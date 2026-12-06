#!/usr/bin/env python3
import bisect, os, sys
sys.setrecursionlimit(20000)
_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'
_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'
_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, _I32: 4, _U32: 4}
stdout = 1
stderr = 2

_IN = None
_INLEN = 0
_IPOS = 0
_OUT = bytearray()
_ARGV = [memoryview(bytearray(a.encode('latin1') + b'\x00')) for a in sys.argv]

_LIVE = {}

class _Ptr:
    __slots__ = ('b', 'o')
    def __init__(self, b, o):
        self.b = b
        self.o = o
    def __getitem__(self, i):
        idx = self.o + i
        if idx < 0:
            raise IndexError('[ASan] negative out-of-bounds pointer read')
        return self.b[idx]
    def __setitem__(self, i, v):
        idx = self.o + i
        if idx < 0:
            raise IndexError('[ASan] negative out-of-bounds pointer write')
        self.b[idx] = v

def _padd(p, k):
    if isinstance(p, _Ptr):
        return _Ptr(p.b, p.o + k)
    return _Ptr(p, k)

def _mv_cast(mv, fmt):
    if mv.format == fmt:
        return mv
    if mv.format == 'B' or fmt == 'B':
        nmv = mv.cast(fmt)
    else:
        tmp = mv.cast('B')
        nmv = tmp.cast(fmt)
        tmp.release()
    ent = _LIVE.get(id(mv.obj))
    if ent is not None:
        ent[1].append(nmv)
    return nmv

def _cast(p, fmt):
    if isinstance(p, _Ptr):
        mv = p.b
        bo = p.o * mv.itemsize
        nmv = _mv_cast(mv, fmt)
        return _Ptr(nmv, bo // nmv.itemsize)
    if isinstance(p, memoryview):
        return _mv_cast(p, fmt)
    return p

def _u32(v):
    return v & 4294967295

def _i32(v):
    return ((v & 4294967295) ^ 2147483648) - 2147483648

def _chk32(v):
    if v < -2147483648 or v > 2147483647:
        raise OverflowError('signed integer overflow')
    return v

def _shl32(a, b):
    if b < 0 or b >= 32:
        raise OverflowError('shift exponent out of range')
    if a < 0:
        raise OverflowError('left shift of negative value')
    v = a << b
    if v < -2147483648 or v > 2147483647:
        raise OverflowError('signed integer overflow')
    return v

def _shr32(a, b):
    if b < 0 or b >= 32:
        raise OverflowError('shift exponent out of range')
    return a >> b

def _cdiv(a, b):
    if a >= 0 and b > 0:
        return a // b
    q = a // b
    return q + 1 if q < 0 and a % b else q

def _cmod(a, b):
    if a >= 0 and b > 0:
        return a % b
    r = a % b
    return r - b if r and ((a < 0) != (b < 0)) else r

def _aset(a, i, v):
    a[i] = v
    return v

def _ainc(a, i, d):
    old = a[i]
    a[i] = old + d
    return old

def _arr(n, fmt):
    return memoryview(bytearray(n * _FMTSZ[fmt])).cast(fmt)

def _slot(fmt, v=0):
    mv = _arr(1, fmt)
    mv[0] = v
    return mv

def _malloc(n, _ln=0):
    sz = (n + 3) & ~3 if n > 0 else 0
    buf = bytearray(sz)
    mv = memoryview(buf).cast(_I32)
    _LIVE[id(buf)] = [buf, [mv], n if n > 0 else 0, _ln]
    return mv

def _calloc(n, sz, _ln=0):
    return _malloc(n * sz, _ln)

def _free(p, _ln=0):
    if p == 0 or p is None:
        return
    if isinstance(p, _Ptr):
        if p.o != 0:
            raise RuntimeError(f'[ASan] invalid free of interior pointer (offset {p.o}) at C line {_ln}')
        mv = p.b
    elif isinstance(p, memoryview):
        mv = p
    else:
        raise RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')
    try:
        bid = id(mv.obj)
    except ValueError:
        raise RuntimeError(f'[ASan] double free detected at C line {_ln}')
    ent = _LIVE.pop(bid, None)
    if ent is None:
        raise RuntimeError(f'[ASan] double or invalid free detected at C line {_ln}')
    for v in ent[1]:
        v.release()

def _check_leaks():
    if not _LIVE or os.environ.get('OTCC_LSAN') == '0':
        return
    items = list(_LIVE.values())
    tot = sum(e[2] for e in items)
    parts = [f'line {e[3]} ({e[2]} B)' for e in items[:16]]
    if len(items) > 16:
        parts.append(f'... +{len(items) - 16} more')
    sys.stderr.write(f'[ASan/LSan] leaked {len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\n')

def _bview(p):
    if isinstance(p, _Ptr):
        mv = p.b
        bo = p.o * mv.itemsize
        if mv.format == 'B':
            return mv, bo, False
        return mv.cast('B'), bo, True
    if p.format == 'B':
        return p, 0, False
    return p.cast('B'), 0, True

def _memcpy(dst, src, n):
    if n > 0:
        db, do, dr = _bview(dst)
        sb, so, sr = _bview(src)
        db[do:do + n] = sb[so:so + n]
        if dr: db.release()
        if sr: sb.release()
    return dst

def _memmove(dst, src, n):
    if n > 0:
        db, do, dr = _bview(dst)
        sb, so, sr = _bview(src)
        db[do:do + n] = bytes(sb[so:so + n])
        if dr: db.release()
        if sr: sb.release()
    return dst

def _memset(dst, c, n):
    if n > 0:
        db, do, dr = _bview(dst)
        db[do:do + n] = bytes([c & 255]) * n
        if dr: db.release()
    return dst

def _getchar():
    global _IN, _INLEN, _IPOS
    if _IN is None:
        _IN = sys.stdin.buffer.read()
        _INLEN = len(_IN)
    if _IPOS >= _INLEN:
        return -1
    c = _IN[_IPOS]
    _IPOS += 1
    return c

def _atoi(p):
    i = 0
    while p[i] in (32, 9, 10, 13): i += 1
    s = 1
    if p[i] == 45: s = -1; i += 1
    elif p[i] == 43: i += 1
    v = 0
    while 48 <= p[i] <= 57:
        v = v * 10 + (p[i] - 48)
        i += 1
    return s * v

def ___fopen_r(p):
    bs = bytearray()
    i = 0
    while p[i] != 0:
        bs.append(p[i])
        i += 1
    try:
        return open(bs.decode('latin1'), 'rb')
    except OSError:
        return 0

def ___fgetc(f):
    b = f.read(1)
    return b[0] if b else -1

def ___fclose(f):
    f.close()

def _putchar(c):
    _OUT.append(c & 255)
    return c & 255

def _cstr(x):
    if isinstance(x, str):
        return x
    bs = bytearray()
    i = 0
    while x[i] != 0:
        bs.append(x[i] & 255)
        i += 1
    return bs.decode('latin1')

def _fmt_c(fmt, args):
    ai = 0
    i = 0
    n = len(fmt)
    out = []
    while i < n:
        if fmt[i] == '%' and i + 1 < n:
            c = fmt[i + 1]
            if c == '%':
                out.append('%')
                i += 2
                continue
            if c == 'd' or c == 'i':
                out.append(str(int(args[ai])))
                ai += 1
                i += 2
                continue
            if c == 'u':
                out.append(str(int(args[ai]) & 4294967295))
                ai += 1
                i += 2
                continue
            if c == 'x':
                out.append(format(int(args[ai]) & 4294967295, 'x'))
                ai += 1
                i += 2
                continue
            if c == 's':
                out.append(_cstr(args[ai]))
                ai += 1
                i += 2
                continue
            if c == 'c':
                out.append(chr(int(args[ai]) & 255))
                ai += 1
                i += 2
                continue
        out.append(fmt[i])
        i += 1
    return ''.join(out).encode('latin1')

def _printf(fmt, *args):
    data = _fmt_c(fmt, args)
    _OUT.extend(data)
    return len(data)

def _fprintf(stream, fmt, *args):
    data = _fmt_c(fmt, args)
    if stream == 2:
        sys.stderr.buffer.write(data)
        sys.stderr.buffer.flush()
    else:
        _OUT.extend(data)
    return len(data)

def _exit(code):
    if int(code) == 0:
        sys.stdout.buffer.write(_OUT)
        _check_leaks()
    sys.exit(int(code))

def _link(mod, name, cfile, cline):
    ex = getattr(mod, '_EXPORTS', None)
    if (ex is not None and name not in ex) or not hasattr(mod, name):
        sys.stderr.write(f"{cfile}:{cline}: link error: undefined reference to '{name}'\n")
        sys.exit(1)
    return getattr(mod, name)

def _run_main(fn, nparams):
    try:
        rc = fn(len(_ARGV), _ARGV) if nparams == 2 else fn()
    except BaseException as e:
        if isinstance(e, SystemExit):
            raise
        tb = e.__traceback__
        frames = []
        while tb is not None:
            frames.append((tb.tb_frame, tb.tb_lineno))
            tb = tb.tb_next
        cfile = '<unknown>'
        cline = 0
        cfunc = '<module>'
        for fr, ln in reversed(frames):
            g = fr.f_globals
            if '_CFILE' in g and '_LMAP' in g and '_LBASE' in g and ln > g['_LBASE']:
                cfile = g['_CFILE']
                cfunc = fr.f_code.co_name
                lmap = g['_LMAP']
                rel = ln - g['_LBASE']
                if lmap:
                    idx = bisect.bisect_right(lmap, (rel, 1000000000)) - 1
                    if idx >= 0:
                        cline = lmap[idx][1]
                break
        if isinstance(e, IndexError):
            msg = str(e) if '[ASan]' in str(e) else f'out-of-bounds memory access ({e})'
        elif isinstance(e, ValueError):
            if 'released' in str(e).lower():
                msg = f'use-after-free ({e})'
            else:
                msg = f'value out of range for typed memory ({e})'
        elif isinstance(e, ZeroDivisionError):
            msg = 'integer division by zero'
        elif isinstance(e, OverflowError):
            msg = str(e)
        else:
            msg = str(e)
        sys.stderr.write(f'{cfile}:{cline}: in {cfunc}(): runtime error: {msg}\n')
        sys.exit(1)
    sys.stdout.buffer.write(_OUT)
    if isinstance(rc, int) and rc != 0:
        sys.exit(rc)
    _check_leaks()

__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

_CFILE = '<stdin>'
_LBASE = sys._getframe().f_lineno
src = 0
src_pos = 0
src_len = 0
src_line = 0
pool = 0
pool_len = 0
ebuf = 0
epos = 0
str_buf = 0
str_len = 0
tok = 0
tok_num = 0
tok_id = 0
tok_is_uns = 0
tok_num_str = 0
loc_name = 0
loc_ptr = 0
loc_bt = 0
loc_arr = 0
loc_esc = 0
n_loc = 0
glb_name = 0
glb_ptr = 0
glb_bt = 0
glb_arr = 0
glb_file = 0
glb_line = 0
glb_stat = 0
n_glb = 0
fn_name = 0
fn_ret = 0
fn_def = 0
fn_file = 0
fn_line = 0
fn_stat = 0
fn_called = 0
fn_cfile = 0
fn_cline = 0
n_fn = 0
inc_dirs = 0
n_inc = 0
opt_werror = 0
eu_calls = 0
n_eu_calls = 0
eu_mod = 0
n_eu_mod = 0
eu_read = 0
n_eu_read = 0
esc_name = 0
n_esc = 0
fn_has_stack = 0
mac_name = 0
mac_val = 0
mac_def = 0
n_mac = 0
pp_active = 0
pp_sp = 0
out_mode = 0
main_nparams = 0
in_hdr_mod = 0
self_mod = 0
ext_name = 0
ext_mod = 0
ext_ptr = 0
ext_bt = 0
n_ext = 0
imp_mod = 0
n_imp = 0
cur_file = 0
err_count = 0
out_line = 0
lmap_py = 0
lmap_c = 0
n_lmap = 0
indent = 0
for_id = 0
expr_is_ptr = 0
expr_is_u32 = 0
expr_sz = 0
in_sizeof = 0
opt_trap = 0
def pool_eq(a, b):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while 1:
        if (pool[(a + i)] != pool[(b + i)]):
            return 0
        if (pool[(a + i)] == 0):
            return 1
        i += 1
    return 0

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (pool[a] != c0):
        return 0
    if (c0 == 0):
        return 1
    if (pool[(a + 1)] != c1):
        return 0
    if (c1 == 0):
        return 1
    if (pool[(a + 2)] != c2):
        return 0
    if (c2 == 0):
        return 1
    if (pool[(a + 3)] != c3):
        return 0
    if (c3 == 0):
        return 1
    if (pool[(a + 4)] != c4):
        return 0
    if (c4 == 0):
        return 1
    if (pool[(a + 5)] != c5):
        return 0
    if (c5 == 0):
        return 1
    if (pool[(a + 6)] != c6):
        return 0
    if (c6 == 0):
        return 1
    if (pool[(a + 7)] != c7):
        return 0
    if (c7 == 0):
        return 1
    if (pool[(a + 8)] != 0):
        return 0
    return 1

def ech(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ebuf[epos] = c
    epos += 1

def eend():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ebuf[epos] = 0
    epos += 1

def ecopy(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (ebuf[(off + i)] != 0):
        ebuf[epos] = ebuf[(off + i)]
        epos += 1
        i += 1

def epool(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (pool[(off + i)] != 0):
        ebuf[epos] = pool[(off + i)]
        epos += 1
        i += 1

def e_int(v):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (v < 0):
        ech(45)
        v = (-v)
    if (v >= 10):
        e_int(_cdiv(v, 10))
    ech((48 + (_cmod(v, 10))))

def e_s2(c0, c1):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ech(c0)
    if c1:
        ech(c1)

def e_s4(c0, c1, c2, c3):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ech(c0)
    if c1:
        ech(c1)
    if c2:
        ech(c2)
    if c3:
        ech(c3)

def e_s6(c0, c1, c2, c3, c4, c5):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ech(c0)
    if c1:
        ech(c1)
    if c2:
        ech(c2)
    if c3:
        ech(c3)
    if c4:
        ech(c4)
    if c5:
        ech(c5)

def print_ebuf(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (ebuf[(off + i)] != 0):
        _putchar(ebuf[(off + i)])
        i += 1

def print_pool(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (pool[(off + i)] != 0):
        _putchar(pool[(off + i)])
        i += 1

def is_py_kw(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if pool_eq_lit(off, 105, 110, 0, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 105, 115, 0, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 111, 114, 0, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 97, 110, 100, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 110, 111, 116, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 100, 101, 102, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 100, 101, 108, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 112, 97, 115, 115, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 102, 114, 111, 109, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 108, 97, 109, 98, 100, 97, 0, 0):
        return 1
    if pool_eq_lit(off, 103, 108, 111, 98, 97, 108, 0, 0):
        return 1
    if pool_eq_lit(off, 105, 109, 112, 111, 114, 116, 0, 0):
        return 1
    if pool_eq_lit(off, 97, 115, 0, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 119, 105, 116, 104, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 116, 114, 121, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 99, 108, 97, 115, 115, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 121, 105, 101, 108, 100, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 114, 97, 105, 115, 101, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 78, 111, 110, 101, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 84, 114, 117, 101, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 70, 97, 108, 115, 101, 0, 0, 0):
        return 1
    return 0

def find_ext(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_ext):
        if pool_eq(ext_name[i], name_off):
            return i
        i += 1
    return (-1)

def nl():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    _putchar(10)
    out_line += 1

def rec_line(c_ln):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((n_lmap < 32760) and ((1 if ((n_lmap == 0) or (lmap_c[(n_lmap - 1)] != c_ln)) else 0))) else 0):
        lmap_py[n_lmap] = (out_line + 1)
        lmap_c[n_lmap] = c_ln
        n_lmap += 1

def err_str(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = off
    while (pool[i] != 0):
        _fprintf(stderr, "%c", pool[i])
        i += 1

def err_loc():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    err_str(cur_file)
    _fprintf(stderr, ":%d: error: ", src_line)

def warn_loc():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    err_str(cur_file)
    if opt_werror:
        _fprintf(stderr, ":%d: error: ", src_line)
        err_count += 1
    else:
        _fprintf(stderr, ":%d: warning: ", src_line)

def eu_reset():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    n_eu_calls = 0
    n_eu_mod = 0
    n_eu_read = 0

def eu_has(arr, n, name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n):
        if pool_eq(arr[i], name_off):
            return 1
        i += 1
    return 0

def eu_note_read(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if in_sizeof:
        return
    if eu_has(eu_mod, n_eu_mod, name_off):
        warn_loc()
        _fprintf(stderr, "unsequenced modification and access to '")
        err_str(name_off)
        _fprintf(stderr, "'\n")
    if (1 if ((n_eu_read < 120) and (0 if eu_has(eu_read, n_eu_read, name_off) else 1)) else 0):
        eu_read[((n_eu_read := n_eu_read + 1) - 1)] = name_off

def eu_note_mod(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if in_sizeof:
        return
    if (1 if (eu_has(eu_mod, n_eu_mod, name_off) or eu_has(eu_read, n_eu_read, name_off)) else 0):
        warn_loc()
        _fprintf(stderr, "unsequenced modification and access to '")
        err_str(name_off)
        _fprintf(stderr, "'\n")
    if (1 if ((n_eu_mod < 120) and (0 if eu_has(eu_mod, n_eu_mod, name_off) else 1)) else 0):
        eu_mod[((n_eu_mod := n_eu_mod + 1) - 1)] = name_off

def err_tok_name(t):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (t == 0):
        _fprintf(stderr, "EOF")
    elif (t == 1):
        _fprintf(stderr, "number")
    elif (t == 2):
        _fprintf(stderr, "string")
    elif (t == 3):
        _fprintf(stderr, "'")
        err_str(tok_id)
        _fprintf(stderr, "'")
    elif (t == 10):
        _fprintf(stderr, "'int'")
    elif (t == 11):
        _fprintf(stderr, "'void'")
    elif (t == 12):
        _fprintf(stderr, "'if'")
    elif (t == 13):
        _fprintf(stderr, "'else'")
    elif (t == 14):
        _fprintf(stderr, "'while'")
    elif (t == 15):
        _fprintf(stderr, "'for'")
    elif (t == 16):
        _fprintf(stderr, "'return'")
    elif (t == 17):
        _fprintf(stderr, "'break'")
    elif (t == 18):
        _fprintf(stderr, "'continue'")
    elif (t == 130):
        _fprintf(stderr, "'char'")
    elif (t == 131):
        _fprintf(stderr, "'short'")
    elif (t == 132):
        _fprintf(stderr, "'unsigned'")
    elif (t == 133):
        _fprintf(stderr, "'signed'")
    elif (t == 134):
        _fprintf(stderr, "'sizeof'")
    elif (t == 135):
        _fprintf(stderr, "'extern'")
    elif (t == 136):
        _fprintf(stderr, "'static'")
    elif (t == 137):
        _fprintf(stderr, "'const'")
    elif (t == 138):
        _fprintf(stderr, "'long'")
    elif (1 if ((t >= 32) and (t < 127)) else 0):
        _fprintf(stderr, "'%c'", t)
    else:
        _fprintf(stderr, "token(%d)", t)

def add_ext(name_off, mod_off, is_ptr, bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (find_ext(name_off) >= 0):
        return
    ext_name[n_ext] = name_off
    ext_mod[n_ext] = mod_off
    ext_ptr[n_ext] = is_ptr
    ext_bt[n_ext] = bt
    n_ext += 1

def ensure_mod_import(mod_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_imp):
        if pool_eq(imp_mod[i], mod_off):
            return
        i += 1
    imp_mod[n_imp] = mod_off
    n_imp += 1
    _printf("import ")
    print_pool(mod_off)
    nl()

def e_py_ident(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((find_loc(off) < 0) and (find_glb(off) < 0)) else 0):
        ei = find_ext(off)
        if (ei >= 0):
            epool(ext_mod[ei])
            ech(46)
    if is_py_kw(off):
        ech(118)
        ech(95)
    epool(off)

def print_py_ident(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((find_loc(off) < 0) and (find_glb(off) < 0)) else 0):
        ei = find_ext(off)
        if (ei >= 0):
            print_pool(ext_mod[ei])
            _putchar(46)
    if is_py_kw(off):
        _printf("v_")
    print_pool(off)

def emit_indent():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < indent):
        _printf("    ")
        i += 1

def e_py_string():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ech(34)
    i = 0
    while (i < str_len):
        c = str_buf[i]
        if (c == 10):
            ech(92)
            ech(110)
        elif (c == 9):
            ech(92)
            ech(116)
        elif (c == 13):
            ech(92)
            ech(114)
        elif (c == 0):
            ech(92)
            ech(120)
            ech(48)
            ech(48)
        elif (c == 92):
            ech(92)
            ech(92)
        elif (c == 34):
            ech(92)
            ech(34)
        else:
            ech(c)
        i += 1
    ech(34)

def is_alpha(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 97) and (c <= 122)) else 0):
        return 1
    if (1 if ((c >= 65) and (c <= 90)) else 0):
        return 1
    if (c == 95):
        return 1
    return 0

def is_digit(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return 1
    return 0

def is_hex(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return 1
    if (1 if ((c >= 97) and (c <= 102)) else 0):
        return 1
    if (1 if ((c >= 65) and (c <= 70)) else 0):
        return 1
    return 0

def hex_val(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return (c - 48)
    if (1 if ((c >= 97) and (c <= 102)) else 0):
        return ((c - 97) + 10)
    return ((c - 65) + 10)

def parse_esc():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    c = src[src_pos]
    src_pos += 1
    if (c == 110):
        return 10
    if (c == 116):
        return 9
    if (c == 114):
        return 13
    if (c == 48):
        return 0
    return c

def find_mac(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_mac):
        if pool_eq(mac_name[i], name_off):
            return i
        i += 1
    return (-1)

def is_mac_def(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = find_mac(name_off)
    if (1 if ((i >= 0) and mac_def[i]) else 0):
        return 1
    return 0

def def_mac(name_off, val):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = find_mac(name_off)
    if (i >= 0):
        mac_val[i] = val
        mac_def[i] = 1
        return
    mac_name[n_mac] = name_off
    mac_val[n_mac] = val
    mac_def[n_mac] = 1
    n_mac += 1

def undef_mac(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = find_mac(name_off)
    if (i >= 0):
        mac_def[i] = 0

def pp_skip_hspace():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    while (1 if ((src_pos < src_len) and ((1 if ((src[src_pos] == 32) or (src[src_pos] == 9)) else 0))) else 0):
        src_pos += 1

def pp_skip_line():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    while (1 if ((src_pos < src_len) and (src[src_pos] != 10)) else 0):
        src_pos += 1
    if (src_pos < src_len):
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    start = pool_len
    while (1 if ((src_pos < src_len) and ((1 if (is_alpha(src[src_pos]) or is_digit(src[src_pos])) else 0))) else 0):
        pool[pool_len] = src[src_pos]
        pool_len += 1
        src_pos += 1
    pool[pool_len] = 0
    pool_len += 1
    return start

def pp_read_atom():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    pp_skip_hspace()
    if (1 if ((1 if ((src_pos >= src_len) or (src[src_pos] == 10)) else 0) or (src[src_pos] == 13)) else 0):
        return 0
    neg = 0
    if (src[src_pos] == 45):
        neg = 1
        src_pos += 1
        pp_skip_hspace()
    if (1 if ((src_pos < src_len) and is_digit(src[src_pos])) else 0):
        v = 0
        if (1 if ((1 if ((src[src_pos] == 48) and ((src_pos + 1) < src_len)) else 0) and ((1 if ((src[(src_pos + 1)] == 120) or (src[(src_pos + 1)] == 88)) else 0))) else 0):
            src_pos += 2
            while (1 if ((src_pos < src_len) and is_hex(src[src_pos])) else 0):
                v = ((v * 16) + hex_val(src[src_pos]))
                src_pos += 1
        else:
            while (1 if ((src_pos < src_len) and is_digit(src[src_pos])) else 0):
                v = ((v * 10) + ((src[src_pos] - 48)))
                src_pos += 1
        return ((-v) if neg else v)
    if (1 if ((src_pos < src_len) and is_alpha(src[src_pos])) else 0):
        id = pp_read_ident()
        idx = find_mac(id)
        v = 0
        if (1 if ((idx >= 0) and mac_def[idx]) else 0):
            v = mac_val[idx]
        return ((-v) if neg else v)
    return 0

def pp_eval_if():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    lhs = pp_read_atom()
    pp_skip_hspace()
    if (1 if ((1 if ((src_pos >= src_len) or (src[src_pos] == 10)) else 0) or (src[src_pos] == 13)) else 0):
        return (lhs != 0)
    c1 = src[src_pos]
    c2 = 0
    if ((src_pos + 1) < src_len):
        c2 = src[(src_pos + 1)]
    if (1 if ((c1 == 62) and (c2 == 61)) else 0):
        src_pos += 2
        return (lhs >= pp_read_atom())
    if (1 if ((c1 == 60) and (c2 == 61)) else 0):
        src_pos += 2
        return (lhs <= pp_read_atom())
    if (1 if ((c1 == 61) and (c2 == 61)) else 0):
        src_pos += 2
        return (lhs == pp_read_atom())
    if (1 if ((c1 == 33) and (c2 == 61)) else 0):
        src_pos += 2
        return (lhs != pp_read_atom())
    if (c1 == 62):
        src_pos += 1
        return (lhs > pp_read_atom())
    if (c1 == 60):
        src_pos += 1
        return (lhs < pp_read_atom())
    return (lhs != 0)

def handle_pp():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    src_pos += 1
    pp_skip_hspace()
    dir = pp_read_ident()
    cur_act = ((1 if ((pp_sp == 0) or pp_active[(pp_sp - 1)]) else 0))
    if pool_eq_lit(dir, 105, 102, 100, 101, 102, 0, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        pp_active[pp_sp] = (1 if ((1 if (cur_act and is_mac_def(id)) else 0)) else 0)
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 110, 100, 101, 102, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        pp_active[pp_sp] = (1 if ((1 if (cur_act and (0 if is_mac_def(id) else 1)) else 0)) else 0)
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 0, 0, 0, 0, 0, 0):
        cond = pp_eval_if()
        pp_active[pp_sp] = (1 if ((1 if (cur_act and cond) else 0)) else 0)
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if (pp_sp > 0):
            parent = (pp_active[(pp_sp - 2)] if ((pp_sp > 1)) else 1)
            pp_active[(pp_sp - 1)] = (1 if ((1 if (parent and (0 if pp_active[(pp_sp - 1)] else 1)) else 0)) else 0)
    elif pool_eq_lit(dir, 101, 110, 100, 105, 102, 0, 0, 0):
        if (pp_sp > 0):
            pp_sp -= 1
    elif pool_eq_lit(dir, 100, 101, 102, 105, 110, 101, 0, 0):
        if cur_act:
            pp_skip_hspace()
            id = pp_read_ident()
            pp_skip_hspace()
            val = 1
            if (1 if ((1 if ((1 if ((src_pos < src_len) and (src[src_pos] != 10)) else 0) and (src[src_pos] != 13)) else 0) and (src[src_pos] != 47)) else 0):
                val = pp_read_atom()
            def_mac(id, val)
    elif pool_eq_lit(dir, 117, 110, 100, 101, 102, 0, 0, 0):
        if cur_act:
            pp_skip_hspace()
            id = pp_read_ident()
            undef_mac(id)
    elif pool_eq_lit(dir, 105, 110, 99, 108, 117, 100, 101, 0):
        if cur_act:
            pp_skip_hspace()
            if (1 if ((src_pos < src_len) and (src[src_pos] == 34)) else 0):
                src_pos += 1
                fname = _cast(_malloc(256, 655), 'B')
                fl = 0
                while (1 if ((1 if ((src_pos < src_len) and (src[src_pos] != 34)) else 0) and (fl < 250)) else 0):
                    fname[fl] = src[src_pos]
                    fl += 1
                    src_pos += 1
                fname[fl] = 0
                inc_line = src_line
                if (1 if ((src_pos < src_len) and (src[src_pos] == 34)) else 0):
                    src_pos += 1
                pp_skip_line()
                base = 0
                k = 0
                while (k < fl):
                    if (1 if ((fname[k] == 47) or (fname[k] == 92)) else 0):
                        base = (k + 1)
                    k += 1
                mod_off = pool_len
                k = base
                while (1 if ((k < fl) and (fname[k] != 46)) else 0):
                    pool[pool_len] = fname[k]
                    pool_len += 1
                    k += 1
                pool[pool_len] = 0
                pool_len += 1
                hfile_off = pool_len
                k = 0
                while (k < fl):
                    pool[pool_len] = fname[k]
                    pool_len += 1
                    k += 1
                pool[pool_len] = 0
                pool_len += 1
                fp = _cast(0, _I32)
                pbuf = _cast(_malloc(512, 696), 'B')
                last_sl = (-1)
                k = 0
                while (pool[(cur_file + k)] != 0):
                    if (1 if ((pool[(cur_file + k)] == 47) or (pool[(cur_file + k)] == 92)) else 0):
                        last_sl = k
                    k += 1
                if (1 if ((last_sl >= 0) and (fname[0] != 47)) else 0):
                    pl = 0
                    k = 0
                    while (1 if ((k <= last_sl) and (pl < 250)) else 0):
                        pbuf[((pl := pl + 1) - 1)] = pool[(cur_file + k)]
                        k += 1
                    k = 0
                    while (1 if ((k < fl) and (pl < 500)) else 0):
                        pbuf[((pl := pl + 1) - 1)] = fname[((k := k + 1) - 1)]
                    pbuf[pl] = 0
                    fp = _cast(___fopen_r(pbuf), _I32)
                if (fp == 0):
                    fp = _cast(___fopen_r(fname), _I32)
                ii = 0
                while (1 if ((fp == 0) and (ii < n_inc)) else 0):
                    pl = 0
                    d = inc_dirs[ii]
                    while (1 if ((pool[d] != 0) and (pl < 250)) else 0):
                        pbuf[((pl := pl + 1) - 1)] = pool[((d := d + 1) - 1)]
                    if (1 if ((pl > 0) and (pbuf[(pl - 1)] != 47)) else 0):
                        pbuf[((pl := pl + 1) - 1)] = 47
                    k = 0
                    while (1 if ((k < fl) and (pl < 500)) else 0):
                        pbuf[((pl := pl + 1) - 1)] = fname[((k := k + 1) - 1)]
                    pbuf[pl] = 0
                    fp = _cast(___fopen_r(pbuf), _I32)
                    ii += 1
                _free(pbuf, 727)
                _free(fname, 728)
                if (fp == 0):
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hbuf = _cast(_malloc((131072 * 4), 736), _I32)
                hlen = 0
                while (hlen < 131060):
                    ch = ___fgetc(fp)
                    if (ch < 0):
                        break
                    hbuf[hlen] = ch
                    hlen += 1
                ___fclose(fp)
                s_src = src
                s_pos = src_pos
                s_len = src_len
                s_line = src_line
                s_tok = tok
                s_num = tok_num
                s_id = tok_id
                s_uns = tok_is_uns
                s_nstr = tok_num_str
                s_hdr = in_hdr_mod
                s_cfile = cur_file
                src = hbuf
                src_pos = 0
                src_len = hlen
                src_line = 1
                if (out_mode != 0):
                    in_hdr_mod = mod_off
                cur_file = hfile_off
                next_tok()
                parse_program()
                src = s_src
                src_pos = s_pos
                src_len = s_len
                src_line = s_line
                tok = s_tok
                tok_num = s_num
                tok_id = s_id
                tok_is_uns = s_uns
                tok_num_str = s_nstr
                in_hdr_mod = s_hdr
                cur_file = s_cfile
                _free(hbuf, 758)
                return
    pp_skip_line()

def is_mem_fn(a):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if pool_eq_lit(a, 109, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 99, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 102, 114, 101, 101, 0, 0, 0, 0):
        return 1
    return 0

def is_bitwidth(a):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((pool[a] != 95) or (pool[(a + 1)] != 95)) else 0):
        return 0
    if (1 if ((1 if ((pool[(a + 2)] != 98) or (pool[(a + 3)] != 105)) else 0) or (pool[(a + 4)] != 116)) else 0):
        return 0
    if (1 if ((1 if ((pool[(a + 5)] != 119) or (pool[(a + 6)] != 105)) else 0) or (pool[(a + 7)] != 100)) else 0):
        return 0
    if (1 if ((1 if ((pool[(a + 8)] != 116) or (pool[(a + 9)] != 104)) else 0) or (pool[(a + 10)] != 0)) else 0):
        return 0
    return 1

def next_tok():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    while 1:
        while (1 if ((src_pos < src_len) and ((1 if ((1 if ((1 if ((src[src_pos] == 32) or (src[src_pos] == 9)) else 0) or (src[src_pos] == 13)) else 0) or (src[src_pos] == 10)) else 0))) else 0):
            if (src[src_pos] == 10):
                src_line += 1
            src_pos += 1
        if (src_pos >= src_len):
            tok = 0
            return
        if (src[src_pos] == 35):
            handle_pp()
            continue
        if (1 if ((pp_sp > 0) and (0 if pp_active[(pp_sp - 1)] else 1)) else 0):
            pp_skip_line()
            continue
        if (1 if ((1 if ((src[src_pos] == 47) and ((src_pos + 1) < src_len)) else 0) and (src[(src_pos + 1)] == 47)) else 0):
            while (1 if ((src_pos < src_len) and (src[src_pos] != 10)) else 0):
                src_pos += 1
            continue
        if (1 if ((1 if ((src[src_pos] == 47) and ((src_pos + 1) < src_len)) else 0) and (src[(src_pos + 1)] == 42)) else 0):
            src_pos += 2
            while (1 if (((src_pos + 1) < src_len) and (0 if ((1 if ((src[src_pos] == 42) and (src[(src_pos + 1)] == 47)) else 0)) else 1)) else 0):
                if (src[src_pos] == 10):
                    src_line += 1
                src_pos += 1
            if ((src_pos + 1) < src_len):
                src_pos += 2
            continue
        break
    c = src[src_pos]
    if is_digit(c):
        v = 0
        nstart = pool_len
        if (1 if ((1 if ((c == 48) and ((src_pos + 1) < src_len)) else 0) and ((1 if ((src[(src_pos + 1)] == 120) or (src[(src_pos + 1)] == 88)) else 0))) else 0):
            pool[((pool_len := pool_len + 1) - 1)] = 48
            pool[((pool_len := pool_len + 1) - 1)] = 120
            src_pos += 2
            while (1 if ((src_pos < src_len) and is_hex(src[src_pos])) else 0):
                pool[((pool_len := pool_len + 1) - 1)] = src[src_pos]
                if (v < 134217728):
                    v = ((v * 16) + hex_val(src[src_pos]))
                src_pos += 1
        else:
            while (1 if ((src_pos < src_len) and is_digit(src[src_pos])) else 0):
                pool[((pool_len := pool_len + 1) - 1)] = src[src_pos]
                if (v < 214748364):
                    v = ((v * 10) + ((src[src_pos] - 48)))
                src_pos += 1
        pool[((pool_len := pool_len + 1) - 1)] = 0
        is_u = 0
        l_cnt = 0
        while (1 if ((src_pos < src_len) and ((1 if ((1 if ((1 if ((src[src_pos] == 117) or (src[src_pos] == 85)) else 0) or (src[src_pos] == 108)) else 0) or (src[src_pos] == 76)) else 0))) else 0):
            if (1 if ((src[src_pos] == 117) or (src[src_pos] == 85)) else 0):
                is_u = 1
            else:
                l_cnt += 1
            src_pos += 1
        if (l_cnt >= 2):
            err_loc()
            _fprintf(stderr, "long long literal suffix is not supported\n")
            err_count += 1
        tok = 1
        tok_num = v
        tok_is_uns = is_u
        tok_num_str = nstart
        return
    if (c == 39):
        src_pos += 1
        v = 0
        if (src[src_pos] == 92):
            src_pos += 1
            v = parse_esc()
        else:
            v = src[src_pos]
            src_pos += 1
        if (src[src_pos] == 39):
            src_pos += 1
        tok = 1
        tok_num = v
        tok_is_uns = 0
        tok_num_str = (-1)
        return
    if (c == 34):
        src_pos += 1
        str_len = 0
        while (1 if ((src_pos < src_len) and (src[src_pos] != 34)) else 0):
            ch = 0
            if (src[src_pos] == 92):
                src_pos += 1
                ch = parse_esc()
            else:
                ch = src[src_pos]
                src_pos += 1
            str_buf[str_len] = ch
            str_len += 1
        if (src[src_pos] == 34):
            src_pos += 1
        tok = 2
        return
    if is_alpha(c):
        start = pool_len
        while (1 if ((src_pos < src_len) and ((1 if (is_alpha(src[src_pos]) or is_digit(src[src_pos])) else 0))) else 0):
            pool[pool_len] = src[src_pos]
            pool_len += 1
            src_pos += 1
        pool[pool_len] = 0
        pool_len += 1
        tok_id = start
        if pool_eq_lit(start, 105, 110, 116, 0, 0, 0, 0, 0):
            tok = 10
            return
        if pool_eq_lit(start, 118, 111, 105, 100, 0, 0, 0, 0):
            tok = 11
            return
        if pool_eq_lit(start, 105, 102, 0, 0, 0, 0, 0, 0):
            tok = 12
            return
        if pool_eq_lit(start, 101, 108, 115, 101, 0, 0, 0, 0):
            tok = 13
            return
        if pool_eq_lit(start, 119, 104, 105, 108, 101, 0, 0, 0):
            tok = 14
            return
        if pool_eq_lit(start, 102, 111, 114, 0, 0, 0, 0, 0):
            tok = 15
            return
        if pool_eq_lit(start, 114, 101, 116, 117, 114, 110, 0, 0):
            tok = 16
            return
        if pool_eq_lit(start, 98, 114, 101, 97, 107, 0, 0, 0):
            tok = 17
            return
        if pool_eq_lit(start, 99, 111, 110, 116, 105, 110, 117, 101):
            tok = 18
            return
        if pool_eq_lit(start, 99, 104, 97, 114, 0, 0, 0, 0):
            tok = 130
            return
        if pool_eq_lit(start, 115, 104, 111, 114, 116, 0, 0, 0):
            tok = 131
            return
        if pool_eq_lit(start, 117, 110, 115, 105, 103, 110, 101, 100):
            tok = 132
            return
        if pool_eq_lit(start, 115, 105, 103, 110, 101, 100, 0, 0):
            tok = 133
            return
        if pool_eq_lit(start, 115, 105, 122, 101, 111, 102, 0, 0):
            tok = 134
            return
        if pool_eq_lit(start, 101, 120, 116, 101, 114, 110, 0, 0):
            tok = 135
            return
        if pool_eq_lit(start, 115, 116, 97, 116, 105, 99, 0, 0):
            tok = 136
            return
        if pool_eq_lit(start, 99, 111, 110, 115, 116, 0, 0, 0):
            tok = 137
            return
        if pool_eq_lit(start, 108, 111, 110, 103, 0, 0, 0, 0):
            tok = 138
            return
        midx = find_mac(start)
        if (1 if ((midx >= 0) and mac_def[midx]) else 0):
            tok = 1
            tok_num = mac_val[midx]
            tok_is_uns = 0
            tok_num_str = (-1)
            return
        tok = 3
        return
    c2 = 0
    if ((src_pos + 1) < src_len):
        c2 = src[(src_pos + 1)]
    if (1 if ((c == 61) and (c2 == 61)) else 0):
        src_pos += 2
        tok = 20
        return
    if (1 if ((c == 33) and (c2 == 61)) else 0):
        src_pos += 2
        tok = 21
        return
    if (1 if ((c == 60) and (c2 == 61)) else 0):
        src_pos += 2
        tok = 22
        return
    if (1 if ((c == 62) and (c2 == 61)) else 0):
        src_pos += 2
        tok = 23
        return
    if (1 if ((c == 38) and (c2 == 38)) else 0):
        src_pos += 2
        tok = 24
        return
    if (1 if ((c == 124) and (c2 == 124)) else 0):
        src_pos += 2
        tok = 25
        return
    c3 = 0
    if ((src_pos + 2) < src_len):
        c3 = src[(src_pos + 2)]
    if (1 if ((1 if ((c == 60) and (c2 == 60)) else 0) and (c3 == 61)) else 0):
        src_pos += 3
        tok = 35
        return
    if (1 if ((1 if ((c == 62) and (c2 == 62)) else 0) and (c3 == 61)) else 0):
        src_pos += 3
        tok = 36
        return
    if (1 if ((c == 60) and (c2 == 60)) else 0):
        src_pos += 2
        tok = 26
        return
    if (1 if ((c == 62) and (c2 == 62)) else 0):
        src_pos += 2
        tok = 27
        return
    if (1 if ((c == 43) and (c2 == 43)) else 0):
        src_pos += 2
        tok = 28
        return
    if (1 if ((c == 45) and (c2 == 45)) else 0):
        src_pos += 2
        tok = 29
        return
    if (1 if ((c == 43) and (c2 == 61)) else 0):
        src_pos += 2
        tok = 30
        return
    if (1 if ((c == 45) and (c2 == 61)) else 0):
        src_pos += 2
        tok = 31
        return
    if (1 if ((c == 42) and (c2 == 61)) else 0):
        src_pos += 2
        tok = 32
        return
    if (1 if ((c == 47) and (c2 == 61)) else 0):
        src_pos += 2
        tok = 33
        return
    if (1 if ((c == 37) and (c2 == 61)) else 0):
        src_pos += 2
        tok = 34
        return
    src_pos += 1
    tok = c

def expect(ch):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (tok != ch):
        err_loc()
        _fprintf(stderr, "expected ")
        err_tok_name(ch)
        _fprintf(stderr, ", got ")
        err_tok_name(tok)
        _fprintf(stderr, "\n")
        _exit(1)
    next_tok()

def is_type_tok(t):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((t == 10) or (t == 11)) else 0):
        return 1
    if (1 if ((t >= 130) and (t <= 133)) else 0):
        return 1
    if (1 if ((1 if ((t == 136) or (t == 137)) else 0) or (t == 138)) else 0):
        return 1
    return 0

def bt_size(bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((bt == 2) or (bt == 3)) else 0):
        return 1
    if (1 if ((bt == 4) or (bt == 5)) else 0):
        return 2
    return 4

def parse_base_type():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    is_uns = 0
    kind = 0
    l_cnt = 0
    while is_type_tok(tok):
        if (tok == 132):
            is_uns = 1
        elif (tok == 130):
            kind = 1
        elif (tok == 131):
            kind = 2
        elif (tok == 11):
            kind = 3
        elif (tok == 138):
            l_cnt += 1
        next_tok()
    if (l_cnt >= 2):
        err_loc()
        _fprintf(stderr, "long long is not supported (long is 4 bytes)\n")
        err_count += 1
    if (kind == 3):
        return 7
    if (kind == 1):
        return (3 if is_uns else 2)
    if (kind == 2):
        return (5 if is_uns else 4)
    return (6 if is_uns else 1)

def check_unsigned_scalar(name, bt, pk, arr_n):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((1 if ((pk == 0) and (arr_n == 0)) else 0) and ((1 if ((1 if ((bt == 3) or (bt == 5)) else 0) or (bt == 6)) else 0))) else 0):
        err_loc()
        _fprintf(stderr, "unsigned scalar '")
        err_str(name)
        _fprintf(stderr, "' is not supported; use unsigned pointer/array or explicit cast\n")
        err_count += 1

def e_fmt_tok(bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (bt == 2):
        ech(39)
        ech(98)
        ech(39)
    elif (bt == 3):
        ech(39)
        ech(66)
        ech(39)
    elif (bt == 4):
        ech(39)
        ech(104)
        ech(39)
    elif (bt == 5):
        ech(39)
        ech(72)
        ech(39)
    elif (bt == 6):
        e_s4(95, 85, 51, 50)
    else:
        e_s4(95, 73, 51, 50)

def print_fmt_tok(bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (bt == 2):
        _printf("'b'")
    elif (bt == 3):
        _printf("'B'")
    elif (bt == 4):
        _printf("'h'")
    elif (bt == 5):
        _printf("'H'")
    elif (bt == 6):
        _printf("_U32")
    else:
        _printf("_I32")

def find_loc(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = (n_loc - 1)
    while (i >= 0):
        if pool_eq(loc_name[i], name_off):
            return i
        i -= 1
    return (-1)

def find_glb(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = (n_glb - 1)
    while (i >= 0):
        if pool_eq(glb_name[i], name_off):
            return i
        i -= 1
    return (-1)

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    loc_name[n_loc] = name_off
    loc_ptr[n_loc] = is_ptr
    loc_bt[n_loc] = bt
    loc_arr[n_loc] = arr_n
    loc_esc[n_loc] = is_esc
    n_loc += 1

def is_esc_name(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_esc):
        if pool_eq(esc_name[i], name_off):
            return 1
        i += 1
    return 0

def is_loc_esc(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    idx = find_loc(name_off)
    if (idx >= 0):
        return loc_esc[idx]
    return 0

def get_sym_bt(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    idx = find_loc(name_off)
    if (idx >= 0):
        return loc_bt[idx]
    idx = find_glb(name_off)
    if (idx >= 0):
        return glb_bt[idx]
    idx = find_ext(name_off)
    if (idx >= 0):
        return ext_bt[idx]
    return 1

def get_sym_arr(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    idx = find_loc(name_off)
    if (idx >= 0):
        return loc_arr[idx]
    idx = find_glb(name_off)
    if (idx >= 0):
        return glb_arr[idx]
    return 0

def scan_fn_body():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    n_esc = 0
    fn_has_stack = 0
    p = src_pos
    depth = 1
    prev_ch = 123
    after_type = 0
    while (1 if ((p < src_len) and (depth > 0)) else 0):
        c = src[p]
        if (1 if ((1 if ((1 if ((c == 32) or (c == 9)) else 0) or (c == 10)) else 0) or (c == 13)) else 0):
            p += 1
            continue
        if (1 if ((1 if ((c == 47) and ((p + 1) < src_len)) else 0) and (src[(p + 1)] == 47)) else 0):
            p += 2
            while (1 if ((p < src_len) and (src[p] != 10)) else 0):
                p += 1
            continue
        if (1 if ((1 if ((c == 47) and ((p + 1) < src_len)) else 0) and (src[(p + 1)] == 42)) else 0):
            p += 2
            while (1 if (((p + 1) < src_len) and (0 if ((1 if ((src[p] == 42) and (src[(p + 1)] == 47)) else 0)) else 1)) else 0):
                p += 1
            if ((p + 1) < src_len):
                p += 2
            continue
        if (1 if ((c == 34) or (c == 39)) else 0):
            q = c
            p += 1
            while (1 if ((p < src_len) and (src[p] != q)) else 0):
                if (1 if ((src[p] == 92) and ((p + 1) < src_len)) else 0):
                    p += 2
                else:
                    p += 1
            if (p < src_len):
                p += 1
            prev_ch = q
            continue
        if (c == 123):
            depth += 1
            prev_ch = c
            after_type = 0
            p += 1
            continue
        if (c == 125):
            depth -= 1
            prev_ch = c
            after_type = 0
            p += 1
            continue
        if (1 if ((1 if ((1 if ((c == 59) or (c == 40)) else 0) or (c == 41)) else 0) or (c == 61)) else 0):
            prev_ch = c
            after_type = 0
            p += 1
            continue
        if (c == 91):
            if after_type:
                fn_has_stack = 1
            prev_ch = c
            p += 1
            continue
        if (c == 38):
            if (1 if (((p + 1) < src_len) and (src[(p + 1)] == 38)) else 0):
                p += 2
                prev_ch = 38
                continue
            is_unary_amp = 1
            if (1 if ((1 if ((1 if (is_alpha(prev_ch) or is_digit(prev_ch)) else 0) or (prev_ch == 41)) else 0) or (prev_ch == 93)) else 0):
                is_unary_amp = 0
            p += 1
            if is_unary_amp:
                while (1 if ((p < src_len) and ((1 if ((src[p] == 32) or (src[p] == 9)) else 0))) else 0):
                    p += 1
                if (1 if ((p < src_len) and is_alpha(src[p])) else 0):
                    id_s = pool_len
                    while (1 if ((p < src_len) and ((1 if (is_alpha(src[p]) or is_digit(src[p])) else 0))) else 0):
                        pool[((pool_len := pool_len + 1) - 1)] = src[((p := p + 1) - 1)]
                    pool[((pool_len := pool_len + 1) - 1)] = 0
                    q = p
                    while (1 if ((q < src_len) and ((1 if ((src[q] == 32) or (src[q] == 9)) else 0))) else 0):
                        q += 1
                    if (1 if ((q >= src_len) or (src[q] != 91)) else 0):
                        if (1 if ((0 if is_esc_name(id_s) else 1) and (n_esc < 120)) else 0):
                            esc_name[((n_esc := n_esc + 1) - 1)] = id_s
                            fn_has_stack = 1
                    prev_ch = 97
                    continue
            prev_ch = 38
            continue
        if is_alpha(c):
            saved_pl = pool_len
            while (1 if ((p < src_len) and ((1 if (is_alpha(src[p]) or is_digit(src[p])) else 0))) else 0):
                pool[((pool_len := pool_len + 1) - 1)] = src[((p := p + 1) - 1)]
            pool[((pool_len := pool_len + 1) - 1)] = 0
            if (1 if ((1 if ((1 if ((1 if ((1 if ((1 if ((1 if (pool_eq_lit(saved_pl, 105, 110, 116, 0, 0, 0, 0, 0) or pool_eq_lit(saved_pl, 99, 104, 97, 114, 0, 0, 0, 0)) else 0) or pool_eq_lit(saved_pl, 115, 104, 111, 114, 116, 0, 0, 0)) else 0) or pool_eq_lit(saved_pl, 108, 111, 110, 103, 0, 0, 0, 0)) else 0) or pool_eq_lit(saved_pl, 117, 110, 115, 105, 103, 110, 101, 100)) else 0) or pool_eq_lit(saved_pl, 115, 105, 103, 110, 101, 100, 0, 0)) else 0) or pool_eq_lit(saved_pl, 99, 111, 110, 115, 116, 0, 0, 0)) else 0) or pool_eq_lit(saved_pl, 115, 116, 97, 116, 105, 99, 0, 0)) else 0):
                after_type = 1
            pool_len = saved_pl
            prev_ch = 97
            continue
        prev_ch = c
        p += 1

def find_fn(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_fn):
        if pool_eq(fn_name[i], name_off):
            return i
        i += 1
    return (-1)

def reg_fn(name_off, ret_kind, def_kind, is_stat, dline):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = find_fn(name_off)
    if (i >= 0):
        fn_ret[i] = ret_kind
        if (def_kind == 1):
            if (fn_def[i] == 1):
                err_str(cur_file)
                _fprintf(stderr, ":%d: error: redefinition of '", dline)
                err_str(name_off)
                _fprintf(stderr, "'\n")
                err_str(fn_file[i])
                _fprintf(stderr, ":%d: note: previous definition is here\n", fn_line[i])
                err_count += 1
            else:
                fn_def[i] = 1
                fn_file[i] = cur_file
                fn_line[i] = dline
                fn_stat[i] = is_stat
        elif (1 if ((def_kind == 2) and (fn_def[i] == 0)) else 0):
            fn_def[i] = 2
        return i
    fn_name[n_fn] = name_off
    fn_ret[n_fn] = ret_kind
    fn_def[n_fn] = def_kind
    fn_file[n_fn] = cur_file
    fn_line[n_fn] = dline
    fn_stat[n_fn] = is_stat
    fn_called[n_fn] = 0
    fn_cfile[n_fn] = cur_file
    fn_cline[n_fn] = dline
    n_fn += 1
    return (n_fn - 1)

def get_fn_ret(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if pool_eq_lit(name_off, 109, 97, 108, 108, 111, 99, 0, 0):
        return 7
    if pool_eq_lit(name_off, 99, 97, 108, 108, 111, 99, 0, 0):
        return 7
    if pool_eq_lit(name_off, 109, 101, 109, 99, 112, 121, 0, 0):
        return 7
    if pool_eq_lit(name_off, 109, 101, 109, 109, 111, 118, 101, 0):
        return 7
    if pool_eq_lit(name_off, 109, 101, 109, 115, 101, 116, 0, 0):
        return 7
    if (1 if ((1 if ((1 if ((1 if ((1 if ((1 if ((1 if ((1 if ((1 if ((pool[name_off] == 95) and (pool[(name_off + 1)] == 95)) else 0) and (pool[(name_off + 2)] == 102)) else 0) and (pool[(name_off + 3)] == 111)) else 0) and (pool[(name_off + 4)] == 112)) else 0) and (pool[(name_off + 5)] == 101)) else 0) and (pool[(name_off + 6)] == 110)) else 0) and (pool[(name_off + 7)] == 95)) else 0) and (pool[(name_off + 8)] == 114)) else 0) and (pool[(name_off + 9)] == 0)) else 0):
        return 7
    i = 0
    while (i < n_fn):
        if pool_eq(fn_name[i], name_off):
            return fn_ret[i]
        i += 1
    return 0

def is_sym_ptr(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    idx = find_loc(name_off)
    if (idx >= 0):
        return loc_ptr[idx]
    idx = find_glb(name_off)
    if (idx >= 0):
        return glb_ptr[idx]
    idx = find_ext(name_off)
    if (idx >= 0):
        return ext_ptr[idx]
    return 0

def is_builtin_fn(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if pool_eq_lit(name_off, 103, 101, 116, 99, 104, 97, 114, 0):
        return 1
    if pool_eq_lit(name_off, 112, 117, 116, 99, 104, 97, 114, 0):
        return 1
    if pool_eq_lit(name_off, 112, 114, 105, 110, 116, 102, 0, 0):
        return 1
    if pool_eq_lit(name_off, 102, 112, 114, 105, 110, 116, 102, 0):
        return 1
    if pool_eq_lit(name_off, 109, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(name_off, 99, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(name_off, 102, 114, 101, 101, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(name_off, 101, 120, 105, 116, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(name_off, 109, 101, 109, 99, 112, 121, 0, 0):
        return 1
    if pool_eq_lit(name_off, 109, 101, 109, 109, 111, 118, 101, 0):
        return 1
    if pool_eq_lit(name_off, 109, 101, 109, 115, 101, 116, 0, 0):
        return 1
    if pool_eq_lit(name_off, 97, 116, 111, 105, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(name_off, 95, 95, 102, 103, 101, 116, 99, 0):
        return 1
    if pool_eq_lit(name_off, 95, 95, 102, 99, 108, 111, 115, 101):
        return 1
    if (1 if ((1 if ((1 if ((1 if ((1 if ((1 if ((1 if ((1 if ((1 if ((pool[name_off] == 95) and (pool[(name_off + 1)] == 95)) else 0) and (pool[(name_off + 2)] == 102)) else 0) and (pool[(name_off + 3)] == 111)) else 0) and (pool[(name_off + 4)] == 112)) else 0) and (pool[(name_off + 5)] == 101)) else 0) and (pool[(name_off + 6)] == 110)) else 0) and (pool[(name_off + 7)] == 95)) else 0) and (pool[(name_off + 8)] == 114)) else 0) and (pool[(name_off + 9)] == 0)) else 0):
        return 1
    return 0

def parse_primary():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (tok == 1):
        s = epos
        if (tok_num_str >= 0):
            epool(tok_num_str)
        else:
            e_int(tok_num)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = tok_is_uns
        expr_sz = 4
        next_tok()
        return s
    if (tok == 2):
        s = epos
        e_py_string()
        eend()
        expr_is_ptr = 1
        expr_is_u32 = 0
        expr_sz = (str_len + 1)
        next_tok()
        return s
    if (tok == 40):
        next_tok()
        inner = parse_expr()
        ip = expr_is_ptr
        iu = expr_is_u32
        isz = expr_sz
        expect(41)
        cur = epos
        ech(40)
        ecopy(inner)
        ech(41)
        eend()
        while (tok == 91):
            next_tok()
            idx = parse_expr()
            expect(93)
            nxt = epos
            ecopy(cur)
            ech(91)
            ecopy(idx)
            ech(93)
            eend()
            cur = nxt
            isz = (bt_size(ip) if ((1 if ((ip >= 1) and (ip <= 6)) else 0)) else 4)
            iu = (1 if ((ip == 6)) else 0)
            ip = 0
        expr_is_ptr = ip
        expr_is_u32 = iu
        expr_sz = isz
        return cur
    if (tok == 3):
        name = tok_id
        next_tok()
        if (tok == 40):
            call_line = src_line
            prev_calls = n_eu_calls
            next_tok()
            args = _cast(_malloc((32 * 4), 1357), _I32)
            nargs = 0
            if (tok != 41):
                while 1:
                    args[nargs] = parse_assign()
                    nargs += 1
                    if (tok == 44):
                        next_tok()
                        continue
                    break
            expect(41)
            if (1 if ((0 if in_sizeof else 1) and (0 if is_bitwidth(name) else 1)) else 0):
                fidx = find_fn(name)
                if (1 if ((fidx >= 0) and (0 if fn_called[fidx] else 1)) else 0):
                    fn_called[fidx] = 1
                    fn_cfile[fidx] = cur_file
                    fn_cline[fidx] = call_line
                if eu_has(eu_calls, prev_calls, name):
                    warn_loc()
                    _fprintf(stderr, "unsequenced side effects: '")
                    err_str(name)
                    _fprintf(stderr, "' called twice; evaluation order is unspecified in C\n")
                if (n_eu_calls < 120):
                    eu_calls[((n_eu_calls := n_eu_calls + 1) - 1)] = name
            if (1 if (is_bitwidth(name) and (nargs == 1)) else 0):
                s = epos
                ech(40)
                ech(40)
                ecopy(args[0])
                e_s6(41, 32, 38, 32, 52, 50)
                e_s6(57, 52, 57, 54, 55, 50)
                e_s6(57, 53, 41, 46, 98, 105)
                e_s6(116, 95, 108, 101, 110, 103)
                e_s4(116, 104, 40, 41)
                eend()
                _free(args, 1393)
                expr_is_ptr = 0
                expr_is_u32 = 0
                expr_sz = 4
                return s
            s = epos
            if is_builtin_fn(name):
                ech(95)
                epool(name)
            else:
                e_py_ident(name)
            ech(40)
            i = 0
            while (i < nargs):
                if (i > 0):
                    ech(44)
                    ech(32)
                ecopy(args[i])
                i += 1
            if is_mem_fn(name):
                if (nargs > 0):
                    ech(44)
                    ech(32)
                e_int(src_line)
            ech(41)
            eend()
            _free(args, 1419)
            expr_is_ptr = get_fn_ret(name)
            expr_is_u32 = 0
            expr_sz = (8 if expr_is_ptr else 4)
            return s
        if (1 if ((tok == 28) or (tok == 29)) else 0):
            is_inc = ((tok == 28))
            eu_note_mod(name)
            next_tok()
            s = epos
            do_t = (1 if ((1 if (opt_trap and (is_sym_ptr(name) == 0)) else 0)) else 0)
            if is_loc_esc(name):
                e_s6(95, 97, 105, 110, 99, 40)
                e_py_ident(name)
                e_s4(44, 32, 48, 44)
                ech(32)
                if is_inc:
                    ech(49)
                else:
                    ech(45)
                    ech(49)
                ech(41)
            elif do_t:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
                e_py_ident(name)
                if is_inc:
                    e_s6(32, 43, 32, 49, 41, 41)
                else:
                    e_s6(32, 45, 32, 49, 41, 41)
                if is_inc:
                    e_s6(32, 45, 32, 49, 41, 0)
                else:
                    e_s6(32, 43, 32, 49, 41, 0)
            else:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                e_py_ident(name)
                if is_inc:
                    e_s6(32, 43, 32, 49, 41, 32)
                else:
                    e_s6(32, 45, 32, 49, 41, 32)
                if is_inc:
                    e_s4(45, 32, 49, 41)
                else:
                    e_s4(43, 32, 49, 41)
            eend()
            expr_is_ptr = 0
            expr_is_u32 = 0
            expr_sz = 4
            return s
        if (tok == 91):
            apk = is_sym_ptr(name)
            cur = epos
            e_py_ident(name)
            eend()
            depth = 0
            while (tok == 91):
                next_tok()
                idx = parse_expr()
                expect(93)
                depth += 1
                if (1 if ((tok == 28) or (tok == 29)) else 0):
                    is_inc = ((tok == 28))
                    next_tok()
                    s = epos
                    e_s6(95, 97, 105, 110, 99, 40)
                    ecopy(cur)
                    ech(44)
                    ech(32)
                    ecopy(idx)
                    ech(44)
                    ech(32)
                    if is_inc:
                        ech(49)
                    else:
                        ech(45)
                        ech(49)
                    ech(41)
                    eend()
                    expr_is_ptr = 0
                    expr_is_u32 = (1 if ((1 if ((depth == 1) and (apk == 6)) else 0)) else 0)
                    expr_sz = (bt_size(apk) if ((1 if ((1 if ((depth == 1) and (apk >= 1)) else 0) and (apk <= 6)) else 0)) else 4)
                    return s
                nxt = epos
                ecopy(cur)
                ech(91)
                ecopy(idx)
                ech(93)
                eend()
                cur = nxt
            expr_is_ptr = 0
            expr_is_u32 = (1 if ((1 if ((depth == 1) and (apk == 6)) else 0)) else 0)
            expr_sz = (bt_size(apk) if ((1 if ((1 if ((depth == 1) and (apk >= 1)) else 0) and (apk <= 6)) else 0)) else 4)
            return cur
        eu_note_read(name)
        s = epos
        if is_loc_esc(name):
            e_py_ident(name)
            ech(91)
            ech(48)
            ech(93)
        else:
            e_py_ident(name)
        eend()
        spk = is_sym_ptr(name)
        sarr = get_sym_arr(name)
        sbt = get_sym_bt(name)
        expr_is_ptr = spk
        expr_is_u32 = 0
        if (sarr > 0):
            expr_sz = (sarr * bt_size(sbt))
        elif (spk > 0):
            expr_sz = 8
        else:
            expr_sz = bt_size(sbt)
        return s
    err_loc()
    _fprintf(stderr, "unexpected ")
    err_tok_name(tok)
    _fprintf(stderr, " in expression\n")
    _exit(1)
    return 0

def parse_unary():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (tok == 134):
        next_tok()
        sz = 4
        if (tok == 40):
            saved_pos = src_pos
            saved_line = src_line
            saved_pool = pool_len
            saved_uns = tok_is_uns
            saved_nstr = tok_num_str
            next_tok()
            if is_type_tok(tok):
                bt = parse_base_type()
                is_p = 0
                while (tok == 42):
                    is_p = 1
                    next_tok()
                    if (tok == 137):
                        next_tok()
                expect(41)
                if is_p:
                    sz = 8
                else:
                    sz = bt_size(bt)
            else:
                src_pos = saved_pos
                src_line = saved_line
                pool_len = saved_pool
                tok_is_uns = saved_uns
                tok_num_str = saved_nstr
                tok = 40
                saved_epos = epos
                in_sizeof += 1
                parse_unary()
                sz = expr_sz
                in_sizeof -= 1
                epos = saved_epos
        else:
            saved_epos = epos
            in_sizeof += 1
            parse_unary()
            sz = expr_sz
            in_sizeof -= 1
            epos = saved_epos
        s = epos
        e_int(sz)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = 0
        expr_sz = 4
        return s
    if (tok == 40):
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        next_tok()
        if is_type_tok(tok):
            bt = parse_base_type()
            is_p = 0
            while (tok == 42):
                is_p = 1
                next_tok()
                if (tok == 137):
                    next_tok()
            expect(41)
            a = parse_unary()
            s = epos
            if is_p:
                if (1 if ((bt >= 1) and (bt <= 6)) else 0):
                    e_s6(95, 99, 97, 115, 116, 40)
                    ecopy(a)
                    ech(44)
                    ech(32)
                    e_fmt_tok(bt)
                    ech(41)
                else:
                    ecopy(a)
                eend()
                expr_is_ptr = bt
                expr_is_u32 = 0
                expr_sz = 8
                return s
            if (bt == 3):
                ech(40)
                ech(40)
                ecopy(a)
                e_s6(41, 32, 38, 32, 50, 53)
                ech(53)
                ech(41)
                expr_is_u32 = 0
                expr_sz = 1
            elif (bt == 2):
                e_s4(40, 40, 40, 40)
                ecopy(a)
                e_s6(41, 32, 38, 32, 50, 53)
                e_s6(53, 41, 32, 94, 32, 49)
                e_s6(50, 56, 41, 32, 45, 32)
                e_s4(49, 50, 56, 41)
                expr_is_u32 = 0
                expr_sz = 1
            elif (bt == 5):
                ech(40)
                ech(40)
                ecopy(a)
                e_s6(41, 32, 38, 32, 54, 53)
                e_s4(53, 51, 53, 41)
                expr_is_u32 = 0
                expr_sz = 2
            elif (bt == 4):
                e_s4(40, 40, 40, 40)
                ecopy(a)
                e_s6(41, 32, 38, 32, 54, 53)
                e_s6(53, 51, 53, 41, 32, 94)
                e_s6(32, 51, 50, 55, 54, 56)
                e_s6(41, 32, 45, 32, 51, 50)
                e_s4(55, 54, 56, 41)
                expr_is_u32 = 0
                expr_sz = 2
            elif (bt == 6):
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
                expr_is_u32 = 1
                expr_sz = 4
            elif (bt == 1):
                e_s4(95, 105, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
                expr_is_u32 = 0
                expr_sz = 4
            else:
                ecopy(a)
                expr_is_u32 = 0
                expr_sz = 4
            eend()
            expr_is_ptr = 0
            return s
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        tok = 40
    if (tok == 38):
        next_tok()
        if (tok == 3):
            name = tok_id
            next_tok()
            if (tok == 91):
                next_tok()
                idx = parse_expr()
                expect(93)
                s = epos
                e_s6(95, 112, 97, 100, 100, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(idx)
                ech(41)
                eend()
                expr_is_ptr = is_sym_ptr(name)
                if (expr_is_ptr == 0):
                    expr_is_ptr = get_sym_bt(name)
                expr_is_u32 = 0
                expr_sz = 8
                return s
            s = epos
            e_py_ident(name)
            eend()
            expr_is_ptr = get_sym_bt(name)
            expr_is_u32 = 0
            expr_sz = 8
            return s
        if (tok == 42):
            next_tok()
            a = parse_unary()
            expr_sz = 8
            expr_is_u32 = 0
            return a
        err_loc()
        _fprintf(stderr, "unsupported operand to unary '&'\n")
        _exit(1)
    if (tok == 45):
        next_tok()
        a = parse_unary()
        au = expr_is_u32
        s = epos
        if au:
            e_s4(95, 117, 51, 50)
            ech(40)
            ech(45)
            ecopy(a)
            ech(41)
        elif opt_trap:
            e_s6(95, 99, 104, 107, 51, 50)
            ech(40)
            ech(45)
            ecopy(a)
            ech(41)
        else:
            ech(40)
            ech(45)
            ecopy(a)
            ech(41)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = au
        expr_sz = 4
        return s
    if (tok == 43):
        next_tok()
        return parse_unary()
    if (tok == 33):
        next_tok()
        a = parse_unary()
        s = epos
        e_s6(40, 48, 32, 105, 102, 32)
        ecopy(a)
        e_s6(32, 101, 108, 115, 101, 32)
        ech(49)
        ech(41)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = 0
        expr_sz = 4
        return s
    if (tok == 126):
        next_tok()
        a = parse_unary()
        au = expr_is_u32
        s = epos
        if au:
            e_s4(95, 117, 51, 50)
            ech(40)
            ech(126)
            ecopy(a)
            ech(41)
        else:
            ech(40)
            ech(126)
            ecopy(a)
            ech(41)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = au
        expr_sz = 4
        return s
    if (tok == 42):
        next_tok()
        a = parse_unary()
        ap = expr_is_ptr
        s = epos
        ech(40)
        ecopy(a)
        e_s4(41, 91, 48, 93)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = (1 if ((ap == 6)) else 0)
        expr_sz = (bt_size(ap) if ((1 if ((ap >= 1) and (ap <= 6)) else 0)) else 4)
        return s
    if (1 if ((tok == 28) or (tok == 29)) else 0):
        is_inc = ((tok == 28))
        next_tok()
        name = tok_id
        eu_note_mod(name)
        next_tok()
        s = epos
        if is_loc_esc(name):
            ech(40)
            e_s6(95, 97, 105, 110, 99, 40)
            e_py_ident(name)
            e_s4(44, 32, 48, 44)
            ech(32)
            if is_inc:
                e_s4(49, 41, 32, 43)
            else:
                e_s6(45, 49, 41, 32, 45, 32)
            if is_inc:
                ech(32)
                ech(49)
            else:
                ech(49)
            ech(41)
        elif (1 if (opt_trap and (is_sym_ptr(name) == 0)) else 0):
            ech(40)
            e_py_ident(name)
            e_s4(32, 58, 61, 32)
            e_s6(95, 99, 104, 107, 51, 50)
            ech(40)
            e_py_ident(name)
            if is_inc:
                e_s4(32, 43, 32, 49)
            else:
                e_s4(32, 45, 32, 49)
            ech(41)
            ech(41)
        else:
            ech(40)
            e_py_ident(name)
            e_s4(32, 58, 61, 32)
            e_py_ident(name)
            if is_inc:
                e_s4(32, 43, 32, 49)
            else:
                e_s4(32, 45, 32, 49)
            ech(41)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = 0
        expr_sz = 4
        return s
    return parse_primary()

def parse_mul():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_unary()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (1 if ((1 if ((tok == 42) or (tok == 47)) else 0) or (tok == 37)) else 0):
        op = tok
        next_tok()
        b = parse_unary()
        ru = expr_is_u32
        is_u = (1 if ((1 if (lu or ru) else 0)) else 0)
        s = epos
        if (op == 42):
            if is_u:
                e_s4(95, 117, 51, 50)
                ech(40)
            elif opt_trap:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                ech(40)
            ecopy(a)
            e_s4(32, 42, 32, 0)
            ecopy(b)
            ech(41)
        elif (op == 47):
            if (1 if (opt_trap and (0 if is_u else 1)) else 0):
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            e_s6(95, 99, 100, 105, 118, 40)
            if (1 if (is_u and (0 if lu else 1)) else 0):
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
            else:
                ecopy(a)
            ech(44)
            ech(32)
            if (1 if (is_u and (0 if ru else 1)) else 0):
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(b)
                ech(41)
            else:
                ecopy(b)
            ech(41)
            if (1 if (opt_trap and (0 if is_u else 1)) else 0):
                ech(41)
        else:
            e_s6(95, 99, 109, 111, 100, 40)
            if (1 if (is_u and (0 if lu else 1)) else 0):
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
            else:
                ecopy(a)
            ech(44)
            ech(32)
            if (1 if (is_u and (0 if ru else 1)) else 0):
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(b)
                ech(41)
            else:
                ecopy(b)
            ech(41)
        eend()
        a = s
        lp = 0
        lu = is_u
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_add():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_mul()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (1 if ((tok == 43) or (tok == 45)) else 0):
        op = tok
        next_tok()
        b = parse_mul()
        rp = expr_is_ptr
        ru = expr_is_u32
        s = epos
        if (1 if (lp and (0 if rp else 1)) else 0):
            e_s6(95, 112, 97, 100, 100, 40)
            ecopy(a)
            ech(44)
            ech(32)
            if (op == 45):
                ech(45)
                ech(40)
                ecopy(b)
                ech(41)
            else:
                ecopy(b)
            ech(41)
            eend()
            a = s
            lu = 0
            lsz = 8
        else:
            is_u = (1 if ((1 if (lu or ru) else 0)) else 0)
            if is_u:
                e_s4(95, 117, 51, 50)
                ech(40)
            elif opt_trap:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                ech(40)
            ecopy(a)
            ech(32)
            ech(op)
            ech(32)
            ecopy(b)
            ech(41)
            eend()
            a = s
            lp = 0
            lu = is_u
            lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_shift():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_add()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (1 if ((tok == 26) or (tok == 27)) else 0):
        op = tok
        next_tok()
        b = parse_add()
        s = epos
        if (1 if ((0 if lu else 1) and opt_trap) else 0):
            if (op == 26):
                e_s6(95, 115, 104, 108, 51, 50)
            else:
                e_s6(95, 115, 104, 114, 51, 50)
            ech(40)
            ecopy(a)
            ech(44)
            ech(32)
            ecopy(b)
            ech(41)
        else:
            if (1 if ((op == 26) and lu) else 0):
                e_s4(95, 117, 51, 50)
                ech(40)
            else:
                ech(40)
            ecopy(a)
            if (op == 26):
                e_s4(32, 60, 60, 32)
            else:
                e_s4(32, 62, 62, 32)
            ecopy(b)
            ech(41)
        eend()
        a = s
        lp = 0
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_rel():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_shift()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (1 if ((1 if ((1 if ((tok == 60) or (tok == 62)) else 0) or (tok == 22)) else 0) or (tok == 23)) else 0):
        op = tok
        next_tok()
        b = parse_shift()
        ru = expr_is_u32
        if (1 if ((0 if in_sizeof else 1) and (lu != ru)) else 0):
            err_loc()
            _fprintf(stderr, "mixed signed/unsigned comparison; cast both sides explicitly\n")
            err_count += 1
        s = epos
        ech(40)
        ecopy(a)
        if (op == 60):
            e_s4(32, 60, 32, 0)
        elif (op == 62):
            e_s4(32, 62, 32, 0)
        elif (op == 22):
            e_s4(32, 60, 61, 32)
        else:
            e_s4(32, 62, 61, 32)
        ecopy(b)
        ech(41)
        eend()
        a = s
        lp = 0
        lu = 0
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_eq():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_rel()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (1 if ((tok == 20) or (tok == 21)) else 0):
        op = tok
        next_tok()
        b = parse_rel()
        ru = expr_is_u32
        if (1 if ((0 if in_sizeof else 1) and (lu != ru)) else 0):
            err_loc()
            _fprintf(stderr, "mixed signed/unsigned comparison; cast both sides explicitly\n")
            err_count += 1
        s = epos
        ech(40)
        ecopy(a)
        if (op == 20):
            e_s4(32, 61, 61, 32)
        else:
            e_s4(32, 33, 61, 32)
        ecopy(b)
        ech(41)
        eend()
        a = s
        lp = 0
        lu = 0
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_bitand():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_eq()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (tok == 38):
        next_tok()
        b = parse_eq()
        ru = expr_is_u32
        is_u = (1 if ((1 if (lu or ru) else 0)) else 0)
        s = epos
        ech(40)
        if (1 if (is_u and (0 if lu else 1)) else 0):
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(a)
            ech(41)
        else:
            ecopy(a)
        e_s4(32, 38, 32, 0)
        if (1 if (is_u and (0 if ru else 1)) else 0):
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(b)
            ech(41)
        else:
            ecopy(b)
        ech(41)
        eend()
        a = s
        lp = 0
        lu = is_u
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_bitxor():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_bitand()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (tok == 94):
        next_tok()
        b = parse_bitand()
        ru = expr_is_u32
        is_u = (1 if ((1 if (lu or ru) else 0)) else 0)
        s = epos
        ech(40)
        if (1 if (is_u and (0 if lu else 1)) else 0):
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(a)
            ech(41)
        else:
            ecopy(a)
        e_s4(32, 94, 32, 0)
        if (1 if (is_u and (0 if ru else 1)) else 0):
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(b)
            ech(41)
        else:
            ecopy(b)
        ech(41)
        eend()
        a = s
        lp = 0
        lu = is_u
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_bitor():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_bitxor()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (tok == 124):
        next_tok()
        b = parse_bitxor()
        ru = expr_is_u32
        is_u = (1 if ((1 if (lu or ru) else 0)) else 0)
        s = epos
        ech(40)
        if (1 if (is_u and (0 if lu else 1)) else 0):
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(a)
            ech(41)
        else:
            ecopy(a)
        e_s4(32, 124, 32, 0)
        if (1 if (is_u and (0 if ru else 1)) else 0):
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(b)
            ech(41)
        else:
            ecopy(b)
        ech(41)
        eend()
        a = s
        lp = 0
        lu = is_u
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_and():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_bitor()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (tok == 24):
        next_tok()
        eu_reset()
        b = parse_bitor()
        s = epos
        e_s6(40, 49, 32, 105, 102, 32)
        ech(40)
        ecopy(a)
        e_s6(32, 97, 110, 100, 32, 0)
        ecopy(b)
        ech(41)
        e_s6(32, 101, 108, 115, 101, 32)
        ech(48)
        ech(41)
        eend()
        a = s
        lp = 0
        lu = 0
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_or():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_and()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (tok == 25):
        next_tok()
        eu_reset()
        b = parse_and()
        s = epos
        e_s6(40, 49, 32, 105, 102, 32)
        ech(40)
        ecopy(a)
        e_s4(32, 111, 114, 32)
        ecopy(b)
        ech(41)
        e_s6(32, 101, 108, 115, 101, 32)
        ech(48)
        ech(41)
        eend()
        a = s
        lp = 0
        lu = 0
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return a

def parse_ternary():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    c = parse_or()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    if (tok == 63):
        next_tok()
        eu_reset()
        tv = parse_expr()
        tp = expr_is_ptr
        tu = expr_is_u32
        tsz = expr_sz
        expect(58)
        eu_reset()
        fv = parse_ternary()
        fu = expr_is_u32
        s = epos
        ech(40)
        ecopy(tv)
        e_s4(32, 105, 102, 32)
        ecopy(c)
        e_s6(32, 101, 108, 115, 101, 32)
        ecopy(fv)
        ech(41)
        eend()
        expr_is_ptr = tp
        expr_is_u32 = (1 if ((1 if (tu or fu) else 0)) else 0)
        expr_sz = tsz
        return s
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    return c

def parse_assign():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (tok == 42):
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        saved_epos = epos
        next_tok()
        lhs = parse_unary()
        if (tok == 61):
            next_tok()
            rhs = parse_assign()
            s = epos
            e_s6(95, 97, 115, 101, 116, 40)
            ecopy(lhs)
            e_s4(44, 32, 48, 44)
            ech(32)
            ecopy(rhs)
            ech(41)
            eend()
            expr_is_ptr = 0
            expr_is_u32 = 0
            expr_sz = 4
            return s
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        epos = saved_epos
        tok = 42
    if (tok == 3):
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        name = tok_id
        next_tok()
        if (1 if ((tok == 61) or ((1 if ((tok >= 30) and (tok <= 36)) else 0))) else 0):
            op = tok
            next_tok()
            rhs = parse_assign()
            if (1 if ((0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name)) else 0):
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            if (1 if ((n_eu_mod < 120) and (0 if eu_has(eu_mod, n_eu_mod, name) else 1)) else 0):
                eu_mod[((n_eu_mod := n_eu_mod + 1) - 1)] = name
            ru = expr_is_u32
            lpk = is_sym_ptr(name)
            lesc = is_loc_esc(name)
            do_t = (1 if ((1 if (opt_trap and (lpk == 0)) else 0)) else 0)
            s = epos
            if lesc:
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                e_s4(44, 32, 48, 44)
                ech(32)
                if (op == 61):
                    if (1 if ((lpk == 0) and ru) else 0):
                        e_s4(95, 105, 51, 50)
                        ech(40)
                        ecopy(rhs)
                        ech(41)
                    else:
                        ecopy(rhs)
                elif (op == 30):
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    else:
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 43, 32)
                    ecopy(rhs)
                    ech(41)
                elif (op == 31):
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    else:
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 45, 32)
                    ecopy(rhs)
                    ech(41)
                elif (op == 32):
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    else:
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 42, 32)
                    ecopy(rhs)
                    ech(41)
                elif (op == 33):
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_s6(95, 99, 100, 105, 118, 40)
                    e_py_ident(name)
                    e_s4(91, 48, 93, 44)
                    ech(32)
                    ecopy(rhs)
                    ech(41)
                    if do_t:
                        ech(41)
                elif (op == 34):
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    e_s4(91, 48, 93, 44)
                    ech(32)
                    ecopy(rhs)
                    ech(41)
                elif (op == 35):
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 44)
                        ech(32)
                        ecopy(rhs)
                        ech(41)
                    else:
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(60, 60, 32, 0)
                        ecopy(rhs)
                        ech(41)
                else:
                    if do_t:
                        e_s6(95, 115, 104, 114, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 44)
                        ech(32)
                        ecopy(rhs)
                        ech(41)
                    else:
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(62, 62, 32, 0)
                        ecopy(rhs)
                        ech(41)
                ech(41)
            else:
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                if (op == 61):
                    if (1 if ((1 if ((lpk >= 1) and (lpk <= 6)) else 0) and (expr_is_ptr != lpk)) else 0):
                        e_s6(95, 99, 97, 115, 116, 40)
                        ecopy(rhs)
                        ech(44)
                        ech(32)
                        e_fmt_tok(lpk)
                        ech(41)
                    elif (1 if ((lpk == 0) and ru) else 0):
                        e_s4(95, 105, 51, 50)
                        ech(40)
                        ecopy(rhs)
                        ech(41)
                    else:
                        ecopy(rhs)
                elif (op == 30):
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    else:
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 43, 32, 0)
                    ecopy(rhs)
                    ech(41)
                elif (op == 31):
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    else:
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 45, 32, 0)
                    ecopy(rhs)
                    ech(41)
                elif (op == 32):
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    else:
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 42, 32, 0)
                    ecopy(rhs)
                    ech(41)
                elif (op == 33):
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_s6(95, 99, 100, 105, 118, 40)
                    e_py_ident(name)
                    ech(44)
                    ech(32)
                    ecopy(rhs)
                    ech(41)
                    if do_t:
                        ech(41)
                elif (op == 34):
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    ech(44)
                    ech(32)
                    ecopy(rhs)
                    ech(41)
                elif (op == 35):
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(rhs)
                        ech(41)
                    else:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 60, 60, 32)
                        ecopy(rhs)
                        ech(41)
                else:
                    if do_t:
                        e_s6(95, 115, 104, 114, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(rhs)
                        ech(41)
                    else:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 62, 62, 32)
                        ecopy(rhs)
                        ech(41)
                ech(41)
            eend()
            expr_is_ptr = lpk
            expr_is_u32 = 0
            expr_sz = (8 if lpk else bt_size(get_sym_bt(name)))
            return s
        if (tok == 91):
            after_br = src_pos
            depth = 1
            p = src_pos
            while (1 if ((p < src_len) and (depth > 0)) else 0):
                if (src[p] == 91):
                    depth += 1
                elif (src[p] == 93):
                    depth -= 1
                p += 1
            while (1 if ((p < src_len) and ((1 if ((src[p] == 32) or (src[p] == 9)) else 0))) else 0):
                p += 1
            if (1 if ((1 if ((p < src_len) and (src[p] == 61)) else 0) and ((1 if (((p + 1) >= src_len) or (src[(p + 1)] != 61)) else 0))) else 0):
                src_pos = after_br
                next_tok()
                idx = parse_expr()
                expect(93)
                expect(61)
                rhs = parse_assign()
                s = epos
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(idx)
                ech(44)
                ech(32)
                ecopy(rhs)
                ech(41)
                eend()
                expr_is_ptr = 0
                return s
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        tok = 3
        tok_id = name
    return parse_ternary()

def parse_expr():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    return parse_assign()

def emit_expr_stmt_body():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (tok == 42):
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        saved_epos = epos
        next_tok()
        lhs = parse_unary()
        if (tok == 61):
            next_tok()
            rhs = parse_assign()
            _putchar(40)
            print_ebuf(lhs)
            _printf(")[0] = ")
            print_ebuf(rhs)
            return
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        epos = saved_epos
        tok = 42
    if (tok == 3):
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        name = tok_id
        next_tok()
        if (1 if ((tok == 28) or (tok == 29)) else 0):
            is_inc = ((tok == 28))
            next_tok()
            if (1 if ((tok == 59) or (tok == 41)) else 0):
                lesc = is_loc_esc(name)
                do_t = (1 if ((1 if (opt_trap and (is_sym_ptr(name) == 0)) else 0)) else 0)
                print_py_ident(name)
                if lesc:
                    _printf("[0]")
                if do_t:
                    _printf(" = _chk32(")
                    print_py_ident(name)
                    if lesc:
                        _printf("[0]")
                    if is_inc:
                        _printf(" + 1)")
                    else:
                        _printf(" - 1)")
                else:
                    if is_inc:
                        _printf(" += 1")
                    else:
                        _printf(" -= 1")
                return
        if (1 if ((tok == 61) or ((1 if ((tok >= 30) and (tok <= 36)) else 0))) else 0):
            op = tok
            next_tok()
            rhs = parse_assign()
            if (1 if ((0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name)) else 0):
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            ru = expr_is_u32
            lesc = is_loc_esc(name)
            print_py_ident(name)
            if lesc:
                _printf("[0]")
            lpk = is_sym_ptr(name)
            do_t = (1 if ((1 if (opt_trap and (lpk == 0)) else 0)) else 0)
            if (op == 61):
                if (1 if ((1 if ((lpk >= 1) and (lpk <= 6)) else 0) and (expr_is_ptr != lpk)) else 0):
                    _printf(" = _cast(")
                    print_ebuf(rhs)
                    _printf(", ")
                    print_fmt_tok(lpk)
                    _putchar(41)
                elif (1 if ((lpk == 0) and ru) else 0):
                    _printf(" = _i32(")
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(" = ")
                    print_ebuf(rhs)
            elif (op == 30):
                if do_t:
                    _printf(" = _chk32(")
                    print_py_ident(name)
                    if lesc:
                        _printf("[0]")
                    _printf(" + ")
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(" += ")
                    print_ebuf(rhs)
            elif (op == 31):
                if do_t:
                    _printf(" = _chk32(")
                    print_py_ident(name)
                    if lesc:
                        _printf("[0]")
                    _printf(" - ")
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(" -= ")
                    print_ebuf(rhs)
            elif (op == 32):
                if do_t:
                    _printf(" = _chk32(")
                    print_py_ident(name)
                    if lesc:
                        _printf("[0]")
                    _printf(" * ")
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(" *= ")
                    print_ebuf(rhs)
            elif (op == 33):
                if do_t:
                    _printf(" = _chk32(_cdiv(")
                else:
                    _printf(" = _cdiv(")
                print_py_ident(name)
                if lesc:
                    _printf("[0]")
                _printf(", ")
                print_ebuf(rhs)
                _putchar(41)
                if do_t:
                    _putchar(41)
            elif (op == 34):
                _printf(" = _cmod(")
                print_py_ident(name)
                if lesc:
                    _printf("[0]")
                _printf(", ")
                print_ebuf(rhs)
                _putchar(41)
            elif (op == 35):
                if do_t:
                    _printf(" = _shl32(")
                    print_py_ident(name)
                    if lesc:
                        _printf("[0]")
                    _printf(", ")
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(" <<= ")
                    print_ebuf(rhs)
            else:
                if do_t:
                    _printf(" = _shr32(")
                    print_py_ident(name)
                    if lesc:
                        _printf("[0]")
                    _printf(", ")
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(" >>= ")
                    print_ebuf(rhs)
            return
        if (tok == 91):
            after_br = src_pos
            depth = 1
            p = src_pos
            while (1 if ((p < src_len) and (depth > 0)) else 0):
                if (src[p] == 91):
                    depth += 1
                elif (src[p] == 93):
                    depth -= 1
                p += 1
            while (1 if ((p < src_len) and ((1 if ((src[p] == 32) or (src[p] == 9)) else 0))) else 0):
                p += 1
            if (1 if ((1 if ((p < src_len) and (src[p] == 61)) else 0) and ((1 if (((p + 1) >= src_len) or (src[(p + 1)] != 61)) else 0))) else 0):
                src_pos = after_br
                next_tok()
                idx = parse_expr()
                expect(93)
                expect(61)
                rhs = parse_assign()
                print_py_ident(name)
                _putchar(91)
                print_ebuf(idx)
                _printf("] = ")
                print_ebuf(rhs)
                return
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        tok = 3
        tok_id = name
    e = parse_expr()
    print_ebuf(e)

def parse_local_decl():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    decl_line = src_line
    bt = parse_base_type()
    while 1:
        pk = 0
        while (tok == 42):
            pk = bt
            next_tok()
            if (tok == 137):
                next_tok()
        if (tok != 3):
            expect(3)
        name = tok_id
        next_tok()
        arr_n = 0
        if (tok == 91):
            next_tok()
            if (tok != 1):
                expect(1)
            arr_n = tok_num
            next_tok()
            expect(93)
            pk = bt
        check_unsigned_scalar(name, bt, pk, arr_n)
        is_esc = (1 if ((1 if ((1 if ((pk == 0) and (arr_n == 0)) else 0) and is_esc_name(name)) else 0)) else 0)
        add_loc(name, pk, bt, arr_n, is_esc)
        rec_line(decl_line)
        emit_indent()
        print_py_ident(name)
        if (arr_n > 0):
            _printf(" = _arr(%d, ", arr_n)
            print_fmt_tok(bt)
            _printf("); _stk.append(")
            print_py_ident(name)
            _putchar(41)
            nl()
        elif is_esc:
            if (tok == 61):
                next_tok()
                init = parse_assign()
                iu = expr_is_u32
                _printf(" = _slot(")
                print_fmt_tok(bt)
                _printf(", ")
                if iu:
                    _printf("_i32(")
                    print_ebuf(init)
                    _putchar(41)
                else:
                    print_ebuf(init)
                _printf("); _stk.append(")
                print_py_ident(name)
                _putchar(41)
                nl()
            else:
                _printf(" = _slot(")
                print_fmt_tok(bt)
                _printf(", 0); _stk.append(")
                print_py_ident(name)
                _putchar(41)
                nl()
        elif (tok == 61):
            next_tok()
            eu_reset()
            init = parse_assign()
            iu = expr_is_u32
            if (1 if ((1 if ((pk >= 1) and (pk <= 6)) else 0) and (expr_is_ptr != pk)) else 0):
                _printf(" = _cast(")
                print_ebuf(init)
                _printf(", ")
                print_fmt_tok(pk)
                _putchar(41)
                nl()
            elif (1 if ((pk == 0) and iu) else 0):
                _printf(" = _i32(")
                print_ebuf(init)
                _putchar(41)
                nl()
            else:
                _printf(" = ")
                print_ebuf(init)
                nl()
        else:
            _printf(" = 0")
            nl()
        epos = 0
        if (tok == 44):
            next_tok()
            continue
        break
    expect(59)

def parse_block():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    expect(123)
    saved_loc = n_loc
    count = 0
    while (1 if ((tok != 125) and (tok != 0)) else 0):
        if (tok == 59):
            next_tok()
            continue
        if is_type_tok(tok):
            parse_local_decl()
        else:
            parse_stmt()
        count += 1
    if (count == 0):
        emit_indent()
        _printf("pass")
        nl()
    expect(125)
    n_loc = saved_loc

def parse_stmt_or_block():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (tok == 123):
        parse_block()
    elif (tok == 59):
        next_tok()
        emit_indent()
        _printf("pass")
        nl()
    else:
        parse_stmt()

def parse_stmt():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    epos = 0
    eu_reset()
    if (tok == 123):
        parse_block()
        return
    if (tok == 59):
        next_tok()
        return
    st_line = src_line
    if (tok == 12):
        next_tok()
        expect(40)
        cond = parse_expr()
        expect(41)
        rec_line(st_line)
        emit_indent()
        _printf("if ")
        print_ebuf(cond)
        _putchar(58)
        nl()
        epos = 0
        indent += 1
        parse_stmt_or_block()
        indent -= 1
        while (tok == 13):
            el_line = src_line
            next_tok()
            if (tok == 12):
                next_tok()
                expect(40)
                eu_reset()
                c2 = parse_expr()
                expect(41)
                rec_line(el_line)
                emit_indent()
                _printf("elif ")
                print_ebuf(c2)
                _putchar(58)
                nl()
                epos = 0
                indent += 1
                parse_stmt_or_block()
                indent -= 1
            else:
                emit_indent()
                _printf("else:")
                nl()
                indent += 1
                parse_stmt_or_block()
                indent -= 1
                break
        return
    if (tok == 14):
        next_tok()
        expect(40)
        cond = parse_expr()
        expect(41)
        rec_line(st_line)
        emit_indent()
        _printf("while ")
        print_ebuf(cond)
        _putchar(58)
        nl()
        epos = 0
        indent += 1
        parse_stmt_or_block()
        indent -= 1
        return
    if (tok == 15):
        next_tok()
        expect(40)
        saved_loc = n_loc
        if is_type_tok(tok):
            parse_local_decl()
        elif (tok != 59):
            rec_line(src_line)
            emit_indent()
            emit_expr_stmt_body()
            nl()
            epos = 0
            expect(59)
        else:
            expect(59)
        has_cond = 0
        cond_off = 0
        cond_line = src_line
        if (tok != 59):
            has_cond = 1
            eu_reset()
            cond_off = parse_expr()
        expect(59)
        cond_save = _cast(_malloc((1024 * 4), 2750), _I32)
        clen = 0
        if has_cond:
            while (ebuf[(cond_off + clen)] != 0):
                cond_save[clen] = ebuf[(cond_off + clen)]
                clen += 1
            cond_save[clen] = 0
        epos = 0
        step_pos = src_pos
        step_line = src_line
        step_tok = tok
        step_num = tok_num
        step_id = tok_id
        step_uns = tok_is_uns
        step_nstr = tok_num_str
        has_step = ((tok != 41))
        depth = 0
        while (1 if ((tok != 0) and (0 if ((1 if ((depth == 0) and (tok == 41)) else 0)) else 1)) else 0):
            if (tok == 40):
                depth += 1
            elif (tok == 41):
                depth -= 1
            next_tok()
        expect(41)
        for_id += 1
        fid = for_id
        if has_step:
            emit_indent()
            _printf("_f%d = True", fid)
            nl()
            emit_indent()
            _printf("while True:")
            nl()
            indent += 1
            emit_indent()
            _printf("if _f%d:", fid)
            nl()
            indent += 1
            emit_indent()
            _printf("_f%d = False", fid)
            nl()
            indent -= 1
            emit_indent()
            _printf("else:")
            nl()
            indent += 1
            after_pos = src_pos
            after_line = src_line
            after_tok = tok
            after_num = tok_num
            after_id = tok_id
            after_uns = tok_is_uns
            after_nstr = tok_num_str
            src_pos = step_pos
            src_line = step_line
            tok = step_tok
            tok_num = step_num
            tok_id = step_id
            tok_is_uns = step_uns
            tok_num_str = step_nstr
            rec_line(step_line)
            eu_reset()
            emit_indent()
            emit_expr_stmt_body()
            nl()
            epos = 0
            src_pos = after_pos
            src_line = after_line
            tok = after_tok
            tok_num = after_num
            tok_id = after_id
            tok_is_uns = after_uns
            tok_num_str = after_nstr
            indent -= 1
            if has_cond:
                rec_line(cond_line)
                emit_indent()
                _printf("if not (")
                k = 0
                while (k < clen):
                    _putchar(cond_save[k])
                    k += 1
                _printf("): break")
                nl()
            parse_stmt_or_block()
            indent -= 1
        else:
            rec_line(cond_line)
            emit_indent()
            if has_cond:
                _printf("while ")
                k = 0
                while (k < clen):
                    _putchar(cond_save[k])
                    k += 1
                _putchar(58)
                nl()
            else:
                _printf("while True:")
                nl()
            indent += 1
            parse_stmt_or_block()
            indent -= 1
        _free(cond_save, 2839)
        n_loc = saved_loc
        return
    if (tok == 16):
        next_tok()
        rec_line(st_line)
        emit_indent()
        if (tok == 59):
            next_tok()
            _printf("return")
            nl()
        else:
            v = parse_expr()
            expect(59)
            _printf("return ")
            print_ebuf(v)
            nl()
        epos = 0
        return
    if (tok == 17):
        next_tok()
        expect(59)
        rec_line(st_line)
        emit_indent()
        _printf("break")
        nl()
        return
    if (tok == 18):
        next_tok()
        expect(59)
        rec_line(st_line)
        emit_indent()
        _printf("continue")
        nl()
        return
    rec_line(st_line)
    emit_indent()
    emit_expr_stmt_body()
    nl()
    epos = 0
    expect(59)

def emit_globals_decl(pnames, nparams):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    any = 0
    i = 0
    while (i < n_glb):
        shadowed = 0
        j = 0
        while (j < nparams):
            if pool_eq(glb_name[i], pnames[j]):
                shadowed = 1
            j += 1
        if (0 if shadowed else 1):
            if (0 if any else 1):
                emit_indent()
                _printf("global ")
                any = 1
            else:
                _printf(", ")
            print_py_ident(glb_name[i])
        i += 1
    if any:
        nl()

def parse_program():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    while (tok != 0):
        is_ext = 0
        is_stat = 0
        while (1 if ((tok == 135) or (tok == 136)) else 0):
            if (tok == 135):
                is_ext = 1
            if (tok == 136):
                is_stat = 1
            next_tok()
        decl_line = src_line
        if (0 if is_type_tok(tok) else 1):
            err_loc()
            _fprintf(stderr, "expected type at top level, got ")
            err_tok_name(tok)
            _fprintf(stderr, "\n")
            _exit(1)
        bt = parse_base_type()
        is_ptr = 0
        while (tok == 42):
            is_ptr = bt
            next_tok()
            if (tok == 137):
                next_tok()
        if (tok != 3):
            expect(3)
        name = tok_id
        next_tok()
        if (tok == 40):
            next_tok()
            pnames = _cast(_malloc((32 * 4), 2940), _I32)
            pptr = _cast(_malloc((32 * 4), 2941), _I32)
            pbt_arr = _cast(_malloc((32 * 4), 2942), _I32)
            nparams = 0
            if (tok != 41):
                while 1:
                    pbt = 1
                    if is_type_tok(tok):
                        pbt = parse_base_type()
                    pp = 0
                    while (tok == 42):
                        pp = pbt
                        next_tok()
                        if (tok == 137):
                            next_tok()
                    if (tok == 3):
                        check_unsigned_scalar(tok_id, pbt, pp, 0)
                        pnames[nparams] = tok_id
                        pptr[nparams] = pp
                        pbt_arr[nparams] = pbt
                        nparams += 1
                        next_tok()
                    if (tok == 44):
                        next_tok()
                        continue
                    break
            expect(41)
            if (tok == 59):
                next_tok()
                if (1 if ((in_hdr_mod >= 0) and ((1 if ((self_mod < 0) or (0 if pool_eq(in_hdr_mod, self_mod) else 1)) else 0))) else 0):
                    reg_fn(name, is_ptr, 2, 0, decl_line)
                    ensure_mod_import(in_hdr_mod)
                    print_py_ident(name)
                    _printf(" = _link(")
                    print_pool(in_hdr_mod)
                    _printf(", '")
                    print_py_ident(name)
                    _printf("', '")
                    print_pool(cur_file)
                    _printf("', %d)", decl_line)
                    nl()
                else:
                    reg_fn(name, is_ptr, 0, is_stat, decl_line)
                _free(pnames, 2982)
                _free(pptr, 2983)
                _free(pbt_arr, 2984)
                continue
            reg_fn(name, is_ptr, 1, is_stat, decl_line)
            if pool_eq_lit(name, 109, 97, 105, 110, 0, 0, 0, 0):
                main_nparams = nparams
            n_loc = 0
            if (tok == 123):
                scan_fn_body()
            else:
                n_esc = 0
                fn_has_stack = 0
            has_stk = fn_has_stack
            rec_line(src_line)
            _printf("def ")
            print_py_ident(name)
            _putchar(40)
            i = 0
            while (i < nparams):
                if (i > 0):
                    _printf(", ")
                print_py_ident(pnames[i])
                pesc = (1 if ((1 if ((pptr[i] == 0) and is_esc_name(pnames[i])) else 0)) else 0)
                add_loc(pnames[i], pptr[i], pbt_arr[i], 0, pesc)
                i += 1
            _printf("):")
            nl()
            indent = 1
            emit_globals_decl(pnames, nparams)
            if has_stk:
                emit_indent()
                _printf("_stk = []")
                nl()
                emit_indent()
                _printf("try:")
                nl()
                indent += 1
                i = 0
                while (i < nparams):
                    if (1 if ((pptr[i] == 0) and is_esc_name(pnames[i])) else 0):
                        emit_indent()
                        print_py_ident(pnames[i])
                        _printf(" = _slot(")
                        print_fmt_tok(pbt_arr[i])
                        _printf(", ")
                        print_py_ident(pnames[i])
                        _printf("); _stk.append(")
                        print_py_ident(pnames[i])
                        _putchar(41)
                        nl()
                    i += 1
            _free(pnames, 3031)
            _free(pptr, 3032)
            _free(pbt_arr, 3033)
            parse_block()
            if has_stk:
                indent -= 1
                emit_indent()
                _printf("finally:")
                nl()
                indent += 1
                emit_indent()
                _printf("for _v in _stk: _v.release()")
                nl()
                indent -= 1
            indent = 0
            nl()
        else:
            arr_n = 0
            if (tok == 91):
                next_tok()
                if (tok != 1):
                    expect(1)
                arr_n = tok_num
                next_tok()
                expect(93)
                is_ptr = bt
            check_unsigned_scalar(name, bt, is_ptr, arr_n)
            init_val = 0
            if (tok == 61):
                next_tok()
                if (tok == 45):
                    next_tok()
                    init_val = (-tok_num)
                else:
                    init_val = tok_num
                next_tok()
            expect(59)
            if (1 if ((1 if (is_ext and (in_hdr_mod >= 0)) else 0) and ((1 if ((self_mod < 0) or (0 if pool_eq(in_hdr_mod, self_mod) else 1)) else 0))) else 0):
                ensure_mod_import(in_hdr_mod)
                _printf("_link(")
                print_pool(in_hdr_mod)
                _printf(", '")
                print_py_ident(name)
                _printf("', '")
                print_pool(cur_file)
                _printf("', %d)", decl_line)
                nl()
                add_ext(name, in_hdr_mod, is_ptr, bt)
            elif (0 if is_ext else 1):
                gidx = find_glb(name)
                if (gidx >= 0):
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: redefinition of '", decl_line)
                    err_str(name)
                    _fprintf(stderr, "'\n")
                    err_str(glb_file[gidx])
                    _fprintf(stderr, ":%d: note: previous definition is here\n", glb_line[gidx])
                    err_count += 1
                else:
                    glb_name[n_glb] = name
                    glb_ptr[n_glb] = is_ptr
                    glb_bt[n_glb] = bt
                    glb_arr[n_glb] = arr_n
                    glb_file[n_glb] = cur_file
                    glb_line[n_glb] = decl_line
                    glb_stat[n_glb] = is_stat
                    n_glb += 1
                    print_py_ident(name)
                    if (arr_n > 0):
                        _printf(" = _arr(%d, ", arr_n)
                        print_fmt_tok(bt)
                        _putchar(41)
                        nl()
                    else:
                        _printf(" = %d", init_val)
                        nl()

def emit_runtime():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    _printf("#!/usr/bin/env python3\n")
    _printf("import bisect, os, sys\n")
    _printf("sys.setrecursionlimit(20000)\n")
    _printf("_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'\n")
    _printf("_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'\n")
    _printf("_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, _I32: 4, _U32: 4}\n")
    _printf("stdout = 1\n")
    _printf("stderr = 2\n\n")
    _printf("_IN = None\n")
    _printf("_INLEN = 0\n")
    _printf("_IPOS = 0\n")
    _printf("_OUT = bytearray()\n")
    _printf("_ARGV = [memoryview(bytearray(a.encode('latin1') + b'\\x00')) for a in sys.argv]\n\n")
    _printf("_LIVE = {}\n\n")
    _printf("class _Ptr:\n")
    _printf("    __slots__ = ('b', 'o')\n")
    _printf("    def __init__(self, b, o):\n")
    _printf("        self.b = b\n")
    _printf("        self.o = o\n")
    _printf("    def __getitem__(self, i):\n")
    _printf("        idx = self.o + i\n")
    _printf("        if idx < 0:\n")
    _printf("            raise IndexError('[ASan] negative out-of-bounds pointer read')\n")
    _printf("        return self.b[idx]\n")
    _printf("    def __setitem__(self, i, v):\n")
    _printf("        idx = self.o + i\n")
    _printf("        if idx < 0:\n")
    _printf("            raise IndexError('[ASan] negative out-of-bounds pointer write')\n")
    _printf("        self.b[idx] = v\n\n")
    _printf("def _padd(p, k):\n")
    _printf("    if isinstance(p, _Ptr):\n")
    _printf("        return _Ptr(p.b, p.o + k)\n")
    _printf("    return _Ptr(p, k)\n\n")
    _printf("def _mv_cast(mv, fmt):\n")
    _printf("    if mv.format == fmt:\n")
    _printf("        return mv\n")
    _printf("    if mv.format == 'B' or fmt == 'B':\n")
    _printf("        nmv = mv.cast(fmt)\n")
    _printf("    else:\n")
    _printf("        tmp = mv.cast('B')\n")
    _printf("        nmv = tmp.cast(fmt)\n")
    _printf("        tmp.release()\n")
    _printf("    ent = _LIVE.get(id(mv.obj))\n")
    _printf("    if ent is not None:\n")
    _printf("        ent[1].append(nmv)\n")
    _printf("    return nmv\n\n")
    _printf("def _cast(p, fmt):\n")
    _printf("    if isinstance(p, _Ptr):\n")
    _printf("        mv = p.b\n")
    _printf("        bo = p.o * mv.itemsize\n")
    _printf("        nmv = _mv_cast(mv, fmt)\n")
    _printf("        return _Ptr(nmv, bo // nmv.itemsize)\n")
    _printf("    if isinstance(p, memoryview):\n")
    _printf("        return _mv_cast(p, fmt)\n")
    _printf("    return p\n\n")
    _printf("def _u32(v):\n")
    _printf("    return v & 4294967295\n\n")
    _printf("def _i32(v):\n")
    _printf("    return ((v & 4294967295) ^ 2147483648) - 2147483648\n\n")
    _printf("def _chk32(v):\n")
    _printf("    if v < -2147483648 or v > 2147483647:\n")
    _printf("        raise OverflowError('signed integer overflow')\n")
    _printf("    return v\n\n")
    _printf("def _shl32(a, b):\n")
    _printf("    if b < 0 or b >= 32:\n")
    _printf("        raise OverflowError('shift exponent out of range')\n")
    _printf("    if a < 0:\n")
    _printf("        raise OverflowError('left shift of negative value')\n")
    _printf("    v = a << b\n")
    _printf("    if v < -2147483648 or v > 2147483647:\n")
    _printf("        raise OverflowError('signed integer overflow')\n")
    _printf("    return v\n\n")
    _printf("def _shr32(a, b):\n")
    _printf("    if b < 0 or b >= 32:\n")
    _printf("        raise OverflowError('shift exponent out of range')\n")
    _printf("    return a >> b\n\n")
    _printf("def _cdiv(a, b):\n")
    _printf("    if a >= 0 and b > 0:\n")
    _printf("        return a // b\n")
    _printf("    q = a // b\n")
    _printf("    return q + 1 if q < 0 and a %% b else q\n\n")
    _printf("def _cmod(a, b):\n")
    _printf("    if a >= 0 and b > 0:\n")
    _printf("        return a %% b\n")
    _printf("    r = a %% b\n")
    _printf("    return r - b if r and ((a < 0) != (b < 0)) else r\n\n")
    _printf("def _aset(a, i, v):\n")
    _printf("    a[i] = v\n")
    _printf("    return v\n\n")
    _printf("def _ainc(a, i, d):\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = old + d\n")
    _printf("    return old\n\n")
    _printf("def _arr(n, fmt):\n")
    _printf("    return memoryview(bytearray(n * _FMTSZ[fmt])).cast(fmt)\n\n")
    _printf("def _slot(fmt, v=0):\n")
    _printf("    mv = _arr(1, fmt)\n")
    _printf("    mv[0] = v\n")
    _printf("    return mv\n\n")
    _printf("def _malloc(n, _ln=0):\n")
    _printf("    sz = (n + 3) & ~3 if n > 0 else 0\n")
    _printf("    buf = bytearray(sz)\n")
    _printf("    mv = memoryview(buf).cast(_I32)\n")
    _printf("    _LIVE[id(buf)] = [buf, [mv], n if n > 0 else 0, _ln]\n")
    _printf("    return mv\n\n")
    _printf("def _calloc(n, sz, _ln=0):\n")
    _printf("    return _malloc(n * sz, _ln)\n\n")
    _printf("def _free(p, _ln=0):\n")
    _printf("    if p == 0 or p is None:\n")
    _printf("        return\n")
    _printf("    if isinstance(p, _Ptr):\n")
    _printf("        if p.o != 0:\n")
    _printf("            raise RuntimeError(f'[ASan] invalid free of interior pointer (offset {p.o}) at C line {_ln}')\n")
    _printf("        mv = p.b\n")
    _printf("    elif isinstance(p, memoryview):\n")
    _printf("        mv = p\n")
    _printf("    else:\n")
    _printf("        raise RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')\n")
    _printf("    try:\n")
    _printf("        bid = id(mv.obj)\n")
    _printf("    except ValueError:\n")
    _printf("        raise RuntimeError(f'[ASan] double free detected at C line {_ln}')\n")
    _printf("    ent = _LIVE.pop(bid, None)\n")
    _printf("    if ent is None:\n")
    _printf("        raise RuntimeError(f'[ASan] double or invalid free detected at C line {_ln}')\n")
    _printf("    for v in ent[1]:\n")
    _printf("        v.release()\n\n")
    _printf("def _check_leaks():\n")
    _printf("    if not _LIVE or os.environ.get('OTCC_LSAN') == '0':\n")
    _printf("        return\n")
    _printf("    items = list(_LIVE.values())\n")
    _printf("    tot = sum(e[2] for e in items)\n")
    _printf("    parts = [f'line {e[3]} ({e[2]} B)' for e in items[:16]]\n")
    _printf("    if len(items) > 16:\n")
    _printf("        parts.append(f'... +{len(items) - 16} more')\n")
    _printf("    sys.stderr.write(f'[ASan/LSan] leaked {len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\\n')\n\n")
    _printf("def _bview(p):\n")
    _printf("    if isinstance(p, _Ptr):\n")
    _printf("        mv = p.b\n")
    _printf("        bo = p.o * mv.itemsize\n")
    _printf("        if mv.format == 'B':\n")
    _printf("            return mv, bo, False\n")
    _printf("        return mv.cast('B'), bo, True\n")
    _printf("    if p.format == 'B':\n")
    _printf("        return p, 0, False\n")
    _printf("    return p.cast('B'), 0, True\n\n")
    _printf("def _memcpy(dst, src, n):\n")
    _printf("    if n > 0:\n")
    _printf("        db, do, dr = _bview(dst)\n")
    _printf("        sb, so, sr = _bview(src)\n")
    _printf("        db[do:do + n] = sb[so:so + n]\n")
    _printf("        if dr: db.release()\n")
    _printf("        if sr: sb.release()\n")
    _printf("    return dst\n\n")
    _printf("def _memmove(dst, src, n):\n")
    _printf("    if n > 0:\n")
    _printf("        db, do, dr = _bview(dst)\n")
    _printf("        sb, so, sr = _bview(src)\n")
    _printf("        db[do:do + n] = bytes(sb[so:so + n])\n")
    _printf("        if dr: db.release()\n")
    _printf("        if sr: sb.release()\n")
    _printf("    return dst\n\n")
    _printf("def _memset(dst, c, n):\n")
    _printf("    if n > 0:\n")
    _printf("        db, do, dr = _bview(dst)\n")
    _printf("        db[do:do + n] = bytes([c & 255]) * n\n")
    _printf("        if dr: db.release()\n")
    _printf("    return dst\n\n")
    _printf("def _getchar():\n")
    _printf("    global _IN, _INLEN, _IPOS\n")
    _printf("    if _IN is None:\n")
    _printf("        _IN = sys.stdin.buffer.read()\n")
    _printf("        _INLEN = len(_IN)\n")
    _printf("    if _IPOS >= _INLEN:\n")
    _printf("        return -1\n")
    _printf("    c = _IN[_IPOS]\n")
    _printf("    _IPOS += 1\n")
    _printf("    return c\n\n")
    _printf("def _atoi(p):\n")
    _printf("    i = 0\n")
    _printf("    while p[i] in (32, 9, 10, 13): i += 1\n")
    _printf("    s = 1\n")
    _printf("    if p[i] == 45: s = -1; i += 1\n")
    _printf("    elif p[i] == 43: i += 1\n")
    _printf("    v = 0\n")
    _printf("    while 48 <= p[i] <= 57:\n")
    _printf("        v = v * 10 + (p[i] - 48)\n")
    _printf("        i += 1\n")
    _printf("    return s * v\n\n")
    _printf("def ___fopen_r(p):\n")
    _printf("    bs = bytearray()\n")
    _printf("    i = 0\n")
    _printf("    while p[i] != 0:\n")
    _printf("        bs.append(p[i])\n")
    _printf("        i += 1\n")
    _printf("    try:\n")
    _printf("        return open(bs.decode('latin1'), 'rb')\n")
    _printf("    except OSError:\n")
    _printf("        return 0\n\n")
    _printf("def ___fgetc(f):\n")
    _printf("    b = f.read(1)\n")
    _printf("    return b[0] if b else -1\n\n")
    _printf("def ___fclose(f):\n")
    _printf("    f.close()\n\n")
    _printf("def _putchar(c):\n")
    _printf("    _OUT.append(c & 255)\n")
    _printf("    return c & 255\n\n")
    _printf("def _cstr(x):\n")
    _printf("    if isinstance(x, str):\n")
    _printf("        return x\n")
    _printf("    bs = bytearray()\n")
    _printf("    i = 0\n")
    _printf("    while x[i] != 0:\n")
    _printf("        bs.append(x[i] & 255)\n")
    _printf("        i += 1\n")
    _printf("    return bs.decode('latin1')\n\n")
    _printf("def _fmt_c(fmt, args):\n")
    _printf("    ai = 0\n")
    _printf("    i = 0\n")
    _printf("    n = len(fmt)\n")
    _printf("    out = []\n")
    _printf("    while i < n:\n")
    _printf("        if fmt[i] == '%%' and i + 1 < n:\n")
    _printf("            c = fmt[i + 1]\n")
    _printf("            if c == '%%':\n")
    _printf("                out.append('%%')\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 'd' or c == 'i':\n")
    _printf("                out.append(str(int(args[ai])))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 'u':\n")
    _printf("                out.append(str(int(args[ai]) & 4294967295))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 'x':\n")
    _printf("                out.append(format(int(args[ai]) & 4294967295, 'x'))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 's':\n")
    _printf("                out.append(_cstr(args[ai]))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 'c':\n")
    _printf("                out.append(chr(int(args[ai]) & 255))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("        out.append(fmt[i])\n")
    _printf("        i += 1\n")
    _printf("    return ''.join(out).encode('latin1')\n\n")
    _printf("def _printf(fmt, *args):\n")
    _printf("    data = _fmt_c(fmt, args)\n")
    _printf("    _OUT.extend(data)\n")
    _printf("    return len(data)\n\n")
    _printf("def _fprintf(stream, fmt, *args):\n")
    _printf("    data = _fmt_c(fmt, args)\n")
    _printf("    if stream == 2:\n")
    _printf("        sys.stderr.buffer.write(data)\n")
    _printf("        sys.stderr.buffer.flush()\n")
    _printf("    else:\n")
    _printf("        _OUT.extend(data)\n")
    _printf("    return len(data)\n\n")
    _printf("def _exit(code):\n")
    _printf("    if int(code) == 0:\n")
    _printf("        sys.stdout.buffer.write(_OUT)\n")
    _printf("        _check_leaks()\n")
    _printf("    sys.exit(int(code))\n\n")
    _printf("def _link(mod, name, cfile, cline):\n")
    _printf("    ex = getattr(mod, '_EXPORTS', None)\n")
    _printf("    if (ex is not None and name not in ex) or not hasattr(mod, name):\n")
    _printf("        sys.stderr.write(f\"{cfile}:{cline}: link error: undefined reference to '{name}'\\n\")\n")
    _printf("        sys.exit(1)\n")
    _printf("    return getattr(mod, name)\n\n")
    _printf("def _run_main(fn, nparams):\n")
    _printf("    try:\n")
    _printf("        rc = fn(len(_ARGV), _ARGV) if nparams == 2 else fn()\n")
    _printf("    except BaseException as e:\n")
    _printf("        if isinstance(e, SystemExit):\n")
    _printf("            raise\n")
    _printf("        tb = e.__traceback__\n")
    _printf("        frames = []\n")
    _printf("        while tb is not None:\n")
    _printf("            frames.append((tb.tb_frame, tb.tb_lineno))\n")
    _printf("            tb = tb.tb_next\n")
    _printf("        cfile = '<unknown>'\n")
    _printf("        cline = 0\n")
    _printf("        cfunc = '<module>'\n")
    _printf("        for fr, ln in reversed(frames):\n")
    _printf("            g = fr.f_globals\n")
    _printf("            if '_CFILE' in g and '_LMAP' in g and '_LBASE' in g and ln > g['_LBASE']:\n")
    _printf("                cfile = g['_CFILE']\n")
    _printf("                cfunc = fr.f_code.co_name\n")
    _printf("                lmap = g['_LMAP']\n")
    _printf("                rel = ln - g['_LBASE']\n")
    _printf("                if lmap:\n")
    _printf("                    idx = bisect.bisect_right(lmap, (rel, 1000000000)) - 1\n")
    _printf("                    if idx >= 0:\n")
    _printf("                        cline = lmap[idx][1]\n")
    _printf("                break\n")
    _printf("        if isinstance(e, IndexError):\n")
    _printf("            msg = str(e) if '[ASan]' in str(e) else f'out-of-bounds memory access ({e})'\n")
    _printf("        elif isinstance(e, ValueError):\n")
    _printf("            if 'released' in str(e).lower():\n")
    _printf("                msg = f'use-after-free ({e})'\n")
    _printf("            else:\n")
    _printf("                msg = f'value out of range for typed memory ({e})'\n")
    _printf("        elif isinstance(e, ZeroDivisionError):\n")
    _printf("            msg = 'integer division by zero'\n")
    _printf("        elif isinstance(e, OverflowError):\n")
    _printf("            msg = str(e)\n")
    _printf("        else:\n")
    _printf("            msg = str(e)\n")
    _printf("        sys.stderr.write(f'{cfile}:{cline}: in {cfunc}(): runtime error: {msg}\\n')\n")
    _printf("        sys.exit(1)\n")
    _printf("    sys.stdout.buffer.write(_OUT)\n")
    _printf("    if isinstance(rc, int) and rc != 0:\n")
    _printf("        sys.exit(rc)\n")
    _printf("    _check_leaks()\n\n")
    _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

def main(argc, argv):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    out_mode = 0
    main_nparams = 0
    in_hdr_mod = (-1)
    self_mod = (-1)
    err_count = 0
    in_sizeof = 0
    opt_trap = 0
    opt_werror = 0
    if (1 if ((1 if ((1 if ((argc >= 2) and (argv[1][0] == 45)) else 0) and (argv[1][1] == 45)) else 0) and (argv[1][2] == 101)) else 0):
        emit_runtime()
        return 0
    src = _cast(_malloc((250000 * 4), 3490), _I32)
    pool = _cast(_malloc((250000 * 4), 3491), _I32)
    ebuf = _cast(_malloc((250000 * 4), 3492), _I32)
    str_buf = _cast(_malloc((16384 * 4), 3493), _I32)
    loc_name = _cast(_malloc((512 * 4), 3494), _I32)
    loc_ptr = _cast(_malloc((512 * 4), 3495), _I32)
    loc_bt = _cast(_malloc((512 * 4), 3496), _I32)
    loc_arr = _cast(_malloc((512 * 4), 3497), _I32)
    loc_esc = _cast(_malloc((512 * 4), 3498), _I32)
    glb_name = _cast(_malloc((512 * 4), 3499), _I32)
    glb_ptr = _cast(_malloc((512 * 4), 3500), _I32)
    glb_bt = _cast(_malloc((512 * 4), 3501), _I32)
    glb_arr = _cast(_malloc((512 * 4), 3502), _I32)
    glb_file = _cast(_malloc((512 * 4), 3503), _I32)
    glb_line = _cast(_malloc((512 * 4), 3504), _I32)
    glb_stat = _cast(_malloc((512 * 4), 3505), _I32)
    fn_name = _cast(_malloc((512 * 4), 3506), _I32)
    fn_ret = _cast(_malloc((512 * 4), 3507), _I32)
    fn_def = _cast(_malloc((512 * 4), 3508), _I32)
    fn_file = _cast(_malloc((512 * 4), 3509), _I32)
    fn_line = _cast(_malloc((512 * 4), 3510), _I32)
    fn_stat = _cast(_malloc((512 * 4), 3511), _I32)
    fn_called = _cast(_malloc((512 * 4), 3512), _I32)
    fn_cfile = _cast(_malloc((512 * 4), 3513), _I32)
    fn_cline = _cast(_malloc((512 * 4), 3514), _I32)
    esc_name = _cast(_malloc((128 * 4), 3515), _I32)
    n_esc = 0
    mac_name = _cast(_malloc((256 * 4), 3517), _I32)
    mac_val = _cast(_malloc((256 * 4), 3518), _I32)
    mac_def = _cast(_malloc((256 * 4), 3519), _I32)
    n_mac = 0
    pp_active = _cast(_malloc((64 * 4), 3521), _I32)
    pp_sp = 0
    ext_name = _cast(_malloc((256 * 4), 3523), _I32)
    ext_mod = _cast(_malloc((256 * 4), 3524), _I32)
    ext_ptr = _cast(_malloc((256 * 4), 3525), _I32)
    ext_bt = _cast(_malloc((256 * 4), 3526), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc((64 * 4), 3528), _I32)
    n_imp = 0
    lmap_py = _cast(_malloc((32768 * 4), 3530), _I32)
    lmap_c = _cast(_malloc((32768 * 4), 3531), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc((64 * 4), 3533), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc((128 * 4), 3535), _I32)
    eu_mod = _cast(_malloc((128 * 4), 3536), _I32)
    eu_read = _cast(_malloc((128 * 4), 3537), _I32)
    eu_reset()
    m1 = pool_len
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 79
    pool[((pool_len := pool_len + 1) - 1)] = 84
    pool[((pool_len := pool_len + 1) - 1)] = 67
    pool[((pool_len := pool_len + 1) - 1)] = 67
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 80
    pool[((pool_len := pool_len + 1) - 1)] = 89
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 0
    def_mac(m1, 8)
    m2 = pool_len
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 79
    pool[((pool_len := pool_len + 1) - 1)] = 84
    pool[((pool_len := pool_len + 1) - 1)] = 67
    pool[((pool_len := pool_len + 1) - 1)] = 67
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 80
    pool[((pool_len := pool_len + 1) - 1)] = 89
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 86
    pool[((pool_len := pool_len + 1) - 1)] = 69
    pool[((pool_len := pool_len + 1) - 1)] = 82
    pool[((pool_len := pool_len + 1) - 1)] = 83
    pool[((pool_len := pool_len + 1) - 1)] = 73
    pool[((pool_len := pool_len + 1) - 1)] = 79
    pool[((pool_len := pool_len + 1) - 1)] = 78
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 95
    pool[((pool_len := pool_len + 1) - 1)] = 0
    def_mac(m2, 820)
    m3 = pool_len
    pool[((pool_len := pool_len + 1) - 1)] = 69
    pool[((pool_len := pool_len + 1) - 1)] = 79
    pool[((pool_len := pool_len + 1) - 1)] = 70
    pool[((pool_len := pool_len + 1) - 1)] = 0
    def_mac(m3, (-1))
    arg_src_idx = (-1)
    arg_file_idx = (-1)
    arg_mod_idx = (-1)
    ai = 1
    while (ai < argc):
        if (1 if ((argv[ai][0] == 45) and (argv[ai][1] == 45)) else 0):
            if (argv[ai][2] == 109):
                out_mode = 1
                if ((ai + 1) < argc):
                    ai += 1
                    arg_mod_idx = ai
            elif (argv[ai][2] == 117):
                out_mode = 2
            elif (argv[ai][2] == 115):
                if ((ai + 1) < argc):
                    ai += 1
                    arg_src_idx = ai
            elif (argv[ai][2] == 116):
                opt_trap = 1
            elif (argv[ai][2] == 87):
                opt_werror = 1
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", argv[ai])
                return 1
        elif (1 if ((argv[ai][0] == 45) and (argv[ai][1] != 0)) else 0):
            opt = argv[ai][1]
            if (1 if ((1 if ((opt == 68) or (opt == 85)) else 0) or (opt == 73)) else 0):
                arg_i = ai
                off = 2
                if (argv[ai][2] == 0):
                    if ((ai + 1) >= argc):
                        _fprintf(stderr, "error: missing argument after '-%c'\n", opt)
                        return 1
                    ai += 1
                    arg_i = ai
                    off = 0
                if (opt == 73):
                    if (n_inc < 60):
                        ds = pool_len
                        while (argv[arg_i][off] != 0):
                            pool[((pool_len := pool_len + 1) - 1)] = argv[arg_i][((off := off + 1) - 1)]
                        pool[((pool_len := pool_len + 1) - 1)] = 0
                        inc_dirs[((n_inc := n_inc + 1) - 1)] = ds
                elif (opt == 85):
                    ns = pool_len
                    while (argv[arg_i][off] != 0):
                        pool[((pool_len := pool_len + 1) - 1)] = argv[arg_i][((off := off + 1) - 1)]
                    pool[((pool_len := pool_len + 1) - 1)] = 0
                    undef_mac(ns)
                else:
                    ns = pool_len
                    while (1 if ((argv[arg_i][off] != 0) and (argv[arg_i][off] != 61)) else 0):
                        pool[((pool_len := pool_len + 1) - 1)] = argv[arg_i][((off := off + 1) - 1)]
                    pool[((pool_len := pool_len + 1) - 1)] = 0
                    val = 1
                    if (argv[arg_i][off] == 61):
                        off += 1
                        neg = 0
                        if (argv[arg_i][off] == 45):
                            neg = 1
                            off += 1
                        val = 0
                        while (1 if ((argv[arg_i][off] >= 48) and (argv[arg_i][off] <= 57)) else 0):
                            val = ((val * 10) + ((argv[arg_i][off] - 48)))
                            off += 1
                        if neg:
                            val = (-val)
                    def_mac(ns, val)
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", argv[ai])
                return 1
        else:
            arg_file_idx = ai
        ai += 1
    if (arg_mod_idx >= 0):
        self_mod = pool_len
        k = 0
        while (argv[arg_mod_idx][k] != 0):
            pool[((pool_len := pool_len + 1) - 1)] = argv[arg_mod_idx][((k := k + 1) - 1)]
        pool[((pool_len := pool_len + 1) - 1)] = 0
    cur_file = pool_len
    if (arg_src_idx >= 0):
        k = 0
        while (argv[arg_src_idx][k] != 0):
            pool[((pool_len := pool_len + 1) - 1)] = argv[arg_src_idx][((k := k + 1) - 1)]
        pool[((pool_len := pool_len + 1) - 1)] = 0
    elif (arg_file_idx >= 0):
        k = 0
        while (argv[arg_file_idx][k] != 0):
            pool[((pool_len := pool_len + 1) - 1)] = argv[arg_file_idx][((k := k + 1) - 1)]
        pool[((pool_len := pool_len + 1) - 1)] = 0
    elif (self_mod >= 0):
        k = self_mod
        while (pool[k] != 0):
            pool[((pool_len := pool_len + 1) - 1)] = pool[((k := k + 1) - 1)]
        pool[((pool_len := pool_len + 1) - 1)] = 46
        pool[((pool_len := pool_len + 1) - 1)] = 99
        pool[((pool_len := pool_len + 1) - 1)] = 0
    else:
        pool[((pool_len := pool_len + 1) - 1)] = 60
        pool[((pool_len := pool_len + 1) - 1)] = 115
        pool[((pool_len := pool_len + 1) - 1)] = 116
        pool[((pool_len := pool_len + 1) - 1)] = 100
        pool[((pool_len := pool_len + 1) - 1)] = 105
        pool[((pool_len := pool_len + 1) - 1)] = 110
        pool[((pool_len := pool_len + 1) - 1)] = 62
        pool[((pool_len := pool_len + 1) - 1)] = 0
    src_len = 0
    if (arg_file_idx >= 0):
        fp = _cast(___fopen_r(_cast(argv[arg_file_idx], 'B')), _I32)
        if (fp == 0):
            _fprintf(stderr, "error: cannot open input file\n")
            return 1
        while 1:
            ch = ___fgetc(fp)
            if (ch < 0):
                break
            src[((src_len := src_len + 1) - 1)] = ch
        ___fclose(fp)
    else:
        while 1:
            ch = _getchar()
            if (ch < 0):
                break
            src[((src_len := src_len + 1) - 1)] = ch
    src_pos = 0
    src_line = 1
    if (1 if ((1 if ((1 if ((src_len >= 3) and (src[0] == 239)) else 0) and (src[1] == 187)) else 0) and (src[2] == 191)) else 0):
        src_pos = 3
    if (out_mode == 0):
        emit_runtime()
    else:
        _printf("#!/usr/bin/env python3\n")
        _printf("import sys\n")
        _printf("from otcc_rt import *\n\n")
    _printf("_CFILE = '")
    print_pool(cur_file)
    _printf("'\n")
    _printf("_LBASE = sys._getframe().f_lineno\n")
    out_line = 0
    n_lmap = 0
    next_tok()
    parse_program()
    fi = 0
    while (fi < n_fn):
        if (1 if ((fn_def[fi] == 0) and fn_called[fi]) else 0):
            err_str(fn_cfile[fi])
            _fprintf(stderr, ":%d: error: undefined reference to '", fn_cline[fi])
            err_str(fn_name[fi])
            _fprintf(stderr, "'\n")
            err_count += 1
        fi += 1
    if (err_count == 0):
        _printf("_LMAP = [")
        li = 0
        while (li < n_lmap):
            if (li > 0):
                _putchar(44)
            _printf("(%d,%d)", lmap_py[li], lmap_c[li])
            li += 1
        _printf("]\n")
        if (out_mode == 1):
            _printf("_EXPORTS = frozenset([")
            first_ex = 1
            fi = 0
            while (fi < n_fn):
                if (1 if ((fn_def[fi] == 1) and (0 if fn_stat[fi] else 1)) else 0):
                    if (0 if first_ex else 1):
                        _putchar(44)
                    _putchar(39)
                    print_py_ident(fn_name[fi])
                    _putchar(39)
                    first_ex = 0
                fi += 1
            gi = 0
            while (gi < n_glb):
                if (0 if glb_stat[gi] else 1):
                    if (0 if first_ex else 1):
                        _putchar(44)
                    _putchar(39)
                    print_py_ident(glb_name[gi])
                    _putchar(39)
                    first_ex = 0
                gi += 1
            _printf("])\n")
        else:
            _printf("if __name__ == '__main__':\n")
            _printf("    _run_main(main, %d)\n", main_nparams)
    _free(src, 3758)
    _free(pool, 3758)
    _free(ebuf, 3758)
    _free(str_buf, 3758)
    _free(loc_name, 3759)
    _free(loc_ptr, 3759)
    _free(loc_bt, 3759)
    _free(loc_arr, 3759)
    _free(loc_esc, 3759)
    _free(glb_name, 3760)
    _free(glb_ptr, 3760)
    _free(glb_bt, 3760)
    _free(glb_arr, 3760)
    _free(glb_file, 3760)
    _free(glb_line, 3760)
    _free(glb_stat, 3760)
    _free(fn_name, 3761)
    _free(fn_ret, 3761)
    _free(fn_def, 3761)
    _free(fn_file, 3761)
    _free(fn_line, 3761)
    _free(fn_stat, 3761)
    _free(fn_called, 3762)
    _free(fn_cfile, 3762)
    _free(fn_cline, 3762)
    _free(esc_name, 3762)
    _free(mac_name, 3763)
    _free(mac_val, 3763)
    _free(mac_def, 3763)
    _free(pp_active, 3763)
    _free(ext_name, 3764)
    _free(ext_mod, 3764)
    _free(ext_ptr, 3764)
    _free(ext_bt, 3764)
    _free(imp_mod, 3764)
    _free(lmap_py, 3765)
    _free(lmap_c, 3765)
    _free(inc_dirs, 3765)
    _free(eu_calls, 3765)
    _free(eu_mod, 3765)
    _free(eu_read, 3765)
    if (err_count > 0):
        return 1
    return 0

_LMAP = [(82,146),(84,147),(85,148),(86,149),(88,150),(90,151),(91,153),(93,156),(95,157),(97,158),(99,159),(101,160),(103,161),(105,162),(107,163),(109,164),(111,165),(113,166),(115,167),(117,168),(119,169),(121,170),(123,171),(125,172),(127,173),(129,174),(131,177),(133,178),(134,179),(136,182),(138,183),(139,184),(141,187),(143,188),(144,189),(145,190),(146,191),(147,192),(149,196),(151,197),(152,198),(153,199),(154,200),(155,201),(157,205),(159,206),(160,207),(161,208),(162,210),(164,211),(166,214),(168,215),(169,216),(172,219),(174,220),(175,221),(177,222),(179,223),(182,226),(184,227),(185,228),(187,229),(189,230),(191,231),(193,232),(196,235),(198,236),(199,237),(200,238),(201,239),(203,243),(205,244),(206,245),(207,246),(208,247),(210,251),(212,252),(214,253),(216,254),(218,255),(220,256),(222,257),(224,258),(226,259),(228,260),(230,261),(232,262),(234,263),(236,264),(238,265),(240,266),(242,267),(244,268),(246,269),(248,270),(250,271),(252,272),(254,273),(256,279),(258,280),(259,281),(260,282),(262,283),(263,285),(265,288),(267,289),(268,290),(270,293),(272,294),(273,295),(274,296),(275,297),(277,301),(279,302),(280,303),(281,304),(282,305),(284,309),(286,310),(287,311),(289,314),(291,315),(292,316),(293,317),(294,318),(296,320),(298,324),(300,325),(301,326),(302,327),(304,330),(306,331),(307,332),(308,333),(310,334),(311,336),(313,339),(315,340),(317,341),(318,342),(319,343),(320,344),(321,345),(322,347),(323,348),(325,352),(327,353),(329,354),(330,355),(331,356),(332,357),(333,358),(334,360),(335,361),(337,365),(339,366),(341,367),(343,368),(345,369),(349,370),(351,371),(353,372),(355,373),(357,374),(359,375),(361,376),(363,377),(365,378),(367,379),(369,380),(371,381),(373,382),(375,383),(377,384),(379,385),(381,386),(383,387),(385,388),(388,389),(390,392),(392,393),(394,394),(395,395),(396,396),(397,397),(398,398),(400,401),(402,402),(403,403),(404,404),(406,405),(407,407),(408,408),(409,409),(410,410),(411,411),(413,414),(415,415),(416,416),(417,417),(418,418),(419,419),(420,422),(421,423),(422,424),(423,426),(425,429),(427,430),(428,431),(429,432),(430,433),(431,434),(432,437),(434,438),(436,441),(438,442),(439,443),(440,444),(441,445),(443,449),(445,450),(446,451),(447,452),(448,453),(449,454),(452,455),(455,456),(458,457),(463,458),(466,459),(470,460),(471,461),(472,463),(474,467),(476,468),(478,469),(480,470),(482,471),(484,474),(486,475),(488,476),(490,479),(492,480),(494,481),(496,482),(498,483),(500,486),(502,487),(504,488),(506,489),(508,492),(510,493),(511,494),(512,495),(514,496),(516,497),(518,498),(520,499),(522,503),(524,504),(525,505),(526,506),(528,507),(529,509),(531,512),(533,513),(534,514),(536,515),(538,518),(540,519),(541,520),(542,521),(543,522),(544,523),(545,525),(546,526),(547,527),(548,528),(550,531),(552,532),(553,533),(556,536),(558,537),(561,540),(563,541),(565,542),(566,543),(567,544),(569,548),(571,549),(572,550),(573,551),(574,552),(575,553),(576,555),(577,556),(578,557),(580,560),(582,561),(583,562),(585,563),(586,564),(590,565),(591,566),(592,567),(593,568),(594,569),(595,570),(596,571),(598,574),(599,575),(600,576),(601,579),(602,581),(603,582),(604,583),(605,584),(606,585),(608,586),(609,588),(611,591),(613,592),(614,593),(615,594),(617,595),(618,596),(619,597),(621,598),(624,599),(627,600),(630,601),(633,602),(636,603),(639,604),(641,607),(643,608),(644,609),(645,610),(646,611),(647,612),(648,613),(649,614),(650,615),(651,616),(652,617),(653,618),(654,619),(655,620),(656,621),(657,622),(658,623),(659,624),(660,625),(661,626),(662,627),(663,628),(664,629),(665,631),(666,632),(668,633),(669,634),(670,635),(671,636),(672,637),(673,638),(674,639),(675,640),(676,642),(677,644),(678,645),(679,646),(680,647),(681,648),(682,650),(683,651),(684,652),(685,653),(686,654),(687,655),(688,656),(689,657),(690,658),(691,659),(692,660),(693,662),(694,663),(695,664),(697,665),(698,668),(699,669),(700,670),(701,671),(703,672),(704,674),(705,675),(706,676),(707,677),(708,678),(709,679),(710,681),(711,682),(712,684),(713,685),(714,686),(715,687),(716,688),(717,689),(718,691),(719,692),(720,695),(721,696),(722,697),(723,698),(724,699),(725,700),(727,701),(728,703),(729,704),(730,705),(731,706),(734,707),(735,708),(737,709),(738,710),(739,712),(740,713),(741,715),(742,716),(743,717),(744,718),(745,719),(747,720),(749,721),(750,722),(752,723),(753,724),(754,725),(755,727),(756,728),(757,729),(758,730),(759,731),(760,732),(761,733),(762,734),(763,736),(764,737),(765,738),(766,739),(767,740),(769,741),(770,742),(771,744),(772,745),(776,746),(779,747),(781,748),(783,749),(787,750),(789,751),(790,752),(791,753),(792,754),(796,755),(799,756),(801,757),(803,758),(804,759),(805,763),(807,766),(809,767),(811,768),(813,769),(815,770),(817,773),(819,774),(821,775),(823,776),(825,777),(827,778),(829,781),(831,782),(832,783),(833,784),(835,785),(836,787),(837,788),(838,789),(839,791),(840,792),(841,793),(842,795),(843,796),(844,797),(845,799),(846,800),(848,801),(849,803),(850,804),(851,805),(852,806),(854,807),(855,809),(857,810),(858,812),(859,815),(860,818),(861,819),(862,820),(863,821),(864,822),(865,823),(866,824),(867,825),(868,826),(869,827),(871,828),(873,831),(874,832),(875,833),(877,834),(878,837),(879,838),(880,839),(881,840),(882,841),(885,842),(886,843),(887,845),(888,846),(889,847),(890,848),(891,850),(892,851),(893,852),(894,853),(895,854),(896,858),(897,859),(898,860),(899,861),(900,862),(901,863),(903,865),(904,866),(905,868),(907,869),(908,870),(909,871),(910,872),(911,873),(912,877),(913,878),(914,879),(915,880),(916,881),(917,882),(918,883),(919,884),(921,886),(922,887),(923,889),(924,890),(925,892),(927,893),(928,894),(929,898),(930,899),(931,900),(932,901),(933,902),(934,903),(935,905),(936,906),(937,907),(938,909),(941,910),(944,911),(947,912),(950,913),(953,914),(956,915),(959,916),(962,917),(965,918),(968,919),(971,920),(974,921),(977,922),(980,923),(983,924),(986,925),(989,926),(992,927),(993,928),(994,929),(995,930),(996,931),(997,932),(998,933),(999,935),(1000,936),(1001,940),(1002,941),(1004,942),(1008,943),(1012,944),(1016,945),(1020,946),(1024,947),(1028,948),(1029,949),(1031,950),(1035,951),(1039,952),(1043,953),(1047,954),(1051,955),(1055,956),(1059,957),(1063,958),(1067,959),(1071,960),(1075,962),(1076,963),(1078,966),(1080,967),(1081,968),(1082,969),(1083,970),(1084,971),(1085,972),(1086,973),(1087,974),(1088,976),(1090,981),(1092,982),(1094,983),(1096,984),(1098,985),(1100,988),(1102,989),(1104,990),(1106,991),(1108,994),(1110,995),(1111,996),(1112,997),(1113,998),(1114,999),(1116,1000),(1118,1001),(1120,1002),(1122,1003),(1124,1004),(1125,1006),(1126,1007),(1127,1008),(1128,1009),(1129,1011),(1131,1012),(1133,1013),(1135,1014),(1137,1017),(1139,1018),(1140,1019),(1141,1020),(1142,1021),(1143,1022),(1144,1023),(1146,1027),(1148,1028),(1152,1029),(1156,1030),(1160,1031),(1164,1032),(1167,1033),(1169,1036),(1171,1037),(1173,1038),(1175,1039),(1177,1040),(1179,1041),(1182,1042),(1184,1046),(1186,1047),(1187,1048),(1188,1049),(1190,1050),(1191,1052),(1193,1055),(1195,1056),(1196,1057),(1197,1058),(1199,1059),(1200,1061),(1202,1064),(1204,1065),(1205,1066),(1206,1067),(1207,1068),(1208,1069),(1209,1070),(1211,1073),(1213,1074),(1214,1075),(1215,1076),(1217,1077),(1218,1079),(1220,1082),(1222,1083),(1223,1084),(1225,1085),(1227,1088),(1229,1089),(1230,1090),(1232,1091),(1233,1092),(1235,1093),(1236,1094),(1238,1095),(1240,1098),(1242,1099),(1243,1100),(1245,1101),(1246,1102),(1248,1103),(1250,1106),(1252,1107),(1253,1108),(1254,1109),(1255,1110),(1256,1111),(1257,1112),(1258,1113),(1259,1114),(1260,1115),(1263,1116),(1264,1117),(1265,1118),(1267,1119),(1268,1121),(1269,1122),(1270,1123),(1272,1124),(1274,1125),(1275,1127),(1276,1128),(1277,1129),(1278,1130),(1279,1131),(1282,1132),(1283,1134),(1285,1135),(1286,1136),(1287,1138),(1293,1139),(1299,1140),(1300,1141),(1304,1143),(1305,1144),(1307,1145),(1310,1147),(1311,1148),(1312,1149),(1315,1151),(1316,1152),(1318,1153),(1319,1154),(1320,1155),(1322,1156),(1323,1157),(1324,1158),(1325,1159),(1326,1161),(1327,1162),(1328,1163),(1330,1164),(1331,1165),(1332,1166),(1333,1167),(1334,1170),(1335,1171),(1336,1174),(1337,1175),(1338,1177),(1339,1178),(1340,1179),(1341,1180),(1342,1182),(1343,1183),(1344,1191),(1345,1193),(1346,1194),(1347,1195),(1348,1197),(1349,1198),(1351,1202),(1353,1203),(1354,1204),(1355,1205),(1357,1206),(1358,1208),(1360,1211),(1362,1212),(1363,1213),(1364,1214),(1365,1215),(1366,1216),(1367,1217),(1368,1218),(1369,1219),(1370,1220),(1371,1221),(1372,1222),(1373,1223),(1375,1225),(1376,1226),(1377,1227),(1378,1228),(1379,1230),(1380,1231),(1381,1233),(1382,1235),(1383,1236),(1384,1237),(1385,1238),(1386,1239),(1387,1240),(1388,1241),(1389,1242),(1390,1243),(1391,1244),(1392,1245),(1394,1248),(1396,1249),(1398,1250),(1400,1251),(1402,1252),(1404,1253),(1406,1254),(1408,1255),(1409,1256),(1410,1257),(1412,1258),(1413,1260),(1415,1263),(1417,1264),(1418,1265),(1420,1266),(1421,1267),(1423,1268),(1424,1269),(1426,1270),(1428,1273),(1430,1274),(1432,1275),(1434,1276),(1436,1277),(1438,1278),(1440,1279),(1442,1280),(1444,1281),(1446,1282),(1448,1283),(1450,1284),(1452,1285),(1454,1286),(1456,1287),(1458,1288),(1460,1289),(1462,1294),(1464,1295),(1465,1296),(1466,1297),(1469,1298),(1470,1299),(1471,1300),(1472,1301),(1473,1302),(1474,1303),(1475,1304),(1476,1306),(1477,1307),(1478,1308),(1479,1309),(1480,1310),(1481,1311),(1482,1312),(1483,1313),(1484,1314),(1485,1316),(1486,1317),(1487,1318),(1488,1319),(1489,1320),(1490,1321),(1491,1322),(1492,1323),(1493,1324),(1494,1325),(1495,1326),(1496,1327),(1497,1328),(1498,1329),(1499,1330),(1500,1331),(1501,1332),(1502,1333),(1503,1334),(1504,1335),(1505,1336),(1506,1337),(1507,1338),(1508,1339),(1509,1340),(1510,1341),(1511,1343),(1512,1344),(1513,1345),(1514,1346),(1515,1348),(1516,1349),(1517,1350),(1518,1353),(1519,1354),(1520,1355),(1521,1356),(1522,1357),(1523,1358),(1524,1359),(1525,1360),(1526,1361),(1527,1362),(1528,1363),(1531,1364),(1532,1367),(1533,1368),(1534,1369),(1535,1370),(1536,1371),(1537,1372),(1538,1373),(1539,1375),(1540,1376),(1541,1377),(1542,1378),(1543,1379),(1544,1381),(1546,1383),(1547,1384),(1548,1385),(1550,1386),(1551,1387),(1552,1388),(1553,1389),(1554,1390),(1555,1391),(1556,1392),(1557,1393),(1558,1394),(1559,1395),(1560,1396),(1561,1397),(1562,1399),(1563,1400),(1564,1401),(1565,1402),(1567,1404),(1568,1406),(1569,1407),(1570,1408),(1571,1409),(1574,1410),(1575,1411),(1576,1413),(1577,1414),(1580,1415),(1581,1417),(1582,1418),(1583,1419),(1584,1420),(1585,1421),(1586,1422),(1587,1423),(1588,1427),(1589,1428),(1590,1429),(1591,1430),(1592,1431),(1593,1432),(1594,1433),(1595,1434),(1596,1435),(1597,1436),(1598,1437),(1599,1438),(1602,1439),(1604,1440),(1605,1441),(1606,1442),(1608,1443),(1609,1444),(1610,1445),(1612,1446),(1613,1447),(1616,1448),(1617,1449),(1620,1450),(1622,1452),(1624,1453),(1625,1454),(1626,1455),(1627,1456),(1630,1457),(1631,1458),(1634,1459),(1635,1461),(1636,1462),(1637,1463),(1638,1464),(1639,1465),(1640,1469),(1641,1470),(1642,1471),(1643,1472),(1644,1473),(1645,1474),(1646,1475),(1647,1476),(1648,1477),(1649,1478),(1650,1479),(1651,1481),(1652,1482),(1653,1483),(1654,1484),(1655,1485),(1656,1486),(1657,1487),(1659,1488),(1660,1489),(1662,1490),(1665,1491),(1667,1492),(1668,1493),(1669,1494),(1670,1495),(1671,1496),(1672,1497),(1673,1499),(1674,1500),(1675,1501),(1676,1502),(1677,1503),(1678,1504),(1679,1505),(1680,1507),(1681,1508),(1682,1509),(1683,1510),(1684,1514),(1685,1515),(1686,1516),(1687,1517),(1688,1518),(1692,1520),(1693,1522),(1694,1523),(1695,1524),(1696,1525),(1697,1526),(1698,1527),(1699,1528),(1701,1529),(1704,1530),(1705,1531),(1706,1534),(1707,1535),(1708,1536),(1709,1537),(1710,1538),(1711,1539),(1713,1542),(1715,1543),(1716,1544),(1717,1545),(1718,1546),(1719,1547),(1720,1548),(1721,1549),(1722,1550),(1723,1551),(1724,1552),(1725,1553),(1726,1554),(1727,1555),(1728,1556),(1733,1557),(1734,1558),(1737,1559),(1739,1561),(1740,1562),(1741,1563),(1742,1564),(1743,1565),(1744,1566),(1745,1567),(1746,1568),(1747,1569),(1748,1570),(1749,1571),(1750,1572),(1752,1575),(1753,1576),(1754,1577),(1755,1578),(1756,1579),(1757,1580),(1758,1582),(1759,1583),(1760,1584),(1761,1585),(1762,1586),(1763,1587),(1764,1588),(1765,1590),(1766,1591),(1767,1592),(1768,1593),(1769,1594),(1770,1595),(1771,1596),(1772,1597),(1773,1598),(1778,1599),(1779,1600),(1780,1601),(1781,1602),(1782,1603),(1783,1604),(1784,1605),(1785,1606),(1787,1607),(1788,1608),(1790,1610),(1791,1612),(1792,1613),(1793,1614),(1794,1615),(1795,1616),(1796,1618),(1797,1619),(1803,1620),(1805,1621),(1806,1622),(1812,1623),(1814,1624),(1815,1625),(1820,1626),(1822,1627),(1823,1628),(1830,1629),(1832,1630),(1833,1631),(1837,1632),(1839,1633),(1840,1634),(1844,1635),(1847,1637),(1848,1638),(1850,1640),(1851,1641),(1852,1642),(1853,1644),(1854,1645),(1855,1646),(1856,1647),(1857,1649),(1858,1650),(1859,1651),(1860,1652),(1861,1653),(1862,1654),(1863,1655),(1864,1656),(1865,1657),(1866,1658),(1867,1659),(1868,1660),(1869,1661),(1871,1662),(1872,1663),(1873,1664),(1874,1665),(1875,1666),(1877,1667),(1878,1668),(1879,1669),(1880,1671),(1881,1672),(1882,1673),(1883,1674),(1884,1675),(1885,1676),(1886,1677),(1887,1679),(1888,1680),(1889,1681),(1890,1682),(1891,1683),(1892,1684),(1893,1686),(1894,1687),(1895,1688),(1896,1690),(1897,1691),(1898,1692),(1899,1693),(1900,1694),(1901,1695),(1902,1696),(1907,1697),(1908,1698),(1914,1700),(1918,1702),(1919,1703),(1920,1704),(1921,1705),(1922,1706),(1923,1708),(1924,1709),(1925,1710),(1926,1712),(1927,1713),(1928,1714),(1929,1715),(1930,1716),(1931,1717),(1932,1718),(1933,1719),(1935,1720),(1936,1721),(1937,1722),(1938,1723),(1939,1724),(1940,1726),(1941,1727),(1942,1728),(1943,1729),(1944,1730),(1945,1731),(1946,1732),(1952,1734),(1956,1736),(1957,1737),(1958,1738),(1959,1739),(1960,1740),(1961,1742),(1962,1743),(1963,1744),(1964,1745),(1965,1746),(1966,1747),(1967,1748),(1968,1749),(1969,1750),(1970,1751),(1971,1752),(1972,1753),(1973,1754),(1974,1756),(1975,1757),(1976,1758),(1977,1759),(1978,1760),(1979,1761),(1980,1762),(1981,1763),(1982,1764),(1983,1765),(1984,1766),(1985,1767),(1986,1768),(1987,1769),(1990,1770),(1991,1771),(1995,1772),(1996,1773),(1997,1774),(1998,1775),(1999,1776),(2000,1777),(2001,1778),(2003,1779),(2004,1780),(2007,1781),(2008,1782),(2011,1784),(2012,1785),(2013,1786),(2014,1787),(2015,1788),(2018,1789),(2019,1790),(2020,1792),(2021,1793),(2022,1794),(2023,1795),(2024,1796),(2025,1798),(2027,1801),(2029,1802),(2030,1803),(2031,1804),(2032,1805),(2033,1806),(2034,1807),(2035,1808),(2036,1809),(2037,1810),(2038,1811),(2039,1812),(2040,1813),(2041,1814),(2044,1815),(2048,1816),(2049,1817),(2050,1818),(2051,1819),(2052,1820),(2053,1821),(2054,1822),(2057,1823),(2058,1824),(2064,1825),(2065,1826),(2067,1827),(2073,1828),(2074,1829),(2075,1830),(2078,1832),(2079,1833),(2085,1834),(2086,1835),(2088,1836),(2094,1837),(2095,1838),(2096,1840),(2097,1841),(2098,1842),(2099,1843),(2100,1844),(2101,1846),(2102,1847),(2103,1848),(2104,1849),(2106,1852),(2108,1853),(2109,1854),(2110,1855),(2111,1856),(2112,1857),(2113,1858),(2114,1859),(2115,1860),(2116,1861),(2117,1862),(2118,1863),(2119,1864),(2120,1865),(2121,1866),(2122,1867),(2124,1868),(2130,1869),(2131,1870),(2132,1871),(2133,1872),(2134,1873),(2135,1874),(2137,1876),(2138,1877),(2141,1878),(2145,1879),(2146,1880),(2147,1881),(2150,1882),(2151,1883),(2152,1884),(2153,1885),(2154,1886),(2155,1887),(2156,1888),(2157,1891),(2158,1892),(2159,1893),(2160,1894),(2162,1897),(2164,1898),(2165,1899),(2166,1900),(2167,1901),(2168,1902),(2169,1903),(2170,1904),(2171,1905),(2172,1906),(2173,1907),(2174,1908),(2177,1909),(2178,1910),(2179,1911),(2180,1912),(2182,1913),(2183,1914),(2185,1916),(2186,1917),(2189,1919),(2190,1921),(2191,1922),(2194,1923),(2195,1924),(2196,1925),(2197,1927),(2198,1928),(2199,1929),(2200,1930),(2201,1932),(2202,1933),(2203,1934),(2204,1935),(2206,1938),(2208,1939),(2209,1940),(2210,1941),(2211,1942),(2212,1943),(2213,1944),(2214,1945),(2215,1946),(2216,1947),(2217,1948),(2218,1949),(2219,1950),(2220,1951),(2221,1953),(2222,1954),(2223,1955),(2224,1956),(2226,1957),(2228,1958),(2231,1959),(2232,1960),(2233,1961),(2234,1962),(2235,1963),(2236,1964),(2237,1965),(2238,1966),(2239,1968),(2240,1969),(2241,1970),(2242,1971),(2244,1974),(2246,1975),(2247,1976),(2248,1977),(2249,1978),(2250,1979),(2251,1980),(2252,1981),(2253,1982),(2254,1983),(2255,1984),(2256,1985),(2257,1986),(2258,1987),(2259,1989),(2260,1990),(2261,1991),(2262,1992),(2265,1993),(2266,1994),(2267,1995),(2268,1996),(2269,1997),(2270,1998),(2271,1999),(2272,2000),(2273,2002),(2274,2003),(2275,2004),(2276,2005),(2278,2008),(2280,2009),(2281,2010),(2282,2011),(2283,2012),(2284,2013),(2285,2014),(2286,2015),(2287,2016),(2288,2017),(2289,2018),(2290,2019),(2291,2020),(2297,2021),(2298,2022),(2299,2023),(2305,2024),(2306,2025),(2307,2026),(2308,2027),(2309,2028),(2310,2029),(2311,2030),(2312,2032),(2313,2033),(2314,2034),(2315,2035),(2317,2038),(2319,2039),(2320,2040),(2321,2041),(2322,2042),(2323,2043),(2324,2044),(2325,2045),(2326,2046),(2327,2047),(2328,2048),(2329,2049),(2330,2050),(2336,2051),(2337,2052),(2338,2053),(2344,2054),(2345,2055),(2346,2056),(2347,2057),(2348,2058),(2349,2059),(2350,2060),(2351,2062),(2352,2063),(2353,2064),(2354,2065),(2356,2068),(2358,2069),(2359,2070),(2360,2071),(2361,2072),(2362,2073),(2363,2074),(2364,2075),(2365,2076),(2366,2077),(2367,2078),(2368,2079),(2369,2080),(2375,2081),(2376,2082),(2377,2083),(2383,2084),(2384,2085),(2385,2086),(2386,2087),(2387,2088),(2388,2089),(2389,2090),(2390,2092),(2391,2093),(2392,2094),(2393,2095),(2395,2098),(2397,2099),(2398,2100),(2399,2101),(2400,2102),(2401,2103),(2402,2104),(2403,2105),(2404,2106),(2405,2107),(2406,2108),(2407,2109),(2408,2110),(2409,2111),(2410,2112),(2411,2113),(2412,2114),(2413,2115),(2415,2116),(2416,2117),(2417,2118),(2418,2119),(2419,2120),(2420,2122),(2421,2123),(2422,2124),(2423,2125),(2425,2128),(2427,2129),(2428,2130),(2429,2131),(2430,2132),(2431,2133),(2432,2134),(2433,2135),(2434,2136),(2435,2137),(2436,2138),(2437,2139),(2438,2140),(2439,2141),(2440,2142),(2441,2143),(2442,2144),(2443,2145),(2445,2146),(2446,2147),(2447,2148),(2448,2149),(2449,2150),(2450,2152),(2451,2153),(2452,2154),(2453,2155),(2455,2158),(2457,2159),(2458,2160),(2459,2161),(2460,2162),(2461,2163),(2462,2164),(2463,2165),(2464,2166),(2465,2167),(2466,2168),(2467,2169),(2468,2170),(2469,2171),(2470,2172),(2471,2173),(2472,2174),(2473,2175),(2474,2176),(2475,2177),(2476,2178),(2477,2179),(2478,2180),(2479,2181),(2480,2182),(2481,2183),(2482,2184),(2483,2185),(2484,2186),(2485,2188),(2486,2189),(2487,2190),(2488,2191),(2490,2194),(2492,2195),(2493,2196),(2494,2197),(2495,2198),(2496,2199),(2497,2200),(2498,2201),(2499,2202),(2500,2203),(2501,2204),(2502,2205),(2503,2206),(2504,2207),(2505,2208),(2506,2209),(2507,2210),(2508,2211),(2509,2212),(2510,2213),(2511,2214),(2512,2215),(2513,2216),(2514,2218),(2515,2219),(2516,2220),(2517,2221),(2518,2222),(2519,2224),(2520,2225),(2521,2226),(2522,2227),(2523,2228),(2524,2229),(2525,2232),(2526,2233),(2527,2234),(2528,2235),(2529,2236),(2530,2237),(2531,2238),(2532,2239),(2533,2240),(2534,2242),(2536,2243),(2537,2244),(2538,2245),(2539,2246),(2540,2247),(2541,2248),(2542,2249),(2543,2250),(2544,2251),(2545,2252),(2546,2253),(2547,2254),(2553,2255),(2554,2256),(2555,2257),(2560,2258),(2564,2259),(2565,2260),(2570,2261),(2574,2262),(2575,2263),(2580,2264),(2584,2265),(2585,2266),(2588,2267),(2594,2268),(2596,2269),(2597,2270),(2603,2271),(2604,2272),(2605,2273),(2607,2274),(2613,2276),(2620,2279),(2621,2280),(2623,2281),(2629,2283),(2635,2286),(2637,2288),(2638,2289),(2639,2290),(2640,2291),(2641,2292),(2642,2293),(2643,2294),(2644,2295),(2646,2296),(2647,2297),(2648,2298),(2649,2299),(2654,2301),(2655,2303),(2656,2304),(2661,2305),(2665,2306),(2666,2307),(2671,2308),(2675,2309),(2676,2310),(2681,2311),(2685,2312),(2686,2313),(2689,2314),(2695,2315),(2697,2316),(2698,2317),(2704,2318),(2705,2319),(2706,2320),(2708,2321),(2714,2323),(2720,2326),(2721,2327),(2723,2328),(2729,2330),(2734,2333),(2735,2335),(2736,2336),(2737,2337),(2738,2338),(2739,2339),(2740,2343),(2741,2344),(2742,2345),(2743,2346),(2744,2347),(2745,2348),(2747,2349),(2749,2350),(2750,2352),(2752,2353),(2753,2354),(2754,2355),(2755,2356),(2756,2357),(2757,2358),(2758,2359),(2759,2360),(2760,2361),(2761,2362),(2762,2363),(2764,2364),(2765,2365),(2767,2366),(2768,2367),(2769,2368),(2770,2369),(2771,2370),(2772,2375),(2773,2376),(2774,2377),(2775,2378),(2776,2379),(2777,2381),(2779,2384),(2781,2385),(2783,2389),(2785,2390),(2786,2391),(2787,2392),(2788,2393),(2789,2394),(2790,2395),(2791,2396),(2792,2397),(2793,2398),(2794,2399),(2795,2400),(2799,2401),(2800,2403),(2801,2404),(2802,2405),(2803,2406),(2804,2407),(2805,2409),(2806,2410),(2807,2411),(2808,2412),(2809,2413),(2810,2414),(2811,2417),(2812,2418),(2813,2419),(2814,2420),(2815,2421),(2816,2422),(2817,2423),(2818,2424),(2820,2425),(2821,2426),(2822,2427),(2823,2428),(2825,2429),(2828,2430),(2830,2432),(2833,2433),(2834,2435),(2835,2440),(2836,2441),(2837,2442),(2838,2443),(2839,2444),(2840,2445),(2841,2446),(2842,2447),(2843,2448),(2844,2450),(2845,2451),(2846,2452),(2847,2453),(2849,2454),(2850,2455),(2851,2456),(2852,2457),(2853,2458),(2858,2459),(2859,2460),(2863,2462),(2865,2465),(2866,2466),(2875,2467),(2877,2469),(2878,2470),(2887,2471),(2889,2473),(2890,2474),(2899,2475),(2901,2477),(2902,2478),(2906,2479),(2912,2480),(2914,2482),(2915,2483),(2922,2485),(2923,2486),(2932,2487),(2935,2490),(2944,2491),(2946,2493),(2947,2497),(2948,2498),(2949,2499),(2950,2500),(2951,2501),(2952,2502),(2954,2503),(2956,2504),(2957,2506),(2959,2507),(2960,2508),(2961,2509),(2962,2510),(2963,2511),(2964,2512),(2965,2513),(2966,2514),(2967,2515),(2968,2516),(2969,2517),(2970,2518),(2971,2519),(2972,2524),(2973,2525),(2974,2526),(2975,2527),(2976,2528),(2977,2531),(2978,2532),(2980,2536),(2982,2537),(2983,2538),(2984,2539),(2985,2540),(2986,2541),(2991,2542),(2993,2543),(2994,2544),(2995,2545),(2996,2546),(2997,2547),(2998,2548),(3000,2549),(3001,2550),(3002,2551),(3003,2552),(3004,2554),(3005,2555),(3006,2556),(3007,2557),(3008,2558),(3009,2559),(3010,2560),(3011,2561),(3012,2562),(3013,2563),(3014,2564),(3015,2565),(3016,2566),(3017,2567),(3018,2568),(3019,2569),(3020,2570),(3021,2571),(3022,2572),(3023,2573),(3024,2574),(3025,2575),(3030,2576),(3031,2577),(3032,2578),(3033,2579),(3034,2580),(3036,2582),(3037,2583),(3038,2584),(3039,2585),(3040,2586),(3041,2587),(3042,2589),(3043,2590),(3044,2591),(3045,2592),(3046,2593),(3047,2594),(3048,2595),(3049,2596),(3050,2597),(3051,2598),(3052,2599),(3053,2600),(3054,2601),(3055,2602),(3056,2603),(3057,2604),(3058,2605),(3060,2607),(3061,2608),(3062,2609),(3064,2612),(3065,2613),(3066,2615),(3067,2616),(3070,2617),(3071,2619),(3073,2622),(3075,2623),(3076,2624),(3077,2625),(3078,2626),(3079,2627),(3082,2628),(3085,2629),(3086,2630),(3087,2632),(3088,2633),(3089,2634),(3090,2635),(3091,2637),(3092,2638),(3094,2641),(3096,2642),(3097,2643),(3098,2644),(3099,2645),(3100,2646),(3101,2647),(3102,2648),(3104,2650),(3106,2654),(3108,2655),(3109,2656),(3110,2657),(3113,2658),(3116,2659),(3117,2661),(3118,2662),(3119,2663),(3120,2664),(3121,2665),(3122,2666),(3123,2667),(3124,2668),(3125,2669),(3126,2670),(3128,2671),(3129,2672),(3130,2673),(3131,2674),(3132,2675),(3133,2676),(3134,2677),(3135,2678),(3136,2679),(3137,2680),(3138,2681),(3139,2682),(3140,2683),(3141,2684),(3142,2685),(3143,2686),(3144,2687),(3145,2688),(3147,2689),(3148,2690),(3149,2691),(3150,2692),(3152,2694),(3153,2695),(3155,2696),(3156,2697),(3157,2698),(3158,2699),(3159,2702),(3160,2705),(3161,2706),(3162,2707),(3163,2708),(3164,2709),(3165,2710),(3166,2711),(3167,2712),(3168,2713),(3169,2714),(3171,2715),(3172,2716),(3173,2717),(3174,2718),(3175,2719),(3176,2722),(3177,2723),(3178,2724),(3179,2725),(3180,2726),(3181,2727),(3182,2728),(3183,2729),(3184,2730),(3185,2731),(3186,2732),(3187,2733),(3188,2734),(3190,2736),(3191,2739),(3192,2740),(3193,2741),(3194,2742),(3195,2743),(3196,2744),(3197,2745),(3198,2747),(3199,2750),(3200,2751),(3201,2752),(3202,2753),(3203,2754),(3204,2755),(3205,2757),(3206,2759),(3207,2762),(3208,2763),(3209,2764),(3210,2765),(3211,2766),(3212,2767),(3213,2768),(3214,2769),(3215,2770),(3216,2771),(3217,2772),(3219,2773),(3221,2774),(3222,2776),(3223,2778),(3224,2779),(3225,2780),(3226,2781),(3227,2782),(3229,2783),(3230,2784),(3232,2785),(3233,2786),(3234,2787),(3236,2788),(3237,2789),(3238,2790),(3240,2791),(3241,2792),(3242,2793),(3244,2794),(3245,2796),(3246,2797),(3247,2798),(3248,2799),(3249,2800),(3250,2801),(3251,2802),(3252,2803),(3257,2804),(3259,2805),(3260,2806),(3261,2807),(3262,2808),(3263,2809),(3264,2810),(3265,2811),(3270,2812),(3272,2813),(3273,2814),(3274,2815),(3275,2816),(3276,2817),(3277,2818),(3278,2819),(3281,2820),(3283,2822),(3284,2823),(3286,2825),(3287,2826),(3288,2827),(3289,2828),(3290,2829),(3291,2830),(3294,2831),(3297,2833),(3299,2835),(3300,2836),(3301,2837),(3302,2839),(3303,2840),(3304,2841),(3305,2844),(3306,2845),(3307,2846),(3308,2847),(3309,2848),(3310,2849),(3311,2850),(3314,2852),(3315,2853),(3316,2854),(3317,2855),(3318,2856),(3319,2858),(3320,2859),(3321,2862),(3322,2863),(3323,2864),(3324,2865),(3325,2866),(3326,2867),(3328,2868),(3329,2871),(3330,2872),(3331,2873),(3332,2874),(3333,2875),(3334,2876),(3336,2877),(3337,2880),(3338,2881),(3339,2882),(3340,2883),(3341,2884),(3342,2885),(3344,2889),(3346,2890),(3347,2891),(3348,2892),(3349,2893),(3350,2894),(3351,2895),(3352,2896),(3354,2897),(3355,2899),(3356,2900),(3357,2901),(3358,2902),(3359,2903),(3361,2905),(3362,2907),(3363,2909),(3364,2911),(3367,2914),(3369,2915),(3370,2916),(3371,2917),(3372,2918),(3373,2919),(3375,2920),(3377,2921),(3378,2923),(3379,2924),(3380,2925),(3381,2926),(3382,2927),(3383,2928),(3384,2929),(3385,2931),(3386,2932),(3387,2933),(3392,2934),(3394,2935),(3395,2936),(3396,2938),(3397,2939),(3398,2940),(3399,2941),(3400,2942),(3401,2943),(3402,2944),(3403,2945),(3404,2946),(3405,2947),(3407,2948),(3408,2949),(3413,2950),(3414,2951),(3415,2952),(3416,2953),(3417,2954),(3418,2955),(3419,2956),(3420,2958),(3423,2959),(3424,2962),(3425,2965),(3426,2966),(3427,2967),(3428,2968),(3429,2969),(3430,2970),(3431,2971),(3432,2972),(3433,2973),(3434,2974),(3435,2975),(3436,2976),(3437,2977),(3438,2978),(3440,2980),(3441,2982),(3442,2983),(3443,2984),(3444,2985),(3445,2988),(3446,2989),(3448,2990),(3449,2991),(3452,2992),(3454,2993),(3455,2994),(3456,2995),(3457,2996),(3458,2997),(3459,2998),(3460,2999),(3461,3000),(3463,3001),(3464,3002),(3465,3003),(3466,3004),(3467,3006),(3469,3007),(3470,3008),(3471,3009),(3472,3010),(3473,3011),(3475,3012),(3476,3013),(3478,3014),(3479,3015),(3480,3016),(3481,3017),(3482,3018),(3483,3019),(3484,3020),(3485,3021),(3486,3022),(3487,3023),(3488,3024),(3489,3025),(3490,3026),(3492,3028),(3493,3031),(3494,3032),(3495,3033),(3496,3034),(3497,3035),(3498,3036),(3499,3037),(3500,3038),(3502,3039),(3503,3040),(3504,3041),(3506,3042),(3507,3044),(3508,3045),(3510,3048),(3511,3049),(3512,3050),(3513,3051),(3515,3052),(3516,3053),(3517,3054),(3518,3055),(3519,3057),(3520,3058),(3521,3059),(3522,3060),(3523,3061),(3527,3062),(3528,3063),(3529,3065),(3530,3066),(3531,3067),(3532,3068),(3533,3069),(3534,3070),(3535,3071),(3536,3072),(3537,3073),(3538,3074),(3539,3075),(3540,3076),(3541,3077),(3542,3078),(3543,3079),(3544,3080),(3545,3081),(3546,3082),(3547,3083),(3548,3084),(3549,3085),(3550,3086),(3552,3088),(3553,3089),(3554,3090),(3555,3091),(3556,3092),(3557,3093),(3558,3094),(3559,3095),(3560,3096),(3561,3097),(3562,3098),(3563,3099),(3564,3100),(3567,3102),(3570,3110),(3572,3111),(3573,3112),(3574,3113),(3575,3114),(3576,3115),(3577,3116),(3578,3117),(3579,3118),(3580,3119),(3581,3120),(3582,3121),(3583,3122),(3584,3123),(3585,3125),(3586,3127),(3587,3128),(3588,3129),(3589,3130),(3590,3131),(3591,3132),(3592,3133),(3593,3134),(3594,3135),(3595,3136),(3596,3137),(3597,3138),(3598,3139),(3599,3140),(3600,3141),(3601,3143),(3602,3144),(3603,3145),(3604,3146),(3605,3148),(3606,3149),(3607,3150),(3608,3151),(3609,3152),(3610,3153),(3611,3154),(3612,3155),(3613,3156),(3614,3157),(3615,3158),(3616,3159),(3617,3160),(3618,3162),(3619,3163),(3620,3164),(3621,3165),(3622,3166),(3623,3167),(3624,3168),(3625,3169),(3626,3170),(3627,3172),(3628,3173),(3629,3175),(3630,3176),(3631,3178),(3632,3179),(3633,3180),(3634,3181),(3635,3183),(3636,3184),(3637,3185),(3638,3186),(3639,3187),(3640,3188),(3641,3189),(3642,3190),(3643,3191),(3644,3193),(3645,3194),(3646,3195),(3647,3196),(3648,3198),(3649,3199),(3650,3200),(3651,3201),(3652,3202),(3653,3204),(3654,3205),(3655,3206),(3656,3207),(3657,3208),(3658,3210),(3659,3211),(3660,3212),(3661,3214),(3662,3215),(3663,3216),(3664,3217),(3665,3219),(3666,3220),(3667,3222),(3668,3223),(3669,3224),(3670,3225),(3671,3227),(3672,3228),(3673,3229),(3674,3230),(3675,3231),(3676,3232),(3677,3234),(3678,3235),(3679,3237),(3680,3238),(3681,3239),(3682,3240),(3683,3241),(3684,3242),(3685,3243),(3686,3244),(3687,3245),(3688,3246),(3689,3247),(3690,3248),(3691,3249),(3692,3250),(3693,3251),(3694,3252),(3695,3253),(3696,3254),(3697,3255),(3698,3256),(3699,3258),(3700,3259),(3701,3260),(3702,3261),(3703,3262),(3704,3263),(3705,3264),(3706,3265),(3707,3266),(3708,3268),(3709,3269),(3710,3270),(3711,3271),(3712,3272),(3713,3273),(3714,3274),(3715,3275),(3716,3276),(3717,3277),(3718,3279),(3719,3280),(3720,3281),(3721,3282),(3722,3283),(3723,3284),(3724,3285),(3725,3286),(3726,3288),(3727,3289),(3728,3290),(3729,3291),(3730,3292),(3731,3293),(3732,3294),(3733,3295),(3734,3297),(3735,3298),(3736,3299),(3737,3300),(3738,3301),(3739,3302),(3740,3304),(3741,3305),(3742,3306),(3743,3307),(3744,3308),(3745,3309),(3746,3310),(3747,3311),(3748,3312),(3749,3313),(3750,3315),(3751,3316),(3752,3317),(3753,3318),(3754,3319),(3755,3320),(3756,3321),(3757,3322),(3758,3323),(3759,3324),(3760,3325),(3761,3327),(3762,3328),(3763,3329),(3764,3330),(3765,3331),(3766,3332),(3767,3333),(3768,3334),(3769,3335),(3770,3336),(3771,3338),(3772,3339),(3773,3340),(3774,3342),(3775,3343),(3776,3345),(3777,3346),(3778,3347),(3779,3349),(3780,3350),(3781,3351),(3782,3352),(3783,3353),(3784,3354),(3785,3355),(3786,3356),(3787,3357),(3788,3359),(3789,3360),(3790,3361),(3791,3362),(3792,3363),(3793,3364),(3794,3365),(3795,3366),(3796,3367),(3797,3368),(3798,3369),(3799,3370),(3800,3371),(3801,3372),(3802,3373),(3803,3374),(3804,3375),(3805,3376),(3806,3377),(3807,3378),(3808,3379),(3809,3380),(3810,3381),(3811,3382),(3812,3383),(3813,3384),(3814,3385),(3815,3386),(3816,3387),(3817,3388),(3818,3389),(3819,3390),(3820,3391),(3821,3392),(3822,3393),(3823,3394),(3824,3395),(3825,3396),(3826,3397),(3827,3398),(3828,3400),(3829,3401),(3830,3402),(3831,3403),(3832,3405),(3833,3406),(3834,3407),(3835,3408),(3836,3409),(3837,3410),(3838,3411),(3839,3412),(3840,3414),(3841,3415),(3842,3416),(3843,3417),(3844,3418),(3845,3420),(3846,3421),(3847,3422),(3848,3423),(3849,3424),(3850,3425),(3851,3427),(3852,3428),(3853,3429),(3854,3430),(3855,3431),(3856,3432),(3857,3433),(3858,3434),(3859,3435),(3860,3436),(3861,3437),(3862,3438),(3863,3439),(3864,3440),(3865,3441),(3866,3442),(3867,3443),(3868,3444),(3869,3445),(3870,3446),(3871,3447),(3872,3448),(3873,3449),(3874,3450),(3875,3451),(3876,3452),(3877,3453),(3878,3454),(3879,3455),(3880,3456),(3881,3457),(3882,3458),(3883,3459),(3884,3460),(3885,3461),(3886,3462),(3887,3463),(3888,3464),(3889,3465),(3890,3466),(3891,3467),(3892,3468),(3893,3469),(3894,3470),(3895,3471),(3896,3472),(3898,3475),(3900,3476),(3901,3477),(3902,3478),(3903,3479),(3904,3480),(3905,3481),(3906,3482),(3907,3483),(3908,3485),(3909,3486),(3910,3487),(3911,3490),(3912,3491),(3913,3492),(3914,3493),(3915,3494),(3916,3495),(3917,3496),(3918,3497),(3919,3498),(3920,3499),(3921,3500),(3922,3501),(3923,3502),(3924,3503),(3925,3504),(3926,3505),(3927,3506),(3928,3507),(3929,3508),(3930,3509),(3931,3510),(3932,3511),(3933,3512),(3934,3513),(3935,3514),(3936,3515),(3937,3516),(3938,3517),(3939,3518),(3940,3519),(3941,3520),(3942,3521),(3943,3522),(3944,3523),(3945,3524),(3946,3525),(3947,3526),(3948,3527),(3949,3528),(3950,3529),(3951,3530),(3952,3531),(3953,3532),(3954,3533),(3955,3534),(3956,3535),(3957,3536),(3958,3537),(3959,3538),(3960,3541),(3961,3542),(3965,3543),(3969,3544),(3973,3545),(3974,3547),(3975,3548),(3979,3549),(3983,3550),(3987,3551),(3991,3552),(3995,3553),(3996,3555),(3997,3556),(4001,3557),(4002,3559),(4003,3560),(4004,3561),(4005,3562),(4006,3563),(4007,3564),(4008,3565),(4009,3566),(4010,3567),(4013,3568),(4014,3569),(4015,3570),(4016,3571),(4019,3572),(4020,3573),(4021,3574),(4022,3575),(4024,3577),(4025,3578),(4026,3580),(4027,3581),(4028,3582),(4029,3583),(4030,3584),(4031,3585),(4032,3586),(4033,3587),(4034,3588),(4035,3590),(4036,3591),(4037,3592),(4038,3594),(4039,3595),(4040,3596),(4041,3597),(4043,3598),(4044,3599),(4045,3601),(4046,3602),(4047,3603),(4049,3604),(4050,3605),(4052,3607),(4053,3608),(4055,3609),(4056,3610),(4057,3611),(4058,3612),(4059,3613),(4060,3614),(4063,3615),(4064,3616),(4065,3617),(4066,3618),(4067,3620),(4069,3622),(4071,3625),(4072,3626),(4074,3629),(4075,3631),(4076,3634),(4077,3635),(4078,3636),(4079,3637),(4080,3638),(4081,3640),(4082,3644),(4083,3645),(4084,3646),(4085,3647),(4087,3648),(4088,3649),(4089,3650),(4090,3651),(4092,3652),(4093,3653),(4094,3654),(4095,3655),(4097,3656),(4101,3658),(4104,3659),(4107,3660),(4109,3665),(4110,3666),(4111,3667),(4112,3668),(4113,3669),(4114,3670),(4115,3672),(4116,3673),(4117,3674),(4119,3675),(4120,3677),(4122,3679),(4123,3680),(4124,3681),(4126,3682),(4127,3685),(4128,3686),(4129,3687),(4130,3688),(4131,3691),(4132,3692),(4134,3694),(4135,3695),(4136,3696),(4137,3698),(4138,3699),(4139,3700),(4140,3701),(4141,3702),(4142,3703),(4143,3705),(4144,3706),(4145,3709),(4146,3710),(4147,3711),(4148,3712),(4149,3713),(4150,3714),(4151,3715),(4152,3716),(4153,3718),(4154,3721),(4155,3722),(4156,3723),(4157,3724),(4158,3725),(4160,3726),(4161,3727),(4162,3729),(4163,3731),(4164,3732),(4165,3733),(4166,3734),(4167,3735),(4168,3736),(4169,3737),(4171,3738),(4174,3739),(4175,3741),(4176,3743),(4177,3744),(4178,3745),(4179,3746),(4181,3747),(4184,3748),(4185,3750),(4186,3752),(4188,3754),(4189,3755),(4190,3758),(4194,3759),(4199,3760),(4206,3761),(4212,3762),(4216,3763),(4220,3764),(4225,3765),(4231,3766),(4233,3767)]
if __name__ == '__main__':
    _run_main(main, 2)
