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
_ARGV = [memoryview(bytearray(os.fsencode(a) + b'\x00')).cast('b') for a in sys.argv]

def _str(b):
    return memoryview(b + b'\x00').cast('b')

def _i8(v):
    return ((v & 255) ^ 128) - 128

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
        bs.append(p[i] & 255)
        i += 1
    try:
        return open(bytes(bs), 'rb')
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
    if not isinstance(fmt, str):
        fmt = _cstr(fmt)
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

__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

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
opt_pedantic = 0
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while 1:
        if (pool[(a + i)] != pool[(b + i)]):
            return 0
        if (pool[(a + i)] == 0):
            return 1
        i += 1
    return 0

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ebuf[epos] = c
    epos += 1

def eend():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ebuf[epos] = 0
    epos += 1

def ecopy(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (ebuf[(off + i)] != 0):
        ebuf[epos] = ebuf[(off + i)]
        epos += 1
        i += 1

def epool(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (pool[(off + i)] != 0):
        ebuf[epos] = pool[(off + i)]
        epos += 1
        i += 1

def e_int(v):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (v < 0):
        ech(45)
        v = (-v)
    if (v >= 10):
        e_int(_cdiv(v, 10))
    ech((48 + (_cmod(v, 10))))

def e_s2(c0, c1):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ech(c0)
    if c1:
        ech(c1)

def e_s4(c0, c1, c2, c3):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ech(c0)
    if c1:
        ech(c1)
    if c2:
        ech(c2)
    if c3:
        ech(c3)

def e_s6(c0, c1, c2, c3, c4, c5):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (ebuf[(off + i)] != 0):
        _putchar(ebuf[(off + i)])
        i += 1

def print_pool(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (pool[(off + i)] != 0):
        _putchar(pool[(off + i)])
        i += 1

def is_py_kw(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_ext):
        if pool_eq(ext_name[i], name_off):
            return i
        i += 1
    return (-1)

def nl():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    _putchar(10)
    out_line += 1

def rec_line(c_ln):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((n_lmap < 32760) and ((1 if ((n_lmap == 0) or (lmap_c[(n_lmap - 1)] != c_ln)) else 0))) else 0):
        lmap_py[n_lmap] = (out_line + 1)
        lmap_c[n_lmap] = c_ln
        n_lmap += 1

def err_str(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = off
    while (pool[i] != 0):
        _fprintf(stderr, _str(b"%c"), pool[i])
        i += 1

def err_loc():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    err_str(cur_file)
    _fprintf(stderr, _str(b":%d: error: "), src_line)

def warn_loc():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    err_str(cur_file)
    if opt_werror:
        _fprintf(stderr, _str(b":%d: error: "), src_line)
        err_count += 1
    else:
        _fprintf(stderr, _str(b":%d: warning: "), src_line)

def eu_reset():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    n_eu_calls = 0
    n_eu_mod = 0
    n_eu_read = 0

def eu_has(arr, n, name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n):
        if pool_eq(arr[i], name_off):
            return 1
        i += 1
    return 0

def eu_note_read(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if in_sizeof:
        return
    if eu_has(eu_mod, n_eu_mod, name_off):
        warn_loc()
        _fprintf(stderr, _str(b"unsequenced modification and access to '"))
        err_str(name_off)
        _fprintf(stderr, _str(b"'\n"))
    if (1 if ((n_eu_read < 120) and (0 if eu_has(eu_read, n_eu_read, name_off) else 1)) else 0):
        eu_read[((n_eu_read := n_eu_read + 1) - 1)] = name_off

def eu_note_mod(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if in_sizeof:
        return
    if (1 if (eu_has(eu_mod, n_eu_mod, name_off) or eu_has(eu_read, n_eu_read, name_off)) else 0):
        warn_loc()
        _fprintf(stderr, _str(b"unsequenced modification and access to '"))
        err_str(name_off)
        _fprintf(stderr, _str(b"'\n"))
    if (1 if ((n_eu_mod < 120) and (0 if eu_has(eu_mod, n_eu_mod, name_off) else 1)) else 0):
        eu_mod[((n_eu_mod := n_eu_mod + 1) - 1)] = name_off

def err_tok_name(t):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (t == 0):
        _fprintf(stderr, _str(b"EOF"))
    elif (t == 1):
        _fprintf(stderr, _str(b"number"))
    elif (t == 2):
        _fprintf(stderr, _str(b"string"))
    elif (t == 3):
        _fprintf(stderr, _str(b"'"))
        err_str(tok_id)
        _fprintf(stderr, _str(b"'"))
    elif (t == 10):
        _fprintf(stderr, _str(b"'int'"))
    elif (t == 11):
        _fprintf(stderr, _str(b"'void'"))
    elif (t == 12):
        _fprintf(stderr, _str(b"'if'"))
    elif (t == 13):
        _fprintf(stderr, _str(b"'else'"))
    elif (t == 14):
        _fprintf(stderr, _str(b"'while'"))
    elif (t == 15):
        _fprintf(stderr, _str(b"'for'"))
    elif (t == 16):
        _fprintf(stderr, _str(b"'return'"))
    elif (t == 17):
        _fprintf(stderr, _str(b"'break'"))
    elif (t == 18):
        _fprintf(stderr, _str(b"'continue'"))
    elif (t == 130):
        _fprintf(stderr, _str(b"'char'"))
    elif (t == 131):
        _fprintf(stderr, _str(b"'short'"))
    elif (t == 132):
        _fprintf(stderr, _str(b"'unsigned'"))
    elif (t == 133):
        _fprintf(stderr, _str(b"'signed'"))
    elif (t == 134):
        _fprintf(stderr, _str(b"'sizeof'"))
    elif (t == 135):
        _fprintf(stderr, _str(b"'extern'"))
    elif (t == 136):
        _fprintf(stderr, _str(b"'static'"))
    elif (t == 137):
        _fprintf(stderr, _str(b"'const'"))
    elif (t == 138):
        _fprintf(stderr, _str(b"'long'"))
    elif (1 if ((t >= 32) and (t < 127)) else 0):
        _fprintf(stderr, _str(b"'%c'"), t)
    else:
        _fprintf(stderr, _str(b"token(%d)"), t)

def add_ext(name_off, mod_off, is_ptr, bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (find_ext(name_off) >= 0):
        return
    ext_name[n_ext] = name_off
    ext_mod[n_ext] = mod_off
    ext_ptr[n_ext] = is_ptr
    ext_bt[n_ext] = bt
    n_ext += 1

def ensure_mod_import(mod_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_imp):
        if pool_eq(imp_mod[i], mod_off):
            return
        i += 1
    imp_mod[n_imp] = mod_off
    n_imp += 1
    _printf(_str(b"import "))
    print_pool(mod_off)
    nl()

def e_py_ident(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((find_loc(off) < 0) and (find_glb(off) < 0)) else 0):
        ei = find_ext(off)
        if (ei >= 0):
            print_pool(ext_mod[ei])
            _putchar(46)
    if is_py_kw(off):
        _printf(_str(b"v_"))
    print_pool(off)

def emit_indent():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < indent):
        _printf(_str(b"    "))
        i += 1

def e_py_string():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    e_s6(95, 115, 116, 114, 40, 98)
    ech(34)
    i = 0
    while (i < str_len):
        c = (str_buf[i] & 255)
        if (c == 10):
            ech(92)
            ech(110)
        elif (c == 9):
            ech(92)
            ech(116)
        elif (c == 13):
            ech(92)
            ech(114)
        elif (c == 92):
            ech(92)
            ech(92)
        elif (c == 34):
            ech(92)
            ech(34)
        elif (1 if ((c < 32) or (c >= 127)) else 0):
            hi = (((c >> 4)) & 15)
            lo = (c & 15)
            ech(92)
            ech(120)
            ech((((48 + hi)) if (hi < 10) else (((97 + hi) - 10))))
            ech((((48 + lo)) if (lo < 10) else (((97 + lo) - 10))))
        else:
            ech(c)
        i += 1
    ech(34)
    ech(41)

def is_alpha(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 97) and (c <= 122)) else 0):
        return 1
    if (1 if ((c >= 65) and (c <= 90)) else 0):
        return 1
    if (c == 95):
        return 1
    return 0

def is_digit(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return 1
    return 0

def is_hex(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return 1
    if (1 if ((c >= 97) and (c <= 102)) else 0):
        return 1
    if (1 if ((c >= 65) and (c <= 70)) else 0):
        return 1
    return 0

def hex_val(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return (c - 48)
    if (1 if ((c >= 97) and (c <= 102)) else 0):
        return ((c - 97) + 10)
    return ((c - 65) + 10)

def parse_esc():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    if (c == 120):
        v = 0
        while (1 if ((src_pos < src_len) and is_hex(src[src_pos])) else 0):
            v = ((v * 16) + hex_val(src[src_pos]))
            src_pos += 1
        return (v & 255)
    return c

def find_mac(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_mac):
        if pool_eq(mac_name[i], name_off):
            return i
        i += 1
    return (-1)

def is_mac_def(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = find_mac(name_off)
    if (1 if ((i >= 0) and mac_def[i]) else 0):
        return 1
    return 0

def def_mac(name_off, val):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = find_mac(name_off)
    if (i >= 0):
        mac_def[i] = 0

def pp_skip_hspace():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    while (1 if ((src_pos < src_len) and ((1 if ((src[src_pos] == 32) or (src[src_pos] == 9)) else 0))) else 0):
        src_pos += 1

def pp_skip_line():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    while (1 if ((src_pos < src_len) and (src[src_pos] != 10)) else 0):
        src_pos += 1
    if (src_pos < src_len):
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    start = pool_len
    while (1 if ((src_pos < src_len) and ((1 if (is_alpha(src[src_pos]) or is_digit(src[src_pos])) else 0))) else 0):
        pool[pool_len] = src[src_pos]
        pool_len += 1
        src_pos += 1
    pool[pool_len] = 0
    pool_len += 1
    return start

def pp_read_atom():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
                fname = _cast(_malloc(256, 672), 'B')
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
                pbuf = _cast(_malloc(512, 713), 'B')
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
                _free(pbuf, 744)
                _free(fname, 745)
                if (fp == 0):
                    err_str(cur_file)
                    _fprintf(stderr, _str(b":%d: error: cannot open include file '"), inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, _str(b"'\n"))
                    _exit(1)
                hbuf = _cast(_malloc((131072 * 4), 753), _I32)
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
                _free(hbuf, 775)
                return
    pp_skip_line()

def is_mem_fn(a):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if pool_eq_lit(a, 109, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 99, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 102, 114, 101, 101, 0, 0, 0, 0):
        return 1
    return 0

def is_bitwidth(a):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
            _fprintf(stderr, _str(b"long long literal suffix is not supported\n"))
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
        if (1 if ((v >= 128) and (v < 256)) else 0):
            v = (v - 256)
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (tok != ch):
        err_loc()
        _fprintf(stderr, _str(b"expected "))
        err_tok_name(ch)
        _fprintf(stderr, _str(b", got "))
        err_tok_name(tok)
        _fprintf(stderr, _str(b"\n"))
        _exit(1)
    next_tok()

def is_type_tok(t):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((t == 10) or (t == 11)) else 0):
        return 1
    if (1 if ((t >= 130) and (t <= 133)) else 0):
        return 1
    if (1 if ((1 if ((t == 136) or (t == 137)) else 0) or (t == 138)) else 0):
        return 1
    return 0

def bt_size(bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((bt == 2) or (bt == 3)) else 0):
        return 1
    if (1 if ((bt == 4) or (bt == 5)) else 0):
        return 2
    return 4

def parse_base_type():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
        _fprintf(stderr, _str(b"long long is not supported (long is 4 bytes)\n"))
        err_count += 1
    if (kind == 3):
        return 7
    if (kind == 1):
        return (3 if is_uns else 2)
    if (kind == 2):
        return (5 if is_uns else 4)
    return (6 if is_uns else 1)

def check_unsigned_scalar(name, bt, pk, arr_n):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((1 if ((pk == 0) and (arr_n == 0)) else 0) and ((1 if ((1 if ((bt == 3) or (bt == 5)) else 0) or (bt == 6)) else 0))) else 0):
        err_loc()
        _fprintf(stderr, _str(b"unsigned scalar '"))
        err_str(name)
        _fprintf(stderr, _str(b"' is not supported; use unsigned pointer/array or explicit cast\n"))
        err_count += 1

def e_fmt_tok(bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (bt == 2):
        _printf(_str(b"'b'"))
    elif (bt == 3):
        _printf(_str(b"'B'"))
    elif (bt == 4):
        _printf(_str(b"'h'"))
    elif (bt == 5):
        _printf(_str(b"'H'"))
    elif (bt == 6):
        _printf(_str(b"_U32"))
    else:
        _printf(_str(b"_I32"))

def find_loc(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = (n_loc - 1)
    while (i >= 0):
        if pool_eq(loc_name[i], name_off):
            return i
        i -= 1
    return (-1)

def find_glb(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = (n_glb - 1)
    while (i >= 0):
        if pool_eq(glb_name[i], name_off):
            return i
        i -= 1
    return (-1)

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    loc_name[n_loc] = name_off
    loc_ptr[n_loc] = is_ptr
    loc_bt[n_loc] = bt
    loc_arr[n_loc] = arr_n
    loc_esc[n_loc] = is_esc
    n_loc += 1

def is_esc_name(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_esc):
        if pool_eq(esc_name[i], name_off):
            return 1
        i += 1
    return 0

def is_loc_esc(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    idx = find_loc(name_off)
    if (idx >= 0):
        return loc_esc[idx]
    return 0

def get_sym_bt(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    idx = find_loc(name_off)
    if (idx >= 0):
        return loc_arr[idx]
    idx = find_glb(name_off)
    if (idx >= 0):
        return glb_arr[idx]
    return 0

def scan_fn_body():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_fn):
        if pool_eq(fn_name[i], name_off):
            return i
        i += 1
    return (-1)

def reg_fn(name_off, ret_kind, def_kind, is_stat, dline):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = find_fn(name_off)
    if (i >= 0):
        fn_ret[i] = ret_kind
        if (def_kind == 1):
            if (fn_def[i] == 1):
                err_str(cur_file)
                _fprintf(stderr, _str(b":%d: error: redefinition of '"), dline)
                err_str(name_off)
                _fprintf(stderr, _str(b"'\n"))
                err_str(fn_file[i])
                _fprintf(stderr, _str(b":%d: note: previous definition is here\n"), fn_line[i])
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
        expr_is_ptr = 2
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
            args = _cast(_malloc((32 * 4), 1375), _I32)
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
                if (1 if (opt_pedantic and eu_has(eu_calls, prev_calls, name)) else 0):
                    warn_loc()
                    _fprintf(stderr, _str(b"unsequenced side effects: '"))
                    err_str(name)
                    _fprintf(stderr, _str(b"' called twice; evaluation order is unspecified in C\n"))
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
                _free(args, 1411)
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
            _free(args, 1437)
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
    _fprintf(stderr, _str(b"unexpected "))
    err_tok_name(tok)
    _fprintf(stderr, _str(b" in expression\n"))
    _exit(1)
    return 0

def parse_unary():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
        _fprintf(stderr, _str(b"unsupported operand to unary '&'\n"))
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
            _fprintf(stderr, _str(b"mixed signed/unsigned comparison; cast both sides explicitly\n"))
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
            _fprintf(stderr, _str(b"mixed signed/unsigned comparison; cast both sides explicitly\n"))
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
                _fprintf(stderr, _str(b"unsequenced modification and access to '"))
                err_str(name)
                _fprintf(stderr, _str(b"'\n"))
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
                    elif (1 if ((lpk == 0) and (get_sym_bt(name) == 2)) else 0):
                        e_s4(95, 105, 56, 40)
                        ecopy(rhs)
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    return parse_assign()

def emit_expr_stmt_body():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
            _printf(_str(b")[0] = "))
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
                    _printf(_str(b"[0]"))
                if do_t:
                    _printf(_str(b" = _chk32("))
                    print_py_ident(name)
                    if lesc:
                        _printf(_str(b"[0]"))
                    if is_inc:
                        _printf(_str(b" + 1)"))
                    else:
                        _printf(_str(b" - 1)"))
                else:
                    if is_inc:
                        _printf(_str(b" += 1"))
                    else:
                        _printf(_str(b" -= 1"))
                return
        if (1 if ((tok == 61) or ((1 if ((tok >= 30) and (tok <= 36)) else 0))) else 0):
            op = tok
            next_tok()
            rhs = parse_assign()
            if (1 if ((0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name)) else 0):
                warn_loc()
                _fprintf(stderr, _str(b"unsequenced modification and access to '"))
                err_str(name)
                _fprintf(stderr, _str(b"'\n"))
            ru = expr_is_u32
            lesc = is_loc_esc(name)
            print_py_ident(name)
            if lesc:
                _printf(_str(b"[0]"))
            lpk = is_sym_ptr(name)
            do_t = (1 if ((1 if (opt_trap and (lpk == 0)) else 0)) else 0)
            if (op == 61):
                if (1 if ((1 if ((lpk >= 1) and (lpk <= 6)) else 0) and (expr_is_ptr != lpk)) else 0):
                    _printf(_str(b" = _cast("))
                    print_ebuf(rhs)
                    _printf(_str(b", "))
                    print_fmt_tok(lpk)
                    _putchar(41)
                elif (1 if ((lpk == 0) and (get_sym_bt(name) == 2)) else 0):
                    _printf(_str(b" = _i8("))
                    print_ebuf(rhs)
                    _putchar(41)
                elif (1 if ((lpk == 0) and ru) else 0):
                    _printf(_str(b" = _i32("))
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(_str(b" = "))
                    print_ebuf(rhs)
            elif (op == 30):
                if do_t:
                    _printf(_str(b" = _chk32("))
                    print_py_ident(name)
                    if lesc:
                        _printf(_str(b"[0]"))
                    _printf(_str(b" + "))
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(_str(b" += "))
                    print_ebuf(rhs)
            elif (op == 31):
                if do_t:
                    _printf(_str(b" = _chk32("))
                    print_py_ident(name)
                    if lesc:
                        _printf(_str(b"[0]"))
                    _printf(_str(b" - "))
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(_str(b" -= "))
                    print_ebuf(rhs)
            elif (op == 32):
                if do_t:
                    _printf(_str(b" = _chk32("))
                    print_py_ident(name)
                    if lesc:
                        _printf(_str(b"[0]"))
                    _printf(_str(b" * "))
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(_str(b" *= "))
                    print_ebuf(rhs)
            elif (op == 33):
                if do_t:
                    _printf(_str(b" = _chk32(_cdiv("))
                else:
                    _printf(_str(b" = _cdiv("))
                print_py_ident(name)
                if lesc:
                    _printf(_str(b"[0]"))
                _printf(_str(b", "))
                print_ebuf(rhs)
                _putchar(41)
                if do_t:
                    _putchar(41)
            elif (op == 34):
                _printf(_str(b" = _cmod("))
                print_py_ident(name)
                if lesc:
                    _printf(_str(b"[0]"))
                _printf(_str(b", "))
                print_ebuf(rhs)
                _putchar(41)
            elif (op == 35):
                if do_t:
                    _printf(_str(b" = _shl32("))
                    print_py_ident(name)
                    if lesc:
                        _printf(_str(b"[0]"))
                    _printf(_str(b", "))
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(_str(b" <<= "))
                    print_ebuf(rhs)
            else:
                if do_t:
                    _printf(_str(b" = _shr32("))
                    print_py_ident(name)
                    if lesc:
                        _printf(_str(b"[0]"))
                    _printf(_str(b", "))
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(_str(b" >>= "))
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
                _printf(_str(b"] = "))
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
            _printf(_str(b" = _arr(%d, "), arr_n)
            print_fmt_tok(bt)
            _printf(_str(b"); _stk.append("))
            print_py_ident(name)
            _putchar(41)
            nl()
        elif is_esc:
            if (tok == 61):
                next_tok()
                init = parse_assign()
                iu = expr_is_u32
                _printf(_str(b" = _slot("))
                print_fmt_tok(bt)
                _printf(_str(b", "))
                if iu:
                    _printf(_str(b"_i32("))
                    print_ebuf(init)
                    _putchar(41)
                else:
                    print_ebuf(init)
                _printf(_str(b"); _stk.append("))
                print_py_ident(name)
                _putchar(41)
                nl()
            else:
                _printf(_str(b" = _slot("))
                print_fmt_tok(bt)
                _printf(_str(b", 0); _stk.append("))
                print_py_ident(name)
                _putchar(41)
                nl()
        elif (tok == 61):
            next_tok()
            eu_reset()
            init = parse_assign()
            iu = expr_is_u32
            if (1 if ((1 if ((pk >= 1) and (pk <= 6)) else 0) and (expr_is_ptr != pk)) else 0):
                _printf(_str(b" = _cast("))
                print_ebuf(init)
                _printf(_str(b", "))
                print_fmt_tok(pk)
                _putchar(41)
                nl()
            elif (1 if ((pk == 0) and (bt == 2)) else 0):
                _printf(_str(b" = _i8("))
                print_ebuf(init)
                _putchar(41)
                nl()
            elif (1 if ((pk == 0) and iu) else 0):
                _printf(_str(b" = _i32("))
                print_ebuf(init)
                _putchar(41)
                nl()
            else:
                _printf(_str(b" = "))
                print_ebuf(init)
                nl()
        else:
            _printf(_str(b" = 0"))
            nl()
        epos = 0
        if (tok == 44):
            next_tok()
            continue
        break
    expect(59)

def parse_block():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
        _printf(_str(b"pass"))
        nl()
    expect(125)
    n_loc = saved_loc

def parse_stmt_or_block():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (tok == 123):
        parse_block()
    elif (tok == 59):
        next_tok()
        emit_indent()
        _printf(_str(b"pass"))
        nl()
    else:
        parse_stmt()

def parse_stmt():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
        _printf(_str(b"if "))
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
                _printf(_str(b"elif "))
                print_ebuf(c2)
                _putchar(58)
                nl()
                epos = 0
                indent += 1
                parse_stmt_or_block()
                indent -= 1
            else:
                emit_indent()
                _printf(_str(b"else:"))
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
        _printf(_str(b"while "))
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
        cond_save = _cast(_malloc((1024 * 4), 2777), _I32)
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
            _printf(_str(b"_f%d = True"), fid)
            nl()
            emit_indent()
            _printf(_str(b"while True:"))
            nl()
            indent += 1
            emit_indent()
            _printf(_str(b"if _f%d:"), fid)
            nl()
            indent += 1
            emit_indent()
            _printf(_str(b"_f%d = False"), fid)
            nl()
            indent -= 1
            emit_indent()
            _printf(_str(b"else:"))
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
                _printf(_str(b"if not ("))
                k = 0
                while (k < clen):
                    _putchar(cond_save[k])
                    k += 1
                _printf(_str(b"): break"))
                nl()
            parse_stmt_or_block()
            indent -= 1
        else:
            rec_line(cond_line)
            emit_indent()
            if has_cond:
                _printf(_str(b"while "))
                k = 0
                while (k < clen):
                    _putchar(cond_save[k])
                    k += 1
                _putchar(58)
                nl()
            else:
                _printf(_str(b"while True:"))
                nl()
            indent += 1
            parse_stmt_or_block()
            indent -= 1
        _free(cond_save, 2866)
        n_loc = saved_loc
        return
    if (tok == 16):
        next_tok()
        rec_line(st_line)
        emit_indent()
        if (tok == 59):
            next_tok()
            _printf(_str(b"return"))
            nl()
        else:
            v = parse_expr()
            expect(59)
            _printf(_str(b"return "))
            print_ebuf(v)
            nl()
        epos = 0
        return
    if (tok == 17):
        next_tok()
        expect(59)
        rec_line(st_line)
        emit_indent()
        _printf(_str(b"break"))
        nl()
        return
    if (tok == 18):
        next_tok()
        expect(59)
        rec_line(st_line)
        emit_indent()
        _printf(_str(b"continue"))
        nl()
        return
    rec_line(st_line)
    emit_indent()
    emit_expr_stmt_body()
    nl()
    epos = 0
    expect(59)

def emit_globals_decl(pnames, nparams):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
                _printf(_str(b"global "))
                any = 1
            else:
                _printf(_str(b", "))
            print_py_ident(glb_name[i])
        i += 1
    if any:
        nl()

def parse_program():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
            _fprintf(stderr, _str(b"expected type at top level, got "))
            err_tok_name(tok)
            _fprintf(stderr, _str(b"\n"))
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
            pnames = _cast(_malloc((32 * 4), 2967), _I32)
            pptr = _cast(_malloc((32 * 4), 2968), _I32)
            pbt_arr = _cast(_malloc((32 * 4), 2969), _I32)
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
                    _printf(_str(b" = _link("))
                    print_pool(in_hdr_mod)
                    _printf(_str(b", '"))
                    print_py_ident(name)
                    _printf(_str(b"', '"))
                    print_pool(cur_file)
                    _printf(_str(b"', %d)"), decl_line)
                    nl()
                else:
                    reg_fn(name, is_ptr, 0, is_stat, decl_line)
                _free(pnames, 3009)
                _free(pptr, 3010)
                _free(pbt_arr, 3011)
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
            _printf(_str(b"def "))
            print_py_ident(name)
            _putchar(40)
            i = 0
            while (i < nparams):
                if (i > 0):
                    _printf(_str(b", "))
                print_py_ident(pnames[i])
                pesc = (1 if ((1 if ((pptr[i] == 0) and is_esc_name(pnames[i])) else 0)) else 0)
                add_loc(pnames[i], pptr[i], pbt_arr[i], 0, pesc)
                i += 1
            _printf(_str(b"):"))
            nl()
            indent = 1
            emit_globals_decl(pnames, nparams)
            if has_stk:
                emit_indent()
                _printf(_str(b"_stk = []"))
                nl()
                emit_indent()
                _printf(_str(b"try:"))
                nl()
                indent += 1
                i = 0
                while (i < nparams):
                    if (1 if ((pptr[i] == 0) and is_esc_name(pnames[i])) else 0):
                        emit_indent()
                        print_py_ident(pnames[i])
                        _printf(_str(b" = _slot("))
                        print_fmt_tok(pbt_arr[i])
                        _printf(_str(b", "))
                        print_py_ident(pnames[i])
                        _printf(_str(b"); _stk.append("))
                        print_py_ident(pnames[i])
                        _putchar(41)
                        nl()
                    i += 1
            _free(pnames, 3058)
            _free(pptr, 3059)
            _free(pbt_arr, 3060)
            parse_block()
            if has_stk:
                indent -= 1
                emit_indent()
                _printf(_str(b"finally:"))
                nl()
                indent += 1
                emit_indent()
                _printf(_str(b"for _v in _stk: _v.release()"))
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
                _printf(_str(b"_link("))
                print_pool(in_hdr_mod)
                _printf(_str(b", '"))
                print_py_ident(name)
                _printf(_str(b"', '"))
                print_pool(cur_file)
                _printf(_str(b"', %d)"), decl_line)
                nl()
                add_ext(name, in_hdr_mod, is_ptr, bt)
            elif (0 if is_ext else 1):
                gidx = find_glb(name)
                if (gidx >= 0):
                    err_str(cur_file)
                    _fprintf(stderr, _str(b":%d: error: redefinition of '"), decl_line)
                    err_str(name)
                    _fprintf(stderr, _str(b"'\n"))
                    err_str(glb_file[gidx])
                    _fprintf(stderr, _str(b":%d: note: previous definition is here\n"), glb_line[gidx])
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
                        _printf(_str(b" = _arr(%d, "), arr_n)
                        print_fmt_tok(bt)
                        _putchar(41)
                        nl()
                    else:
                        _printf(_str(b" = %d"), init_val)
                        nl()

def emit_runtime():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    _printf(_str(b"#!/usr/bin/env python3\n"))
    _printf(_str(b"import bisect, os, sys\n"))
    _printf(_str(b"sys.setrecursionlimit(20000)\n"))
    _printf(_str(b"_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'\n"))
    _printf(_str(b"_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'\n"))
    _printf(_str(b"_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, _I32: 4, _U32: 4}\n"))
    _printf(_str(b"stdout = 1\n"))
    _printf(_str(b"stderr = 2\n\n"))
    _printf(_str(b"_IN = None\n"))
    _printf(_str(b"_INLEN = 0\n"))
    _printf(_str(b"_IPOS = 0\n"))
    _printf(_str(b"_OUT = bytearray()\n"))
    _printf(_str(b"_ARGV = [memoryview(bytearray(os.fsencode(a) + b'\\x00')).cast('b') for a in sys.argv]\n\n"))
    _printf(_str(b"def _str(b):\n"))
    _printf(_str(b"    return memoryview(b + b'\\x00').cast('b')\n\n"))
    _printf(_str(b"def _i8(v):\n"))
    _printf(_str(b"    return ((v & 255) ^ 128) - 128\n\n"))
    _printf(_str(b"_LIVE = {}\n\n"))
    _printf(_str(b"class _Ptr:\n"))
    _printf(_str(b"    __slots__ = ('b', 'o')\n"))
    _printf(_str(b"    def __init__(self, b, o):\n"))
    _printf(_str(b"        self.b = b\n"))
    _printf(_str(b"        self.o = o\n"))
    _printf(_str(b"    def __getitem__(self, i):\n"))
    _printf(_str(b"        idx = self.o + i\n"))
    _printf(_str(b"        if idx < 0:\n"))
    _printf(_str(b"            raise IndexError('[ASan] negative out-of-bounds pointer read')\n"))
    _printf(_str(b"        return self.b[idx]\n"))
    _printf(_str(b"    def __setitem__(self, i, v):\n"))
    _printf(_str(b"        idx = self.o + i\n"))
    _printf(_str(b"        if idx < 0:\n"))
    _printf(_str(b"            raise IndexError('[ASan] negative out-of-bounds pointer write')\n"))
    _printf(_str(b"        self.b[idx] = v\n\n"))
    _printf(_str(b"def _padd(p, k):\n"))
    _printf(_str(b"    if isinstance(p, _Ptr):\n"))
    _printf(_str(b"        return _Ptr(p.b, p.o + k)\n"))
    _printf(_str(b"    return _Ptr(p, k)\n\n"))
    _printf(_str(b"def _mv_cast(mv, fmt):\n"))
    _printf(_str(b"    if mv.format == fmt:\n"))
    _printf(_str(b"        return mv\n"))
    _printf(_str(b"    if mv.format == 'B' or fmt == 'B':\n"))
    _printf(_str(b"        nmv = mv.cast(fmt)\n"))
    _printf(_str(b"    else:\n"))
    _printf(_str(b"        tmp = mv.cast('B')\n"))
    _printf(_str(b"        nmv = tmp.cast(fmt)\n"))
    _printf(_str(b"        tmp.release()\n"))
    _printf(_str(b"    ent = _LIVE.get(id(mv.obj))\n"))
    _printf(_str(b"    if ent is not None:\n"))
    _printf(_str(b"        ent[1].append(nmv)\n"))
    _printf(_str(b"    return nmv\n\n"))
    _printf(_str(b"def _cast(p, fmt):\n"))
    _printf(_str(b"    if isinstance(p, _Ptr):\n"))
    _printf(_str(b"        mv = p.b\n"))
    _printf(_str(b"        bo = p.o * mv.itemsize\n"))
    _printf(_str(b"        nmv = _mv_cast(mv, fmt)\n"))
    _printf(_str(b"        return _Ptr(nmv, bo // nmv.itemsize)\n"))
    _printf(_str(b"    if isinstance(p, memoryview):\n"))
    _printf(_str(b"        return _mv_cast(p, fmt)\n"))
    _printf(_str(b"    return p\n\n"))
    _printf(_str(b"def _u32(v):\n"))
    _printf(_str(b"    return v & 4294967295\n\n"))
    _printf(_str(b"def _i32(v):\n"))
    _printf(_str(b"    return ((v & 4294967295) ^ 2147483648) - 2147483648\n\n"))
    _printf(_str(b"def _chk32(v):\n"))
    _printf(_str(b"    if v < -2147483648 or v > 2147483647:\n"))
    _printf(_str(b"        raise OverflowError('signed integer overflow')\n"))
    _printf(_str(b"    return v\n\n"))
    _printf(_str(b"def _shl32(a, b):\n"))
    _printf(_str(b"    if b < 0 or b >= 32:\n"))
    _printf(_str(b"        raise OverflowError('shift exponent out of range')\n"))
    _printf(_str(b"    if a < 0:\n"))
    _printf(_str(b"        raise OverflowError('left shift of negative value')\n"))
    _printf(_str(b"    v = a << b\n"))
    _printf(_str(b"    if v < -2147483648 or v > 2147483647:\n"))
    _printf(_str(b"        raise OverflowError('signed integer overflow')\n"))
    _printf(_str(b"    return v\n\n"))
    _printf(_str(b"def _shr32(a, b):\n"))
    _printf(_str(b"    if b < 0 or b >= 32:\n"))
    _printf(_str(b"        raise OverflowError('shift exponent out of range')\n"))
    _printf(_str(b"    return a >> b\n\n"))
    _printf(_str(b"def _cdiv(a, b):\n"))
    _printf(_str(b"    if a >= 0 and b > 0:\n"))
    _printf(_str(b"        return a // b\n"))
    _printf(_str(b"    q = a // b\n"))
    _printf(_str(b"    return q + 1 if q < 0 and a %% b else q\n\n"))
    _printf(_str(b"def _cmod(a, b):\n"))
    _printf(_str(b"    if a >= 0 and b > 0:\n"))
    _printf(_str(b"        return a %% b\n"))
    _printf(_str(b"    r = a %% b\n"))
    _printf(_str(b"    return r - b if r and ((a < 0) != (b < 0)) else r\n\n"))
    _printf(_str(b"def _aset(a, i, v):\n"))
    _printf(_str(b"    a[i] = v\n"))
    _printf(_str(b"    return v\n\n"))
    _printf(_str(b"def _ainc(a, i, d):\n"))
    _printf(_str(b"    old = a[i]\n"))
    _printf(_str(b"    a[i] = old + d\n"))
    _printf(_str(b"    return old\n\n"))
    _printf(_str(b"def _arr(n, fmt):\n"))
    _printf(_str(b"    return memoryview(bytearray(n * _FMTSZ[fmt])).cast(fmt)\n\n"))
    _printf(_str(b"def _slot(fmt, v=0):\n"))
    _printf(_str(b"    mv = _arr(1, fmt)\n"))
    _printf(_str(b"    mv[0] = v\n"))
    _printf(_str(b"    return mv\n\n"))
    _printf(_str(b"def _malloc(n, _ln=0):\n"))
    _printf(_str(b"    sz = (n + 3) & ~3 if n > 0 else 0\n"))
    _printf(_str(b"    buf = bytearray(sz)\n"))
    _printf(_str(b"    mv = memoryview(buf).cast(_I32)\n"))
    _printf(_str(b"    _LIVE[id(buf)] = [buf, [mv], n if n > 0 else 0, _ln]\n"))
    _printf(_str(b"    return mv\n\n"))
    _printf(_str(b"def _calloc(n, sz, _ln=0):\n"))
    _printf(_str(b"    return _malloc(n * sz, _ln)\n\n"))
    _printf(_str(b"def _free(p, _ln=0):\n"))
    _printf(_str(b"    if p == 0 or p is None:\n"))
    _printf(_str(b"        return\n"))
    _printf(_str(b"    if isinstance(p, _Ptr):\n"))
    _printf(_str(b"        if p.o != 0:\n"))
    _printf(_str(b"            raise RuntimeError(f'[ASan] invalid free of interior pointer (offset {p.o}) at C line {_ln}')\n"))
    _printf(_str(b"        mv = p.b\n"))
    _printf(_str(b"    elif isinstance(p, memoryview):\n"))
    _printf(_str(b"        mv = p\n"))
    _printf(_str(b"    else:\n"))
    _printf(_str(b"        raise RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')\n"))
    _printf(_str(b"    try:\n"))
    _printf(_str(b"        bid = id(mv.obj)\n"))
    _printf(_str(b"    except ValueError:\n"))
    _printf(_str(b"        raise RuntimeError(f'[ASan] double free detected at C line {_ln}')\n"))
    _printf(_str(b"    ent = _LIVE.pop(bid, None)\n"))
    _printf(_str(b"    if ent is None:\n"))
    _printf(_str(b"        raise RuntimeError(f'[ASan] double or invalid free detected at C line {_ln}')\n"))
    _printf(_str(b"    for v in ent[1]:\n"))
    _printf(_str(b"        v.release()\n\n"))
    _printf(_str(b"def _check_leaks():\n"))
    _printf(_str(b"    if not _LIVE or os.environ.get('OTCC_LSAN') == '0':\n"))
    _printf(_str(b"        return\n"))
    _printf(_str(b"    items = list(_LIVE.values())\n"))
    _printf(_str(b"    tot = sum(e[2] for e in items)\n"))
    _printf(_str(b"    parts = [f'line {e[3]} ({e[2]} B)' for e in items[:16]]\n"))
    _printf(_str(b"    if len(items) > 16:\n"))
    _printf(_str(b"        parts.append(f'... +{len(items) - 16} more')\n"))
    _printf(_str(b"    sys.stderr.write(f'[ASan/LSan] leaked {len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\\n')\n\n"))
    _printf(_str(b"def _bview(p):\n"))
    _printf(_str(b"    if isinstance(p, _Ptr):\n"))
    _printf(_str(b"        mv = p.b\n"))
    _printf(_str(b"        bo = p.o * mv.itemsize\n"))
    _printf(_str(b"        if mv.format == 'B':\n"))
    _printf(_str(b"            return mv, bo, False\n"))
    _printf(_str(b"        return mv.cast('B'), bo, True\n"))
    _printf(_str(b"    if p.format == 'B':\n"))
    _printf(_str(b"        return p, 0, False\n"))
    _printf(_str(b"    return p.cast('B'), 0, True\n\n"))
    _printf(_str(b"def _memcpy(dst, src, n):\n"))
    _printf(_str(b"    if n > 0:\n"))
    _printf(_str(b"        db, do, dr = _bview(dst)\n"))
    _printf(_str(b"        sb, so, sr = _bview(src)\n"))
    _printf(_str(b"        db[do:do + n] = sb[so:so + n]\n"))
    _printf(_str(b"        if dr: db.release()\n"))
    _printf(_str(b"        if sr: sb.release()\n"))
    _printf(_str(b"    return dst\n\n"))
    _printf(_str(b"def _memmove(dst, src, n):\n"))
    _printf(_str(b"    if n > 0:\n"))
    _printf(_str(b"        db, do, dr = _bview(dst)\n"))
    _printf(_str(b"        sb, so, sr = _bview(src)\n"))
    _printf(_str(b"        db[do:do + n] = bytes(sb[so:so + n])\n"))
    _printf(_str(b"        if dr: db.release()\n"))
    _printf(_str(b"        if sr: sb.release()\n"))
    _printf(_str(b"    return dst\n\n"))
    _printf(_str(b"def _memset(dst, c, n):\n"))
    _printf(_str(b"    if n > 0:\n"))
    _printf(_str(b"        db, do, dr = _bview(dst)\n"))
    _printf(_str(b"        db[do:do + n] = bytes([c & 255]) * n\n"))
    _printf(_str(b"        if dr: db.release()\n"))
    _printf(_str(b"    return dst\n\n"))
    _printf(_str(b"def _getchar():\n"))
    _printf(_str(b"    global _IN, _INLEN, _IPOS\n"))
    _printf(_str(b"    if _IN is None:\n"))
    _printf(_str(b"        _IN = sys.stdin.buffer.read()\n"))
    _printf(_str(b"        _INLEN = len(_IN)\n"))
    _printf(_str(b"    if _IPOS >= _INLEN:\n"))
    _printf(_str(b"        return -1\n"))
    _printf(_str(b"    c = _IN[_IPOS]\n"))
    _printf(_str(b"    _IPOS += 1\n"))
    _printf(_str(b"    return c\n\n"))
    _printf(_str(b"def _atoi(p):\n"))
    _printf(_str(b"    i = 0\n"))
    _printf(_str(b"    while p[i] in (32, 9, 10, 13): i += 1\n"))
    _printf(_str(b"    s = 1\n"))
    _printf(_str(b"    if p[i] == 45: s = -1; i += 1\n"))
    _printf(_str(b"    elif p[i] == 43: i += 1\n"))
    _printf(_str(b"    v = 0\n"))
    _printf(_str(b"    while 48 <= p[i] <= 57:\n"))
    _printf(_str(b"        v = v * 10 + (p[i] - 48)\n"))
    _printf(_str(b"        i += 1\n"))
    _printf(_str(b"    return s * v\n\n"))
    _printf(_str(b"def ___fopen_r(p):\n"))
    _printf(_str(b"    bs = bytearray()\n"))
    _printf(_str(b"    i = 0\n"))
    _printf(_str(b"    while p[i] != 0:\n"))
    _printf(_str(b"        bs.append(p[i] & 255)\n"))
    _printf(_str(b"        i += 1\n"))
    _printf(_str(b"    try:\n"))
    _printf(_str(b"        return open(bytes(bs), 'rb')\n"))
    _printf(_str(b"    except OSError:\n"))
    _printf(_str(b"        return 0\n\n"))
    _printf(_str(b"def ___fgetc(f):\n"))
    _printf(_str(b"    b = f.read(1)\n"))
    _printf(_str(b"    return b[0] if b else -1\n\n"))
    _printf(_str(b"def ___fclose(f):\n"))
    _printf(_str(b"    f.close()\n\n"))
    _printf(_str(b"def _putchar(c):\n"))
    _printf(_str(b"    _OUT.append(c & 255)\n"))
    _printf(_str(b"    return c & 255\n\n"))
    _printf(_str(b"def _cstr(x):\n"))
    _printf(_str(b"    if isinstance(x, str):\n"))
    _printf(_str(b"        return x\n"))
    _printf(_str(b"    bs = bytearray()\n"))
    _printf(_str(b"    i = 0\n"))
    _printf(_str(b"    while x[i] != 0:\n"))
    _printf(_str(b"        bs.append(x[i] & 255)\n"))
    _printf(_str(b"        i += 1\n"))
    _printf(_str(b"    return bs.decode('latin1')\n\n"))
    _printf(_str(b"def _fmt_c(fmt, args):\n"))
    _printf(_str(b"    if not isinstance(fmt, str):\n"))
    _printf(_str(b"        fmt = _cstr(fmt)\n"))
    _printf(_str(b"    ai = 0\n"))
    _printf(_str(b"    i = 0\n"))
    _printf(_str(b"    n = len(fmt)\n"))
    _printf(_str(b"    out = []\n"))
    _printf(_str(b"    while i < n:\n"))
    _printf(_str(b"        if fmt[i] == '%%' and i + 1 < n:\n"))
    _printf(_str(b"            c = fmt[i + 1]\n"))
    _printf(_str(b"            if c == '%%':\n"))
    _printf(_str(b"                out.append('%%')\n"))
    _printf(_str(b"                i += 2\n"))
    _printf(_str(b"                continue\n"))
    _printf(_str(b"            if c == 'd' or c == 'i':\n"))
    _printf(_str(b"                out.append(str(int(args[ai])))\n"))
    _printf(_str(b"                ai += 1\n"))
    _printf(_str(b"                i += 2\n"))
    _printf(_str(b"                continue\n"))
    _printf(_str(b"            if c == 'u':\n"))
    _printf(_str(b"                out.append(str(int(args[ai]) & 4294967295))\n"))
    _printf(_str(b"                ai += 1\n"))
    _printf(_str(b"                i += 2\n"))
    _printf(_str(b"                continue\n"))
    _printf(_str(b"            if c == 'x':\n"))
    _printf(_str(b"                out.append(format(int(args[ai]) & 4294967295, 'x'))\n"))
    _printf(_str(b"                ai += 1\n"))
    _printf(_str(b"                i += 2\n"))
    _printf(_str(b"                continue\n"))
    _printf(_str(b"            if c == 's':\n"))
    _printf(_str(b"                out.append(_cstr(args[ai]))\n"))
    _printf(_str(b"                ai += 1\n"))
    _printf(_str(b"                i += 2\n"))
    _printf(_str(b"                continue\n"))
    _printf(_str(b"            if c == 'c':\n"))
    _printf(_str(b"                out.append(chr(int(args[ai]) & 255))\n"))
    _printf(_str(b"                ai += 1\n"))
    _printf(_str(b"                i += 2\n"))
    _printf(_str(b"                continue\n"))
    _printf(_str(b"        out.append(fmt[i])\n"))
    _printf(_str(b"        i += 1\n"))
    _printf(_str(b"    return ''.join(out).encode('latin1')\n\n"))
    _printf(_str(b"def _printf(fmt, *args):\n"))
    _printf(_str(b"    data = _fmt_c(fmt, args)\n"))
    _printf(_str(b"    _OUT.extend(data)\n"))
    _printf(_str(b"    return len(data)\n\n"))
    _printf(_str(b"def _fprintf(stream, fmt, *args):\n"))
    _printf(_str(b"    data = _fmt_c(fmt, args)\n"))
    _printf(_str(b"    if stream == 2:\n"))
    _printf(_str(b"        sys.stderr.buffer.write(data)\n"))
    _printf(_str(b"        sys.stderr.buffer.flush()\n"))
    _printf(_str(b"    else:\n"))
    _printf(_str(b"        _OUT.extend(data)\n"))
    _printf(_str(b"    return len(data)\n\n"))
    _printf(_str(b"def _exit(code):\n"))
    _printf(_str(b"    if int(code) == 0:\n"))
    _printf(_str(b"        sys.stdout.buffer.write(_OUT)\n"))
    _printf(_str(b"        _check_leaks()\n"))
    _printf(_str(b"    sys.exit(int(code))\n\n"))
    _printf(_str(b"def _link(mod, name, cfile, cline):\n"))
    _printf(_str(b"    ex = getattr(mod, '_EXPORTS', None)\n"))
    _printf(_str(b"    if (ex is not None and name not in ex) or not hasattr(mod, name):\n"))
    _printf(_str(b"        sys.stderr.write(f\"{cfile}:{cline}: link error: undefined reference to '{name}'\\n\")\n"))
    _printf(_str(b"        sys.exit(1)\n"))
    _printf(_str(b"    return getattr(mod, name)\n\n"))
    _printf(_str(b"def _run_main(fn, nparams):\n"))
    _printf(_str(b"    try:\n"))
    _printf(_str(b"        rc = fn(len(_ARGV), _ARGV) if nparams == 2 else fn()\n"))
    _printf(_str(b"    except BaseException as e:\n"))
    _printf(_str(b"        if isinstance(e, SystemExit):\n"))
    _printf(_str(b"            raise\n"))
    _printf(_str(b"        tb = e.__traceback__\n"))
    _printf(_str(b"        frames = []\n"))
    _printf(_str(b"        while tb is not None:\n"))
    _printf(_str(b"            frames.append((tb.tb_frame, tb.tb_lineno))\n"))
    _printf(_str(b"            tb = tb.tb_next\n"))
    _printf(_str(b"        cfile = '<unknown>'\n"))
    _printf(_str(b"        cline = 0\n"))
    _printf(_str(b"        cfunc = '<module>'\n"))
    _printf(_str(b"        for fr, ln in reversed(frames):\n"))
    _printf(_str(b"            g = fr.f_globals\n"))
    _printf(_str(b"            if '_CFILE' in g and '_LMAP' in g and '_LBASE' in g and ln > g['_LBASE']:\n"))
    _printf(_str(b"                cfile = g['_CFILE']\n"))
    _printf(_str(b"                cfunc = fr.f_code.co_name\n"))
    _printf(_str(b"                lmap = g['_LMAP']\n"))
    _printf(_str(b"                rel = ln - g['_LBASE']\n"))
    _printf(_str(b"                if lmap:\n"))
    _printf(_str(b"                    idx = bisect.bisect_right(lmap, (rel, 1000000000)) - 1\n"))
    _printf(_str(b"                    if idx >= 0:\n"))
    _printf(_str(b"                        cline = lmap[idx][1]\n"))
    _printf(_str(b"                break\n"))
    _printf(_str(b"        if isinstance(e, IndexError):\n"))
    _printf(_str(b"            msg = str(e) if '[ASan]' in str(e) else f'out-of-bounds memory access ({e})'\n"))
    _printf(_str(b"        elif isinstance(e, ValueError):\n"))
    _printf(_str(b"            if 'released' in str(e).lower():\n"))
    _printf(_str(b"                msg = f'use-after-free ({e})'\n"))
    _printf(_str(b"            else:\n"))
    _printf(_str(b"                msg = f'value out of range for typed memory ({e})'\n"))
    _printf(_str(b"        elif isinstance(e, ZeroDivisionError):\n"))
    _printf(_str(b"            msg = 'integer division by zero'\n"))
    _printf(_str(b"        elif isinstance(e, OverflowError):\n"))
    _printf(_str(b"            msg = str(e)\n"))
    _printf(_str(b"        else:\n"))
    _printf(_str(b"            msg = str(e)\n"))
    _printf(_str(b"        sys.stderr.write(f'{cfile}:{cline}: in {cfunc}(): runtime error: {msg}\\n')\n"))
    _printf(_str(b"        sys.exit(1)\n"))
    _printf(_str(b"    sys.stdout.buffer.write(_OUT)\n"))
    _printf(_str(b"    if isinstance(rc, int) and rc != 0:\n"))
    _printf(_str(b"        sys.exit(rc)\n"))
    _printf(_str(b"    _check_leaks()\n\n"))
    _printf(_str(b"__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n"))

def main(argc, argv):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, n_glb, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, n_eu_calls, eu_mod, n_eu_mod, eu_read, n_eu_read, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    out_mode = 0
    main_nparams = 0
    in_hdr_mod = (-1)
    self_mod = (-1)
    err_count = 0
    in_sizeof = 0
    opt_trap = 0
    opt_werror = 0
    opt_pedantic = 0
    if (1 if ((1 if ((1 if ((argc >= 2) and (argv[1][0] == 45)) else 0) and (argv[1][1] == 45)) else 0) and (argv[1][2] == 101)) else 0):
        emit_runtime()
        return 0
    src = _cast(_malloc((250000 * 4), 3526), _I32)
    pool = _cast(_malloc((250000 * 4), 3527), _I32)
    ebuf = _cast(_malloc((250000 * 4), 3528), _I32)
    str_buf = _cast(_malloc((16384 * 4), 3529), _I32)
    loc_name = _cast(_malloc((512 * 4), 3530), _I32)
    loc_ptr = _cast(_malloc((512 * 4), 3531), _I32)
    loc_bt = _cast(_malloc((512 * 4), 3532), _I32)
    loc_arr = _cast(_malloc((512 * 4), 3533), _I32)
    loc_esc = _cast(_malloc((512 * 4), 3534), _I32)
    glb_name = _cast(_malloc((512 * 4), 3535), _I32)
    glb_ptr = _cast(_malloc((512 * 4), 3536), _I32)
    glb_bt = _cast(_malloc((512 * 4), 3537), _I32)
    glb_arr = _cast(_malloc((512 * 4), 3538), _I32)
    glb_file = _cast(_malloc((512 * 4), 3539), _I32)
    glb_line = _cast(_malloc((512 * 4), 3540), _I32)
    glb_stat = _cast(_malloc((512 * 4), 3541), _I32)
    fn_name = _cast(_malloc((512 * 4), 3542), _I32)
    fn_ret = _cast(_malloc((512 * 4), 3543), _I32)
    fn_def = _cast(_malloc((512 * 4), 3544), _I32)
    fn_file = _cast(_malloc((512 * 4), 3545), _I32)
    fn_line = _cast(_malloc((512 * 4), 3546), _I32)
    fn_stat = _cast(_malloc((512 * 4), 3547), _I32)
    fn_called = _cast(_malloc((512 * 4), 3548), _I32)
    fn_cfile = _cast(_malloc((512 * 4), 3549), _I32)
    fn_cline = _cast(_malloc((512 * 4), 3550), _I32)
    esc_name = _cast(_malloc((128 * 4), 3551), _I32)
    n_esc = 0
    mac_name = _cast(_malloc((256 * 4), 3553), _I32)
    mac_val = _cast(_malloc((256 * 4), 3554), _I32)
    mac_def = _cast(_malloc((256 * 4), 3555), _I32)
    n_mac = 0
    pp_active = _cast(_malloc((64 * 4), 3557), _I32)
    pp_sp = 0
    ext_name = _cast(_malloc((256 * 4), 3559), _I32)
    ext_mod = _cast(_malloc((256 * 4), 3560), _I32)
    ext_ptr = _cast(_malloc((256 * 4), 3561), _I32)
    ext_bt = _cast(_malloc((256 * 4), 3562), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc((64 * 4), 3564), _I32)
    n_imp = 0
    lmap_py = _cast(_malloc((32768 * 4), 3566), _I32)
    lmap_c = _cast(_malloc((32768 * 4), 3567), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc((64 * 4), 3569), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc((128 * 4), 3571), _I32)
    eu_mod = _cast(_malloc((128 * 4), 3572), _I32)
    eu_read = _cast(_malloc((128 * 4), 3573), _I32)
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
    def_mac(m2, 840)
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
            elif (argv[ai][2] == 112):
                opt_pedantic = 1
            else:
                _fprintf(stderr, _str(b"error: unknown option '%s'\n"), argv[ai])
                return 1
        elif (1 if ((argv[ai][0] == 45) and (argv[ai][1] != 0)) else 0):
            opt = argv[ai][1]
            if (1 if ((1 if ((opt == 68) or (opt == 85)) else 0) or (opt == 73)) else 0):
                arg_i = ai
                off = 2
                if (argv[ai][2] == 0):
                    if ((ai + 1) >= argc):
                        _fprintf(stderr, _str(b"error: missing argument after '-%c'\n"), opt)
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
                _fprintf(stderr, _str(b"error: unknown option '%s'\n"), argv[ai])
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
            _fprintf(stderr, _str(b"error: cannot open input file\n"))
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
        _printf(_str(b"#!/usr/bin/env python3\n"))
        _printf(_str(b"import sys\n"))
        _printf(_str(b"from otcc_rt import *\n\n"))
    _printf(_str(b"_CFILE = '"))
    print_pool(cur_file)
    _printf(_str(b"'\n"))
    _printf(_str(b"_LBASE = sys._getframe().f_lineno\n"))
    out_line = 0
    n_lmap = 0
    next_tok()
    parse_program()
    fi = 0
    while (fi < n_fn):
        if (1 if ((fn_def[fi] == 0) and fn_called[fi]) else 0):
            err_str(fn_cfile[fi])
            _fprintf(stderr, _str(b":%d: error: undefined reference to '"), fn_cline[fi])
            err_str(fn_name[fi])
            _fprintf(stderr, _str(b"'\n"))
            err_count += 1
        fi += 1
    if (err_count == 0):
        _printf(_str(b"_LMAP = ["))
        li = 0
        while (li < n_lmap):
            if (li > 0):
                _putchar(44)
            _printf(_str(b"(%d,%d)"), lmap_py[li], lmap_c[li])
            li += 1
        _printf(_str(b"]\n"))
        if (out_mode == 1):
            _printf(_str(b"_EXPORTS = frozenset(["))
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
            _printf(_str(b"])\n"))
        else:
            _printf(_str(b"if __name__ == '__main__':\n"))
            _printf(_str(b"    _run_main(main, %d)\n"), main_nparams)
    _free(src, 3796)
    _free(pool, 3796)
    _free(ebuf, 3796)
    _free(str_buf, 3796)
    _free(loc_name, 3797)
    _free(loc_ptr, 3797)
    _free(loc_bt, 3797)
    _free(loc_arr, 3797)
    _free(loc_esc, 3797)
    _free(glb_name, 3798)
    _free(glb_ptr, 3798)
    _free(glb_bt, 3798)
    _free(glb_arr, 3798)
    _free(glb_file, 3798)
    _free(glb_line, 3798)
    _free(glb_stat, 3798)
    _free(fn_name, 3799)
    _free(fn_ret, 3799)
    _free(fn_def, 3799)
    _free(fn_file, 3799)
    _free(fn_line, 3799)
    _free(fn_stat, 3799)
    _free(fn_called, 3800)
    _free(fn_cfile, 3800)
    _free(fn_cline, 3800)
    _free(esc_name, 3800)
    _free(mac_name, 3801)
    _free(mac_val, 3801)
    _free(mac_def, 3801)
    _free(pp_active, 3801)
    _free(ext_name, 3802)
    _free(ext_mod, 3802)
    _free(ext_ptr, 3802)
    _free(ext_bt, 3802)
    _free(imp_mod, 3802)
    _free(lmap_py, 3803)
    _free(lmap_c, 3803)
    _free(inc_dirs, 3803)
    _free(eu_calls, 3803)
    _free(eu_mod, 3803)
    _free(eu_read, 3803)
    if (err_count > 0):
        return 1
    return 0

_LMAP = [(83,147),(85,148),(86,149),(87,150),(89,151),(91,152),(92,154),(94,157),(96,158),(98,159),(100,160),(102,161),(104,162),(106,163),(108,164),(110,165),(112,166),(114,167),(116,168),(118,169),(120,170),(122,171),(124,172),(126,173),(128,174),(130,175),(132,178),(134,179),(135,180),(137,183),(139,184),(140,185),(142,188),(144,189),(145,190),(146,191),(147,192),(148,193),(150,197),(152,198),(153,199),(154,200),(155,201),(156,202),(158,206),(160,207),(161,208),(162,209),(163,211),(165,212),(167,215),(169,216),(170,217),(173,220),(175,221),(176,222),(178,223),(180,224),(183,227),(185,228),(186,229),(188,230),(190,231),(192,232),(194,233),(197,236),(199,237),(200,238),(201,239),(202,240),(204,244),(206,245),(207,246),(208,247),(209,248),(211,252),(213,253),(215,254),(217,255),(219,256),(221,257),(223,258),(225,259),(227,260),(229,261),(231,262),(233,263),(235,264),(237,265),(239,266),(241,267),(243,268),(245,269),(247,270),(249,271),(251,272),(253,273),(255,274),(257,280),(259,281),(260,282),(261,283),(263,284),(264,286),(266,289),(268,290),(269,291),(271,294),(273,295),(274,296),(275,297),(276,298),(278,302),(280,303),(281,304),(282,305),(283,306),(285,310),(287,311),(288,312),(290,315),(292,316),(293,317),(294,318),(295,319),(297,321),(299,325),(301,326),(302,327),(303,328),(305,331),(307,332),(308,333),(309,334),(311,335),(312,337),(314,340),(316,341),(318,342),(319,343),(320,344),(321,345),(322,346),(323,348),(324,349),(326,353),(328,354),(330,355),(331,356),(332,357),(333,358),(334,359),(335,361),(336,362),(338,366),(340,367),(342,368),(344,369),(346,370),(350,371),(352,372),(354,373),(356,374),(358,375),(360,376),(362,377),(364,378),(366,379),(368,380),(370,381),(372,382),(374,383),(376,384),(378,385),(380,386),(382,387),(384,388),(386,389),(389,390),(391,393),(393,394),(395,395),(396,396),(397,397),(398,398),(399,399),(401,402),(403,403),(404,404),(405,405),(407,406),(408,408),(409,409),(410,410),(411,411),(412,412),(414,415),(416,416),(417,417),(418,418),(419,419),(420,420),(421,423),(422,424),(423,425),(424,427),(426,430),(428,431),(429,432),(430,433),(431,434),(432,435),(433,438),(435,439),(437,442),(439,443),(440,444),(441,445),(442,446),(444,450),(446,451),(447,452),(448,453),(449,454),(450,455),(451,456),(454,457),(457,458),(460,459),(463,460),(466,461),(467,462),(468,463),(469,464),(471,465),(472,466),(474,468),(475,470),(476,472),(479,476),(481,477),(483,478),(485,479),(487,480),(489,483),(491,484),(493,485),(495,488),(497,489),(499,490),(501,491),(503,492),(505,495),(507,496),(509,497),(511,498),(513,501),(515,502),(516,503),(517,504),(519,505),(521,506),(523,507),(525,508),(526,509),(527,510),(528,511),(529,512),(530,514),(531,516),(533,520),(535,521),(536,522),(537,523),(539,524),(540,526),(542,529),(544,530),(545,531),(547,532),(549,535),(551,536),(552,537),(553,538),(554,539),(555,540),(556,542),(557,543),(558,544),(559,545),(561,548),(563,549),(564,550),(567,553),(569,554),(572,557),(574,558),(576,559),(577,560),(578,561),(580,565),(582,566),(583,567),(584,568),(585,569),(586,570),(587,572),(588,573),(589,574),(591,577),(593,578),(594,579),(596,580),(597,581),(601,582),(602,583),(603,584),(604,585),(605,586),(606,587),(607,588),(609,591),(610,592),(611,593),(612,596),(613,598),(614,599),(615,600),(616,601),(617,602),(619,603),(620,605),(622,608),(624,609),(625,610),(626,611),(628,612),(629,613),(630,614),(632,615),(635,616),(638,617),(641,618),(644,619),(647,620),(650,621),(652,624),(654,625),(655,626),(656,627),(657,628),(658,629),(659,630),(660,631),(661,632),(662,633),(663,634),(664,635),(665,636),(666,637),(667,638),(668,639),(669,640),(670,641),(671,642),(672,643),(673,644),(674,645),(675,646),(676,648),(677,649),(679,650),(680,651),(681,652),(682,653),(683,654),(684,655),(685,656),(686,657),(687,659),(688,661),(689,662),(690,663),(691,664),(692,665),(693,667),(694,668),(695,669),(696,670),(697,671),(698,672),(699,673),(700,674),(701,675),(702,676),(703,677),(704,679),(705,680),(706,681),(708,682),(709,685),(710,686),(711,687),(712,688),(714,689),(715,691),(716,692),(717,693),(718,694),(719,695),(720,696),(721,698),(722,699),(723,701),(724,702),(725,703),(726,704),(727,705),(728,706),(729,708),(730,709),(731,712),(732,713),(733,714),(734,715),(735,716),(736,717),(738,718),(739,720),(740,721),(741,722),(742,723),(745,724),(746,725),(748,726),(749,727),(750,729),(751,730),(752,732),(753,733),(754,734),(755,735),(756,736),(758,737),(760,738),(761,739),(763,740),(764,741),(765,742),(766,744),(767,745),(768,746),(769,747),(770,748),(771,749),(772,750),(773,751),(774,753),(775,754),(776,755),(777,756),(778,757),(780,758),(781,759),(782,761),(783,762),(787,763),(790,764),(792,765),(794,766),(798,767),(800,768),(801,769),(802,770),(803,771),(807,772),(810,773),(812,774),(814,775),(815,776),(816,780),(818,783),(820,784),(822,785),(824,786),(826,787),(828,790),(830,791),(832,792),(834,793),(836,794),(838,795),(840,798),(842,799),(843,800),(844,801),(846,802),(847,804),(848,805),(849,806),(850,808),(851,809),(852,810),(853,812),(854,813),(855,814),(856,816),(857,817),(859,818),(860,820),(861,821),(862,822),(863,823),(865,824),(866,826),(868,827),(869,829),(870,832),(871,835),(872,836),(873,837),(874,838),(875,839),(876,840),(877,841),(878,842),(879,843),(880,844),(882,845),(884,848),(885,849),(886,850),(888,851),(889,854),(890,855),(891,856),(892,857),(893,858),(896,859),(897,860),(898,862),(899,863),(900,864),(901,865),(902,867),(903,868),(904,869),(905,870),(906,871),(907,875),(908,876),(909,877),(910,878),(911,879),(912,880),(914,882),(915,883),(916,885),(918,886),(920,887),(921,888),(922,889),(923,890),(924,891),(925,895),(926,896),(927,897),(928,898),(929,899),(930,900),(931,901),(932,902),(934,904),(935,905),(936,907),(937,908),(938,910),(940,911),(941,912),(942,916),(943,917),(944,918),(945,919),(946,920),(947,921),(948,923),(949,924),(950,925),(951,927),(954,928),(957,929),(960,930),(963,931),(966,932),(969,933),(972,934),(975,935),(978,936),(981,937),(984,938),(987,939),(990,940),(993,941),(996,942),(999,943),(1002,944),(1005,945),(1006,946),(1007,947),(1008,948),(1009,949),(1010,950),(1011,951),(1012,953),(1013,954),(1014,958),(1015,959),(1017,960),(1021,961),(1025,962),(1029,963),(1033,964),(1037,965),(1041,966),(1042,967),(1044,968),(1048,969),(1052,970),(1056,971),(1060,972),(1064,973),(1068,974),(1072,975),(1076,976),(1080,977),(1084,978),(1088,980),(1089,981),(1091,984),(1093,985),(1094,986),(1095,987),(1096,988),(1097,989),(1098,990),(1099,991),(1100,992),(1101,994),(1103,999),(1105,1000),(1107,1001),(1109,1002),(1111,1003),(1113,1006),(1115,1007),(1117,1008),(1119,1009),(1121,1012),(1123,1013),(1124,1014),(1125,1015),(1126,1016),(1127,1017),(1129,1018),(1131,1019),(1133,1020),(1135,1021),(1137,1022),(1138,1024),(1139,1025),(1140,1026),(1141,1027),(1142,1029),(1144,1030),(1146,1031),(1148,1032),(1150,1035),(1152,1036),(1153,1037),(1154,1038),(1155,1039),(1156,1040),(1157,1041),(1159,1045),(1161,1046),(1165,1047),(1169,1048),(1173,1049),(1177,1050),(1180,1051),(1182,1054),(1184,1055),(1186,1056),(1188,1057),(1190,1058),(1192,1059),(1195,1060),(1197,1064),(1199,1065),(1200,1066),(1201,1067),(1203,1068),(1204,1070),(1206,1073),(1208,1074),(1209,1075),(1210,1076),(1212,1077),(1213,1079),(1215,1082),(1217,1083),(1218,1084),(1219,1085),(1220,1086),(1221,1087),(1222,1088),(1224,1091),(1226,1092),(1227,1093),(1228,1094),(1230,1095),(1231,1097),(1233,1100),(1235,1101),(1236,1102),(1238,1103),(1240,1106),(1242,1107),(1243,1108),(1245,1109),(1246,1110),(1248,1111),(1249,1112),(1251,1113),(1253,1116),(1255,1117),(1256,1118),(1258,1119),(1259,1120),(1261,1121),(1263,1124),(1265,1125),(1266,1126),(1267,1127),(1268,1128),(1269,1129),(1270,1130),(1271,1131),(1272,1132),(1273,1133),(1276,1134),(1277,1135),(1278,1136),(1280,1137),(1281,1139),(1282,1140),(1283,1141),(1285,1142),(1287,1143),(1288,1145),(1289,1146),(1290,1147),(1291,1148),(1292,1149),(1295,1150),(1296,1152),(1298,1153),(1299,1154),(1300,1156),(1306,1157),(1312,1158),(1313,1159),(1317,1161),(1318,1162),(1320,1163),(1323,1165),(1324,1166),(1325,1167),(1328,1169),(1329,1170),(1331,1171),(1332,1172),(1333,1173),(1335,1174),(1336,1175),(1337,1176),(1338,1177),(1339,1179),(1340,1180),(1341,1181),(1343,1182),(1344,1183),(1345,1184),(1346,1185),(1347,1188),(1348,1189),(1349,1192),(1350,1193),(1351,1195),(1352,1196),(1353,1197),(1354,1198),(1355,1200),(1356,1201),(1357,1209),(1358,1211),(1359,1212),(1360,1213),(1361,1215),(1362,1216),(1364,1220),(1366,1221),(1367,1222),(1368,1223),(1370,1224),(1371,1226),(1373,1229),(1375,1230),(1376,1231),(1377,1232),(1378,1233),(1379,1234),(1380,1235),(1381,1236),(1382,1237),(1383,1238),(1384,1239),(1385,1240),(1386,1241),(1388,1243),(1389,1244),(1390,1245),(1391,1246),(1392,1248),(1393,1249),(1394,1251),(1395,1253),(1396,1254),(1397,1255),(1398,1256),(1399,1257),(1400,1258),(1401,1259),(1402,1260),(1403,1261),(1404,1262),(1405,1263),(1407,1266),(1409,1267),(1411,1268),(1413,1269),(1415,1270),(1417,1271),(1419,1272),(1421,1273),(1422,1274),(1423,1275),(1425,1276),(1426,1278),(1428,1281),(1430,1282),(1431,1283),(1433,1284),(1434,1285),(1436,1286),(1437,1287),(1439,1288),(1441,1291),(1443,1292),(1445,1293),(1447,1294),(1449,1295),(1451,1296),(1453,1297),(1455,1298),(1457,1299),(1459,1300),(1461,1301),(1463,1302),(1465,1303),(1467,1304),(1469,1305),(1471,1306),(1473,1307),(1475,1312),(1477,1313),(1478,1314),(1479,1315),(1482,1316),(1483,1317),(1484,1318),(1485,1319),(1486,1320),(1487,1321),(1488,1322),(1489,1324),(1490,1325),(1491,1326),(1492,1327),(1493,1328),(1494,1329),(1495,1330),(1496,1331),(1497,1332),(1498,1334),(1499,1335),(1500,1336),(1501,1337),(1502,1338),(1503,1339),(1504,1340),(1505,1341),(1506,1342),(1507,1343),(1508,1344),(1509,1345),(1510,1346),(1511,1347),(1512,1348),(1513,1349),(1514,1350),(1515,1351),(1516,1352),(1517,1353),(1518,1354),(1519,1355),(1520,1356),(1521,1357),(1522,1358),(1523,1359),(1524,1361),(1525,1362),(1526,1363),(1527,1364),(1528,1366),(1529,1367),(1530,1368),(1531,1371),(1532,1372),(1533,1373),(1534,1374),(1535,1375),(1536,1376),(1537,1377),(1538,1378),(1539,1379),(1540,1380),(1541,1381),(1544,1382),(1545,1385),(1546,1386),(1547,1387),(1548,1388),(1549,1389),(1550,1390),(1551,1391),(1552,1393),(1553,1394),(1554,1395),(1555,1396),(1556,1397),(1557,1399),(1559,1401),(1560,1402),(1561,1403),(1563,1404),(1564,1405),(1565,1406),(1566,1407),(1567,1408),(1568,1409),(1569,1410),(1570,1411),(1571,1412),(1572,1413),(1573,1414),(1574,1415),(1575,1417),(1576,1418),(1577,1419),(1578,1420),(1580,1422),(1581,1424),(1582,1425),(1583,1426),(1584,1427),(1587,1428),(1588,1429),(1589,1431),(1590,1432),(1593,1433),(1594,1435),(1595,1436),(1596,1437),(1597,1438),(1598,1439),(1599,1440),(1600,1441),(1601,1445),(1602,1446),(1603,1447),(1604,1448),(1605,1449),(1606,1450),(1607,1451),(1608,1452),(1609,1453),(1610,1454),(1611,1455),(1612,1456),(1615,1457),(1617,1458),(1618,1459),(1619,1460),(1621,1461),(1622,1462),(1623,1463),(1625,1464),(1626,1465),(1629,1466),(1630,1467),(1633,1468),(1635,1470),(1637,1471),(1638,1472),(1639,1473),(1640,1474),(1643,1475),(1644,1476),(1647,1477),(1648,1479),(1649,1480),(1650,1481),(1651,1482),(1652,1483),(1653,1487),(1654,1488),(1655,1489),(1656,1490),(1657,1491),(1658,1492),(1659,1493),(1660,1494),(1661,1495),(1662,1496),(1663,1497),(1664,1499),(1665,1500),(1666,1501),(1667,1502),(1668,1503),(1669,1504),(1670,1505),(1672,1506),(1673,1507),(1675,1508),(1678,1509),(1680,1510),(1681,1511),(1682,1512),(1683,1513),(1684,1514),(1685,1515),(1686,1517),(1687,1518),(1688,1519),(1689,1520),(1690,1521),(1691,1522),(1692,1523),(1693,1525),(1694,1526),(1695,1527),(1696,1528),(1697,1532),(1698,1533),(1699,1534),(1700,1535),(1701,1536),(1705,1538),(1706,1540),(1707,1541),(1708,1542),(1709,1543),(1710,1544),(1711,1545),(1712,1546),(1714,1547),(1717,1548),(1718,1549),(1719,1552),(1720,1553),(1721,1554),(1722,1555),(1723,1556),(1724,1557),(1726,1560),(1728,1561),(1729,1562),(1730,1563),(1731,1564),(1732,1565),(1733,1566),(1734,1567),(1735,1568),(1736,1569),(1737,1570),(1738,1571),(1739,1572),(1740,1573),(1741,1574),(1746,1575),(1747,1576),(1750,1577),(1752,1579),(1753,1580),(1754,1581),(1755,1582),(1756,1583),(1757,1584),(1758,1585),(1759,1586),(1760,1587),(1761,1588),(1762,1589),(1763,1590),(1765,1593),(1766,1594),(1767,1595),(1768,1596),(1769,1597),(1770,1598),(1771,1600),(1772,1601),(1773,1602),(1774,1603),(1775,1604),(1776,1605),(1777,1606),(1778,1608),(1779,1609),(1780,1610),(1781,1611),(1782,1612),(1783,1613),(1784,1614),(1785,1615),(1786,1616),(1791,1617),(1792,1618),(1793,1619),(1794,1620),(1795,1621),(1796,1622),(1797,1623),(1798,1624),(1800,1625),(1801,1626),(1803,1628),(1804,1630),(1805,1631),(1806,1632),(1807,1633),(1808,1634),(1809,1636),(1810,1637),(1816,1638),(1818,1639),(1819,1640),(1825,1641),(1827,1642),(1828,1643),(1833,1644),(1835,1645),(1836,1646),(1843,1647),(1845,1648),(1846,1649),(1850,1650),(1852,1651),(1853,1652),(1857,1653),(1860,1655),(1861,1656),(1863,1658),(1864,1659),(1865,1660),(1866,1662),(1867,1663),(1868,1664),(1869,1665),(1870,1667),(1871,1668),(1872,1669),(1873,1670),(1874,1671),(1875,1672),(1876,1673),(1877,1674),(1878,1675),(1879,1676),(1880,1677),(1881,1678),(1882,1679),(1884,1680),(1885,1681),(1886,1682),(1887,1683),(1888,1684),(1890,1685),(1891,1686),(1892,1687),(1893,1689),(1894,1690),(1895,1691),(1896,1692),(1897,1693),(1898,1694),(1899,1695),(1900,1697),(1901,1698),(1902,1699),(1903,1700),(1904,1701),(1905,1702),(1906,1704),(1907,1705),(1908,1706),(1909,1708),(1910,1709),(1911,1710),(1912,1711),(1913,1712),(1914,1713),(1915,1714),(1920,1715),(1921,1716),(1927,1718),(1931,1720),(1932,1721),(1933,1722),(1934,1723),(1935,1724),(1936,1726),(1937,1727),(1938,1728),(1939,1730),(1940,1731),(1941,1732),(1942,1733),(1943,1734),(1944,1735),(1945,1736),(1946,1737),(1948,1738),(1949,1739),(1950,1740),(1951,1741),(1952,1742),(1953,1744),(1954,1745),(1955,1746),(1956,1747),(1957,1748),(1958,1749),(1959,1750),(1965,1752),(1969,1754),(1970,1755),(1971,1756),(1972,1757),(1973,1758),(1974,1760),(1975,1761),(1976,1762),(1977,1763),(1978,1764),(1979,1765),(1980,1766),(1981,1767),(1982,1768),(1983,1769),(1984,1770),(1985,1771),(1986,1772),(1987,1774),(1988,1775),(1989,1776),(1990,1777),(1991,1778),(1992,1779),(1993,1780),(1994,1781),(1995,1782),(1996,1783),(1997,1784),(1998,1785),(1999,1786),(2000,1787),(2003,1788),(2004,1789),(2008,1790),(2009,1791),(2010,1792),(2011,1793),(2012,1794),(2013,1795),(2014,1796),(2016,1797),(2017,1798),(2020,1799),(2021,1800),(2024,1802),(2025,1803),(2026,1804),(2027,1805),(2028,1806),(2031,1807),(2032,1808),(2033,1810),(2034,1811),(2035,1812),(2036,1813),(2037,1814),(2038,1816),(2040,1819),(2042,1820),(2043,1821),(2044,1822),(2045,1823),(2046,1824),(2047,1825),(2048,1826),(2049,1827),(2050,1828),(2051,1829),(2052,1830),(2053,1831),(2054,1832),(2057,1833),(2061,1834),(2062,1835),(2063,1836),(2064,1837),(2065,1838),(2066,1839),(2067,1840),(2070,1841),(2071,1842),(2077,1843),(2078,1844),(2080,1845),(2086,1846),(2087,1847),(2088,1848),(2091,1850),(2092,1851),(2098,1852),(2099,1853),(2101,1854),(2107,1855),(2108,1856),(2109,1858),(2110,1859),(2111,1860),(2112,1861),(2113,1862),(2114,1864),(2115,1865),(2116,1866),(2117,1867),(2119,1870),(2121,1871),(2122,1872),(2123,1873),(2124,1874),(2125,1875),(2126,1876),(2127,1877),(2128,1878),(2129,1879),(2130,1880),(2131,1881),(2132,1882),(2133,1883),(2134,1884),(2135,1885),(2137,1886),(2143,1887),(2144,1888),(2145,1889),(2146,1890),(2147,1891),(2148,1892),(2150,1894),(2151,1895),(2154,1896),(2158,1897),(2159,1898),(2160,1899),(2163,1900),(2164,1901),(2165,1902),(2166,1903),(2167,1904),(2168,1905),(2169,1906),(2170,1909),(2171,1910),(2172,1911),(2173,1912),(2175,1915),(2177,1916),(2178,1917),(2179,1918),(2180,1919),(2181,1920),(2182,1921),(2183,1922),(2184,1923),(2185,1924),(2186,1925),(2187,1926),(2190,1927),(2191,1928),(2192,1929),(2193,1930),(2195,1931),(2196,1932),(2198,1934),(2199,1935),(2202,1937),(2203,1939),(2204,1940),(2207,1941),(2208,1942),(2209,1943),(2210,1945),(2211,1946),(2212,1947),(2213,1948),(2214,1950),(2215,1951),(2216,1952),(2217,1953),(2219,1956),(2221,1957),(2222,1958),(2223,1959),(2224,1960),(2225,1961),(2226,1962),(2227,1963),(2228,1964),(2229,1965),(2230,1966),(2231,1967),(2232,1968),(2233,1969),(2234,1971),(2235,1972),(2236,1973),(2237,1974),(2239,1975),(2241,1976),(2244,1977),(2245,1978),(2246,1979),(2247,1980),(2248,1981),(2249,1982),(2250,1983),(2251,1984),(2252,1986),(2253,1987),(2254,1988),(2255,1989),(2257,1992),(2259,1993),(2260,1994),(2261,1995),(2262,1996),(2263,1997),(2264,1998),(2265,1999),(2266,2000),(2267,2001),(2268,2002),(2269,2003),(2270,2004),(2271,2005),(2272,2007),(2273,2008),(2274,2009),(2275,2010),(2278,2011),(2279,2012),(2280,2013),(2281,2014),(2282,2015),(2283,2016),(2284,2017),(2285,2018),(2286,2020),(2287,2021),(2288,2022),(2289,2023),(2291,2026),(2293,2027),(2294,2028),(2295,2029),(2296,2030),(2297,2031),(2298,2032),(2299,2033),(2300,2034),(2301,2035),(2302,2036),(2303,2037),(2304,2038),(2310,2039),(2311,2040),(2312,2041),(2318,2042),(2319,2043),(2320,2044),(2321,2045),(2322,2046),(2323,2047),(2324,2048),(2325,2050),(2326,2051),(2327,2052),(2328,2053),(2330,2056),(2332,2057),(2333,2058),(2334,2059),(2335,2060),(2336,2061),(2337,2062),(2338,2063),(2339,2064),(2340,2065),(2341,2066),(2342,2067),(2343,2068),(2349,2069),(2350,2070),(2351,2071),(2357,2072),(2358,2073),(2359,2074),(2360,2075),(2361,2076),(2362,2077),(2363,2078),(2364,2080),(2365,2081),(2366,2082),(2367,2083),(2369,2086),(2371,2087),(2372,2088),(2373,2089),(2374,2090),(2375,2091),(2376,2092),(2377,2093),(2378,2094),(2379,2095),(2380,2096),(2381,2097),(2382,2098),(2388,2099),(2389,2100),(2390,2101),(2396,2102),(2397,2103),(2398,2104),(2399,2105),(2400,2106),(2401,2107),(2402,2108),(2403,2110),(2404,2111),(2405,2112),(2406,2113),(2408,2116),(2410,2117),(2411,2118),(2412,2119),(2413,2120),(2414,2121),(2415,2122),(2416,2123),(2417,2124),(2418,2125),(2419,2126),(2420,2127),(2421,2128),(2422,2129),(2423,2130),(2424,2131),(2425,2132),(2426,2133),(2428,2134),(2429,2135),(2430,2136),(2431,2137),(2432,2138),(2433,2140),(2434,2141),(2435,2142),(2436,2143),(2438,2146),(2440,2147),(2441,2148),(2442,2149),(2443,2150),(2444,2151),(2445,2152),(2446,2153),(2447,2154),(2448,2155),(2449,2156),(2450,2157),(2451,2158),(2452,2159),(2453,2160),(2454,2161),(2455,2162),(2456,2163),(2458,2164),(2459,2165),(2460,2166),(2461,2167),(2462,2168),(2463,2170),(2464,2171),(2465,2172),(2466,2173),(2468,2176),(2470,2177),(2471,2178),(2472,2179),(2473,2180),(2474,2181),(2475,2182),(2476,2183),(2477,2184),(2478,2185),(2479,2186),(2480,2187),(2481,2188),(2482,2189),(2483,2190),(2484,2191),(2485,2192),(2486,2193),(2487,2194),(2488,2195),(2489,2196),(2490,2197),(2491,2198),(2492,2199),(2493,2200),(2494,2201),(2495,2202),(2496,2203),(2497,2204),(2498,2206),(2499,2207),(2500,2208),(2501,2209),(2503,2212),(2505,2213),(2506,2214),(2507,2215),(2508,2216),(2509,2217),(2510,2218),(2511,2219),(2512,2220),(2513,2221),(2514,2222),(2515,2223),(2516,2224),(2517,2225),(2518,2226),(2519,2227),(2520,2228),(2521,2229),(2522,2230),(2523,2231),(2524,2232),(2525,2233),(2526,2234),(2527,2236),(2528,2237),(2529,2238),(2530,2239),(2531,2240),(2532,2242),(2533,2243),(2534,2244),(2535,2245),(2536,2246),(2537,2247),(2538,2250),(2539,2251),(2540,2252),(2541,2253),(2542,2254),(2543,2255),(2544,2256),(2545,2257),(2546,2258),(2547,2260),(2549,2261),(2550,2262),(2551,2263),(2552,2264),(2553,2265),(2554,2266),(2555,2267),(2556,2268),(2557,2269),(2558,2270),(2559,2271),(2560,2272),(2566,2273),(2567,2274),(2568,2275),(2573,2276),(2577,2277),(2578,2278),(2583,2279),(2587,2280),(2588,2281),(2593,2282),(2597,2283),(2598,2284),(2601,2285),(2607,2286),(2609,2287),(2610,2288),(2616,2289),(2617,2290),(2618,2291),(2620,2292),(2626,2294),(2633,2297),(2634,2298),(2636,2299),(2642,2301),(2648,2304),(2650,2306),(2651,2307),(2652,2308),(2653,2309),(2654,2310),(2655,2311),(2656,2312),(2657,2313),(2659,2314),(2660,2315),(2661,2316),(2662,2317),(2665,2318),(2666,2319),(2671,2321),(2672,2323),(2673,2324),(2678,2325),(2682,2326),(2683,2327),(2688,2328),(2692,2329),(2693,2330),(2698,2331),(2702,2332),(2703,2333),(2706,2334),(2712,2335),(2714,2336),(2715,2337),(2721,2338),(2722,2339),(2723,2340),(2725,2341),(2731,2343),(2737,2346),(2738,2347),(2740,2348),(2746,2350),(2751,2353),(2752,2355),(2753,2356),(2754,2357),(2755,2358),(2756,2359),(2757,2363),(2758,2364),(2759,2365),(2760,2366),(2761,2367),(2762,2368),(2764,2369),(2766,2370),(2767,2372),(2769,2373),(2770,2374),(2771,2375),(2772,2376),(2773,2377),(2774,2378),(2775,2379),(2776,2380),(2777,2381),(2778,2382),(2779,2383),(2781,2384),(2782,2385),(2784,2386),(2785,2387),(2786,2388),(2787,2389),(2788,2390),(2789,2395),(2790,2396),(2791,2397),(2792,2398),(2793,2399),(2794,2401),(2796,2404),(2798,2405),(2800,2409),(2802,2410),(2803,2411),(2804,2412),(2805,2413),(2806,2414),(2807,2415),(2808,2416),(2809,2417),(2810,2418),(2811,2419),(2812,2420),(2816,2421),(2817,2423),(2818,2424),(2819,2425),(2820,2426),(2821,2427),(2822,2429),(2823,2430),(2824,2431),(2825,2432),(2826,2433),(2827,2434),(2828,2437),(2829,2438),(2830,2439),(2831,2440),(2832,2441),(2833,2442),(2834,2443),(2835,2444),(2837,2445),(2838,2446),(2839,2447),(2840,2448),(2842,2449),(2845,2450),(2847,2452),(2850,2453),(2851,2455),(2852,2460),(2853,2461),(2854,2462),(2855,2463),(2856,2464),(2857,2465),(2858,2466),(2859,2467),(2860,2468),(2861,2470),(2862,2471),(2863,2472),(2864,2473),(2866,2474),(2867,2475),(2868,2476),(2869,2477),(2870,2478),(2875,2479),(2876,2480),(2879,2481),(2880,2482),(2884,2484),(2886,2487),(2887,2488),(2896,2489),(2898,2491),(2899,2492),(2908,2493),(2910,2495),(2911,2496),(2920,2497),(2922,2499),(2923,2500),(2927,2501),(2933,2502),(2935,2504),(2936,2505),(2943,2507),(2944,2508),(2953,2509),(2956,2512),(2965,2513),(2967,2515),(2968,2519),(2969,2520),(2970,2521),(2971,2522),(2972,2523),(2973,2524),(2975,2525),(2977,2526),(2978,2528),(2980,2529),(2981,2530),(2982,2531),(2983,2532),(2984,2533),(2985,2534),(2986,2535),(2987,2536),(2988,2537),(2989,2538),(2990,2539),(2991,2540),(2992,2541),(2993,2546),(2994,2547),(2995,2548),(2996,2549),(2997,2550),(2998,2553),(2999,2554),(3001,2558),(3003,2559),(3004,2560),(3005,2561),(3006,2562),(3007,2563),(3012,2564),(3014,2565),(3015,2566),(3016,2567),(3017,2568),(3018,2569),(3019,2570),(3021,2571),(3022,2572),(3023,2573),(3024,2574),(3025,2576),(3026,2577),(3027,2578),(3028,2579),(3029,2580),(3030,2581),(3031,2582),(3032,2583),(3033,2584),(3034,2585),(3035,2586),(3036,2587),(3037,2588),(3038,2589),(3039,2590),(3040,2591),(3041,2592),(3042,2593),(3043,2594),(3044,2595),(3045,2596),(3046,2597),(3051,2598),(3052,2599),(3053,2600),(3054,2601),(3055,2602),(3057,2604),(3058,2605),(3059,2606),(3060,2607),(3061,2608),(3062,2609),(3063,2611),(3064,2612),(3065,2613),(3066,2614),(3067,2615),(3068,2616),(3069,2617),(3070,2618),(3071,2619),(3072,2620),(3073,2621),(3074,2622),(3075,2623),(3076,2624),(3077,2625),(3078,2626),(3079,2627),(3080,2628),(3081,2629),(3082,2630),(3083,2631),(3084,2632),(3086,2634),(3087,2635),(3088,2636),(3090,2639),(3091,2640),(3092,2642),(3093,2643),(3096,2644),(3097,2646),(3099,2649),(3101,2650),(3102,2651),(3103,2652),(3104,2653),(3105,2654),(3108,2655),(3111,2656),(3112,2657),(3113,2659),(3114,2660),(3115,2661),(3116,2662),(3117,2664),(3118,2665),(3120,2668),(3122,2669),(3123,2670),(3124,2671),(3125,2672),(3126,2673),(3127,2674),(3128,2675),(3130,2677),(3132,2681),(3134,2682),(3135,2683),(3136,2684),(3139,2685),(3142,2686),(3143,2688),(3144,2689),(3145,2690),(3146,2691),(3147,2692),(3148,2693),(3149,2694),(3150,2695),(3151,2696),(3152,2697),(3154,2698),(3155,2699),(3156,2700),(3157,2701),(3158,2702),(3159,2703),(3160,2704),(3161,2705),(3162,2706),(3163,2707),(3164,2708),(3165,2709),(3166,2710),(3167,2711),(3168,2712),(3169,2713),(3170,2714),(3171,2715),(3173,2716),(3174,2717),(3175,2718),(3176,2719),(3178,2721),(3179,2722),(3181,2723),(3182,2724),(3183,2725),(3184,2726),(3185,2729),(3186,2732),(3187,2733),(3188,2734),(3189,2735),(3190,2736),(3191,2737),(3192,2738),(3193,2739),(3194,2740),(3195,2741),(3197,2742),(3198,2743),(3199,2744),(3200,2745),(3201,2746),(3202,2749),(3203,2750),(3204,2751),(3205,2752),(3206,2753),(3207,2754),(3208,2755),(3209,2756),(3210,2757),(3211,2758),(3212,2759),(3213,2760),(3214,2761),(3216,2763),(3217,2766),(3218,2767),(3219,2768),(3220,2769),(3221,2770),(3222,2771),(3223,2772),(3224,2774),(3225,2777),(3226,2778),(3227,2779),(3228,2780),(3229,2781),(3230,2782),(3231,2784),(3232,2786),(3233,2789),(3234,2790),(3235,2791),(3236,2792),(3237,2793),(3238,2794),(3239,2795),(3240,2796),(3241,2797),(3242,2798),(3243,2799),(3245,2800),(3247,2801),(3248,2803),(3249,2805),(3250,2806),(3251,2807),(3252,2808),(3253,2809),(3255,2810),(3256,2811),(3258,2812),(3259,2813),(3260,2814),(3262,2815),(3263,2816),(3264,2817),(3266,2818),(3267,2819),(3268,2820),(3270,2821),(3271,2823),(3272,2824),(3273,2825),(3274,2826),(3275,2827),(3276,2828),(3277,2829),(3278,2830),(3283,2831),(3285,2832),(3286,2833),(3287,2834),(3288,2835),(3289,2836),(3290,2837),(3291,2838),(3296,2839),(3298,2840),(3299,2841),(3300,2842),(3301,2843),(3302,2844),(3303,2845),(3304,2846),(3307,2847),(3309,2849),(3310,2850),(3312,2852),(3313,2853),(3314,2854),(3315,2855),(3316,2856),(3317,2857),(3320,2858),(3323,2860),(3325,2862),(3326,2863),(3327,2864),(3328,2866),(3329,2867),(3330,2868),(3331,2871),(3332,2872),(3333,2873),(3334,2874),(3335,2875),(3336,2876),(3337,2877),(3340,2879),(3341,2880),(3342,2881),(3343,2882),(3344,2883),(3345,2885),(3346,2886),(3347,2889),(3348,2890),(3349,2891),(3350,2892),(3351,2893),(3352,2894),(3354,2895),(3355,2898),(3356,2899),(3357,2900),(3358,2901),(3359,2902),(3360,2903),(3362,2904),(3363,2907),(3364,2908),(3365,2909),(3366,2910),(3367,2911),(3368,2912),(3370,2916),(3372,2917),(3373,2918),(3374,2919),(3375,2920),(3376,2921),(3377,2922),(3378,2923),(3380,2924),(3381,2926),(3382,2927),(3383,2928),(3384,2929),(3385,2930),(3387,2932),(3388,2934),(3389,2936),(3390,2938),(3393,2941),(3395,2942),(3396,2943),(3397,2944),(3398,2945),(3399,2946),(3401,2947),(3403,2948),(3404,2950),(3405,2951),(3406,2952),(3407,2953),(3408,2954),(3409,2955),(3410,2956),(3411,2958),(3412,2959),(3413,2960),(3418,2961),(3420,2962),(3421,2963),(3422,2965),(3423,2966),(3424,2967),(3425,2968),(3426,2969),(3427,2970),(3428,2971),(3429,2972),(3430,2973),(3431,2974),(3433,2975),(3434,2976),(3439,2977),(3440,2978),(3441,2979),(3442,2980),(3443,2981),(3444,2982),(3445,2983),(3446,2985),(3449,2986),(3450,2989),(3451,2992),(3452,2993),(3453,2994),(3454,2995),(3455,2996),(3456,2997),(3457,2998),(3458,2999),(3459,3000),(3460,3001),(3461,3002),(3462,3003),(3463,3004),(3464,3005),(3466,3007),(3467,3009),(3468,3010),(3469,3011),(3470,3012),(3471,3015),(3472,3016),(3474,3017),(3475,3018),(3478,3019),(3480,3020),(3481,3021),(3482,3022),(3483,3023),(3484,3024),(3485,3025),(3486,3026),(3487,3027),(3489,3028),(3490,3029),(3491,3030),(3492,3031),(3493,3033),(3495,3034),(3496,3035),(3497,3036),(3498,3037),(3499,3038),(3501,3039),(3502,3040),(3504,3041),(3505,3042),(3506,3043),(3507,3044),(3508,3045),(3509,3046),(3510,3047),(3511,3048),(3512,3049),(3513,3050),(3514,3051),(3515,3052),(3516,3053),(3518,3055),(3519,3058),(3520,3059),(3521,3060),(3522,3061),(3523,3062),(3524,3063),(3525,3064),(3526,3065),(3528,3066),(3529,3067),(3530,3068),(3532,3069),(3533,3071),(3534,3072),(3536,3075),(3537,3076),(3538,3077),(3539,3078),(3541,3079),(3542,3080),(3543,3081),(3544,3082),(3545,3084),(3546,3085),(3547,3086),(3548,3087),(3549,3088),(3553,3089),(3554,3090),(3555,3092),(3556,3093),(3557,3094),(3558,3095),(3559,3096),(3560,3097),(3561,3098),(3562,3099),(3563,3100),(3564,3101),(3565,3102),(3566,3103),(3567,3104),(3568,3105),(3569,3106),(3570,3107),(3571,3108),(3572,3109),(3573,3110),(3574,3111),(3575,3112),(3576,3113),(3578,3115),(3579,3116),(3580,3117),(3581,3118),(3582,3119),(3583,3120),(3584,3121),(3585,3122),(3586,3123),(3587,3124),(3588,3125),(3589,3126),(3590,3127),(3593,3129),(3596,3137),(3598,3138),(3599,3139),(3600,3140),(3601,3141),(3602,3142),(3603,3143),(3604,3144),(3605,3145),(3606,3146),(3607,3147),(3608,3148),(3609,3149),(3610,3150),(3611,3152),(3612,3153),(3613,3155),(3614,3156),(3615,3158),(3616,3160),(3617,3161),(3618,3162),(3619,3163),(3620,3164),(3621,3165),(3622,3166),(3623,3167),(3624,3168),(3625,3169),(3626,3170),(3627,3171),(3628,3172),(3629,3173),(3630,3174),(3631,3176),(3632,3177),(3633,3178),(3634,3179),(3635,3181),(3636,3182),(3637,3183),(3638,3184),(3639,3185),(3640,3186),(3641,3187),(3642,3188),(3643,3189),(3644,3190),(3645,3191),(3646,3192),(3647,3193),(3648,3195),(3649,3196),(3650,3197),(3651,3198),(3652,3199),(3653,3200),(3654,3201),(3655,3202),(3656,3203),(3657,3205),(3658,3206),(3659,3208),(3660,3209),(3661,3211),(3662,3212),(3663,3213),(3664,3214),(3665,3216),(3666,3217),(3667,3218),(3668,3219),(3669,3220),(3670,3221),(3671,3222),(3672,3223),(3673,3224),(3674,3226),(3675,3227),(3676,3228),(3677,3229),(3678,3231),(3679,3232),(3680,3233),(3681,3234),(3682,3235),(3683,3237),(3684,3238),(3685,3239),(3686,3240),(3687,3241),(3688,3243),(3689,3244),(3690,3245),(3691,3247),(3692,3248),(3693,3249),(3694,3250),(3695,3252),(3696,3253),(3697,3255),(3698,3256),(3699,3257),(3700,3258),(3701,3260),(3702,3261),(3703,3262),(3704,3263),(3705,3264),(3706,3265),(3707,3267),(3708,3268),(3709,3270),(3710,3271),(3711,3272),(3712,3273),(3713,3274),(3714,3275),(3715,3276),(3716,3277),(3717,3278),(3718,3279),(3719,3280),(3720,3281),(3721,3282),(3722,3283),(3723,3284),(3724,3285),(3725,3286),(3726,3287),(3727,3288),(3728,3289),(3729,3291),(3730,3292),(3731,3293),(3732,3294),(3733,3295),(3734,3296),(3735,3297),(3736,3298),(3737,3299),(3738,3301),(3739,3302),(3740,3303),(3741,3304),(3742,3305),(3743,3306),(3744,3307),(3745,3308),(3746,3309),(3747,3310),(3748,3312),(3749,3313),(3750,3314),(3751,3315),(3752,3316),(3753,3317),(3754,3318),(3755,3319),(3756,3321),(3757,3322),(3758,3323),(3759,3324),(3760,3325),(3761,3326),(3762,3327),(3763,3328),(3764,3330),(3765,3331),(3766,3332),(3767,3333),(3768,3334),(3769,3335),(3770,3337),(3771,3338),(3772,3339),(3773,3340),(3774,3341),(3775,3342),(3776,3343),(3777,3344),(3778,3345),(3779,3346),(3780,3348),(3781,3349),(3782,3350),(3783,3351),(3784,3352),(3785,3353),(3786,3354),(3787,3355),(3788,3356),(3789,3357),(3790,3358),(3791,3360),(3792,3361),(3793,3362),(3794,3363),(3795,3364),(3796,3365),(3797,3366),(3798,3367),(3799,3368),(3800,3369),(3801,3371),(3802,3372),(3803,3373),(3804,3375),(3805,3376),(3806,3378),(3807,3379),(3808,3380),(3809,3382),(3810,3383),(3811,3384),(3812,3385),(3813,3386),(3814,3387),(3815,3388),(3816,3389),(3817,3390),(3818,3392),(3819,3393),(3820,3394),(3821,3395),(3822,3396),(3823,3397),(3824,3398),(3825,3399),(3826,3400),(3827,3401),(3828,3402),(3829,3403),(3830,3404),(3831,3405),(3832,3406),(3833,3407),(3834,3408),(3835,3409),(3836,3410),(3837,3411),(3838,3412),(3839,3413),(3840,3414),(3841,3415),(3842,3416),(3843,3417),(3844,3418),(3845,3419),(3846,3420),(3847,3421),(3848,3422),(3849,3423),(3850,3424),(3851,3425),(3852,3426),(3853,3427),(3854,3428),(3855,3429),(3856,3430),(3857,3431),(3858,3432),(3859,3433),(3860,3435),(3861,3436),(3862,3437),(3863,3438),(3864,3440),(3865,3441),(3866,3442),(3867,3443),(3868,3444),(3869,3445),(3870,3446),(3871,3447),(3872,3449),(3873,3450),(3874,3451),(3875,3452),(3876,3453),(3877,3455),(3878,3456),(3879,3457),(3880,3458),(3881,3459),(3882,3460),(3883,3462),(3884,3463),(3885,3464),(3886,3465),(3887,3466),(3888,3467),(3889,3468),(3890,3469),(3891,3470),(3892,3471),(3893,3472),(3894,3473),(3895,3474),(3896,3475),(3897,3476),(3898,3477),(3899,3478),(3900,3479),(3901,3480),(3902,3481),(3903,3482),(3904,3483),(3905,3484),(3906,3485),(3907,3486),(3908,3487),(3909,3488),(3910,3489),(3911,3490),(3912,3491),(3913,3492),(3914,3493),(3915,3494),(3916,3495),(3917,3496),(3918,3497),(3919,3498),(3920,3499),(3921,3500),(3922,3501),(3923,3502),(3924,3503),(3925,3504),(3926,3505),(3927,3506),(3928,3507),(3930,3510),(3932,3511),(3933,3512),(3934,3513),(3935,3514),(3936,3515),(3937,3516),(3938,3517),(3939,3518),(3940,3519),(3941,3521),(3942,3522),(3943,3523),(3944,3526),(3945,3527),(3946,3528),(3947,3529),(3948,3530),(3949,3531),(3950,3532),(3951,3533),(3952,3534),(3953,3535),(3954,3536),(3955,3537),(3956,3538),(3957,3539),(3958,3540),(3959,3541),(3960,3542),(3961,3543),(3962,3544),(3963,3545),(3964,3546),(3965,3547),(3966,3548),(3967,3549),(3968,3550),(3969,3551),(3970,3552),(3971,3553),(3972,3554),(3973,3555),(3974,3556),(3975,3557),(3976,3558),(3977,3559),(3978,3560),(3979,3561),(3980,3562),(3981,3563),(3982,3564),(3983,3565),(3984,3566),(3985,3567),(3986,3568),(3987,3569),(3988,3570),(3989,3571),(3990,3572),(3991,3573),(3992,3574),(3993,3577),(3994,3578),(3998,3579),(4002,3580),(4006,3581),(4007,3583),(4008,3584),(4012,3585),(4016,3586),(4020,3587),(4024,3588),(4028,3589),(4029,3591),(4030,3592),(4034,3593),(4035,3595),(4036,3596),(4037,3597),(4038,3598),(4039,3599),(4040,3600),(4041,3601),(4042,3602),(4043,3603),(4046,3604),(4047,3605),(4048,3606),(4049,3607),(4052,3608),(4053,3609),(4054,3610),(4055,3611),(4056,3612),(4057,3613),(4059,3615),(4060,3616),(4061,3618),(4062,3619),(4063,3620),(4064,3621),(4065,3622),(4066,3623),(4067,3624),(4068,3625),(4069,3626),(4070,3628),(4071,3629),(4072,3630),(4073,3632),(4074,3633),(4075,3634),(4076,3635),(4078,3636),(4079,3637),(4080,3639),(4081,3640),(4082,3641),(4084,3642),(4085,3643),(4087,3645),(4088,3646),(4090,3647),(4091,3648),(4092,3649),(4093,3650),(4094,3651),(4095,3652),(4098,3653),(4099,3654),(4100,3655),(4101,3656),(4102,3658),(4104,3660),(4106,3663),(4107,3664),(4109,3667),(4110,3669),(4111,3672),(4112,3673),(4113,3674),(4114,3675),(4115,3676),(4116,3678),(4117,3682),(4118,3683),(4119,3684),(4120,3685),(4122,3686),(4123,3687),(4124,3688),(4125,3689),(4127,3690),(4128,3691),(4129,3692),(4130,3693),(4132,3694),(4136,3696),(4139,3697),(4142,3698),(4144,3703),(4145,3704),(4146,3705),(4147,3706),(4148,3707),(4149,3708),(4150,3710),(4151,3711),(4152,3712),(4154,3713),(4155,3715),(4157,3717),(4158,3718),(4159,3719),(4161,3720),(4162,3723),(4163,3724),(4164,3725),(4165,3726),(4166,3729),(4167,3730),(4169,3732),(4170,3733),(4171,3734),(4172,3736),(4173,3737),(4174,3738),(4175,3739),(4176,3740),(4177,3741),(4178,3743),(4179,3744),(4180,3747),(4181,3748),(4182,3749),(4183,3750),(4184,3751),(4185,3752),(4186,3753),(4187,3754),(4188,3756),(4189,3759),(4190,3760),(4191,3761),(4192,3762),(4193,3763),(4195,3764),(4196,3765),(4197,3767),(4198,3769),(4199,3770),(4200,3771),(4201,3772),(4202,3773),(4203,3774),(4204,3775),(4206,3776),(4209,3777),(4210,3779),(4211,3781),(4212,3782),(4213,3783),(4214,3784),(4216,3785),(4219,3786),(4220,3788),(4221,3790),(4223,3792),(4224,3793),(4225,3796),(4229,3797),(4234,3798),(4241,3799),(4247,3800),(4251,3801),(4255,3802),(4260,3803),(4266,3804),(4268,3805)]
if __name__ == '__main__':
    _run_main(main, 2)
