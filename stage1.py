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

__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_cstr','_fmt_c','_printf','_fprintf','_exit','_run_main']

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
n_glb = 0
fn_name = 0
fn_ret = 0
n_fn = 0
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while 1:
        if (pool[(a + i)] != pool[(b + i)]):
            return 0
        if (pool[(a + i)] == 0):
            return 1
        i += 1
    return 0

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ebuf[epos] = c
    epos += 1

def eend():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ebuf[epos] = 0
    epos += 1

def ecopy(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (ebuf[(off + i)] != 0):
        ebuf[epos] = ebuf[(off + i)]
        epos += 1
        i += 1

def epool(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (pool[(off + i)] != 0):
        ebuf[epos] = pool[(off + i)]
        epos += 1
        i += 1

def e_int(v):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (v < 0):
        ech(45)
        v = (-v)
    if (v >= 10):
        e_int(_cdiv(v, 10))
    ech((48 + (_cmod(v, 10))))

def e_s2(c0, c1):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ech(c0)
    if c1:
        ech(c1)

def e_s4(c0, c1, c2, c3):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    ech(c0)
    if c1:
        ech(c1)
    if c2:
        ech(c2)
    if c3:
        ech(c3)

def e_s6(c0, c1, c2, c3, c4, c5):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (ebuf[(off + i)] != 0):
        _putchar(ebuf[(off + i)])
        i += 1

def print_pool(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (pool[(off + i)] != 0):
        _putchar(pool[(off + i)])
        i += 1

def is_py_kw(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_ext):
        if pool_eq(ext_name[i], name_off):
            return i
        i += 1
    return (-1)

def nl():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    _putchar(10)
    out_line += 1

def rec_line(c_ln):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((n_lmap < 32760) and ((1 if ((n_lmap == 0) or (lmap_c[(n_lmap - 1)] != c_ln)) else 0))) else 0):
        lmap_py[n_lmap] = (out_line + 1)
        lmap_c[n_lmap] = c_ln
        n_lmap += 1

def err_str(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = off
    while (pool[i] != 0):
        _fprintf(stderr, "%c", pool[i])
        i += 1

def err_loc():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    err_str(cur_file)
    _fprintf(stderr, ":%d: error: ", src_line)

def err_tok_name(t):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (find_ext(name_off) >= 0):
        return
    ext_name[n_ext] = name_off
    ext_mod[n_ext] = mod_off
    ext_ptr[n_ext] = is_ptr
    ext_bt[n_ext] = bt
    n_ext += 1

def ensure_mod_import(mod_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((find_loc(off) < 0) and (find_glb(off) < 0)) else 0):
        ei = find_ext(off)
        if (ei >= 0):
            print_pool(ext_mod[ei])
            _putchar(46)
    if is_py_kw(off):
        _printf("v_")
    print_pool(off)

def emit_indent():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < indent):
        _printf("    ")
        i += 1

def e_py_string():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 97) and (c <= 122)) else 0):
        return 1
    if (1 if ((c >= 65) and (c <= 90)) else 0):
        return 1
    if (c == 95):
        return 1
    return 0

def is_digit(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return 1
    return 0

def is_hex(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return 1
    if (1 if ((c >= 97) and (c <= 102)) else 0):
        return 1
    if (1 if ((c >= 65) and (c <= 70)) else 0):
        return 1
    return 0

def hex_val(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return (c - 48)
    if (1 if ((c >= 97) and (c <= 102)) else 0):
        return ((c - 97) + 10)
    return ((c - 65) + 10)

def parse_esc():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_mac):
        if pool_eq(mac_name[i], name_off):
            return i
        i += 1
    return (-1)

def is_mac_def(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = find_mac(name_off)
    if (1 if ((i >= 0) and mac_def[i]) else 0):
        return 1
    return 0

def def_mac(name_off, val):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = find_mac(name_off)
    if (i >= 0):
        mac_def[i] = 0

def pp_skip_hspace():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    while (1 if ((src_pos < src_len) and ((1 if ((src[src_pos] == 32) or (src[src_pos] == 9)) else 0))) else 0):
        src_pos += 1

def pp_skip_line():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    while (1 if ((src_pos < src_len) and (src[src_pos] != 10)) else 0):
        src_pos += 1
    if (src_pos < src_len):
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    start = pool_len
    while (1 if ((src_pos < src_len) and ((1 if (is_alpha(src[src_pos]) or is_digit(src[src_pos])) else 0))) else 0):
        pool[pool_len] = src[src_pos]
        pool_len += 1
        src_pos += 1
    pool[pool_len] = 0
    pool_len += 1
    return start

def pp_read_atom():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
                fname = _cast(_malloc(256, 583), 'B')
                fl = 0
                while (1 if ((1 if ((src_pos < src_len) and (src[src_pos] != 34)) else 0) and (fl < 250)) else 0):
                    fname[fl] = src[src_pos]
                    fl += 1
                    src_pos += 1
                fname[fl] = 0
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
                fp = _cast(___fopen_r(fname), _I32)
                _free(fname, 622)
                if (fp != 0):
                    hbuf = _cast(_malloc((65536 * 4), 624), _I32)
                    hlen = 0
                    while (hlen < 65530):
                        ch = ___fgetc(fp)
                        if (ch < 0):
                            break
                        hbuf[hlen] = ch
                        hlen += 1
                    ___fclose(fp)
                    if (out_mode == 0):
                        rem = (src_len - src_pos)
                        if (((src_len + hlen) + 2) < 250000):
                            _memmove(_padd(_padd(_padd(src, src_pos), hlen), 1), _padd(src, src_pos), (rem * 4))
                            _memcpy(_padd(src, src_pos), hbuf, (hlen * 4))
                            src[(src_pos + hlen)] = 10
                            src_len = ((src_len + hlen) + 1)
                    else:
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
                    _free(hbuf, 657)
                return
    pp_skip_line()

def is_mem_fn(a):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if pool_eq_lit(a, 109, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 99, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 102, 114, 101, 101, 0, 0, 0, 0):
        return 1
    return 0

def is_bitwidth(a):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((t == 10) or (t == 11)) else 0):
        return 1
    if (1 if ((t >= 130) and (t <= 133)) else 0):
        return 1
    if (1 if ((1 if ((t == 136) or (t == 137)) else 0) or (t == 138)) else 0):
        return 1
    return 0

def bt_size(bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((bt == 2) or (bt == 3)) else 0):
        return 1
    if (1 if ((bt == 4) or (bt == 5)) else 0):
        return 2
    return 4

def parse_base_type():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    if (1 if ((1 if ((pk == 0) and (arr_n == 0)) else 0) and ((1 if ((1 if ((bt == 3) or (bt == 5)) else 0) or (bt == 6)) else 0))) else 0):
        err_loc()
        _fprintf(stderr, "unsigned scalar '")
        err_str(name)
        _fprintf(stderr, "' is not supported; use unsigned pointer/array or explicit cast\n")
        err_count += 1

def e_fmt_tok(bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = (n_loc - 1)
    while (i >= 0):
        if pool_eq(loc_name[i], name_off):
            return i
        i -= 1
    return (-1)

def find_glb(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = (n_glb - 1)
    while (i >= 0):
        if pool_eq(glb_name[i], name_off):
            return i
        i -= 1
    return (-1)

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    loc_name[n_loc] = name_off
    loc_ptr[n_loc] = is_ptr
    loc_bt[n_loc] = bt
    loc_arr[n_loc] = arr_n
    loc_esc[n_loc] = is_esc
    n_loc += 1

def is_esc_name(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_esc):
        if pool_eq(esc_name[i], name_off):
            return 1
        i += 1
    return 0

def is_loc_esc(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    idx = find_loc(name_off)
    if (idx >= 0):
        return loc_esc[idx]
    return 0

def get_sym_bt(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    idx = find_loc(name_off)
    if (idx >= 0):
        return loc_arr[idx]
    idx = find_glb(name_off)
    if (idx >= 0):
        return glb_arr[idx]
    return 0

def scan_fn_body():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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

def reg_fn(name_off, ret_kind):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    i = 0
    while (i < n_fn):
        if pool_eq(fn_name[i], name_off):
            fn_ret[i] = ret_kind
            return
        i += 1
    fn_name[n_fn] = name_off
    fn_ret[n_fn] = ret_kind
    n_fn += 1

def get_fn_ret(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
            next_tok()
            args = _cast(_malloc((32 * 4), 1223), _I32)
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
                _free(args, 1244)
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
            _free(args, 1270)
            expr_is_ptr = get_fn_ret(name)
            expr_is_u32 = 0
            expr_sz = (8 if expr_is_ptr else 4)
            return s
        if (1 if ((tok == 28) or (tok == 29)) else 0):
            is_inc = ((tok == 28))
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_bitor()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (tok == 24):
        next_tok()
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    a = parse_and()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    while (tok == 25):
        next_tok()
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    c = parse_or()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    if (tok == 63):
        next_tok()
        tv = parse_expr()
        tp = expr_is_ptr
        tu = expr_is_u32
        tsz = expr_sz
        expect(58)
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    return parse_assign()

def emit_expr_stmt_body():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    epos = 0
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
            cond_off = parse_expr()
        expect(59)
        cond_save = _cast(_malloc((1024 * 4), 2577), _I32)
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
        _free(cond_save, 2665)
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    while (tok != 0):
        is_ext = 0
        if (tok == 135):
            is_ext = 1
            next_tok()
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
            reg_fn(name, is_ptr)
            next_tok()
            pnames = _cast(_malloc((32 * 4), 2761), _I32)
            pptr = _cast(_malloc((32 * 4), 2762), _I32)
            pbt_arr = _cast(_malloc((32 * 4), 2763), _I32)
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
                    _printf("from ")
                    print_pool(in_hdr_mod)
                    _printf(" import ")
                    print_py_ident(name)
                    nl()
                _free(pnames, 2795)
                _free(pptr, 2796)
                _free(pbt_arr, 2797)
                continue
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
            _free(pnames, 2843)
            _free(pptr, 2844)
            _free(pbt_arr, 2845)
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
                add_ext(name, in_hdr_mod, is_ptr, bt)
            elif (0 if is_ext else 1):
                glb_name[n_glb] = name
                glb_ptr[n_glb] = is_ptr
                glb_bt[n_glb] = bt
                glb_arr[n_glb] = arr_n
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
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
    _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_cstr','_fmt_c','_printf','_fprintf','_exit','_run_main']\n\n")

def main(argc, argv):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, n_glb, fn_name, fn_ret, n_fn, esc_name, n_esc, fn_has_stack, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, indent, for_id, expr_is_ptr, expr_is_u32, expr_sz, in_sizeof, opt_trap
    out_mode = 0
    main_nparams = 0
    in_hdr_mod = (-1)
    self_mod = (-1)
    err_count = 0
    in_sizeof = 0
    opt_trap = 0
    arg_src_idx = (-1)
    arg_file_idx = (-1)
    arg_mod_idx = (-1)
    ai = 1
    while (ai < argc):
        if (1 if ((argv[ai][0] == 45) and (argv[ai][1] == 45)) else 0):
            if (argv[ai][2] == 101):
                emit_runtime()
                return 0
            elif (argv[ai][2] == 109):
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
        else:
            arg_file_idx = ai
        ai += 1
    src = _cast(_malloc((250000 * 4), 3290), _I32)
    pool = _cast(_malloc((250000 * 4), 3291), _I32)
    ebuf = _cast(_malloc((250000 * 4), 3292), _I32)
    str_buf = _cast(_malloc((16384 * 4), 3293), _I32)
    loc_name = _cast(_malloc((512 * 4), 3294), _I32)
    loc_ptr = _cast(_malloc((512 * 4), 3295), _I32)
    loc_bt = _cast(_malloc((512 * 4), 3296), _I32)
    loc_arr = _cast(_malloc((512 * 4), 3297), _I32)
    loc_esc = _cast(_malloc((512 * 4), 3298), _I32)
    glb_name = _cast(_malloc((512 * 4), 3299), _I32)
    glb_ptr = _cast(_malloc((512 * 4), 3300), _I32)
    glb_bt = _cast(_malloc((512 * 4), 3301), _I32)
    glb_arr = _cast(_malloc((512 * 4), 3302), _I32)
    fn_name = _cast(_malloc((512 * 4), 3303), _I32)
    fn_ret = _cast(_malloc((512 * 4), 3304), _I32)
    esc_name = _cast(_malloc((128 * 4), 3305), _I32)
    n_esc = 0
    mac_name = _cast(_malloc((256 * 4), 3307), _I32)
    mac_val = _cast(_malloc((256 * 4), 3308), _I32)
    mac_def = _cast(_malloc((256 * 4), 3309), _I32)
    n_mac = 0
    pp_active = _cast(_malloc((64 * 4), 3311), _I32)
    pp_sp = 0
    ext_name = _cast(_malloc((256 * 4), 3313), _I32)
    ext_mod = _cast(_malloc((256 * 4), 3314), _I32)
    ext_ptr = _cast(_malloc((256 * 4), 3315), _I32)
    ext_bt = _cast(_malloc((256 * 4), 3316), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc((64 * 4), 3318), _I32)
    n_imp = 0
    lmap_py = _cast(_malloc((32768 * 4), 3320), _I32)
    lmap_c = _cast(_malloc((32768 * 4), 3321), _I32)
    n_lmap = 0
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
    def_mac(m2, 810)
    m3 = pool_len
    pool[((pool_len := pool_len + 1) - 1)] = 69
    pool[((pool_len := pool_len + 1) - 1)] = 79
    pool[((pool_len := pool_len + 1) - 1)] = 70
    pool[((pool_len := pool_len + 1) - 1)] = 0
    def_mac(m3, (-1))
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
    if (err_count == 0):
        _printf("_LMAP = [")
        li = 0
        while (li < n_lmap):
            if (li > 0):
                _putchar(44)
            _printf("(%d,%d)", lmap_py[li], lmap_c[li])
            li += 1
        _printf("]\n")
        if (out_mode != 1):
            _printf("if __name__ == '__main__':\n")
            _printf("    _run_main(main, %d)\n", main_nparams)
    _free(src, 3430)
    _free(pool, 3430)
    _free(ebuf, 3430)
    _free(str_buf, 3430)
    _free(loc_name, 3431)
    _free(loc_ptr, 3431)
    _free(loc_bt, 3431)
    _free(loc_arr, 3431)
    _free(loc_esc, 3431)
    _free(glb_name, 3432)
    _free(glb_ptr, 3432)
    _free(glb_bt, 3432)
    _free(glb_arr, 3432)
    _free(fn_name, 3433)
    _free(fn_ret, 3433)
    _free(esc_name, 3433)
    _free(mac_name, 3434)
    _free(mac_val, 3434)
    _free(mac_def, 3434)
    _free(pp_active, 3434)
    _free(ext_name, 3435)
    _free(ext_mod, 3435)
    _free(ext_ptr, 3435)
    _free(ext_bt, 3435)
    _free(imp_mod, 3435)
    _free(lmap_py, 3436)
    _free(lmap_c, 3436)
    if (err_count > 0):
        return 1
    return 0

_LMAP = [(63,125),(65,126),(66,127),(67,128),(69,129),(71,130),(72,132),(74,135),(76,136),(78,137),(80,138),(82,139),(84,140),(86,141),(88,142),(90,143),(92,144),(94,145),(96,146),(98,147),(100,148),(102,149),(104,150),(106,151),(108,152),(110,153),(112,156),(114,157),(115,158),(117,161),(119,162),(120,163),(122,166),(124,167),(125,168),(126,169),(127,170),(128,171),(130,175),(132,176),(133,177),(134,178),(135,179),(136,180),(138,184),(140,185),(141,186),(142,187),(143,189),(145,190),(147,193),(149,194),(150,195),(153,198),(155,199),(156,200),(158,201),(160,202),(163,205),(165,206),(166,207),(168,208),(170,209),(172,210),(174,211),(177,214),(179,215),(180,216),(181,217),(182,218),(184,222),(186,223),(187,224),(188,225),(189,226),(191,230),(193,231),(195,232),(197,233),(199,234),(201,235),(203,236),(205,237),(207,238),(209,239),(211,240),(213,241),(215,242),(217,243),(219,244),(221,245),(223,246),(225,247),(227,248),(229,249),(231,250),(233,251),(235,252),(237,258),(239,259),(240,260),(241,261),(243,262),(244,264),(246,267),(248,268),(249,269),(251,272),(253,273),(254,274),(255,275),(256,276),(258,280),(260,281),(261,282),(262,283),(263,284),(265,288),(267,289),(268,290),(270,293),(272,294),(274,295),(276,296),(278,297),(282,298),(284,299),(286,300),(288,301),(290,302),(292,303),(294,304),(296,305),(298,306),(300,307),(302,308),(304,309),(306,310),(308,311),(310,312),(312,313),(314,314),(316,315),(318,316),(321,317),(323,320),(325,321),(327,322),(328,323),(329,324),(330,325),(331,326),(333,329),(335,330),(336,331),(337,332),(339,333),(340,335),(341,336),(342,337),(343,338),(344,339),(346,342),(348,343),(349,344),(350,345),(351,346),(352,347),(353,350),(354,351),(355,352),(356,354),(358,357),(360,358),(361,359),(362,360),(363,361),(364,362),(365,365),(367,366),(369,369),(371,370),(372,371),(373,372),(374,373),(376,377),(378,378),(379,379),(380,380),(381,381),(382,382),(385,383),(388,384),(391,385),(396,386),(399,387),(403,388),(404,389),(405,391),(407,395),(409,396),(411,397),(413,398),(415,399),(417,402),(419,403),(421,404),(423,407),(425,408),(427,409),(429,410),(431,411),(433,414),(435,415),(437,416),(439,417),(441,420),(443,421),(444,422),(445,423),(447,424),(449,425),(451,426),(453,427),(455,431),(457,432),(458,433),(459,434),(461,435),(462,437),(464,440),(466,441),(467,442),(469,443),(471,446),(473,447),(474,448),(475,449),(476,450),(477,451),(478,453),(479,454),(480,455),(481,456),(483,459),(485,460),(486,461),(489,464),(491,465),(494,468),(496,469),(498,470),(499,471),(500,472),(502,476),(504,477),(505,478),(506,479),(507,480),(508,481),(509,483),(510,484),(511,485),(513,488),(515,489),(516,490),(518,491),(519,492),(523,493),(524,494),(525,495),(526,496),(527,497),(528,498),(529,499),(531,502),(532,503),(533,504),(534,507),(535,509),(536,510),(537,511),(538,512),(539,513),(541,514),(542,516),(544,519),(546,520),(547,521),(548,522),(550,523),(551,524),(552,525),(554,526),(557,527),(560,528),(563,529),(566,530),(569,531),(572,532),(574,535),(576,536),(577,537),(578,538),(579,539),(580,540),(581,541),(582,542),(583,543),(584,544),(585,545),(586,546),(587,547),(588,548),(589,549),(590,550),(591,551),(592,552),(593,553),(594,554),(595,555),(596,556),(597,557),(598,559),(599,560),(601,561),(602,562),(603,563),(604,564),(605,565),(606,566),(607,567),(608,568),(609,570),(610,572),(611,573),(612,574),(613,575),(614,576),(615,578),(616,579),(617,580),(618,581),(619,582),(620,583),(621,584),(622,585),(623,586),(624,587),(625,588),(626,590),(627,591),(629,592),(630,595),(631,596),(632,597),(633,598),(635,599),(636,601),(637,602),(638,603),(639,604),(640,605),(641,606),(642,608),(643,609),(644,611),(645,612),(646,613),(647,614),(648,615),(649,616),(650,618),(651,619),(652,621),(653,622),(654,623),(655,624),(656,625),(657,626),(658,627),(659,628),(661,629),(662,630),(663,632),(664,633),(665,635),(666,636),(667,637),(668,638),(669,639),(670,640),(672,644),(676,645),(679,646),(681,647),(683,648),(687,649),(689,650),(690,651),(691,652),(695,653),(698,654),(700,655),(702,657),(703,659),(704,663),(706,666),(708,667),(710,668),(712,669),(714,670),(716,673),(718,674),(720,675),(722,676),(724,677),(726,678),(728,681),(730,682),(731,683),(732,684),(734,685),(735,687),(736,688),(737,689),(738,691),(739,692),(740,693),(741,695),(742,696),(743,697),(744,699),(745,700),(747,701),(748,703),(749,704),(750,705),(751,706),(753,707),(754,709),(756,710),(757,712),(758,715),(759,718),(760,719),(761,720),(762,721),(763,722),(764,723),(765,724),(766,725),(767,726),(768,727),(770,728),(772,731),(773,732),(774,733),(776,734),(777,737),(778,738),(779,739),(780,740),(781,741),(784,742),(785,743),(786,745),(787,746),(788,747),(789,748),(790,750),(791,751),(792,752),(793,753),(794,754),(795,758),(796,759),(797,760),(798,761),(799,762),(800,763),(802,765),(803,766),(804,768),(806,769),(807,770),(808,771),(809,772),(810,773),(811,777),(812,778),(813,779),(814,780),(815,781),(816,782),(817,783),(818,784),(820,786),(821,787),(822,789),(823,790),(824,792),(826,793),(827,794),(828,798),(829,799),(830,800),(831,801),(832,802),(833,803),(834,805),(835,806),(836,807),(837,809),(840,810),(843,811),(846,812),(849,813),(852,814),(855,815),(858,816),(861,817),(864,818),(867,819),(870,820),(873,821),(876,822),(879,823),(882,824),(885,825),(888,826),(891,827),(892,828),(893,829),(894,830),(895,831),(896,832),(897,833),(898,835),(899,836),(900,840),(901,841),(903,842),(907,843),(911,844),(915,845),(919,846),(923,847),(927,848),(928,849),(930,850),(934,851),(938,852),(942,853),(946,854),(950,855),(954,856),(958,857),(962,858),(966,859),(970,860),(974,862),(975,863),(977,866),(979,867),(980,868),(981,869),(982,870),(983,871),(984,872),(985,873),(986,874),(987,876),(989,881),(991,882),(993,883),(995,884),(997,885),(999,888),(1001,889),(1003,890),(1005,891),(1007,894),(1009,895),(1010,896),(1011,897),(1012,898),(1013,899),(1015,900),(1017,901),(1019,902),(1021,903),(1023,904),(1024,906),(1025,907),(1026,908),(1027,909),(1028,911),(1030,912),(1032,913),(1034,914),(1036,917),(1038,918),(1039,919),(1040,920),(1041,921),(1042,922),(1043,923),(1045,927),(1047,928),(1051,929),(1055,930),(1059,931),(1063,932),(1066,933),(1068,936),(1070,937),(1072,938),(1074,939),(1076,940),(1078,941),(1081,942),(1083,946),(1085,947),(1086,948),(1087,949),(1089,950),(1090,952),(1092,955),(1094,956),(1095,957),(1096,958),(1098,959),(1099,961),(1101,964),(1103,965),(1104,966),(1105,967),(1106,968),(1107,969),(1108,970),(1110,973),(1112,974),(1113,975),(1114,976),(1116,977),(1117,979),(1119,982),(1121,983),(1122,984),(1124,985),(1126,988),(1128,989),(1129,990),(1131,991),(1132,992),(1134,993),(1135,994),(1137,995),(1139,998),(1141,999),(1142,1000),(1144,1001),(1145,1002),(1147,1003),(1149,1006),(1151,1007),(1152,1008),(1153,1009),(1154,1010),(1155,1011),(1156,1012),(1157,1013),(1158,1014),(1159,1015),(1162,1016),(1163,1017),(1164,1018),(1166,1019),(1167,1021),(1168,1022),(1169,1023),(1171,1024),(1173,1025),(1174,1027),(1175,1028),(1176,1029),(1177,1030),(1178,1031),(1181,1032),(1182,1034),(1184,1035),(1185,1036),(1186,1038),(1192,1039),(1198,1040),(1199,1041),(1203,1043),(1204,1044),(1206,1045),(1209,1047),(1210,1048),(1211,1049),(1214,1051),(1215,1052),(1217,1053),(1218,1054),(1219,1055),(1221,1056),(1222,1057),(1223,1058),(1224,1059),(1225,1061),(1226,1062),(1227,1063),(1229,1064),(1230,1065),(1231,1066),(1232,1067),(1233,1070),(1234,1071),(1235,1074),(1236,1075),(1237,1077),(1238,1078),(1239,1079),(1240,1080),(1241,1082),(1242,1083),(1243,1091),(1244,1093),(1245,1094),(1246,1095),(1247,1097),(1248,1098),(1250,1102),(1252,1103),(1253,1104),(1254,1105),(1255,1106),(1256,1107),(1257,1109),(1258,1111),(1259,1112),(1260,1113),(1262,1116),(1264,1117),(1266,1118),(1268,1119),(1270,1120),(1272,1121),(1274,1122),(1276,1123),(1277,1124),(1278,1125),(1280,1126),(1281,1128),(1283,1131),(1285,1132),(1286,1133),(1288,1134),(1289,1135),(1291,1136),(1292,1137),(1294,1138),(1296,1141),(1298,1142),(1300,1143),(1302,1144),(1304,1145),(1306,1146),(1308,1147),(1310,1148),(1312,1149),(1314,1150),(1316,1151),(1318,1152),(1320,1153),(1322,1154),(1324,1155),(1326,1156),(1328,1157),(1330,1162),(1332,1163),(1333,1164),(1334,1165),(1337,1166),(1338,1167),(1339,1168),(1340,1169),(1341,1170),(1342,1171),(1343,1172),(1344,1174),(1345,1175),(1346,1176),(1347,1177),(1348,1178),(1349,1179),(1350,1180),(1351,1181),(1352,1182),(1353,1184),(1354,1185),(1355,1186),(1356,1187),(1357,1188),(1358,1189),(1359,1190),(1360,1191),(1361,1192),(1362,1193),(1363,1194),(1364,1195),(1365,1196),(1366,1197),(1367,1198),(1368,1199),(1369,1200),(1370,1201),(1371,1202),(1372,1203),(1373,1204),(1374,1205),(1375,1206),(1376,1207),(1377,1208),(1378,1209),(1379,1211),(1380,1212),(1381,1213),(1382,1214),(1383,1216),(1384,1217),(1385,1218),(1386,1221),(1387,1222),(1388,1223),(1389,1224),(1390,1225),(1391,1226),(1392,1227),(1393,1228),(1394,1229),(1397,1230),(1398,1233),(1399,1234),(1400,1235),(1401,1236),(1403,1237),(1404,1238),(1405,1239),(1406,1240),(1407,1241),(1408,1242),(1409,1243),(1410,1244),(1411,1245),(1412,1246),(1413,1247),(1414,1248),(1415,1250),(1416,1251),(1417,1252),(1418,1253),(1420,1255),(1421,1257),(1422,1258),(1423,1259),(1424,1260),(1427,1261),(1428,1262),(1429,1264),(1430,1265),(1433,1266),(1434,1268),(1435,1269),(1436,1270),(1437,1271),(1438,1272),(1439,1273),(1440,1274),(1441,1278),(1442,1279),(1443,1280),(1444,1281),(1445,1282),(1446,1283),(1447,1284),(1448,1285),(1449,1286),(1450,1287),(1451,1288),(1454,1289),(1456,1290),(1457,1291),(1458,1292),(1460,1293),(1461,1294),(1462,1295),(1464,1296),(1465,1297),(1468,1298),(1469,1299),(1472,1300),(1474,1302),(1476,1303),(1477,1304),(1478,1305),(1479,1306),(1482,1307),(1483,1308),(1486,1309),(1487,1311),(1488,1312),(1489,1313),(1490,1314),(1491,1315),(1492,1319),(1493,1320),(1494,1321),(1495,1322),(1496,1323),(1497,1324),(1498,1325),(1499,1326),(1500,1327),(1501,1328),(1502,1329),(1503,1331),(1504,1332),(1505,1333),(1506,1334),(1507,1335),(1508,1336),(1509,1337),(1511,1338),(1512,1339),(1514,1340),(1517,1341),(1519,1342),(1520,1343),(1521,1344),(1522,1345),(1523,1346),(1524,1347),(1525,1349),(1526,1350),(1527,1351),(1528,1352),(1529,1353),(1530,1354),(1531,1355),(1532,1357),(1533,1358),(1534,1359),(1535,1360),(1536,1364),(1537,1365),(1538,1366),(1539,1367),(1543,1369),(1544,1371),(1545,1372),(1546,1373),(1547,1374),(1548,1375),(1549,1376),(1550,1377),(1552,1378),(1555,1379),(1556,1380),(1557,1383),(1558,1384),(1559,1385),(1560,1386),(1561,1387),(1562,1388),(1564,1391),(1566,1392),(1567,1393),(1568,1394),(1569,1395),(1570,1396),(1571,1397),(1572,1398),(1573,1399),(1574,1400),(1575,1401),(1576,1402),(1577,1403),(1578,1404),(1579,1405),(1584,1406),(1585,1407),(1588,1408),(1590,1410),(1591,1411),(1592,1412),(1593,1413),(1594,1414),(1595,1415),(1596,1416),(1597,1417),(1598,1418),(1599,1419),(1600,1420),(1601,1421),(1603,1424),(1604,1425),(1605,1426),(1606,1427),(1607,1428),(1608,1429),(1609,1431),(1610,1432),(1611,1433),(1612,1434),(1613,1435),(1614,1436),(1615,1437),(1616,1439),(1617,1440),(1618,1441),(1619,1442),(1620,1443),(1621,1444),(1622,1445),(1623,1446),(1624,1447),(1629,1448),(1630,1449),(1631,1450),(1632,1451),(1633,1452),(1634,1453),(1635,1454),(1636,1455),(1638,1456),(1639,1457),(1641,1459),(1642,1461),(1643,1462),(1644,1463),(1645,1464),(1646,1465),(1647,1467),(1648,1468),(1654,1469),(1656,1470),(1657,1471),(1663,1472),(1665,1473),(1666,1474),(1671,1475),(1673,1476),(1674,1477),(1681,1478),(1683,1479),(1684,1480),(1688,1481),(1690,1482),(1691,1483),(1695,1484),(1698,1486),(1699,1487),(1701,1489),(1702,1490),(1703,1491),(1704,1493),(1705,1494),(1706,1495),(1707,1496),(1708,1498),(1709,1499),(1710,1500),(1711,1501),(1712,1502),(1713,1503),(1714,1504),(1715,1505),(1716,1506),(1717,1507),(1718,1508),(1719,1509),(1720,1510),(1722,1511),(1723,1512),(1724,1513),(1725,1514),(1726,1515),(1728,1516),(1729,1517),(1730,1518),(1731,1520),(1732,1521),(1733,1522),(1734,1523),(1735,1524),(1736,1525),(1737,1526),(1738,1528),(1739,1529),(1740,1530),(1741,1531),(1742,1532),(1743,1533),(1744,1535),(1745,1536),(1746,1537),(1747,1539),(1748,1540),(1749,1541),(1750,1542),(1751,1543),(1752,1544),(1753,1545),(1758,1546),(1759,1547),(1765,1549),(1769,1551),(1770,1552),(1771,1553),(1772,1554),(1773,1555),(1774,1557),(1775,1558),(1776,1559),(1777,1561),(1778,1562),(1779,1563),(1780,1564),(1781,1565),(1782,1566),(1783,1567),(1784,1568),(1786,1569),(1787,1570),(1788,1571),(1789,1572),(1790,1573),(1791,1575),(1792,1576),(1793,1577),(1794,1578),(1795,1579),(1796,1580),(1797,1581),(1803,1583),(1807,1585),(1808,1586),(1809,1587),(1810,1588),(1811,1589),(1812,1591),(1813,1592),(1814,1593),(1815,1594),(1816,1595),(1817,1596),(1818,1597),(1819,1598),(1820,1599),(1821,1600),(1822,1601),(1823,1602),(1824,1603),(1825,1605),(1826,1606),(1827,1607),(1828,1608),(1829,1609),(1830,1610),(1831,1611),(1832,1612),(1833,1613),(1834,1614),(1835,1615),(1836,1616),(1837,1617),(1840,1618),(1841,1619),(1845,1620),(1846,1621),(1847,1622),(1848,1623),(1849,1624),(1850,1625),(1851,1626),(1853,1627),(1854,1628),(1857,1629),(1858,1630),(1861,1632),(1862,1633),(1863,1634),(1864,1635),(1865,1636),(1868,1637),(1869,1638),(1870,1640),(1871,1641),(1872,1642),(1873,1643),(1874,1644),(1875,1646),(1877,1649),(1879,1650),(1880,1651),(1881,1652),(1882,1653),(1883,1654),(1884,1655),(1885,1656),(1886,1657),(1887,1658),(1888,1659),(1889,1660),(1890,1661),(1891,1662),(1894,1663),(1898,1664),(1899,1665),(1900,1666),(1901,1667),(1902,1668),(1903,1669),(1904,1670),(1907,1671),(1908,1672),(1914,1673),(1915,1674),(1917,1675),(1923,1676),(1924,1677),(1925,1678),(1928,1680),(1929,1681),(1935,1682),(1936,1683),(1938,1684),(1944,1685),(1945,1686),(1946,1688),(1947,1689),(1948,1690),(1949,1691),(1950,1692),(1951,1694),(1952,1695),(1953,1696),(1954,1697),(1956,1700),(1958,1701),(1959,1702),(1960,1703),(1961,1704),(1962,1705),(1963,1706),(1964,1707),(1965,1708),(1966,1709),(1967,1710),(1968,1711),(1969,1712),(1970,1713),(1971,1714),(1972,1715),(1974,1716),(1980,1717),(1981,1718),(1982,1719),(1983,1720),(1984,1721),(1985,1722),(1987,1724),(1988,1725),(1991,1726),(1995,1727),(1996,1728),(1997,1729),(2000,1730),(2001,1731),(2002,1732),(2003,1733),(2004,1734),(2005,1735),(2006,1736),(2007,1739),(2008,1740),(2009,1741),(2010,1742),(2012,1745),(2014,1746),(2015,1747),(2016,1748),(2017,1749),(2018,1750),(2019,1751),(2020,1752),(2021,1753),(2022,1754),(2023,1755),(2024,1756),(2027,1757),(2028,1758),(2029,1759),(2030,1760),(2032,1761),(2033,1762),(2035,1764),(2036,1765),(2039,1767),(2040,1769),(2041,1770),(2044,1771),(2045,1772),(2046,1773),(2047,1775),(2048,1776),(2049,1777),(2050,1778),(2051,1780),(2052,1781),(2053,1782),(2054,1783),(2056,1786),(2058,1787),(2059,1788),(2060,1789),(2061,1790),(2062,1791),(2063,1792),(2064,1793),(2065,1794),(2066,1795),(2067,1796),(2068,1797),(2069,1798),(2070,1799),(2071,1801),(2072,1802),(2073,1803),(2074,1804),(2076,1805),(2078,1806),(2081,1807),(2082,1808),(2083,1809),(2084,1810),(2085,1811),(2086,1812),(2087,1813),(2088,1814),(2089,1816),(2090,1817),(2091,1818),(2092,1819),(2094,1822),(2096,1823),(2097,1824),(2098,1825),(2099,1826),(2100,1827),(2101,1828),(2102,1829),(2103,1830),(2104,1831),(2105,1832),(2106,1833),(2107,1834),(2108,1835),(2109,1837),(2110,1838),(2111,1839),(2112,1840),(2115,1841),(2116,1842),(2117,1843),(2118,1844),(2119,1845),(2120,1846),(2121,1847),(2122,1848),(2123,1850),(2124,1851),(2125,1852),(2126,1853),(2128,1856),(2130,1857),(2131,1858),(2132,1859),(2133,1860),(2134,1861),(2135,1862),(2136,1863),(2137,1864),(2138,1865),(2139,1866),(2140,1867),(2141,1868),(2147,1869),(2148,1870),(2149,1871),(2155,1872),(2156,1873),(2157,1874),(2158,1875),(2159,1876),(2160,1877),(2161,1878),(2162,1880),(2163,1881),(2164,1882),(2165,1883),(2167,1886),(2169,1887),(2170,1888),(2171,1889),(2172,1890),(2173,1891),(2174,1892),(2175,1893),(2176,1894),(2177,1895),(2178,1896),(2179,1897),(2180,1898),(2186,1899),(2187,1900),(2188,1901),(2194,1902),(2195,1903),(2196,1904),(2197,1905),(2198,1906),(2199,1907),(2200,1908),(2201,1910),(2202,1911),(2203,1912),(2204,1913),(2206,1916),(2208,1917),(2209,1918),(2210,1919),(2211,1920),(2212,1921),(2213,1922),(2214,1923),(2215,1924),(2216,1925),(2217,1926),(2218,1927),(2219,1928),(2225,1929),(2226,1930),(2227,1931),(2233,1932),(2234,1933),(2235,1934),(2236,1935),(2237,1936),(2238,1937),(2239,1938),(2240,1940),(2241,1941),(2242,1942),(2243,1943),(2245,1946),(2247,1947),(2248,1948),(2249,1949),(2250,1950),(2251,1951),(2252,1952),(2253,1953),(2254,1954),(2255,1955),(2256,1956),(2257,1957),(2258,1958),(2259,1959),(2260,1960),(2261,1961),(2262,1962),(2264,1963),(2265,1964),(2266,1965),(2267,1966),(2268,1967),(2269,1969),(2270,1970),(2271,1971),(2272,1972),(2274,1975),(2276,1976),(2277,1977),(2278,1978),(2279,1979),(2280,1980),(2281,1981),(2282,1982),(2283,1983),(2284,1984),(2285,1985),(2286,1986),(2287,1987),(2288,1988),(2289,1989),(2290,1990),(2291,1991),(2293,1992),(2294,1993),(2295,1994),(2296,1995),(2297,1996),(2298,1998),(2299,1999),(2300,2000),(2301,2001),(2303,2004),(2305,2005),(2306,2006),(2307,2007),(2308,2008),(2309,2009),(2310,2010),(2311,2011),(2312,2012),(2313,2013),(2314,2014),(2315,2015),(2316,2016),(2317,2017),(2318,2018),(2319,2019),(2320,2020),(2321,2021),(2322,2022),(2323,2023),(2324,2024),(2325,2025),(2326,2026),(2327,2027),(2328,2028),(2329,2029),(2330,2030),(2331,2032),(2332,2033),(2333,2034),(2334,2035),(2336,2038),(2338,2039),(2339,2040),(2340,2041),(2341,2042),(2342,2043),(2343,2044),(2344,2045),(2345,2046),(2346,2047),(2347,2048),(2348,2049),(2349,2050),(2350,2051),(2351,2052),(2352,2053),(2353,2054),(2354,2055),(2355,2056),(2356,2057),(2357,2058),(2358,2059),(2359,2060),(2360,2062),(2361,2063),(2362,2064),(2363,2065),(2364,2066),(2365,2068),(2366,2069),(2367,2070),(2368,2071),(2369,2072),(2370,2073),(2371,2076),(2372,2077),(2373,2078),(2374,2079),(2375,2080),(2376,2081),(2377,2082),(2378,2083),(2379,2084),(2380,2085),(2381,2086),(2382,2087),(2383,2088),(2384,2089),(2385,2090),(2386,2091),(2392,2092),(2393,2093),(2394,2094),(2399,2095),(2403,2096),(2404,2097),(2409,2098),(2413,2099),(2414,2100),(2419,2101),(2423,2102),(2424,2103),(2427,2104),(2433,2105),(2435,2106),(2436,2107),(2442,2108),(2443,2109),(2444,2110),(2446,2111),(2452,2113),(2459,2116),(2460,2117),(2462,2118),(2468,2120),(2474,2123),(2476,2125),(2477,2126),(2478,2127),(2479,2128),(2480,2129),(2481,2130),(2482,2131),(2483,2132),(2485,2133),(2486,2134),(2487,2135),(2488,2136),(2493,2138),(2494,2140),(2495,2141),(2500,2142),(2504,2143),(2505,2144),(2510,2145),(2514,2146),(2515,2147),(2520,2148),(2524,2149),(2525,2150),(2528,2151),(2534,2152),(2536,2153),(2537,2154),(2543,2155),(2544,2156),(2545,2157),(2547,2158),(2553,2160),(2559,2163),(2560,2164),(2562,2165),(2568,2167),(2573,2170),(2574,2172),(2575,2173),(2576,2174),(2577,2175),(2578,2176),(2579,2180),(2580,2181),(2581,2182),(2582,2183),(2583,2184),(2584,2185),(2586,2186),(2588,2187),(2589,2189),(2591,2190),(2592,2191),(2593,2192),(2594,2193),(2595,2194),(2596,2195),(2597,2196),(2598,2197),(2599,2198),(2600,2199),(2601,2200),(2603,2201),(2604,2202),(2606,2203),(2607,2204),(2608,2205),(2609,2206),(2610,2207),(2611,2212),(2612,2213),(2613,2214),(2614,2215),(2615,2216),(2616,2218),(2618,2221),(2620,2222),(2622,2226),(2624,2227),(2625,2228),(2626,2229),(2627,2230),(2628,2231),(2629,2232),(2630,2233),(2631,2234),(2632,2235),(2633,2236),(2634,2237),(2638,2238),(2639,2240),(2640,2241),(2641,2242),(2642,2243),(2643,2244),(2644,2246),(2645,2247),(2646,2248),(2647,2249),(2648,2250),(2649,2251),(2650,2254),(2651,2255),(2652,2256),(2653,2257),(2654,2258),(2655,2259),(2656,2260),(2657,2261),(2659,2262),(2660,2263),(2661,2264),(2662,2265),(2664,2266),(2667,2267),(2669,2269),(2672,2270),(2673,2272),(2674,2277),(2675,2278),(2676,2279),(2677,2280),(2678,2281),(2679,2282),(2680,2283),(2681,2284),(2683,2285),(2684,2286),(2685,2287),(2686,2288),(2687,2289),(2692,2290),(2693,2291),(2697,2293),(2699,2296),(2700,2297),(2709,2298),(2711,2300),(2712,2301),(2721,2302),(2723,2304),(2724,2305),(2733,2306),(2735,2308),(2736,2309),(2740,2310),(2746,2311),(2748,2313),(2749,2314),(2756,2316),(2757,2317),(2766,2318),(2769,2321),(2778,2322),(2780,2324),(2781,2328),(2782,2329),(2783,2330),(2784,2331),(2785,2332),(2786,2333),(2788,2334),(2790,2335),(2791,2337),(2793,2338),(2794,2339),(2795,2340),(2796,2341),(2797,2342),(2798,2343),(2799,2344),(2800,2345),(2801,2346),(2802,2347),(2803,2348),(2804,2349),(2805,2350),(2806,2355),(2807,2356),(2808,2357),(2809,2358),(2810,2359),(2811,2362),(2812,2363),(2814,2367),(2816,2368),(2817,2369),(2818,2370),(2819,2371),(2820,2372),(2825,2373),(2827,2374),(2828,2375),(2829,2376),(2830,2377),(2831,2378),(2832,2379),(2834,2380),(2835,2381),(2836,2382),(2837,2383),(2838,2385),(2839,2386),(2840,2387),(2841,2388),(2842,2389),(2843,2390),(2844,2391),(2845,2392),(2846,2393),(2847,2394),(2848,2395),(2849,2396),(2850,2397),(2851,2398),(2852,2399),(2853,2400),(2854,2401),(2855,2402),(2856,2403),(2857,2404),(2858,2405),(2859,2406),(2864,2407),(2865,2408),(2866,2409),(2867,2410),(2868,2411),(2870,2413),(2871,2414),(2872,2415),(2873,2416),(2874,2417),(2875,2418),(2876,2420),(2877,2421),(2878,2422),(2879,2423),(2880,2424),(2881,2425),(2882,2426),(2883,2427),(2884,2428),(2885,2429),(2886,2430),(2887,2431),(2888,2432),(2889,2433),(2890,2434),(2891,2435),(2893,2437),(2894,2438),(2895,2439),(2897,2442),(2898,2443),(2899,2445),(2900,2446),(2903,2447),(2904,2449),(2906,2452),(2908,2453),(2909,2454),(2910,2455),(2911,2456),(2912,2457),(2915,2458),(2918,2459),(2919,2460),(2920,2462),(2921,2463),(2922,2464),(2923,2465),(2924,2467),(2925,2468),(2927,2471),(2929,2472),(2930,2473),(2931,2474),(2932,2475),(2933,2476),(2934,2477),(2935,2478),(2937,2480),(2939,2484),(2941,2485),(2942,2486),(2945,2487),(2948,2488),(2949,2490),(2950,2491),(2951,2492),(2952,2493),(2953,2494),(2954,2495),(2955,2496),(2956,2497),(2957,2498),(2958,2499),(2960,2500),(2961,2501),(2962,2502),(2963,2503),(2964,2504),(2965,2505),(2966,2506),(2967,2507),(2968,2508),(2969,2509),(2970,2510),(2971,2511),(2972,2512),(2973,2513),(2974,2514),(2975,2515),(2976,2516),(2978,2517),(2979,2518),(2980,2519),(2981,2520),(2983,2522),(2984,2523),(2986,2524),(2987,2525),(2988,2526),(2989,2527),(2990,2530),(2991,2533),(2992,2534),(2993,2535),(2994,2536),(2995,2537),(2996,2538),(2997,2539),(2998,2540),(2999,2541),(3000,2542),(3002,2543),(3003,2544),(3004,2545),(3005,2546),(3006,2547),(3007,2550),(3008,2551),(3009,2552),(3010,2553),(3011,2554),(3012,2555),(3013,2556),(3014,2557),(3015,2558),(3016,2559),(3017,2560),(3018,2561),(3019,2562),(3021,2564),(3022,2567),(3023,2568),(3024,2569),(3025,2570),(3026,2571),(3027,2572),(3028,2574),(3029,2577),(3030,2578),(3031,2579),(3032,2580),(3033,2581),(3034,2582),(3035,2584),(3036,2586),(3037,2589),(3038,2590),(3039,2591),(3040,2592),(3041,2593),(3042,2594),(3043,2595),(3044,2596),(3045,2597),(3046,2598),(3047,2599),(3049,2600),(3051,2601),(3052,2603),(3053,2605),(3054,2606),(3055,2607),(3056,2608),(3057,2609),(3059,2610),(3060,2611),(3062,2612),(3063,2613),(3064,2614),(3066,2615),(3067,2616),(3068,2617),(3070,2618),(3071,2619),(3072,2620),(3074,2621),(3075,2623),(3076,2624),(3077,2625),(3078,2626),(3079,2627),(3080,2628),(3081,2629),(3082,2630),(3087,2631),(3089,2632),(3090,2633),(3091,2634),(3092,2635),(3093,2636),(3094,2637),(3099,2638),(3101,2639),(3102,2640),(3103,2641),(3104,2642),(3105,2643),(3106,2644),(3107,2645),(3110,2646),(3112,2648),(3113,2649),(3115,2651),(3116,2652),(3117,2653),(3118,2654),(3119,2655),(3120,2656),(3123,2657),(3126,2659),(3128,2661),(3129,2662),(3130,2663),(3131,2665),(3132,2666),(3133,2667),(3134,2670),(3135,2671),(3136,2672),(3137,2673),(3138,2674),(3139,2675),(3140,2676),(3143,2678),(3144,2679),(3145,2680),(3146,2681),(3147,2682),(3148,2684),(3149,2685),(3150,2688),(3151,2689),(3152,2690),(3153,2691),(3154,2692),(3155,2693),(3157,2694),(3158,2697),(3159,2698),(3160,2699),(3161,2700),(3162,2701),(3163,2702),(3165,2703),(3166,2706),(3167,2707),(3168,2708),(3169,2709),(3170,2710),(3171,2711),(3173,2715),(3175,2716),(3176,2717),(3177,2718),(3178,2719),(3179,2720),(3180,2721),(3181,2722),(3183,2723),(3184,2725),(3185,2726),(3186,2727),(3187,2728),(3188,2729),(3190,2731),(3191,2733),(3192,2735),(3193,2737),(3196,2740),(3198,2741),(3199,2742),(3200,2743),(3203,2744),(3204,2745),(3205,2746),(3206,2747),(3207,2748),(3208,2749),(3209,2751),(3210,2752),(3211,2753),(3216,2754),(3218,2755),(3219,2756),(3220,2758),(3221,2759),(3222,2760),(3223,2761),(3224,2762),(3225,2763),(3226,2764),(3227,2765),(3228,2766),(3229,2767),(3230,2768),(3232,2769),(3233,2770),(3238,2771),(3239,2772),(3240,2773),(3241,2774),(3242,2775),(3243,2776),(3244,2777),(3245,2779),(3248,2780),(3249,2783),(3250,2786),(3251,2787),(3252,2788),(3253,2789),(3254,2790),(3255,2791),(3256,2792),(3257,2793),(3258,2795),(3259,2796),(3260,2797),(3261,2798),(3262,2801),(3264,2802),(3265,2803),(3268,2804),(3270,2805),(3271,2806),(3272,2807),(3273,2808),(3274,2809),(3275,2810),(3276,2811),(3277,2812),(3279,2813),(3280,2814),(3281,2815),(3282,2816),(3283,2818),(3285,2819),(3286,2820),(3287,2821),(3288,2822),(3289,2823),(3291,2824),(3292,2825),(3294,2826),(3295,2827),(3296,2828),(3297,2829),(3298,2830),(3299,2831),(3300,2832),(3301,2833),(3302,2834),(3303,2835),(3304,2836),(3305,2837),(3306,2838),(3308,2840),(3309,2843),(3310,2844),(3311,2845),(3312,2846),(3313,2847),(3314,2848),(3315,2849),(3316,2850),(3318,2851),(3319,2852),(3320,2853),(3322,2854),(3323,2856),(3324,2857),(3326,2860),(3327,2861),(3328,2862),(3329,2863),(3331,2864),(3332,2865),(3333,2866),(3334,2867),(3335,2869),(3336,2870),(3337,2871),(3338,2872),(3339,2873),(3343,2874),(3344,2875),(3345,2877),(3346,2878),(3347,2879),(3348,2880),(3349,2881),(3350,2882),(3351,2883),(3352,2884),(3353,2885),(3354,2886),(3355,2887),(3356,2888),(3357,2889),(3358,2890),(3359,2891),(3362,2893),(3365,2900),(3367,2901),(3368,2902),(3369,2903),(3370,2904),(3371,2905),(3372,2906),(3373,2907),(3374,2908),(3375,2909),(3376,2910),(3377,2911),(3378,2912),(3379,2913),(3380,2915),(3381,2917),(3382,2918),(3383,2919),(3384,2920),(3385,2921),(3386,2922),(3387,2923),(3388,2924),(3389,2925),(3390,2926),(3391,2927),(3392,2928),(3393,2929),(3394,2930),(3395,2931),(3396,2933),(3397,2934),(3398,2935),(3399,2936),(3400,2938),(3401,2939),(3402,2940),(3403,2941),(3404,2942),(3405,2943),(3406,2944),(3407,2945),(3408,2946),(3409,2947),(3410,2948),(3411,2949),(3412,2950),(3413,2952),(3414,2953),(3415,2954),(3416,2955),(3417,2956),(3418,2957),(3419,2958),(3420,2959),(3421,2960),(3422,2962),(3423,2963),(3424,2965),(3425,2966),(3426,2968),(3427,2969),(3428,2970),(3429,2971),(3430,2973),(3431,2974),(3432,2975),(3433,2976),(3434,2977),(3435,2978),(3436,2979),(3437,2980),(3438,2981),(3439,2983),(3440,2984),(3441,2985),(3442,2986),(3443,2988),(3444,2989),(3445,2990),(3446,2991),(3447,2992),(3448,2994),(3449,2995),(3450,2996),(3451,2997),(3452,2998),(3453,3000),(3454,3001),(3455,3002),(3456,3004),(3457,3005),(3458,3006),(3459,3007),(3460,3009),(3461,3010),(3462,3012),(3463,3013),(3464,3014),(3465,3015),(3466,3017),(3467,3018),(3468,3019),(3469,3020),(3470,3021),(3471,3022),(3472,3024),(3473,3025),(3474,3027),(3475,3028),(3476,3029),(3477,3030),(3478,3031),(3479,3032),(3480,3033),(3481,3034),(3482,3035),(3483,3036),(3484,3037),(3485,3038),(3486,3039),(3487,3040),(3488,3041),(3489,3042),(3490,3043),(3491,3044),(3492,3045),(3493,3046),(3494,3048),(3495,3049),(3496,3050),(3497,3051),(3498,3052),(3499,3053),(3500,3054),(3501,3055),(3502,3056),(3503,3058),(3504,3059),(3505,3060),(3506,3061),(3507,3062),(3508,3063),(3509,3064),(3510,3065),(3511,3066),(3512,3067),(3513,3069),(3514,3070),(3515,3071),(3516,3072),(3517,3073),(3518,3074),(3519,3075),(3520,3076),(3521,3078),(3522,3079),(3523,3080),(3524,3081),(3525,3082),(3526,3083),(3527,3084),(3528,3085),(3529,3087),(3530,3088),(3531,3089),(3532,3090),(3533,3091),(3534,3092),(3535,3094),(3536,3095),(3537,3096),(3538,3097),(3539,3098),(3540,3099),(3541,3100),(3542,3101),(3543,3102),(3544,3103),(3545,3105),(3546,3106),(3547,3107),(3548,3108),(3549,3109),(3550,3110),(3551,3111),(3552,3112),(3553,3113),(3554,3114),(3555,3115),(3556,3117),(3557,3118),(3558,3119),(3559,3120),(3560,3121),(3561,3122),(3562,3123),(3563,3124),(3564,3125),(3565,3126),(3566,3128),(3567,3129),(3568,3130),(3569,3132),(3570,3133),(3571,3135),(3572,3136),(3573,3137),(3574,3139),(3575,3140),(3576,3141),(3577,3142),(3578,3143),(3579,3144),(3580,3145),(3581,3146),(3582,3147),(3583,3149),(3584,3150),(3585,3151),(3586,3152),(3587,3153),(3588,3154),(3589,3155),(3590,3156),(3591,3157),(3592,3158),(3593,3159),(3594,3160),(3595,3161),(3596,3162),(3597,3163),(3598,3164),(3599,3165),(3600,3166),(3601,3167),(3602,3168),(3603,3169),(3604,3170),(3605,3171),(3606,3172),(3607,3173),(3608,3174),(3609,3175),(3610,3176),(3611,3177),(3612,3178),(3613,3179),(3614,3180),(3615,3181),(3616,3182),(3617,3183),(3618,3184),(3619,3185),(3620,3186),(3621,3187),(3622,3188),(3623,3190),(3624,3191),(3625,3192),(3626,3193),(3627,3195),(3628,3196),(3629,3197),(3630,3198),(3631,3199),(3632,3200),(3633,3201),(3634,3202),(3635,3204),(3636,3205),(3637,3206),(3638,3207),(3639,3208),(3640,3210),(3641,3211),(3642,3212),(3643,3213),(3644,3214),(3645,3215),(3646,3216),(3647,3217),(3648,3218),(3649,3219),(3650,3220),(3651,3221),(3652,3222),(3653,3223),(3654,3224),(3655,3225),(3656,3226),(3657,3227),(3658,3228),(3659,3229),(3660,3230),(3661,3231),(3662,3232),(3663,3233),(3664,3234),(3665,3235),(3666,3236),(3667,3237),(3668,3238),(3669,3239),(3670,3240),(3671,3241),(3672,3242),(3673,3243),(3674,3244),(3675,3245),(3676,3246),(3677,3247),(3678,3248),(3679,3249),(3680,3250),(3681,3251),(3682,3252),(3683,3253),(3684,3254),(3685,3255),(3687,3258),(3689,3259),(3690,3260),(3691,3261),(3692,3262),(3693,3263),(3694,3264),(3695,3265),(3696,3266),(3697,3267),(3698,3268),(3699,3269),(3700,3270),(3701,3271),(3702,3272),(3703,3273),(3704,3274),(3705,3275),(3706,3276),(3707,3277),(3710,3278),(3711,3279),(3712,3280),(3713,3281),(3716,3282),(3717,3283),(3719,3286),(3720,3288),(3721,3290),(3722,3291),(3723,3292),(3724,3293),(3725,3294),(3726,3295),(3727,3296),(3728,3297),(3729,3298),(3730,3299),(3731,3300),(3732,3301),(3733,3302),(3734,3303),(3735,3304),(3736,3305),(3737,3306),(3738,3307),(3739,3308),(3740,3309),(3741,3310),(3742,3311),(3743,3312),(3744,3313),(3745,3314),(3746,3315),(3747,3316),(3748,3317),(3749,3318),(3750,3319),(3751,3320),(3752,3321),(3753,3322),(3754,3324),(3755,3325),(3756,3326),(3757,3327),(3758,3328),(3759,3330),(3760,3334),(3761,3335),(3762,3336),(3763,3337),(3765,3338),(3766,3339),(3767,3340),(3768,3341),(3770,3342),(3771,3343),(3772,3344),(3773,3345),(3775,3346),(3779,3348),(3782,3349),(3785,3350),(3787,3354),(3788,3355),(3792,3356),(3796,3357),(3800,3358),(3801,3360),(3802,3361),(3806,3362),(3810,3363),(3814,3364),(3818,3365),(3822,3366),(3823,3368),(3824,3369),(3828,3370),(3829,3372),(3830,3373),(3831,3374),(3832,3375),(3833,3376),(3834,3377),(3835,3379),(3836,3380),(3837,3381),(3839,3382),(3840,3384),(3842,3386),(3843,3387),(3844,3388),(3846,3389),(3847,3392),(3848,3393),(3849,3394),(3850,3395),(3851,3398),(3852,3399),(3854,3401),(3855,3402),(3856,3403),(3857,3405),(3858,3406),(3859,3407),(3860,3408),(3861,3409),(3862,3410),(3863,3412),(3864,3413),(3865,3415),(3866,3416),(3867,3417),(3868,3418),(3869,3419),(3871,3420),(3872,3421),(3873,3423),(3874,3425),(3875,3426),(3876,3427),(3877,3430),(3881,3431),(3886,3432),(3890,3433),(3893,3434),(3897,3435),(3902,3436),(3904,3437),(3906,3438)]
if __name__ == '__main__':
    _run_main(main, 2)
