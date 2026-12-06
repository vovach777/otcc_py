#!/usr/bin/env python3
import os, sys
sys.setrecursionlimit(20000)
_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'
_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'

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

def _printf(fmt, *args):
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
            if c == 's':
                out.append(str(args[ai]))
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
    data = ''.join(out).encode('latin1')
    _OUT.extend(data)
    return len(data)

def _exit(code):
    sys.stdout.buffer.write(_OUT)
    _check_leaks()
    sys.exit(int(code))

__all__ = ['_I32','_U32','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_u32','_i32','_cdiv','_cmod','_aset','_ainc','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_printf','_exit']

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
loc_name = 0
loc_ptr = 0
n_loc = 0
glb_name = 0
glb_ptr = 0
n_glb = 0
fn_name = 0
fn_ret = 0
n_fn = 0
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
n_ext = 0
imp_mod = 0
n_imp = 0
indent = 0
for_id = 0
expr_is_ptr = 0
def pool_eq(a, b):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = 0
    while 1:
        if (pool[(a + i)] != pool[(b + i)]):
            return 0
        if (pool[(a + i)] == 0):
            return 1
        i += 1
    return 0

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    ebuf[epos] = c
    epos += 1

def eend():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    ebuf[epos] = 0
    epos += 1

def ecopy(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = 0
    while (ebuf[(off + i)] != 0):
        ebuf[epos] = ebuf[(off + i)]
        epos += 1
        i += 1

def epool(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = 0
    while (pool[(off + i)] != 0):
        ebuf[epos] = pool[(off + i)]
        epos += 1
        i += 1

def e_int(v):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (v < 0):
        ech(45)
        v = (-v)
    if (v >= 10):
        e_int(_cdiv(v, 10))
    ech((48 + (_cmod(v, 10))))

def e_s2(c0, c1):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    ech(c0)
    if c1:
        ech(c1)

def e_s4(c0, c1, c2, c3):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    ech(c0)
    if c1:
        ech(c1)
    if c2:
        ech(c2)
    if c3:
        ech(c3)

def e_s6(c0, c1, c2, c3, c4, c5):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = 0
    while (ebuf[(off + i)] != 0):
        _putchar(ebuf[(off + i)])
        i += 1

def print_pool(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = 0
    while (pool[(off + i)] != 0):
        _putchar(pool[(off + i)])
        i += 1

def is_py_kw(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = 0
    while (i < n_ext):
        if pool_eq(ext_name[i], name_off):
            return i
        i += 1
    return (-1)

def add_ext(name_off, mod_off, is_ptr):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (find_ext(name_off) >= 0):
        return
    ext_name[n_ext] = name_off
    ext_mod[n_ext] = mod_off
    ext_ptr[n_ext] = is_ptr
    n_ext += 1

def ensure_mod_import(mod_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = 0
    while (i < n_imp):
        if pool_eq(imp_mod[i], mod_off):
            return
        i += 1
    imp_mod[n_imp] = mod_off
    n_imp += 1
    _printf("import ")
    print_pool(mod_off)
    _putchar(10)

def e_py_ident(off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (1 if ((find_loc(off) < 0) and (find_glb(off) < 0)) else 0):
        ei = find_ext(off)
        if (ei >= 0):
            print_pool(ext_mod[ei])
            _putchar(46)
    if is_py_kw(off):
        _printf("v_")
    print_pool(off)

def emit_indent():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = 0
    while (i < indent):
        _printf("    ")
        i += 1

def e_py_string():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (1 if ((c >= 97) and (c <= 122)) else 0):
        return 1
    if (1 if ((c >= 65) and (c <= 90)) else 0):
        return 1
    if (c == 95):
        return 1
    return 0

def is_digit(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return 1
    return 0

def is_hex(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return 1
    if (1 if ((c >= 97) and (c <= 102)) else 0):
        return 1
    if (1 if ((c >= 65) and (c <= 70)) else 0):
        return 1
    return 0

def hex_val(c):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (1 if ((c >= 48) and (c <= 57)) else 0):
        return (c - 48)
    if (1 if ((c >= 97) and (c <= 102)) else 0):
        return ((c - 97) + 10)
    return ((c - 65) + 10)

def parse_esc():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = 0
    while (i < n_mac):
        if pool_eq(mac_name[i], name_off):
            return i
        i += 1
    return (-1)

def is_mac_def(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = find_mac(name_off)
    if (1 if ((i >= 0) and mac_def[i]) else 0):
        return 1
    return 0

def def_mac(name_off, val):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = find_mac(name_off)
    if (i >= 0):
        mac_def[i] = 0

def pp_skip_hspace():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    while (1 if ((src_pos < src_len) and ((1 if ((src[src_pos] == 32) or (src[src_pos] == 9)) else 0))) else 0):
        src_pos += 1

def pp_skip_line():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    while (1 if ((src_pos < src_len) and (src[src_pos] != 10)) else 0):
        src_pos += 1
    if (src_pos < src_len):
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    start = pool_len
    while (1 if ((src_pos < src_len) and ((1 if (is_alpha(src[src_pos]) or is_digit(src[src_pos])) else 0))) else 0):
        pool[pool_len] = src[src_pos]
        pool_len += 1
        src_pos += 1
    pool[pool_len] = 0
    pool_len += 1
    return start

def pp_read_atom():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
                fname = _cast(_malloc(256, 504), 'B')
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
                fp = _cast(___fopen_r(fname), _I32)
                _free(fname, 533)
                if (fp != 0):
                    hbuf = _cast(_malloc((65536 * 4), 535), _I32)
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
                        s_hdr = in_hdr_mod
                        src = hbuf
                        src_pos = 0
                        src_len = hlen
                        src_line = 1
                        in_hdr_mod = mod_off
                        next_tok()
                        parse_program()
                        src = s_src
                        src_pos = s_pos
                        src_len = s_len
                        src_line = s_line
                        tok = s_tok
                        tok_num = s_num
                        tok_id = s_id
                        in_hdr_mod = s_hdr
                    _free(hbuf, 566)
                return
    pp_skip_line()

def is_mem_fn(a):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if pool_eq_lit(a, 109, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 99, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 102, 114, 101, 101, 0, 0, 0, 0):
        return 1
    return 0

def is_bitwidth(a):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
        if (1 if ((1 if ((c == 48) and ((src_pos + 1) < src_len)) else 0) and ((1 if ((src[(src_pos + 1)] == 120) or (src[(src_pos + 1)] == 88)) else 0))) else 0):
            src_pos += 2
            while (1 if ((src_pos < src_len) and is_hex(src[src_pos])) else 0):
                v = ((v * 16) + hex_val(src[src_pos]))
                src_pos += 1
        else:
            while (1 if ((src_pos < src_len) and is_digit(src[src_pos])) else 0):
                v = ((v * 10) + ((src[src_pos] - 48)))
                src_pos += 1
        tok = 1
        tok_num = v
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
        midx = find_mac(start)
        if (1 if ((midx >= 0) and mac_def[midx]) else 0):
            tok = 1
            tok_num = mac_val[midx]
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (tok != ch):
        _printf("# SYNTAX_ERROR expected %d got %d\n", ch, tok)
    next_tok()

def is_type_tok(t):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (1 if ((t == 10) or (t == 11)) else 0):
        return 1
    if (1 if ((t >= 130) and (t <= 133)) else 0):
        return 1
    return 0

def parse_base_type():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    is_uns = 0
    kind = 0
    while is_type_tok(tok):
        if (tok == 132):
            is_uns = 1
        elif (tok == 130):
            kind = 1
        elif (tok == 131):
            kind = 2
        elif (tok == 11):
            kind = 3
        next_tok()
    if (kind == 3):
        return 7
    if (kind == 1):
        return (3 if is_uns else 2)
    if (kind == 2):
        return (5 if is_uns else 4)
    return (6 if is_uns else 1)

def e_fmt_tok(bt):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = (n_loc - 1)
    while (i >= 0):
        if pool_eq(loc_name[i], name_off):
            return i
        i -= 1
    return (-1)

def find_glb(name_off):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    i = (n_glb - 1)
    while (i >= 0):
        if pool_eq(glb_name[i], name_off):
            return i
        i -= 1
    return (-1)

def add_loc(name_off, is_ptr):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    loc_name[n_loc] = name_off
    loc_ptr[n_loc] = is_ptr
    n_loc += 1

def reg_fn(name_off, ret_kind):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if pool_eq_lit(name_off, 103, 101, 116, 99, 104, 97, 114, 0):
        return 1
    if pool_eq_lit(name_off, 112, 117, 116, 99, 104, 97, 114, 0):
        return 1
    if pool_eq_lit(name_off, 112, 114, 105, 110, 116, 102, 0, 0):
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (tok == 1):
        s = epos
        e_int(tok_num)
        eend()
        expr_is_ptr = 0
        next_tok()
        return s
    if (tok == 2):
        s = epos
        e_py_string()
        eend()
        expr_is_ptr = 1
        next_tok()
        return s
    if (tok == 40):
        next_tok()
        inner = parse_expr()
        ip = expr_is_ptr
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
            ip = 0
        expr_is_ptr = ip
        return cur
    if (tok == 3):
        name = tok_id
        next_tok()
        if (tok == 40):
            next_tok()
            args = _cast(_malloc((32 * 4), 927), _I32)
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
                _free(args, 948)
                expr_is_ptr = 0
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
            _free(args, 972)
            expr_is_ptr = get_fn_ret(name)
            return s
        if (1 if ((tok == 28) or (tok == 29)) else 0):
            is_inc = ((tok == 28))
            next_tok()
            s = epos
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
            return s
        if (tok == 91):
            cur = epos
            e_py_ident(name)
            eend()
            while (tok == 91):
                next_tok()
                idx = parse_expr()
                expect(93)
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
                    return s
                nxt = epos
                ecopy(cur)
                ech(91)
                ecopy(idx)
                ech(93)
                eend()
                cur = nxt
            expr_is_ptr = 0
            return cur
        s = epos
        e_py_ident(name)
        eend()
        expr_is_ptr = is_sym_ptr(name)
        return s
    s = epos
    ech(48)
    eend()
    expr_is_ptr = 0
    return s

def parse_unary():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (tok == 134):
        next_tok()
        expect(40)
        sz = 4
        if is_type_tok(tok):
            bt = parse_base_type()
            is_p = 0
            while (tok == 42):
                is_p = 1
                next_tok()
            if is_p:
                sz = 8
            elif (1 if ((bt == 2) or (bt == 3)) else 0):
                sz = 1
            elif (1 if ((bt == 4) or (bt == 5)) else 0):
                sz = 2
            else:
                sz = 4
        else:
            depth = 0
            while (1 if ((tok != 0) and (0 if ((1 if ((depth == 0) and (tok == 41)) else 0)) else 1)) else 0):
                if (tok == 40):
                    depth += 1
                elif (tok == 41):
                    depth -= 1
                next_tok()
            sz = 4
        expect(41)
        s = epos
        e_int(sz)
        eend()
        expr_is_ptr = 0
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
                return s
            if (bt == 3):
                ech(40)
                ech(40)
                ecopy(a)
                e_s6(41, 32, 38, 32, 50, 53)
                ech(53)
                ech(41)
            elif (bt == 2):
                e_s4(40, 40, 40, 40)
                ecopy(a)
                e_s6(41, 32, 38, 32, 50, 53)
                e_s6(53, 41, 32, 94, 32, 49)
                e_s6(50, 56, 41, 32, 45, 32)
                e_s4(49, 50, 56, 41)
            elif (bt == 5):
                ech(40)
                ech(40)
                ecopy(a)
                e_s6(41, 32, 38, 32, 54, 53)
                e_s4(53, 51, 53, 41)
            elif (bt == 4):
                e_s4(40, 40, 40, 40)
                ecopy(a)
                e_s6(41, 32, 38, 32, 54, 53)
                e_s6(53, 51, 53, 41, 32, 94)
                e_s6(32, 51, 50, 55, 54, 56)
                e_s6(41, 32, 45, 32, 51, 50)
                e_s4(55, 54, 56, 41)
            elif (bt == 6):
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
            elif (bt == 1):
                e_s4(95, 105, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
            else:
                ecopy(a)
            eend()
            expr_is_ptr = 0
            return s
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        tok = 40
    if (tok == 45):
        next_tok()
        a = parse_unary()
        s = epos
        ech(40)
        ech(45)
        ecopy(a)
        ech(41)
        eend()
        expr_is_ptr = 0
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
        return s
    if (tok == 126):
        next_tok()
        a = parse_unary()
        s = epos
        ech(40)
        ech(126)
        ecopy(a)
        ech(41)
        eend()
        expr_is_ptr = 0
        return s
    if (tok == 42):
        next_tok()
        a = parse_unary()
        s = epos
        ech(40)
        ecopy(a)
        e_s4(41, 91, 48, 93)
        eend()
        expr_is_ptr = 0
        return s
    if (1 if ((tok == 28) or (tok == 29)) else 0):
        is_inc = ((tok == 28))
        next_tok()
        name = tok_id
        next_tok()
        s = epos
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
        return s
    return parse_primary()

def parse_mul():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_unary()
    lp = expr_is_ptr
    while (1 if ((1 if ((tok == 42) or (tok == 47)) else 0) or (tok == 37)) else 0):
        op = tok
        next_tok()
        b = parse_unary()
        s = epos
        if (op == 42):
            ech(40)
            ecopy(a)
            e_s4(32, 42, 32, 0)
            ecopy(b)
            ech(41)
        elif (op == 47):
            e_s6(95, 99, 100, 105, 118, 40)
            ecopy(a)
            ech(44)
            ech(32)
            ecopy(b)
            ech(41)
        else:
            e_s6(95, 99, 109, 111, 100, 40)
            ecopy(a)
            ech(44)
            ech(32)
            ecopy(b)
            ech(41)
        eend()
        a = s
        lp = 0
    expr_is_ptr = lp
    return a

def parse_add():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_mul()
    lp = expr_is_ptr
    while (1 if ((tok == 43) or (tok == 45)) else 0):
        op = tok
        next_tok()
        b = parse_mul()
        rp = expr_is_ptr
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
    expr_is_ptr = lp
    return a

def parse_shift():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_add()
    lp = expr_is_ptr
    while (1 if ((tok == 26) or (tok == 27)) else 0):
        op = tok
        next_tok()
        b = parse_add()
        s = epos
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
    expr_is_ptr = lp
    return a

def parse_rel():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_shift()
    lp = expr_is_ptr
    while (1 if ((1 if ((1 if ((tok == 60) or (tok == 62)) else 0) or (tok == 22)) else 0) or (tok == 23)) else 0):
        op = tok
        next_tok()
        b = parse_shift()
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
    expr_is_ptr = lp
    return a

def parse_eq():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_rel()
    lp = expr_is_ptr
    while (1 if ((tok == 20) or (tok == 21)) else 0):
        op = tok
        next_tok()
        b = parse_rel()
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
    expr_is_ptr = lp
    return a

def parse_bitand():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_eq()
    lp = expr_is_ptr
    while (tok == 38):
        next_tok()
        b = parse_eq()
        s = epos
        ech(40)
        ecopy(a)
        e_s4(32, 38, 32, 0)
        ecopy(b)
        ech(41)
        eend()
        a = s
        lp = 0
    expr_is_ptr = lp
    return a

def parse_bitxor():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_bitand()
    lp = expr_is_ptr
    while (tok == 94):
        next_tok()
        b = parse_bitand()
        s = epos
        ech(40)
        ecopy(a)
        e_s4(32, 94, 32, 0)
        ecopy(b)
        ech(41)
        eend()
        a = s
        lp = 0
    expr_is_ptr = lp
    return a

def parse_bitor():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_bitxor()
    lp = expr_is_ptr
    while (tok == 124):
        next_tok()
        b = parse_bitxor()
        s = epos
        ech(40)
        ecopy(a)
        e_s4(32, 124, 32, 0)
        ecopy(b)
        ech(41)
        eend()
        a = s
        lp = 0
    expr_is_ptr = lp
    return a

def parse_and():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_bitor()
    lp = expr_is_ptr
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
    expr_is_ptr = lp
    return a

def parse_or():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    a = parse_and()
    lp = expr_is_ptr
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
    expr_is_ptr = lp
    return a

def parse_ternary():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    c = parse_or()
    lp = expr_is_ptr
    if (tok == 63):
        next_tok()
        tv = parse_expr()
        tp = expr_is_ptr
        expect(58)
        fv = parse_ternary()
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
        return s
    expr_is_ptr = lp
    return c

def parse_assign():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (tok == 3):
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        name = tok_id
        next_tok()
        if (1 if ((tok == 61) or ((1 if ((tok >= 30) and (tok <= 34)) else 0))) else 0):
            op = tok
            next_tok()
            rhs = parse_assign()
            s = epos
            ech(40)
            e_py_ident(name)
            e_s4(32, 58, 61, 32)
            lpk = is_sym_ptr(name)
            if (op == 61):
                if (1 if ((1 if ((lpk >= 1) and (lpk <= 6)) else 0) and (expr_is_ptr != lpk)) else 0):
                    e_s6(95, 99, 97, 115, 116, 40)
                    ecopy(rhs)
                    ech(44)
                    ech(32)
                    e_fmt_tok(lpk)
                    ech(41)
                else:
                    ecopy(rhs)
            elif (op == 30):
                ech(40)
                e_py_ident(name)
                e_s4(32, 43, 32, 0)
                ecopy(rhs)
                ech(41)
            elif (op == 31):
                ech(40)
                e_py_ident(name)
                e_s4(32, 45, 32, 0)
                ecopy(rhs)
                ech(41)
            elif (op == 32):
                ech(40)
                e_py_ident(name)
                e_s4(32, 42, 32, 0)
                ecopy(rhs)
                ech(41)
            elif (op == 33):
                e_s6(95, 99, 100, 105, 118, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(rhs)
                ech(41)
            else:
                e_s6(95, 99, 109, 111, 100, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(rhs)
                ech(41)
            ech(41)
            eend()
            expr_is_ptr = is_sym_ptr(name)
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    return parse_assign()

def emit_expr_stmt_body():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
                print_py_ident(name)
                if is_inc:
                    _printf(" += 1")
                else:
                    _printf(" -= 1")
                return
        if (1 if ((tok == 61) or ((1 if ((tok >= 30) and (tok <= 34)) else 0))) else 0):
            op = tok
            next_tok()
            rhs = parse_assign()
            print_py_ident(name)
            lpk = is_sym_ptr(name)
            if (op == 61):
                if (1 if ((1 if ((lpk >= 1) and (lpk <= 6)) else 0) and (expr_is_ptr != lpk)) else 0):
                    _printf(" = _cast(")
                    print_ebuf(rhs)
                    _printf(", ")
                    print_fmt_tok(lpk)
                    _putchar(41)
                else:
                    _printf(" = ")
                    print_ebuf(rhs)
            elif (op == 30):
                _printf(" += ")
                print_ebuf(rhs)
            elif (op == 31):
                _printf(" -= ")
                print_ebuf(rhs)
            elif (op == 32):
                _printf(" *= ")
                print_ebuf(rhs)
            elif (op == 33):
                _printf(" = _cdiv(")
                print_py_ident(name)
                _printf(", ")
                print_ebuf(rhs)
                _putchar(41)
            else:
                _printf(" = _cmod(")
                print_py_ident(name)
                _printf(", ")
                print_ebuf(rhs)
                _putchar(41)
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    bt = parse_base_type()
    while 1:
        pk = 0
        while (tok == 42):
            pk = bt
            next_tok()
        name = tok_id
        next_tok()
        add_loc(name, pk)
        emit_indent()
        print_py_ident(name)
        if (tok == 61):
            next_tok()
            init = parse_assign()
            if (1 if ((1 if ((pk >= 1) and (pk <= 6)) else 0) and (expr_is_ptr != pk)) else 0):
                _printf(" = _cast(")
                print_ebuf(init)
                _printf(", ")
                print_fmt_tok(pk)
                _printf(")\n")
            else:
                _printf(" = ")
                print_ebuf(init)
                _putchar(10)
        else:
            _printf(" = 0\n")
        epos = 0
        if (tok == 44):
            next_tok()
            continue
        break
    expect(59)

def parse_block():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
        _printf("pass\n")
    expect(125)
    n_loc = saved_loc

def parse_stmt_or_block():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    if (tok == 123):
        parse_block()
    elif (tok == 59):
        next_tok()
        emit_indent()
        _printf("pass\n")
    else:
        parse_stmt()

def parse_stmt():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    epos = 0
    if (tok == 123):
        parse_block()
        return
    if (tok == 59):
        next_tok()
        return
    if (tok == 12):
        next_tok()
        expect(40)
        cond = parse_expr()
        expect(41)
        emit_indent()
        _printf("if ")
        print_ebuf(cond)
        _printf(":\n")
        epos = 0
        indent += 1
        parse_stmt_or_block()
        indent -= 1
        while (tok == 13):
            next_tok()
            if (tok == 12):
                next_tok()
                expect(40)
                c2 = parse_expr()
                expect(41)
                emit_indent()
                _printf("elif ")
                print_ebuf(c2)
                _printf(":\n")
                epos = 0
                indent += 1
                parse_stmt_or_block()
                indent -= 1
            else:
                emit_indent()
                _printf("else:\n")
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
        emit_indent()
        _printf("while ")
        print_ebuf(cond)
        _printf(":\n")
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
            emit_indent()
            emit_expr_stmt_body()
            _putchar(10)
            epos = 0
            expect(59)
        else:
            expect(59)
        has_cond = 0
        cond_off = 0
        if (tok != 59):
            has_cond = 1
            cond_off = parse_expr()
        expect(59)
        cond_save = _cast(_malloc((1024 * 4), 1787), _I32)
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
            _printf("_f%d = True\n", fid)
            emit_indent()
            _printf("while True:\n")
            indent += 1
            emit_indent()
            _printf("if _f%d:\n", fid)
            indent += 1
            emit_indent()
            _printf("_f%d = False\n", fid)
            indent -= 1
            emit_indent()
            _printf("else:\n")
            indent += 1
            after_pos = src_pos
            after_line = src_line
            after_tok = tok
            after_num = tok_num
            after_id = tok_id
            src_pos = step_pos
            src_line = step_line
            tok = step_tok
            tok_num = step_num
            tok_id = step_id
            emit_indent()
            emit_expr_stmt_body()
            _putchar(10)
            epos = 0
            src_pos = after_pos
            src_line = after_line
            tok = after_tok
            tok_num = after_num
            tok_id = after_id
            indent -= 1
            if has_cond:
                emit_indent()
                _printf("if not (")
                k = 0
                while (k < clen):
                    _putchar(cond_save[k])
                    k += 1
                _printf("): break\n")
            parse_stmt_or_block()
            indent -= 1
        else:
            emit_indent()
            if has_cond:
                _printf("while ")
                k = 0
                while (k < clen):
                    _putchar(cond_save[k])
                    k += 1
                _printf(":\n")
            else:
                _printf("while True:\n")
            indent += 1
            parse_stmt_or_block()
            indent -= 1
        _free(cond_save, 1866)
        n_loc = saved_loc
        return
    if (tok == 16):
        next_tok()
        emit_indent()
        if (tok == 59):
            next_tok()
            _printf("return\n")
        else:
            v = parse_expr()
            expect(59)
            _printf("return ")
            print_ebuf(v)
            _putchar(10)
        epos = 0
        return
    if (tok == 17):
        next_tok()
        expect(59)
        emit_indent()
        _printf("break\n")
        return
    if (tok == 18):
        next_tok()
        expect(59)
        emit_indent()
        _printf("continue\n")
        return
    emit_indent()
    emit_expr_stmt_body()
    _putchar(10)
    epos = 0
    expect(59)

def emit_globals_decl(pnames, nparams):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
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
        _putchar(10)

def parse_program():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    while (tok != 0):
        is_ext = 0
        if (tok == 135):
            is_ext = 1
            next_tok()
        bt = parse_base_type()
        is_ptr = 0
        while (tok == 42):
            is_ptr = bt
            next_tok()
        name = tok_id
        next_tok()
        if (tok == 40):
            reg_fn(name, is_ptr)
            next_tok()
            pnames = _cast(_malloc((32 * 4), 1950), _I32)
            pptr = _cast(_malloc((32 * 4), 1951), _I32)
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
                    if (tok == 3):
                        pnames[nparams] = tok_id
                        pptr[nparams] = pp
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
                    _putchar(10)
                _free(pnames, 1981)
                _free(pptr, 1982)
                continue
            if pool_eq_lit(name, 109, 97, 105, 110, 0, 0, 0, 0):
                main_nparams = nparams
            n_loc = 0
            _printf("def ")
            print_py_ident(name)
            _putchar(40)
            i = 0
            while (i < nparams):
                if (i > 0):
                    _printf(", ")
                print_py_ident(pnames[i])
                add_loc(pnames[i], pptr[i])
                i += 1
            _printf("):\n")
            indent = 1
            emit_globals_decl(pnames, nparams)
            _free(pnames, 2001)
            _free(pptr, 2002)
            parse_block()
            indent = 0
            _putchar(10)
        else:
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
                add_ext(name, in_hdr_mod, is_ptr)
            elif (0 if is_ext else 1):
                glb_name[n_glb] = name
                glb_ptr[n_glb] = is_ptr
                n_glb += 1
                print_py_ident(name)
                _printf(" = %d\n", init_val)

def emit_runtime():
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    _printf("#!/usr/bin/env python3\n")
    _printf("import os, sys\n")
    _printf("sys.setrecursionlimit(20000)\n")
    _printf("_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'\n")
    _printf("_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'\n\n")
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
    _printf("def _printf(fmt, *args):\n")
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
    _printf("            if c == 's':\n")
    _printf("                out.append(str(args[ai]))\n")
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
    _printf("    data = ''.join(out).encode('latin1')\n")
    _printf("    _OUT.extend(data)\n")
    _printf("    return len(data)\n\n")
    _printf("def _exit(code):\n")
    _printf("    sys.stdout.buffer.write(_OUT)\n")
    _printf("    _check_leaks()\n")
    _printf("    sys.exit(int(code))\n\n")
    _printf("__all__ = ['_I32','_U32','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_u32','_i32','_cdiv','_cmod','_aset','_ainc','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_printf','_exit']\n\n")

def main(argc, argv):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, epos, str_buf, str_len, tok, tok_num, tok_id, loc_name, loc_ptr, n_loc, glb_name, glb_ptr, n_glb, fn_name, fn_ret, n_fn, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, n_ext, imp_mod, n_imp, indent, for_id, expr_is_ptr
    out_mode = 0
    main_nparams = 0
    in_hdr_mod = (-1)
    self_mod = (-1)
    if (1 if ((1 if ((argc >= 2) and (argv[1][0] == 45)) else 0) and (argv[1][1] == 45)) else 0):
        if (argv[1][2] == 101):
            emit_runtime()
            return 0
        if (argv[1][2] == 109):
            out_mode = 1
        if (argv[1][2] == 117):
            out_mode = 2
    src = _cast(_malloc((250000 * 4), 2291), _I32)
    pool = _cast(_malloc((250000 * 4), 2292), _I32)
    ebuf = _cast(_malloc((250000 * 4), 2293), _I32)
    str_buf = _cast(_malloc((16384 * 4), 2294), _I32)
    loc_name = _cast(_malloc((512 * 4), 2295), _I32)
    loc_ptr = _cast(_malloc((512 * 4), 2296), _I32)
    glb_name = _cast(_malloc((512 * 4), 2297), _I32)
    glb_ptr = _cast(_malloc((512 * 4), 2298), _I32)
    fn_name = _cast(_malloc((512 * 4), 2299), _I32)
    fn_ret = _cast(_malloc((512 * 4), 2300), _I32)
    mac_name = _cast(_malloc((256 * 4), 2301), _I32)
    mac_val = _cast(_malloc((256 * 4), 2302), _I32)
    mac_def = _cast(_malloc((256 * 4), 2303), _I32)
    n_mac = 0
    pp_active = _cast(_malloc((64 * 4), 2305), _I32)
    pp_sp = 0
    ext_name = _cast(_malloc((256 * 4), 2307), _I32)
    ext_mod = _cast(_malloc((256 * 4), 2308), _I32)
    ext_ptr = _cast(_malloc((256 * 4), 2309), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc((64 * 4), 2311), _I32)
    n_imp = 0
    if (1 if ((out_mode == 1) and (argc >= 3)) else 0):
        self_mod = pool_len
        ai = 0
        while (argv[2][ai] != 0):
            pool[pool_len] = argv[2][ai]
            pool_len += 1
            ai += 1
        pool[pool_len] = 0
        pool_len += 1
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
    def_mac(m1, 6)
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
    def_mac(m2, 600)
    src_len = 0
    while 1:
        ch = _getchar()
        if (ch < 0):
            break
        src[src_len] = ch
        src_len += 1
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
    next_tok()
    parse_program()
    if (out_mode != 1):
        _printf("if __name__ == '__main__':\n")
        if (main_nparams == 2):
            _printf("    _rc = main(len(_ARGV), _ARGV)\n")
        else:
            _printf("    _rc = main()\n")
        _printf("    sys.stdout.buffer.write(_OUT)\n")
        _printf("    _check_leaks()\n")
        _printf("    if isinstance(_rc, int) and _rc != 0:\n")
        _printf("        sys.exit(_rc)\n")
    _free(src, 2372)
    _free(pool, 2372)
    _free(ebuf, 2372)
    _free(str_buf, 2372)
    _free(loc_name, 2373)
    _free(loc_ptr, 2373)
    _free(glb_name, 2373)
    _free(glb_ptr, 2373)
    _free(fn_name, 2374)
    _free(fn_ret, 2374)
    _free(mac_name, 2375)
    _free(mac_val, 2375)
    _free(mac_def, 2375)
    _free(pp_active, 2375)
    _free(ext_name, 2376)
    _free(ext_mod, 2376)
    _free(ext_ptr, 2376)
    _free(imp_mod, 2376)
    return 0

if __name__ == '__main__':
    _rc = main(len(_ARGV), _ARGV)
    sys.stdout.buffer.write(_OUT)
    _check_leaks()
    if isinstance(_rc, int) and _rc != 0:
        sys.exit(_rc)
