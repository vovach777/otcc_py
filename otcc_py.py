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
glb_written = 0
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
fn_end_pos = 0
loop_depth = 0
outer_loop_start = 0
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
expr_prec = 0
in_sizeof = 0
opt_trap = 0
opt_strip = 0
def pool_eq(a, b):
    i = 0
    while 1:
        if pool[a + i] != pool[b + i]:
            return 0
        if pool[a + i] == 0:
            return 1
        i += 1
    return 0

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    if pool[a] != c0:
        return 0
    if c0 == 0:
        return 1
    if pool[a + 1] != c1:
        return 0
    if c1 == 0:
        return 1
    if pool[a + 2] != c2:
        return 0
    if c2 == 0:
        return 1
    if pool[a + 3] != c3:
        return 0
    if c3 == 0:
        return 1
    if pool[a + 4] != c4:
        return 0
    if c4 == 0:
        return 1
    if pool[a + 5] != c5:
        return 0
    if c5 == 0:
        return 1
    if pool[a + 6] != c6:
        return 0
    if c6 == 0:
        return 1
    if pool[a + 7] != c7:
        return 0
    if c7 == 0:
        return 1
    if pool[a + 8] != 0:
        return 0
    return 1

def ech(c):
    global epos
    ebuf[epos] = c
    epos += 1

def eend():
    global epos
    ebuf[epos] = 0
    epos += 1

def ecopy(off):
    global epos
    i = 0
    while ebuf[off + i] != 0:
        ebuf[epos] = ebuf[off + i]
        epos += 1
        i += 1

def epool(off):
    global epos
    i = 0
    while pool[off + i] != 0:
        ebuf[epos] = pool[off + i]
        epos += 1
        i += 1

def e_int(v):
    if v < 0:
        ech(45)
        v = -v
    if v >= 10:
        e_int(_cdiv(v, 10))
    ech(48 + _cmod(v, 10))

def e_s2(c0, c1):
    ech(c0)
    if c1:
        ech(c1)

def e_s4(c0, c1, c2, c3):
    ech(c0)
    if c1:
        ech(c1)
    if c2:
        ech(c2)
    if c3:
        ech(c3)

def e_s6(c0, c1, c2, c3, c4, c5):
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
    i = 0
    while ebuf[off + i] != 0:
        _putchar(ebuf[off + i])
        i += 1

def print_pool(off):
    i = 0
    while pool[off + i] != 0:
        _putchar(pool[off + i])
        i += 1

def is_py_kw(off):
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
    i = 0
    while i < n_ext:
        if pool_eq(ext_name[i], name_off):
            return i
        i += 1
    return -1

def nl():
    global out_line
    _putchar(10)
    out_line += 1

def rec_line(c_ln):
    global n_lmap
    if 1 if n_lmap < 32760 and (1 if n_lmap == 0 or lmap_c[n_lmap - 1] != c_ln else 0) else 0:
        lmap_py[n_lmap] = out_line + 1
        lmap_c[n_lmap] = c_ln
        n_lmap += 1

def err_str(off):
    i = off
    while pool[i] != 0:
        _fprintf(stderr, "%c", pool[i])
        i += 1

def err_loc():
    err_str(cur_file)
    _fprintf(stderr, ":%d: error: ", src_line)

def warn_loc():
    global err_count
    err_str(cur_file)
    if opt_werror:
        _fprintf(stderr, ":%d: error: ", src_line)
        err_count += 1
    else:
        _fprintf(stderr, ":%d: warning: ", src_line)

def eu_reset():
    global n_eu_calls, n_eu_mod, n_eu_read
    n_eu_calls = 0
    n_eu_mod = 0
    n_eu_read = 0

def eu_has(arr, n, name_off):
    i = 0
    while i < n:
        if pool_eq(arr[i], name_off):
            return 1
        i += 1
    return 0

def eu_note_read(name_off):
    global n_eu_read
    if in_sizeof:
        return
    if eu_has(eu_mod, n_eu_mod, name_off):
        warn_loc()
        _fprintf(stderr, "unsequenced modification and access to '")
        err_str(name_off)
        _fprintf(stderr, "'\n")
    if 1 if n_eu_read < 120 and (0 if eu_has(eu_read, n_eu_read, name_off) else 1) else 0:
        eu_read[((n_eu_read := n_eu_read + 1) - 1)] = name_off

def eu_note_mod(name_off):
    global n_eu_mod
    if in_sizeof:
        return
    if 1 if eu_has(eu_mod, n_eu_mod, name_off) or eu_has(eu_read, n_eu_read, name_off) else 0:
        warn_loc()
        _fprintf(stderr, "unsequenced modification and access to '")
        err_str(name_off)
        _fprintf(stderr, "'\n")
    if 1 if n_eu_mod < 120 and (0 if eu_has(eu_mod, n_eu_mod, name_off) else 1) else 0:
        eu_mod[((n_eu_mod := n_eu_mod + 1) - 1)] = name_off

def err_tok_name(t):
    if t == 0:
        _fprintf(stderr, "EOF")
    elif t == 1:
        _fprintf(stderr, "number")
    elif t == 2:
        _fprintf(stderr, "string")
    elif t == 3:
        _fprintf(stderr, "'")
        err_str(tok_id)
        _fprintf(stderr, "'")
    elif t == 10:
        _fprintf(stderr, "'int'")
    elif t == 11:
        _fprintf(stderr, "'void'")
    elif t == 12:
        _fprintf(stderr, "'if'")
    elif t == 13:
        _fprintf(stderr, "'else'")
    elif t == 14:
        _fprintf(stderr, "'while'")
    elif t == 15:
        _fprintf(stderr, "'for'")
    elif t == 16:
        _fprintf(stderr, "'return'")
    elif t == 17:
        _fprintf(stderr, "'break'")
    elif t == 18:
        _fprintf(stderr, "'continue'")
    elif t == 130:
        _fprintf(stderr, "'char'")
    elif t == 131:
        _fprintf(stderr, "'short'")
    elif t == 132:
        _fprintf(stderr, "'unsigned'")
    elif t == 133:
        _fprintf(stderr, "'signed'")
    elif t == 134:
        _fprintf(stderr, "'sizeof'")
    elif t == 135:
        _fprintf(stderr, "'extern'")
    elif t == 136:
        _fprintf(stderr, "'static'")
    elif t == 137:
        _fprintf(stderr, "'const'")
    elif t == 138:
        _fprintf(stderr, "'long'")
    elif 1 if t >= 32 and t < 127 else 0:
        _fprintf(stderr, "'%c'", t)
    else:
        _fprintf(stderr, "token(%d)", t)

def add_ext(name_off, mod_off, is_ptr, bt):
    global n_ext
    if find_ext(name_off) >= 0:
        return
    ext_name[n_ext] = name_off
    ext_mod[n_ext] = mod_off
    ext_ptr[n_ext] = is_ptr
    ext_bt[n_ext] = bt
    n_ext += 1

def ensure_mod_import(mod_off):
    global n_imp
    i = 0
    while i < n_imp:
        if pool_eq(imp_mod[i], mod_off):
            return
        i += 1
    imp_mod[n_imp] = mod_off
    n_imp += 1
    _printf("import ")
    print_pool(mod_off)
    nl()

def e_py_ident(off):
    if 1 if find_loc(off) < 0 and find_glb(off) < 0 else 0:
        ei = find_ext(off)
        if ei >= 0:
            epool(ext_mod[ei])
            ech(46)
    if is_py_kw(off):
        ech(118)
        ech(95)
    epool(off)

def print_py_ident(off):
    if 1 if find_loc(off) < 0 and find_glb(off) < 0 else 0:
        ei = find_ext(off)
        if ei >= 0:
            print_pool(ext_mod[ei])
            _putchar(46)
    if is_py_kw(off):
        _printf("v_")
    print_pool(off)

def emit_indent():
    i = 0
    while i < indent:
        _printf("    ")
        i += 1

def ecopy_p(off, prec, min_prec):
    if prec < min_prec:
        ech(40)
        ecopy(off)
        ech(41)
    else:
        ecopy(off)

def str_is_plain_ascii():
    i = 0
    while i < str_len:
        c = str_buf[i] & 255
        if 1 if c == 0 or c >= 128 else 0:
            return 0
        i += 1
    return 1

def e_py_str_body():
    ech(34)
    i = 0
    while i < str_len:
        c = str_buf[i] & 255
        if c == 10:
            ech(92)
            ech(110)
        elif c == 9:
            ech(92)
            ech(116)
        elif c == 13:
            ech(92)
            ech(114)
        elif c == 92:
            ech(92)
            ech(92)
        elif c == 34:
            ech(92)
            ech(34)
        elif 1 if c < 32 or c >= 127 else 0:
            hi = c >> 4 & 15
            lo = c & 15
            ech(92)
            ech(120)
            ech(48 + hi if hi < 10 else 97 + hi - 10)
            ech(48 + lo if lo < 10 else 97 + lo - 10)
        else:
            ech(c)
        i += 1
    ech(34)

def e_py_string():
    e_s6(95, 115, 116, 114, 40, 98)
    e_py_str_body()
    ech(41)

def is_alpha(c):
    if 1 if c >= 97 and c <= 122 else 0:
        return 1
    if 1 if c >= 65 and c <= 90 else 0:
        return 1
    if c == 95:
        return 1
    return 0

def is_digit(c):
    if 1 if c >= 48 and c <= 57 else 0:
        return 1
    return 0

def is_hex(c):
    if 1 if c >= 48 and c <= 57 else 0:
        return 1
    if 1 if c >= 97 and c <= 102 else 0:
        return 1
    if 1 if c >= 65 and c <= 70 else 0:
        return 1
    return 0

def hex_val(c):
    if 1 if c >= 48 and c <= 57 else 0:
        return c - 48
    if 1 if c >= 97 and c <= 102 else 0:
        return c - 97 + 10
    return c - 65 + 10

def parse_esc():
    global src_pos
    c = src[src_pos]
    src_pos += 1
    if c == 110:
        return 10
    if c == 116:
        return 9
    if c == 114:
        return 13
    if c == 48:
        return 0
    if c == 120:
        v = 0
        while 1 if src_pos < src_len and is_hex(src[src_pos]) else 0:
            v = v * 16 + hex_val(src[src_pos])
            src_pos += 1
        return v & 255
    return c

def find_mac(name_off):
    i = 0
    while i < n_mac:
        if pool_eq(mac_name[i], name_off):
            return i
        i += 1
    return -1

def is_mac_def(name_off):
    i = find_mac(name_off)
    if 1 if i >= 0 and mac_def[i] else 0:
        return 1
    return 0

def def_mac(name_off, val):
    global n_mac
    i = find_mac(name_off)
    if i >= 0:
        mac_val[i] = val
        mac_def[i] = 1
        return
    mac_name[n_mac] = name_off
    mac_val[n_mac] = val
    mac_def[n_mac] = 1
    n_mac += 1

def undef_mac(name_off):
    i = find_mac(name_off)
    if i >= 0:
        mac_def[i] = 0

def pp_skip_hspace():
    global src_pos
    while 1 if src_pos < src_len and (1 if src[src_pos] == 32 or src[src_pos] == 9 else 0) else 0:
        src_pos += 1

def pp_skip_line():
    global src_pos, src_line
    while 1 if src_pos < src_len and src[src_pos] != 10 else 0:
        src_pos += 1
    if src_pos < src_len:
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src_pos, pool_len
    start = pool_len
    while 1 if src_pos < src_len and (1 if is_alpha(src[src_pos]) or is_digit(src[src_pos]) else 0) else 0:
        pool[pool_len] = src[src_pos]
        pool_len += 1
        src_pos += 1
    pool[pool_len] = 0
    pool_len += 1
    return start

def pp_read_atom():
    global src_pos
    pp_skip_hspace()
    if 1 if (1 if src_pos >= src_len or src[src_pos] == 10 else 0) or src[src_pos] == 13 else 0:
        return 0
    neg = 0
    if src[src_pos] == 45:
        neg = 1
        src_pos += 1
        pp_skip_hspace()
    if 1 if src_pos < src_len and is_digit(src[src_pos]) else 0:
        v = 0
        if 1 if (1 if src[src_pos] == 48 and src_pos + 1 < src_len else 0) and (1 if src[src_pos + 1] == 120 or src[src_pos + 1] == 88 else 0) else 0:
            src_pos += 2
            while 1 if src_pos < src_len and is_hex(src[src_pos]) else 0:
                v = v * 16 + hex_val(src[src_pos])
                src_pos += 1
        else:
            while 1 if src_pos < src_len and is_digit(src[src_pos]) else 0:
                v = v * 10 + (src[src_pos] - 48)
                src_pos += 1
        return -v if neg else v
    if 1 if src_pos < src_len and is_alpha(src[src_pos]) else 0:
        id = pp_read_ident()
        idx = find_mac(id)
        v = 0
        if 1 if idx >= 0 and mac_def[idx] else 0:
            v = mac_val[idx]
        return -v if neg else v
    return 0

def pp_eval_if():
    global src_pos
    lhs = pp_read_atom()
    pp_skip_hspace()
    if 1 if (1 if src_pos >= src_len or src[src_pos] == 10 else 0) or src[src_pos] == 13 else 0:
        return lhs != 0
    c1 = src[src_pos]
    c2 = 0
    if src_pos + 1 < src_len:
        c2 = src[src_pos + 1]
    if 1 if c1 == 62 and c2 == 61 else 0:
        src_pos += 2
        return lhs >= pp_read_atom()
    if 1 if c1 == 60 and c2 == 61 else 0:
        src_pos += 2
        return lhs <= pp_read_atom()
    if 1 if c1 == 61 and c2 == 61 else 0:
        src_pos += 2
        return lhs == pp_read_atom()
    if 1 if c1 == 33 and c2 == 61 else 0:
        src_pos += 2
        return lhs != pp_read_atom()
    if c1 == 62:
        src_pos += 1
        return lhs > pp_read_atom()
    if c1 == 60:
        src_pos += 1
        return lhs < pp_read_atom()
    return lhs != 0

def handle_pp():
    global src, src_pos, src_len, src_line, pool_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, pp_sp, in_hdr_mod, cur_file
    src_pos += 1
    pp_skip_hspace()
    dir = pp_read_ident()
    cur_act = 1 if pp_sp == 0 or pp_active[pp_sp - 1] else 0
    if pool_eq_lit(dir, 105, 102, 100, 101, 102, 0, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        pp_active[pp_sp] = 1 if (1 if cur_act and is_mac_def(id) else 0) else 0
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 110, 100, 101, 102, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        pp_active[pp_sp] = 1 if (1 if cur_act and (0 if is_mac_def(id) else 1) else 0) else 0
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 0, 0, 0, 0, 0, 0):
        cond = pp_eval_if()
        pp_active[pp_sp] = 1 if (1 if cur_act and cond else 0) else 0
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = pp_active[pp_sp - 2] if pp_sp > 1 else 1
            pp_active[pp_sp - 1] = 1 if (1 if parent and (0 if pp_active[pp_sp - 1] else 1) else 0) else 0
    elif pool_eq_lit(dir, 101, 110, 100, 105, 102, 0, 0, 0):
        if pp_sp > 0:
            pp_sp -= 1
    elif pool_eq_lit(dir, 100, 101, 102, 105, 110, 101, 0, 0):
        if cur_act:
            pp_skip_hspace()
            id = pp_read_ident()
            pp_skip_hspace()
            val = 1
            if 1 if (1 if (1 if src_pos < src_len and src[src_pos] != 10 else 0) and src[src_pos] != 13 else 0) and src[src_pos] != 47 else 0:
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
            if 1 if src_pos < src_len and src[src_pos] == 34 else 0:
                src_pos += 1
                fname = _cast(_malloc(256, 703), 'B')
                fl = 0
                while 1 if (1 if src_pos < src_len and src[src_pos] != 34 else 0) and fl < 250 else 0:
                    fname[fl] = src[src_pos]
                    fl += 1
                    src_pos += 1
                fname[fl] = 0
                inc_line = src_line
                if 1 if src_pos < src_len and src[src_pos] == 34 else 0:
                    src_pos += 1
                pp_skip_line()
                base = 0
                k = 0
                while k < fl:
                    if 1 if fname[k] == 47 or fname[k] == 92 else 0:
                        base = k + 1
                    k += 1
                mod_off = pool_len
                k = base
                while 1 if k < fl and fname[k] != 46 else 0:
                    pool[pool_len] = fname[k]
                    pool_len += 1
                    k += 1
                pool[pool_len] = 0
                pool_len += 1
                hfile_off = pool_len
                k = 0
                while k < fl:
                    pool[pool_len] = fname[k]
                    pool_len += 1
                    k += 1
                pool[pool_len] = 0
                pool_len += 1
                fp = _cast(0, _I32)
                pbuf = _cast(_malloc(512, 744), 'B')
                last_sl = -1
                k = 0
                while pool[cur_file + k] != 0:
                    if 1 if pool[cur_file + k] == 47 or pool[cur_file + k] == 92 else 0:
                        last_sl = k
                    k += 1
                if 1 if last_sl >= 0 and fname[0] != 47 else 0:
                    pl = 0
                    k = 0
                    while 1 if k <= last_sl and pl < 250 else 0:
                        pbuf[((pl := pl + 1) - 1)] = pool[cur_file + k]
                        k += 1
                    k = 0
                    while 1 if k < fl and pl < 500 else 0:
                        pbuf[((pl := pl + 1) - 1)] = fname[((k := k + 1) - 1)]
                    pbuf[pl] = 0
                    fp = _cast(___fopen_r(pbuf), _I32)
                if fp == 0:
                    fp = _cast(___fopen_r(fname), _I32)
                ii = 0
                while 1 if fp == 0 and ii < n_inc else 0:
                    pl = 0
                    d = inc_dirs[ii]
                    while 1 if pool[d] != 0 and pl < 250 else 0:
                        pbuf[((pl := pl + 1) - 1)] = pool[((d := d + 1) - 1)]
                    if 1 if pl > 0 and pbuf[pl - 1] != 47 else 0:
                        pbuf[((pl := pl + 1) - 1)] = 47
                    k = 0
                    while 1 if k < fl and pl < 500 else 0:
                        pbuf[((pl := pl + 1) - 1)] = fname[((k := k + 1) - 1)]
                    pbuf[pl] = 0
                    fp = _cast(___fopen_r(pbuf), _I32)
                    ii += 1
                _free(pbuf, 775)
                _free(fname, 776)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hbuf = _cast(_malloc(131072 * 4, 784), _I32)
                hlen = 0
                while hlen < 131060:
                    ch = ___fgetc(fp)
                    if ch < 0:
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
                if out_mode != 0:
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
                _free(hbuf, 806)
                return
    pp_skip_line()

def is_mem_fn(a):
    if pool_eq_lit(a, 109, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 99, 97, 108, 108, 111, 99, 0, 0):
        return 1
    if pool_eq_lit(a, 102, 114, 101, 101, 0, 0, 0, 0):
        return 1
    return 0

def is_bitwidth(a):
    if 1 if pool[a] != 95 or pool[a + 1] != 95 else 0:
        return 0
    if 1 if (1 if pool[a + 2] != 98 or pool[a + 3] != 105 else 0) or pool[a + 4] != 116 else 0:
        return 0
    if 1 if (1 if pool[a + 5] != 119 or pool[a + 6] != 105 else 0) or pool[a + 7] != 100 else 0:
        return 0
    if 1 if (1 if pool[a + 8] != 116 or pool[a + 9] != 104 else 0) or pool[a + 10] != 0 else 0:
        return 0
    return 1

def next_tok():
    global src_pos, src_line, pool_len, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, err_count
    while 1:
        while 1 if src_pos < src_len and (1 if (1 if (1 if src[src_pos] == 32 or src[src_pos] == 9 else 0) or src[src_pos] == 13 else 0) or src[src_pos] == 10 else 0) else 0:
            if src[src_pos] == 10:
                src_line += 1
            src_pos += 1
        if src_pos >= src_len:
            tok = 0
            return
        if src[src_pos] == 35:
            handle_pp()
            continue
        if 1 if pp_sp > 0 and (0 if pp_active[pp_sp - 1] else 1) else 0:
            pp_skip_line()
            continue
        if 1 if (1 if src[src_pos] == 47 and src_pos + 1 < src_len else 0) and src[src_pos + 1] == 47 else 0:
            while 1 if src_pos < src_len and src[src_pos] != 10 else 0:
                src_pos += 1
            continue
        if 1 if (1 if src[src_pos] == 47 and src_pos + 1 < src_len else 0) and src[src_pos + 1] == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if src[src_pos] == 42 and src[src_pos + 1] == 47 else 0) else 1) else 0:
                if src[src_pos] == 10:
                    src_line += 1
                src_pos += 1
            if src_pos + 1 < src_len:
                src_pos += 2
            continue
        break
    c = src[src_pos]
    if is_digit(c):
        v = 0
        nstart = pool_len
        if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if src[src_pos + 1] == 120 or src[src_pos + 1] == 88 else 0) else 0:
            pool[((pool_len := pool_len + 1) - 1)] = 48
            pool[((pool_len := pool_len + 1) - 1)] = 120
            src_pos += 2
            while 1 if src_pos < src_len and is_hex(src[src_pos]) else 0:
                pool[((pool_len := pool_len + 1) - 1)] = src[src_pos]
                if v < 134217728:
                    v = v * 16 + hex_val(src[src_pos])
                src_pos += 1
        else:
            while 1 if src_pos < src_len and is_digit(src[src_pos]) else 0:
                pool[((pool_len := pool_len + 1) - 1)] = src[src_pos]
                if v < 214748364:
                    v = v * 10 + (src[src_pos] - 48)
                src_pos += 1
        pool[((pool_len := pool_len + 1) - 1)] = 0
        is_u = 0
        l_cnt = 0
        while 1 if src_pos < src_len and (1 if (1 if (1 if src[src_pos] == 117 or src[src_pos] == 85 else 0) or src[src_pos] == 108 else 0) or src[src_pos] == 76 else 0) else 0:
            if 1 if src[src_pos] == 117 or src[src_pos] == 85 else 0:
                is_u = 1
            else:
                l_cnt += 1
            src_pos += 1
        if l_cnt >= 2:
            err_loc()
            _fprintf(stderr, "long long literal suffix is not supported\n")
            err_count += 1
        tok = 1
        tok_num = v
        tok_is_uns = is_u
        tok_num_str = nstart
        return
    if c == 39:
        src_pos += 1
        v = 0
        if src[src_pos] == 92:
            src_pos += 1
            v = parse_esc()
        else:
            v = src[src_pos]
            src_pos += 1
        if src[src_pos] == 39:
            src_pos += 1
        if 1 if v >= 128 and v < 256 else 0:
            v = v - 256
        tok = 1
        tok_num = v
        tok_is_uns = 0
        tok_num_str = -1
        return
    if c == 34:
        src_pos += 1
        str_len = 0
        while 1 if src_pos < src_len and src[src_pos] != 34 else 0:
            ch = 0
            if src[src_pos] == 92:
                src_pos += 1
                ch = parse_esc()
            else:
                ch = src[src_pos]
                src_pos += 1
            str_buf[str_len] = ch
            str_len += 1
        if src[src_pos] == 34:
            src_pos += 1
        tok = 2
        return
    if is_alpha(c):
        start = pool_len
        while 1 if src_pos < src_len and (1 if is_alpha(src[src_pos]) or is_digit(src[src_pos]) else 0) else 0:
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
        if 1 if midx >= 0 and mac_def[midx] else 0:
            tok = 1
            tok_num = mac_val[midx]
            tok_is_uns = 0
            tok_num_str = -1
            return
        tok = 3
        return
    c2 = 0
    if src_pos + 1 < src_len:
        c2 = src[src_pos + 1]
    if 1 if c == 61 and c2 == 61 else 0:
        src_pos += 2
        tok = 20
        return
    if 1 if c == 33 and c2 == 61 else 0:
        src_pos += 2
        tok = 21
        return
    if 1 if c == 60 and c2 == 61 else 0:
        src_pos += 2
        tok = 22
        return
    if 1 if c == 62 and c2 == 61 else 0:
        src_pos += 2
        tok = 23
        return
    if 1 if c == 38 and c2 == 38 else 0:
        src_pos += 2
        tok = 24
        return
    if 1 if c == 124 and c2 == 124 else 0:
        src_pos += 2
        tok = 25
        return
    c3 = 0
    if src_pos + 2 < src_len:
        c3 = src[src_pos + 2]
    if 1 if (1 if c == 60 and c2 == 60 else 0) and c3 == 61 else 0:
        src_pos += 3
        tok = 35
        return
    if 1 if (1 if c == 62 and c2 == 62 else 0) and c3 == 61 else 0:
        src_pos += 3
        tok = 36
        return
    if 1 if c == 60 and c2 == 60 else 0:
        src_pos += 2
        tok = 26
        return
    if 1 if c == 62 and c2 == 62 else 0:
        src_pos += 2
        tok = 27
        return
    if 1 if c == 43 and c2 == 43 else 0:
        src_pos += 2
        tok = 28
        return
    if 1 if c == 45 and c2 == 45 else 0:
        src_pos += 2
        tok = 29
        return
    if 1 if c == 43 and c2 == 61 else 0:
        src_pos += 2
        tok = 30
        return
    if 1 if c == 45 and c2 == 61 else 0:
        src_pos += 2
        tok = 31
        return
    if 1 if c == 42 and c2 == 61 else 0:
        src_pos += 2
        tok = 32
        return
    if 1 if c == 47 and c2 == 61 else 0:
        src_pos += 2
        tok = 33
        return
    if 1 if c == 37 and c2 == 61 else 0:
        src_pos += 2
        tok = 34
        return
    src_pos += 1
    tok = c

def expect(ch):
    if tok != ch:
        err_loc()
        _fprintf(stderr, "expected ")
        err_tok_name(ch)
        _fprintf(stderr, ", got ")
        err_tok_name(tok)
        _fprintf(stderr, "\n")
        _exit(1)
    next_tok()

def is_type_tok(t):
    if 1 if t == 10 or t == 11 else 0:
        return 1
    if 1 if t >= 130 and t <= 133 else 0:
        return 1
    if 1 if (1 if t == 136 or t == 137 else 0) or t == 138 else 0:
        return 1
    return 0

def bt_size(bt):
    if 1 if bt == 2 or bt == 3 else 0:
        return 1
    if 1 if bt == 4 or bt == 5 else 0:
        return 2
    return 4

def parse_base_type():
    global err_count
    is_uns = 0
    kind = 0
    l_cnt = 0
    while is_type_tok(tok):
        if tok == 132:
            is_uns = 1
        elif tok == 130:
            kind = 1
        elif tok == 131:
            kind = 2
        elif tok == 11:
            kind = 3
        elif tok == 138:
            l_cnt += 1
        next_tok()
    if l_cnt >= 2:
        err_loc()
        _fprintf(stderr, "long long is not supported (long is 4 bytes)\n")
        err_count += 1
    if kind == 3:
        return 7
    if kind == 1:
        return 3 if is_uns else 2
    if kind == 2:
        return 5 if is_uns else 4
    return 6 if is_uns else 1

def check_unsigned_scalar(name, bt, pk, arr_n):
    global err_count
    if 1 if (1 if pk == 0 and arr_n == 0 else 0) and (1 if (1 if bt == 3 or bt == 5 else 0) or bt == 6 else 0) else 0:
        err_loc()
        _fprintf(stderr, "unsigned scalar '")
        err_str(name)
        _fprintf(stderr, "' is not supported; use unsigned pointer/array or explicit cast\n")
        err_count += 1

def e_fmt_tok(bt):
    if bt == 2:
        ech(39)
        ech(98)
        ech(39)
    elif bt == 3:
        ech(39)
        ech(66)
        ech(39)
    elif bt == 4:
        ech(39)
        ech(104)
        ech(39)
    elif bt == 5:
        ech(39)
        ech(72)
        ech(39)
    elif bt == 6:
        e_s4(95, 85, 51, 50)
    else:
        e_s4(95, 73, 51, 50)

def print_fmt_tok(bt):
    if bt == 2:
        _printf("'b'")
    elif bt == 3:
        _printf("'B'")
    elif bt == 4:
        _printf("'h'")
    elif bt == 5:
        _printf("'H'")
    elif bt == 6:
        _printf("_U32")
    else:
        _printf("_I32")

def find_loc(name_off):
    i = n_loc - 1
    while i >= 0:
        if pool_eq(loc_name[i], name_off):
            return i
        i -= 1
    return -1

def find_glb(name_off):
    i = n_glb - 1
    while i >= 0:
        if pool_eq(glb_name[i], name_off):
            return i
        i -= 1
    return -1

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    global n_loc
    loc_name[n_loc] = name_off
    loc_ptr[n_loc] = is_ptr
    loc_bt[n_loc] = bt
    loc_arr[n_loc] = arr_n
    loc_esc[n_loc] = is_esc
    n_loc += 1

def is_esc_name(name_off):
    i = 0
    while i < n_esc:
        if pool_eq(esc_name[i], name_off):
            return 1
        i += 1
    return 0

def is_loc_esc(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return loc_esc[idx]
    return 0

def get_sym_bt(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return loc_bt[idx]
    idx = find_glb(name_off)
    if idx >= 0:
        return glb_bt[idx]
    idx = find_ext(name_off)
    if idx >= 0:
        return ext_bt[idx]
    return 1

def get_sym_arr(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return loc_arr[idx]
    idx = find_glb(name_off)
    if idx >= 0:
        return glb_arr[idx]
    return 0

def scan_fn_body():
    global pool_len, n_esc, fn_has_stack, fn_end_pos
    n_esc = 0
    fn_has_stack = 0
    gi = 0
    while gi < n_glb:
        glb_written[gi] = 0
        gi += 1
    floc = _cast(_malloc(256 * 4, 1160), _I32)
    n_floc = 0
    p = src_pos
    depth = 1
    prev_ch = 123
    after_type = 0
    prev_incdec = 0
    while 1 if p < src_len and depth > 0 else 0:
        c = src[p]
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[p + 1] == 47 else 0:
            p += 2
            while 1 if p < src_len and src[p] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[p + 1] == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if src[p] == 42 and src[p + 1] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and src[p] != q else 0:
                if 1 if src[p] == 92 and p + 1 < src_len else 0:
                    p += 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            prev_ch = q
            prev_incdec = 0
            continue
        if 1 if (1 if (1 if c == 43 and p + 1 < src_len else 0) and src[p + 1] == 43 else 0) or (1 if (1 if c == 45 and p + 1 < src_len else 0) and src[p + 1] == 45 else 0) else 0:
            p += 2
            prev_ch = c
            prev_incdec = 1
            continue
        if c == 123:
            depth += 1
            prev_ch = c
            after_type = 0
            prev_incdec = 0
            p += 1
            continue
        if c == 125:
            depth -= 1
            prev_ch = c
            after_type = 0
            prev_incdec = 0
            p += 1
            continue
        if 1 if (1 if (1 if c == 59 or c == 40 else 0) or c == 41 else 0) or c == 61 else 0:
            prev_ch = c
            after_type = 0
            prev_incdec = 0
            p += 1
            continue
        if c == 91:
            if after_type:
                fn_has_stack = 1
            prev_ch = c
            prev_incdec = 0
            p += 1
            continue
        if c == 38:
            prev_incdec = 0
            if 1 if p + 1 < src_len and src[p + 1] == 38 else 0:
                p += 2
                prev_ch = 38
                continue
            is_unary_amp = 1
            if 1 if (1 if (1 if is_alpha(prev_ch) or is_digit(prev_ch) else 0) or prev_ch == 41 else 0) or prev_ch == 93 else 0:
                is_unary_amp = 0
            p += 1
            if is_unary_amp:
                while 1 if p < src_len and (1 if src[p] == 32 or src[p] == 9 else 0) else 0:
                    p += 1
                if 1 if p < src_len and is_alpha(src[p]) else 0:
                    id_s = pool_len
                    while 1 if p < src_len and (1 if is_alpha(src[p]) or is_digit(src[p]) else 0) else 0:
                        pool[((pool_len := pool_len + 1) - 1)] = src[((p := p + 1) - 1)]
                    pool[((pool_len := pool_len + 1) - 1)] = 0
                    q = p
                    while 1 if q < src_len and (1 if src[q] == 32 or src[q] == 9 else 0) else 0:
                        q += 1
                    if 1 if q >= src_len or src[q] != 91 else 0:
                        if 1 if (0 if is_esc_name(id_s) else 1) and n_esc < 120 else 0:
                            esc_name[((n_esc := n_esc + 1) - 1)] = id_s
                            fn_has_stack = 1
                    prev_ch = 97
                    continue
            prev_ch = 38
            continue
        if is_alpha(c):
            saved_pl = pool_len
            while 1 if p < src_len and (1 if is_alpha(src[p]) or is_digit(src[p]) else 0) else 0:
                pool[((pool_len := pool_len + 1) - 1)] = src[((p := p + 1) - 1)]
            pool[((pool_len := pool_len + 1) - 1)] = 0
            is_tk = 1 if (1 if (1 if (1 if (1 if (1 if (1 if pool_eq_lit(saved_pl, 105, 110, 116, 0, 0, 0, 0, 0) or pool_eq_lit(saved_pl, 99, 104, 97, 114, 0, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 115, 104, 111, 114, 116, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 108, 111, 110, 103, 0, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 117, 110, 115, 105, 103, 110, 101, 100) else 0) or pool_eq_lit(saved_pl, 115, 105, 103, 110, 101, 100, 0, 0) else 0) or pool_eq_lit(saved_pl, 99, 111, 110, 115, 116, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 115, 116, 97, 116, 105, 99, 0, 0) else 0
            if is_tk:
                after_type = 1
                pool_len = saved_pl
            elif after_type:
                q = p
                while 1 if q < src_len and (1 if src[q] == 32 or src[q] == 9 else 0) else 0:
                    q += 1
                if 1 if (1 if q < src_len and src[q] != 41 else 0) and n_floc < 256 else 0:
                    floc[((n_floc := n_floc + 1) - 1)] = saved_pl
                else:
                    pool_len = saved_pl
            else:
                gidx = find_glb(saved_pl)
                if 1 if gidx >= 0 and glb_arr[gidx] == 0 else 0:
                    is_fl = 0
                    fi = 0
                    while fi < n_floc:
                        if pool_eq(floc[fi], saved_pl):
                            is_fl = 1
                            break
                        fi += 1
                    if 0 if is_fl else 1:
                        wr = prev_incdec
                        q = p
                        while 1 if q < src_len and (1 if (1 if (1 if src[q] == 32 or src[q] == 9 else 0) or src[q] == 10 else 0) or src[q] == 13 else 0) else 0:
                            q += 1
                        if 1 if (0 if wr else 1) and q < src_len else 0:
                            nc = src[q]
                            nc2 = src[q + 1] if q + 1 < src_len else 0
                            nc3 = src[q + 2] if q + 2 < src_len else 0
                            if 1 if nc == 61 and nc2 != 61 else 0:
                                wr = 1
                            elif 1 if (1 if nc == 43 and nc2 == 43 else 0) or (1 if nc == 45 and nc2 == 45 else 0) else 0:
                                wr = 1
                            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if nc == 43 or nc == 45 else 0) or nc == 42 else 0) or nc == 47 else 0) or nc == 37 else 0) or nc == 38 else 0) or nc == 124 else 0) or nc == 94 else 0) and nc2 == 61 else 0:
                                wr = 1
                            elif 1 if (1 if (1 if nc == 60 and nc2 == 60 else 0) or (1 if nc == 62 and nc2 == 62 else 0) else 0) and nc3 == 61 else 0:
                                wr = 1
                        if wr:
                            glb_written[gidx] = 1
                pool_len = saved_pl
            prev_ch = 97
            prev_incdec = 0
            continue
        prev_ch = c
        prev_incdec = 0
        p += 1
    fn_end_pos = p
    _free(floc, 1301)

def find_fn(name_off):
    i = 0
    while i < n_fn:
        if pool_eq(fn_name[i], name_off):
            return i
        i += 1
    return -1

def reg_fn(name_off, ret_kind, def_kind, is_stat, dline):
    global n_fn, err_count
    i = find_fn(name_off)
    if i >= 0:
        fn_ret[i] = ret_kind
        if def_kind == 1:
            if fn_def[i] == 1:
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
        elif 1 if def_kind == 2 and fn_def[i] == 0 else 0:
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
    return n_fn - 1

def get_fn_ret(name_off):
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if pool[name_off] == 95 and pool[name_off + 1] == 95 else 0) and pool[name_off + 2] == 102 else 0) and pool[name_off + 3] == 111 else 0) and pool[name_off + 4] == 112 else 0) and pool[name_off + 5] == 101 else 0) and pool[name_off + 6] == 110 else 0) and pool[name_off + 7] == 95 else 0) and pool[name_off + 8] == 114 else 0) and pool[name_off + 9] == 0 else 0:
        return 7
    i = 0
    while i < n_fn:
        if pool_eq(fn_name[i], name_off):
            return fn_ret[i]
        i += 1
    return 0

def is_sym_ptr(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return loc_ptr[idx]
    idx = find_glb(name_off)
    if idx >= 0:
        return glb_ptr[idx]
    idx = find_ext(name_off)
    if idx >= 0:
        return ext_ptr[idx]
    return 0

def is_builtin_fn(name_off):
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if pool[name_off] == 95 and pool[name_off + 1] == 95 else 0) and pool[name_off + 2] == 102 else 0) and pool[name_off + 3] == 111 else 0) and pool[name_off + 4] == 112 else 0) and pool[name_off + 5] == 101 else 0) and pool[name_off + 6] == 110 else 0) and pool[name_off + 7] == 95 else 0) and pool[name_off + 8] == 114 else 0) and pool[name_off + 9] == 0 else 0:
        return 1
    return 0

def parse_primary():
    global n_eu_calls, expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    if tok == 1:
        s = epos
        if tok_num_str >= 0:
            epool(tok_num_str)
        else:
            e_int(tok_num)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = tok_is_uns
        expr_sz = 4
        expr_prec = 12 if (1 if tok_num_str < 0 and tok_num < 0 else 0) else 100
        next_tok()
        return s
    if tok == 2:
        s = epos
        e_py_string()
        eend()
        expr_is_ptr = 2
        expr_is_u32 = 0
        expr_sz = str_len + 1
        expr_prec = 100
        next_tok()
        return s
    if tok == 40:
        next_tok()
        cur = parse_expr()
        ip = expr_is_ptr
        iu = expr_is_u32
        isz = expr_sz
        iprec = expr_prec
        expect(41)
        while tok == 91:
            next_tok()
            idx = parse_expr()
            expect(93)
            nxt = epos
            ecopy_p(cur, iprec, 100)
            ech(91)
            ecopy(idx)
            ech(93)
            eend()
            cur = nxt
            iprec = 100
            isz = bt_size(ip) if (1 if ip >= 1 and ip <= 6 else 0) else 4
            iu = 1 if ip == 6 else 0
            ip = 0
        expr_is_ptr = ip
        expr_is_u32 = iu
        expr_sz = isz
        expr_prec = iprec
        return cur
    if tok == 3:
        name = tok_id
        next_tok()
        if tok == 40:
            call_line = src_line
            prev_calls = n_eu_calls
            next_tok()
            args = _cast(_malloc(32 * 4, 1459), _I32)
            arg_precs = _cast(_malloc(32 * 4, 1460), _I32)
            nargs = 0
            is_pf = pool_eq_lit(name, 112, 114, 105, 110, 116, 102, 0, 0)
            is_fpf = pool_eq_lit(name, 102, 112, 114, 105, 110, 116, 102, 0)
            if tok != 41:
                while 1:
                    if 1 if (1 if (1 if (1 if is_pf and nargs == 0 else 0) or (1 if is_fpf and nargs == 1 else 0) else 0) and tok == 2 else 0) and str_is_plain_ascii() else 0:
                        q = src_pos
                        while 1 if q < src_len and (1 if (1 if (1 if src[q] == 32 or src[q] == 9 else 0) or src[q] == 10 else 0) or src[q] == 13 else 0) else 0:
                            q += 1
                        if 1 if q < src_len and (1 if src[q] == 44 or src[q] == 41 else 0) else 0:
                            ps = epos
                            e_py_str_body()
                            eend()
                            args[nargs] = ps
                            arg_precs[nargs] = 100
                            nargs += 1
                            next_tok()
                            if tok == 44:
                                next_tok()
                                continue
                            break
                    args[nargs] = parse_assign()
                    arg_precs[nargs] = expr_prec
                    nargs += 1
                    if tok == 44:
                        next_tok()
                        continue
                    break
            expect(41)
            if 1 if (0 if in_sizeof else 1) and (0 if is_bitwidth(name) else 1) else 0:
                fidx = find_fn(name)
                if 1 if fidx >= 0 and (0 if fn_called[fidx] else 1) else 0:
                    fn_called[fidx] = 1
                    fn_cfile[fidx] = cur_file
                    fn_cline[fidx] = call_line
                if 1 if opt_pedantic and eu_has(eu_calls, prev_calls, name) else 0:
                    warn_loc()
                    _fprintf(stderr, "unsequenced side effects: '")
                    err_str(name)
                    _fprintf(stderr, "' called twice; evaluation order is unspecified in C\n")
                if n_eu_calls < 120:
                    eu_calls[((n_eu_calls := n_eu_calls + 1) - 1)] = name
            if 1 if is_bitwidth(name) and nargs == 1 else 0:
                s = epos
                ech(40)
                ecopy_p(args[0], arg_precs[0], 8)
                e_s6(32, 38, 32, 52, 50, 57)
                e_s6(52, 57, 54, 55, 50, 57)
                e_s6(53, 41, 46, 98, 105, 116)
                e_s6(95, 108, 101, 110, 103, 116)
                e_s4(104, 40, 41, 0)
                eend()
                _free(args, 1514)
                _free(arg_precs, 1515)
                expr_is_ptr = 0
                expr_is_u32 = 0
                expr_sz = 4
                expr_prec = 100
                return s
            s = epos
            if is_builtin_fn(name):
                ech(95)
                epool(name)
            else:
                e_py_ident(name)
            ech(40)
            i = 0
            while i < nargs:
                if i > 0:
                    ech(44)
                    ech(32)
                ecopy(args[i])
                i += 1
            if is_mem_fn(name):
                if nargs > 0:
                    ech(44)
                    ech(32)
                e_int(src_line)
            ech(41)
            eend()
            _free(args, 1542)
            _free(arg_precs, 1543)
            expr_is_ptr = get_fn_ret(name)
            expr_is_u32 = 0
            expr_sz = 8 if expr_is_ptr else 4
            expr_prec = 100
            return s
        if 1 if tok == 28 or tok == 29 else 0:
            is_inc = tok == 28
            eu_note_mod(name)
            next_tok()
            s = epos
            do_t = 1 if (1 if opt_trap and is_sym_ptr(name) == 0 else 0) else 0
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
            expr_prec = 100
            return s
        if tok == 91:
            apk = is_sym_ptr(name)
            cur = epos
            e_py_ident(name)
            eend()
            depth = 0
            while tok == 91:
                next_tok()
                idx = parse_expr()
                expect(93)
                depth += 1
                if 1 if tok == 28 or tok == 29 else 0:
                    is_inc = tok == 28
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
                    expr_is_u32 = 1 if (1 if depth == 1 and apk == 6 else 0) else 0
                    expr_sz = bt_size(apk) if (1 if (1 if depth == 1 and apk >= 1 else 0) and apk <= 6 else 0) else 4
                    expr_prec = 100
                    return s
                nxt = epos
                ecopy(cur)
                ech(91)
                ecopy(idx)
                ech(93)
                eend()
                cur = nxt
            expr_is_ptr = 0
            expr_is_u32 = 1 if (1 if depth == 1 and apk == 6 else 0) else 0
            expr_sz = bt_size(apk) if (1 if (1 if depth == 1 and apk >= 1 else 0) and apk <= 6 else 0) else 4
            expr_prec = 100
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
        if sarr > 0:
            expr_sz = sarr * bt_size(sbt)
        elif spk > 0:
            expr_sz = 8
        else:
            expr_sz = bt_size(sbt)
        expr_prec = 100
        return s
    err_loc()
    _fprintf(stderr, "unexpected ")
    err_tok_name(tok)
    _fprintf(stderr, " in expression\n")
    _exit(1)
    return 0

def parse_unary():
    global src_pos, src_line, pool_len, epos, tok, tok_is_uns, tok_num_str, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, in_sizeof
    if tok == 134:
        next_tok()
        sz = 4
        if tok == 40:
            saved_pos = src_pos
            saved_line = src_line
            saved_pool = pool_len
            saved_uns = tok_is_uns
            saved_nstr = tok_num_str
            next_tok()
            if is_type_tok(tok):
                bt = parse_base_type()
                is_p = 0
                while tok == 42:
                    is_p = 1
                    next_tok()
                    if tok == 137:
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
        expr_prec = 100
        return s
    if tok == 40:
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        next_tok()
        if is_type_tok(tok):
            bt = parse_base_type()
            is_p = 0
            while tok == 42:
                is_p = 1
                next_tok()
                if tok == 137:
                    next_tok()
            expect(41)
            a = parse_unary()
            aprec = expr_prec
            s = epos
            if is_p:
                if 1 if bt >= 1 and bt <= 6 else 0:
                    e_s6(95, 99, 97, 115, 116, 40)
                    ecopy(a)
                    ech(44)
                    ech(32)
                    e_fmt_tok(bt)
                    ech(41)
                    expr_prec = 100
                else:
                    ecopy(a)
                    expr_prec = aprec
                eend()
                expr_is_ptr = bt
                expr_is_u32 = 0
                expr_sz = 8
                return s
            if bt == 3:
                ecopy_p(a, aprec, 8)
                e_s6(32, 38, 32, 50, 53, 53)
                expr_is_u32 = 0
                expr_sz = 1
                expr_prec = 8
            elif bt == 2:
                ech(40)
                ecopy_p(a, aprec, 8)
                e_s6(32, 38, 32, 50, 53, 53)
                e_s6(32, 94, 32, 49, 50, 56)
                e_s6(41, 32, 45, 32, 49, 50)
                ech(56)
                expr_is_u32 = 0
                expr_sz = 1
                expr_prec = 10
            elif bt == 5:
                ecopy_p(a, aprec, 8)
                e_s6(32, 38, 32, 54, 53, 53)
                e_s4(51, 53, 0, 0)
                expr_is_u32 = 0
                expr_sz = 2
                expr_prec = 8
            elif bt == 4:
                ech(40)
                ecopy_p(a, aprec, 8)
                e_s6(32, 38, 32, 54, 53, 53)
                e_s6(51, 53, 32, 94, 32, 51)
                e_s6(50, 55, 54, 56, 41, 32)
                e_s6(45, 32, 51, 50, 55, 54)
                ech(56)
                expr_is_u32 = 0
                expr_sz = 2
                expr_prec = 10
            elif bt == 6:
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
                expr_is_u32 = 1
                expr_sz = 4
                expr_prec = 100
            elif bt == 1:
                e_s4(95, 105, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
                expr_is_u32 = 0
                expr_sz = 4
                expr_prec = 100
            else:
                ecopy(a)
                expr_is_u32 = 0
                expr_sz = 4
                expr_prec = aprec
            eend()
            expr_is_ptr = 0
            return s
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        tok = 40
    if tok == 38:
        next_tok()
        if tok == 3:
            name = tok_id
            next_tok()
            if tok == 91:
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
                if expr_is_ptr == 0:
                    expr_is_ptr = get_sym_bt(name)
                expr_is_u32 = 0
                expr_sz = 8
                expr_prec = 100
                return s
            s = epos
            e_py_ident(name)
            eend()
            expr_is_ptr = get_sym_bt(name)
            expr_is_u32 = 0
            expr_sz = 8
            expr_prec = 100
            return s
        if tok == 42:
            next_tok()
            a = parse_unary()
            expr_sz = 8
            expr_is_u32 = 0
            return a
        err_loc()
        _fprintf(stderr, "unsupported operand to unary '&'\n")
        _exit(1)
    if tok == 45:
        next_tok()
        a = parse_unary()
        au = expr_is_u32
        aprec = expr_prec
        s = epos
        if au:
            e_s4(95, 117, 51, 50)
            ech(40)
            ech(45)
            ecopy_p(a, aprec, 13)
            ech(41)
            expr_prec = 100
        elif opt_trap:
            e_s6(95, 99, 104, 107, 51, 50)
            ech(40)
            ech(45)
            ecopy_p(a, aprec, 13)
            ech(41)
            expr_prec = 100
        else:
            ech(45)
            ecopy_p(a, aprec, 13)
            expr_prec = 12
        eend()
        expr_is_ptr = 0
        expr_is_u32 = au
        expr_sz = 4
        return s
    if tok == 43:
        next_tok()
        return parse_unary()
    if tok == 33:
        next_tok()
        a = parse_unary()
        aprec = expr_prec
        s = epos
        e_s6(48, 32, 105, 102, 32, 0)
        ecopy_p(a, aprec, 2)
        e_s6(32, 101, 108, 115, 101, 32)
        ech(49)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = 0
        expr_sz = 4
        expr_prec = 1
        return s
    if tok == 126:
        next_tok()
        a = parse_unary()
        au = expr_is_u32
        aprec = expr_prec
        s = epos
        if au:
            e_s4(95, 117, 51, 50)
            ech(40)
            ech(126)
            ecopy_p(a, aprec, 13)
            ech(41)
            expr_prec = 100
        else:
            ech(126)
            ecopy_p(a, aprec, 13)
            expr_prec = 12
        eend()
        expr_is_ptr = 0
        expr_is_u32 = au
        expr_sz = 4
        return s
    if tok == 42:
        next_tok()
        a = parse_unary()
        ap = expr_is_ptr
        aprec = expr_prec
        s = epos
        ecopy_p(a, aprec, 100)
        ech(91)
        ech(48)
        ech(93)
        eend()
        expr_is_ptr = 0
        expr_is_u32 = 1 if ap == 6 else 0
        expr_sz = bt_size(ap) if (1 if ap >= 1 and ap <= 6 else 0) else 4
        expr_prec = 100
        return s
    if 1 if tok == 28 or tok == 29 else 0:
        is_inc = tok == 28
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
        elif 1 if opt_trap and is_sym_ptr(name) == 0 else 0:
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
        expr_prec = 100
        return s
    return parse_primary()

def parse_mul():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_unary()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while 1 if (1 if tok == 42 or tok == 47 else 0) or tok == 37 else 0:
        op = tok
        next_tok()
        b = parse_unary()
        ru = expr_is_u32
        rprec = expr_prec
        is_u = 1 if (1 if lu or ru else 0) else 0
        s = epos
        if op == 42:
            if is_u:
                e_s4(95, 117, 51, 50)
                ech(40)
            elif opt_trap:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            ecopy_p(a, lprec, 11)
            e_s4(32, 42, 32, 0)
            ecopy_p(b, rprec, 12)
            if 1 if is_u or opt_trap else 0:
                ech(41)
                lprec = 100
            else:
                lprec = 11
        elif op == 47:
            if 1 if opt_trap and (0 if is_u else 1) else 0:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            e_s6(95, 99, 100, 105, 118, 40)
            if 1 if is_u and (0 if lu else 1) else 0:
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
            else:
                ecopy(a)
            ech(44)
            ech(32)
            if 1 if is_u and (0 if ru else 1) else 0:
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(b)
                ech(41)
            else:
                ecopy(b)
            ech(41)
            if 1 if opt_trap and (0 if is_u else 1) else 0:
                ech(41)
            lprec = 100
        else:
            e_s6(95, 99, 109, 111, 100, 40)
            if 1 if is_u and (0 if lu else 1) else 0:
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
            else:
                ecopy(a)
            ech(44)
            ech(32)
            if 1 if is_u and (0 if ru else 1) else 0:
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(b)
                ech(41)
            else:
                ecopy(b)
            ech(41)
            lprec = 100
        eend()
        a = s
        lp = 0
        lu = is_u
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_add():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_mul()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while 1 if tok == 43 or tok == 45 else 0:
        op = tok
        next_tok()
        b = parse_mul()
        rp = expr_is_ptr
        ru = expr_is_u32
        rprec = expr_prec
        s = epos
        if 1 if lp and (0 if rp else 1) else 0:
            e_s6(95, 112, 97, 100, 100, 40)
            ecopy(a)
            ech(44)
            ech(32)
            if op == 45:
                ech(45)
                ecopy_p(b, rprec, 13)
            else:
                ecopy(b)
            ech(41)
            eend()
            a = s
            lu = 0
            lsz = 8
            lprec = 100
        else:
            is_u = 1 if (1 if lu or ru else 0) else 0
            if is_u:
                e_s4(95, 117, 51, 50)
                ech(40)
            elif opt_trap:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            ecopy_p(a, lprec, 10)
            ech(32)
            ech(op)
            ech(32)
            ecopy_p(b, rprec, 11)
            if 1 if is_u or opt_trap else 0:
                ech(41)
                lprec = 100
            else:
                lprec = 10
            eend()
            a = s
            lp = 0
            lu = is_u
            lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_shift():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_add()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while 1 if tok == 26 or tok == 27 else 0:
        op = tok
        next_tok()
        b = parse_add()
        rprec = expr_prec
        s = epos
        if 1 if (0 if lu else 1) and opt_trap else 0:
            if op == 26:
                e_s6(95, 115, 104, 108, 51, 50)
            else:
                e_s6(95, 115, 104, 114, 51, 50)
            ech(40)
            ecopy(a)
            ech(44)
            ech(32)
            ecopy(b)
            ech(41)
            lprec = 100
        else:
            wrap_u = 1 if (1 if op == 26 and lu else 0) else 0
            if wrap_u:
                e_s4(95, 117, 51, 50)
                ech(40)
            ecopy_p(a, lprec, 9)
            if op == 26:
                e_s4(32, 60, 60, 32)
            else:
                e_s4(32, 62, 62, 32)
            ecopy_p(b, rprec, 10)
            if wrap_u:
                ech(41)
                lprec = 100
            else:
                lprec = 9
        eend()
        a = s
        lp = 0
        lsz = 4
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_rel():
    global err_count, expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_shift()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while 1 if (1 if (1 if tok == 60 or tok == 62 else 0) or tok == 22 else 0) or tok == 23 else 0:
        op = tok
        next_tok()
        b = parse_shift()
        ru = expr_is_u32
        rprec = expr_prec
        if 1 if (0 if in_sizeof else 1) and lu != ru else 0:
            err_loc()
            _fprintf(stderr, "mixed signed/unsigned comparison; cast both sides explicitly\n")
            err_count += 1
        s = epos
        ecopy_p(a, lprec, 6)
        if op == 60:
            e_s4(32, 60, 32, 0)
        elif op == 62:
            e_s4(32, 62, 32, 0)
        elif op == 22:
            e_s4(32, 60, 61, 32)
        else:
            e_s4(32, 62, 61, 32)
        ecopy_p(b, rprec, 6)
        eend()
        a = s
        lp = 0
        lu = 0
        lsz = 4
        lprec = 5
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_eq():
    global err_count, expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_rel()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while 1 if tok == 20 or tok == 21 else 0:
        op = tok
        next_tok()
        b = parse_rel()
        ru = expr_is_u32
        rprec = expr_prec
        if 1 if (0 if in_sizeof else 1) and lu != ru else 0:
            err_loc()
            _fprintf(stderr, "mixed signed/unsigned comparison; cast both sides explicitly\n")
            err_count += 1
        s = epos
        ecopy_p(a, lprec, 6)
        if op == 20:
            e_s4(32, 61, 61, 32)
        else:
            e_s4(32, 33, 61, 32)
        ecopy_p(b, rprec, 6)
        eend()
        a = s
        lp = 0
        lu = 0
        lsz = 4
        lprec = 5
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_bitand():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_eq()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while tok == 38:
        next_tok()
        b = parse_eq()
        ru = expr_is_u32
        rprec = expr_prec
        is_u = 1 if (1 if lu or ru else 0) else 0
        s = epos
        if 1 if is_u and (0 if lu else 1) else 0:
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(a)
            ech(41)
        else:
            ecopy_p(a, lprec, 8)
        e_s4(32, 38, 32, 0)
        if 1 if is_u and (0 if ru else 1) else 0:
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(b)
            ech(41)
        else:
            ecopy_p(b, rprec, 9)
        eend()
        a = s
        lp = 0
        lu = is_u
        lsz = 4
        lprec = 8
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_bitxor():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_bitand()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while tok == 94:
        next_tok()
        b = parse_bitand()
        ru = expr_is_u32
        rprec = expr_prec
        is_u = 1 if (1 if lu or ru else 0) else 0
        s = epos
        if 1 if is_u and (0 if lu else 1) else 0:
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(a)
            ech(41)
        else:
            ecopy_p(a, lprec, 7)
        e_s4(32, 94, 32, 0)
        if 1 if is_u and (0 if ru else 1) else 0:
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(b)
            ech(41)
        else:
            ecopy_p(b, rprec, 8)
        eend()
        a = s
        lp = 0
        lu = is_u
        lsz = 4
        lprec = 7
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_bitor():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_bitxor()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while tok == 124:
        next_tok()
        b = parse_bitxor()
        ru = expr_is_u32
        rprec = expr_prec
        is_u = 1 if (1 if lu or ru else 0) else 0
        s = epos
        if 1 if is_u and (0 if lu else 1) else 0:
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(a)
            ech(41)
        else:
            ecopy_p(a, lprec, 6)
        e_s4(32, 124, 32, 0)
        if 1 if is_u and (0 if ru else 1) else 0:
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(b)
            ech(41)
        else:
            ecopy_p(b, rprec, 7)
        eend()
        a = s
        lp = 0
        lu = is_u
        lsz = 4
        lprec = 6
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_and():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_bitor()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while tok == 24:
        next_tok()
        eu_reset()
        b = parse_bitor()
        rprec = expr_prec
        s = epos
        e_s6(49, 32, 105, 102, 32, 0)
        ecopy_p(a, lprec, 3)
        e_s6(32, 97, 110, 100, 32, 0)
        ecopy_p(b, rprec, 4)
        e_s6(32, 101, 108, 115, 101, 32)
        ech(48)
        eend()
        a = s
        lp = 0
        lu = 0
        lsz = 4
        lprec = 1
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_or():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    a = parse_and()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    while tok == 25:
        next_tok()
        eu_reset()
        b = parse_and()
        rprec = expr_prec
        s = epos
        e_s6(49, 32, 105, 102, 32, 0)
        ecopy_p(a, lprec, 2)
        e_s4(32, 111, 114, 32)
        ecopy_p(b, rprec, 3)
        e_s6(32, 101, 108, 115, 101, 32)
        ech(48)
        eend()
        a = s
        lp = 0
        lu = 0
        lsz = 4
        lprec = 1
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    return a

def parse_ternary():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    c = parse_or()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    cprec = expr_prec
    if tok == 63:
        next_tok()
        eu_reset()
        tv = parse_expr()
        tp = expr_is_ptr
        tu = expr_is_u32
        tsz = expr_sz
        tprec = expr_prec
        expect(58)
        eu_reset()
        fv = parse_ternary()
        fu = expr_is_u32
        fprec = expr_prec
        s = epos
        ecopy_p(tv, tprec, 2)
        e_s4(32, 105, 102, 32)
        ecopy_p(c, cprec, 2)
        e_s6(32, 101, 108, 115, 101, 32)
        ecopy_p(fv, fprec, 1)
        eend()
        expr_is_ptr = tp
        expr_is_u32 = 1 if (1 if tu or fu else 0) else 0
        expr_sz = tsz
        expr_prec = 1
        return s
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = cprec
    return c

def parse_assign():
    global src_pos, src_line, pool_len, epos, tok, tok_id, n_eu_mod, expr_is_ptr, expr_is_u32, expr_sz, expr_prec
    if tok == 42:
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        saved_epos = epos
        next_tok()
        lhs = parse_unary()
        if tok == 61:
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
            expr_prec = 100
            return s
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        epos = saved_epos
        tok = 42
    if tok == 3:
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        name = tok_id
        next_tok()
        if 1 if tok == 61 or (1 if tok >= 30 and tok <= 36 else 0) else 0:
            op = tok
            next_tok()
            rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            if 1 if n_eu_mod < 120 and (0 if eu_has(eu_mod, n_eu_mod, name) else 1) else 0:
                eu_mod[((n_eu_mod := n_eu_mod + 1) - 1)] = name
            ru = expr_is_u32
            rprec = expr_prec
            lpk = is_sym_ptr(name)
            lesc = is_loc_esc(name)
            do_t = 1 if (1 if opt_trap and lpk == 0 else 0) else 0
            s = epos
            if lesc:
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                e_s4(44, 32, 48, 44)
                ech(32)
                if op == 61:
                    if 1 if lpk == 0 and ru else 0:
                        e_s4(95, 105, 51, 50)
                        ech(40)
                        ecopy(rhs)
                        ech(41)
                    else:
                        ecopy(rhs)
                elif op == 30:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 43, 32)
                    ecopy_p(rhs, rprec, 11)
                    if do_t:
                        ech(41)
                elif op == 31:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 45, 32)
                    ecopy_p(rhs, rprec, 11)
                    if do_t:
                        ech(41)
                elif op == 32:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 42, 32)
                    ecopy_p(rhs, rprec, 12)
                    if do_t:
                        ech(41)
                elif op == 33:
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
                elif op == 34:
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    e_s4(91, 48, 93, 44)
                    ech(32)
                    ecopy(rhs)
                    ech(41)
                elif op == 35:
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 44)
                        ech(32)
                        ecopy(rhs)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(60, 60, 32, 0)
                        ecopy_p(rhs, rprec, 10)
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
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(62, 62, 32, 0)
                        ecopy_p(rhs, rprec, 10)
                ech(41)
            else:
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                if op == 61:
                    if 1 if (1 if lpk >= 1 and lpk <= 6 else 0) and expr_is_ptr != lpk else 0:
                        e_s6(95, 99, 97, 115, 116, 40)
                        ecopy(rhs)
                        ech(44)
                        ech(32)
                        e_fmt_tok(lpk)
                        ech(41)
                    elif 1 if lpk == 0 and get_sym_bt(name) == 2 else 0:
                        e_s4(95, 105, 56, 40)
                        ecopy(rhs)
                        ech(41)
                    elif 1 if lpk == 0 and ru else 0:
                        e_s4(95, 105, 51, 50)
                        ech(40)
                        ecopy(rhs)
                        ech(41)
                    else:
                        ecopy(rhs)
                elif op == 30:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 43, 32, 0)
                    ecopy_p(rhs, rprec, 11)
                    if do_t:
                        ech(41)
                elif op == 31:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 45, 32, 0)
                    ecopy_p(rhs, rprec, 11)
                    if do_t:
                        ech(41)
                elif op == 32:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(rhs, rprec, 12)
                    if do_t:
                        ech(41)
                elif op == 33:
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
                elif op == 34:
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    ech(44)
                    ech(32)
                    ecopy(rhs)
                    ech(41)
                elif op == 35:
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(rhs)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(32, 60, 60, 32)
                        ecopy_p(rhs, rprec, 10)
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
                        e_py_ident(name)
                        e_s4(32, 62, 62, 32)
                        ecopy_p(rhs, rprec, 10)
                ech(41)
            eend()
            expr_is_ptr = lpk
            expr_is_u32 = 0
            expr_sz = 8 if lpk else bt_size(get_sym_bt(name))
            expr_prec = 100
            return s
        if tok == 91:
            after_br = src_pos
            depth = 1
            p = src_pos
            while 1 if p < src_len and depth > 0 else 0:
                if src[p] == 91:
                    depth += 1
                elif src[p] == 93:
                    depth -= 1
                p += 1
            while 1 if p < src_len and (1 if src[p] == 32 or src[p] == 9 else 0) else 0:
                p += 1
            if 1 if (1 if p < src_len and src[p] == 61 else 0) and (1 if p + 1 >= src_len or src[p + 1] != 61 else 0) else 0:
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
                expr_prec = 100
                return s
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        tok = 3
        tok_id = name
    return parse_ternary()

def parse_expr():
    return parse_assign()

def emit_expr_stmt_body():
    global src_pos, src_line, pool_len, epos, tok, tok_id
    if tok == 42:
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        saved_epos = epos
        next_tok()
        lhs = parse_unary()
        lprec = expr_prec
        if tok == 61:
            next_tok()
            rhs = parse_assign()
            if lprec < 100:
                _putchar(40)
                print_ebuf(lhs)
                _putchar(41)
            else:
                print_ebuf(lhs)
            _printf("[0] = ")
            print_ebuf(rhs)
            return
        src_pos = saved_pos
        src_line = saved_line
        pool_len = saved_pool
        epos = saved_epos
        tok = 42
    if tok == 3:
        saved_pos = src_pos
        saved_line = src_line
        saved_pool = pool_len
        name = tok_id
        next_tok()
        if 1 if tok == 28 or tok == 29 else 0:
            is_inc = tok == 28
            next_tok()
            if 1 if tok == 59 or tok == 41 else 0:
                lesc = is_loc_esc(name)
                do_t = 1 if (1 if opt_trap and is_sym_ptr(name) == 0 else 0) else 0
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
        if 1 if tok == 61 or (1 if tok >= 30 and tok <= 36 else 0) else 0:
            op = tok
            next_tok()
            rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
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
            do_t = 1 if (1 if opt_trap and lpk == 0 else 0) else 0
            if op == 61:
                if 1 if (1 if lpk >= 1 and lpk <= 6 else 0) and expr_is_ptr != lpk else 0:
                    _printf(" = _cast(")
                    print_ebuf(rhs)
                    _printf(", ")
                    print_fmt_tok(lpk)
                    _putchar(41)
                elif 1 if lpk == 0 and get_sym_bt(name) == 2 else 0:
                    _printf(" = _i8(")
                    print_ebuf(rhs)
                    _putchar(41)
                elif 1 if lpk == 0 and ru else 0:
                    _printf(" = _i32(")
                    print_ebuf(rhs)
                    _putchar(41)
                else:
                    _printf(" = ")
                    print_ebuf(rhs)
            elif op == 30:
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
            elif op == 31:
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
            elif op == 32:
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
            elif op == 33:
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
            elif op == 34:
                _printf(" = _cmod(")
                print_py_ident(name)
                if lesc:
                    _printf("[0]")
                _printf(", ")
                print_ebuf(rhs)
                _putchar(41)
            elif op == 35:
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
        if tok == 91:
            after_br = src_pos
            depth = 1
            p = src_pos
            while 1 if p < src_len and depth > 0 else 0:
                if src[p] == 91:
                    depth += 1
                elif src[p] == 93:
                    depth -= 1
                p += 1
            while 1 if p < src_len and (1 if src[p] == 32 or src[p] == 9 else 0) else 0:
                p += 1
            if 1 if (1 if p < src_len and src[p] == 61 else 0) and (1 if p + 1 >= src_len or src[p + 1] != 61 else 0) else 0:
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
    global epos
    decl_line = src_line
    bt = parse_base_type()
    while 1:
        pk = 0
        while tok == 42:
            pk = bt
            next_tok()
            if tok == 137:
                next_tok()
        if tok != 3:
            expect(3)
        name = tok_id
        next_tok()
        arr_n = 0
        if tok == 91:
            next_tok()
            if tok != 1:
                expect(1)
            arr_n = tok_num
            next_tok()
            expect(93)
            pk = bt
        check_unsigned_scalar(name, bt, pk, arr_n)
        is_esc = 1 if (1 if (1 if pk == 0 and arr_n == 0 else 0) and is_esc_name(name) else 0) else 0
        add_loc(name, pk, bt, arr_n, is_esc)
        rec_line(decl_line)
        emit_indent()
        print_py_ident(name)
        if arr_n > 0:
            _printf(" = _arr(%d, ", arr_n)
            print_fmt_tok(bt)
            _printf("); _stk.append(")
            print_py_ident(name)
            _putchar(41)
            nl()
        elif is_esc:
            if tok == 61:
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
        elif tok == 61:
            next_tok()
            eu_reset()
            init = parse_assign()
            iu = expr_is_u32
            if 1 if (1 if pk >= 1 and pk <= 6 else 0) and expr_is_ptr != pk else 0:
                _printf(" = _cast(")
                print_ebuf(init)
                _printf(", ")
                print_fmt_tok(pk)
                _putchar(41)
                nl()
            elif 1 if pk == 0 and bt == 2 else 0:
                _printf(" = _i8(")
                print_ebuf(init)
                _putchar(41)
                nl()
            elif 1 if pk == 0 and iu else 0:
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
        if tok == 44:
            next_tok()
            continue
        break
    expect(59)

def parse_block():
    global n_loc
    expect(123)
    saved_loc = n_loc
    count = 0
    while 1 if tok != 125 and tok != 0 else 0:
        if tok == 59:
            next_tok()
            continue
        if is_type_tok(tok):
            parse_local_decl()
        else:
            parse_stmt()
        count += 1
    if count == 0:
        emit_indent()
        _printf("pass")
        nl()
    expect(125)
    n_loc = saved_loc

def loop_body_has_continue():
    global pool_len
    if 1 if (1 if (1 if tok == 18 or tok == 12 else 0) or tok == 14 else 0) or tok == 15 else 0:
        return 1
    if tok != 123:
        return 0
    p = src_pos
    depth = 1
    while 1 if p < src_len and depth > 0 else 0:
        c = src[p]
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[p + 1] == 47 else 0:
            p += 2
            while 1 if p < src_len and src[p] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[p + 1] == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if src[p] == 42 and src[p + 1] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and src[p] != q else 0:
                if 1 if src[p] == 92 and p + 1 < src_len else 0:
                    p += 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            continue
        if c == 123:
            depth += 1
            p += 1
            continue
        if c == 125:
            depth -= 1
            p += 1
            continue
        if is_alpha(c):
            saved_pl = pool_len
            while 1 if p < src_len and (1 if is_alpha(src[p]) or is_digit(src[p]) else 0) else 0:
                pool[((pool_len := pool_len + 1) - 1)] = src[((p := p + 1) - 1)]
            pool[((pool_len := pool_len + 1) - 1)] = 0
            is_cont = pool_eq_lit(saved_pl, 99, 111, 110, 116, 105, 110, 117, 101)
            pool_len = saved_pl
            if is_cont:
                return 1
            continue
        p += 1
    return 0

def find_stmt_end(start_p, first_tok):
    if first_tok == 123:
        p = start_p
        depth = 1
        while 1 if p < src_len and depth > 0 else 0:
            c = src[p]
            if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[p + 1] == 47 else 0:
                p += 2
                while 1 if p < src_len and src[p] != 10 else 0:
                    p += 1
                continue
            if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[p + 1] == 42 else 0:
                p += 2
                while 1 if p + 1 < src_len and (0 if (1 if src[p] == 42 and src[p + 1] == 47 else 0) else 1) else 0:
                    p += 1
                if p + 1 < src_len:
                    p += 2
                continue
            if 1 if c == 34 or c == 39 else 0:
                q = c
                p += 1
                while 1 if p < src_len and src[p] != q else 0:
                    if 1 if src[p] == 92 and p + 1 < src_len else 0:
                        p += 2
                    else:
                        p += 1
                if p < src_len:
                    p += 1
                continue
            if c == 123:
                depth += 1
            elif c == 125:
                depth -= 1
            p += 1
        return p if depth == 0 else -1
    if 1 if (1 if first_tok == 12 or first_tok == 14 else 0) or first_tok == 15 else 0:
        return -1
    p = start_p
    pdepth = 0
    while p < src_len:
        c = src[p]
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[p + 1] == 47 else 0:
            p += 2
            while 1 if p < src_len and src[p] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[p + 1] == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if src[p] == 42 and src[p + 1] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and src[p] != q else 0:
                if 1 if src[p] == 92 and p + 1 < src_len else 0:
                    p += 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            continue
        if c == 40:
            pdepth += 1
        elif c == 41:
            pdepth -= 1
        elif 1 if c == 59 and pdepth == 0 else 0:
            return p + 1
        elif 1 if c == 123 or c == 125 else 0:
            return -1
        p += 1
    return -1

def scan_var_modified(p_start, p_end, v1, v2):
    global pool_len
    p = p_start
    prev_ch = 123
    prev_incdec = 0
    while p < p_end:
        c = src[p]
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[p + 1] == 47 else 0:
            p += 2
            while 1 if p < p_end and src[p] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[p + 1] == 42 else 0:
            p += 2
            while 1 if p + 1 < p_end and (0 if (1 if src[p] == 42 and src[p + 1] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < p_end:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < p_end and src[p] != q else 0:
                if 1 if src[p] == 92 and p + 1 < p_end else 0:
                    p += 2
                else:
                    p += 1
            if p < p_end:
                p += 1
            prev_ch = q
            prev_incdec = 0
            continue
        if 1 if (1 if (1 if c == 43 and p + 1 < p_end else 0) and src[p + 1] == 43 else 0) or (1 if (1 if c == 45 and p + 1 < p_end else 0) and src[p + 1] == 45 else 0) else 0:
            p += 2
            prev_ch = c
            prev_incdec = 1
            continue
        if c == 38:
            prev_incdec = 0
            if 1 if p + 1 < p_end and src[p + 1] == 38 else 0:
                p += 2
                prev_ch = 38
                continue
            is_u = 0 if (1 if (1 if (1 if is_alpha(prev_ch) or is_digit(prev_ch) else 0) or prev_ch == 41 else 0) or prev_ch == 93 else 0) else 1
            p += 1
            if is_u:
                while 1 if p < p_end and (1 if src[p] == 32 or src[p] == 9 else 0) else 0:
                    p += 1
                if 1 if p < p_end and is_alpha(src[p]) else 0:
                    spl = pool_len
                    while 1 if p < p_end and (1 if is_alpha(src[p]) or is_digit(src[p]) else 0) else 0:
                        pool[((pool_len := pool_len + 1) - 1)] = src[((p := p + 1) - 1)]
                    pool[((pool_len := pool_len + 1) - 1)] = 0
                    hit = 1 if pool_eq(spl, v1) or (1 if v2 >= 0 and pool_eq(spl, v2) else 0) else 0
                    pool_len = spl
                    if hit:
                        return 1
                    prev_ch = 97
                    continue
            prev_ch = 38
            continue
        if is_alpha(c):
            spl = pool_len
            while 1 if p < p_end and (1 if is_alpha(src[p]) or is_digit(src[p]) else 0) else 0:
                pool[((pool_len := pool_len + 1) - 1)] = src[((p := p + 1) - 1)]
            pool[((pool_len := pool_len + 1) - 1)] = 0
            hit = 1 if pool_eq(spl, v1) or (1 if v2 >= 0 and pool_eq(spl, v2) else 0) else 0
            pool_len = spl
            if hit:
                if prev_incdec:
                    return 1
                q = p
                while 1 if q < p_end and (1 if (1 if (1 if src[q] == 32 or src[q] == 9 else 0) or src[q] == 10 else 0) or src[q] == 13 else 0) else 0:
                    q += 1
                if q < p_end:
                    nc = src[q]
                    nc2 = src[q + 1] if q + 1 < p_end else 0
                    nc3 = src[q + 2] if q + 2 < p_end else 0
                    if 1 if nc == 61 and nc2 != 61 else 0:
                        return 1
                    if 1 if (1 if nc == 43 and nc2 == 43 else 0) or (1 if nc == 45 and nc2 == 45 else 0) else 0:
                        return 1
                    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if nc == 43 or nc == 45 else 0) or nc == 42 else 0) or nc == 47 else 0) or nc == 37 else 0) or nc == 38 else 0) or nc == 124 else 0) or nc == 94 else 0) and nc2 == 61 else 0:
                        return 1
                    if 1 if (1 if (1 if nc == 60 and nc2 == 60 else 0) or (1 if nc == 62 and nc2 == 62 else 0) else 0) and nc3 == 61 else 0:
                        return 1
            prev_ch = 97
            prev_incdec = 0
            continue
        prev_ch = c
        prev_incdec = 0
        p += 1
    return 0

def var_dead_in_range(p_start, p_end, vname):
    global pool_len
    p = p_start
    depth = 0
    uncond = 1
    in_for_init = 0
    while p < p_end:
        c = src[p]
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[p + 1] == 47 else 0:
            p += 2
            while 1 if p < p_end and src[p] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[p + 1] == 42 else 0:
            p += 2
            while 1 if p + 1 < p_end and (0 if (1 if src[p] == 42 and src[p + 1] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < p_end:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < p_end and src[p] != q else 0:
                if 1 if src[p] == 92 and p + 1 < p_end else 0:
                    p += 2
                else:
                    p += 1
            if p < p_end:
                p += 1
            continue
        if c == 123:
            depth += 1
            uncond = 0
            in_for_init = 0
            p += 1
            continue
        if c == 125:
            depth -= 1
            uncond = 0
            in_for_init = 0
            p += 1
            continue
        if c == 59:
            in_for_init = 0
            p += 1
            continue
        if is_alpha(c):
            spl = pool_len
            while 1 if p < p_end and (1 if is_alpha(src[p]) or is_digit(src[p]) else 0) else 0:
                pool[((pool_len := pool_len + 1) - 1)] = src[((p := p + 1) - 1)]
            pool[((pool_len := pool_len + 1) - 1)] = 0
            if 1 if (1 if depth == 0 and uncond else 0) and pool_eq_lit(spl, 102, 111, 114, 0, 0, 0, 0, 0) else 0:
                pool_len = spl
                q = p
                while 1 if q < p_end and (1 if (1 if (1 if src[q] == 32 or src[q] == 9 else 0) or src[q] == 10 else 0) or src[q] == 13 else 0) else 0:
                    q += 1
                if 1 if q < p_end and src[q] == 40 else 0:
                    p = q + 1
                    in_for_init = 1
                    continue
                uncond = 0
                continue
            if 1 if (1 if (1 if (1 if (1 if pool_eq_lit(spl, 105, 102, 0, 0, 0, 0, 0, 0) or pool_eq_lit(spl, 101, 108, 115, 101, 0, 0, 0, 0) else 0) or pool_eq_lit(spl, 119, 104, 105, 108, 101, 0, 0, 0) else 0) or pool_eq_lit(spl, 114, 101, 116, 117, 114, 110, 0, 0) else 0) or pool_eq_lit(spl, 98, 114, 101, 97, 107, 0, 0, 0) else 0) or pool_eq_lit(spl, 99, 111, 110, 116, 105, 110, 117, 101) else 0:
                pool_len = spl
                uncond = 0
                in_for_init = 0
                continue
            hit = pool_eq(spl, vname)
            pool_len = spl
            if hit:
                if 1 if depth == 0 and uncond else 0:
                    q = p
                    while 1 if q < p_end and (1 if (1 if (1 if src[q] == 32 or src[q] == 9 else 0) or src[q] == 10 else 0) or src[q] == 13 else 0) else 0:
                        q += 1
                    if 1 if (1 if q < p_end and src[q] == 61 else 0) and (1 if q + 1 >= p_end or src[q + 1] != 61 else 0) else 0:
                        r = q + 1
                        rhs_ok = 1
                        while 1 if r < p_end and src[r] != 59 else 0:
                            if is_alpha(src[r]):
                                rpl = pool_len
                                while 1 if r < p_end and (1 if is_alpha(src[r]) or is_digit(src[r]) else 0) else 0:
                                    pool[((pool_len := pool_len + 1) - 1)] = src[((r := r + 1) - 1)]
                                pool[((pool_len := pool_len + 1) - 1)] = 0
                                if pool_eq(rpl, vname):
                                    rhs_ok = 0
                                pool_len = rpl
                                if 0 if rhs_ok else 1:
                                    break
                                continue
                            if 1 if src[r] == 123 or src[r] == 125 else 0:
                                rhs_ok = 0
                                break
                            r += 1
                        if rhs_ok:
                            return 1
                return 0
            if in_for_init:
                uncond = 0
                in_for_init = 0
            continue
        p += 1
    return 1

def parse_stmt_or_block():
    if tok == 123:
        parse_block()
    elif tok == 59:
        next_tok()
        emit_indent()
        _printf("pass")
        nl()
    else:
        parse_stmt()

def parse_stmt():
    global src_pos, src_line, pool_len, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, loop_depth, outer_loop_start, indent, for_id
    epos = 0
    eu_reset()
    if tok == 123:
        parse_block()
        return
    if tok == 59:
        next_tok()
        return
    st_line = src_line
    if tok == 12:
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
        while tok == 13:
            el_line = src_line
            next_tok()
            if tok == 12:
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
    if tok == 14:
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
        saved_ols = outer_loop_start
        if loop_depth == 0:
            outer_loop_start = src_pos
        loop_depth += 1
        indent += 1
        parse_stmt_or_block()
        indent -= 1
        loop_depth -= 1
        outer_loop_start = saved_ols
        return
    if tok == 15:
        for_start_pos = src_pos
        next_tok()
        expect(40)
        saved_loc = n_loc
        if 0 if opt_trap else 1:
            sp_pos = src_pos
            sp_line = src_line
            sp_tok = tok
            sp_num = tok_num
            sp_id = tok_id
            sp_uns = tok_is_uns
            sp_nstr = tok_num_str
            sp_pl = pool_len
            ok_r = 1
            decl_in_for = 0
            if tok == 10:
                decl_in_for = 1
                next_tok()
            r_var = -1
            if tok == 3:
                r_var = tok_id
                if decl_in_for:
                    if is_esc_name(r_var):
                        ok_r = 0
                else:
                    if 1 if (1 if (1 if find_loc(r_var) < 0 or is_loc_esc(r_var) else 0) or is_sym_ptr(r_var) != 0 else 0) or get_sym_bt(r_var) != 1 else 0:
                        ok_r = 0
                next_tok()
            else:
                ok_r = 0
            if 1 if ok_r and tok == 61 else 0:
                next_tok()
            else:
                ok_r = 0
            st_is_id = 0
            st_num = 0
            st_id = -1
            if ok_r:
                if 1 if tok == 1 and (0 if tok_is_uns else 1) else 0:
                    st_num = tok_num
                    next_tok()
                elif 1 if (1 if (1 if tok == 3 and is_sym_ptr(tok_id) == 0 else 0) and (0 if is_loc_esc(tok_id) else 1) else 0) and (0 if pool_eq(tok_id, r_var) else 1) else 0:
                    st_is_id = 1
                    st_id = tok_id
                    next_tok()
                else:
                    ok_r = 0
            if 1 if ok_r and tok == 59 else 0:
                next_tok()
            else:
                ok_r = 0
            if 1 if (1 if ok_r and tok == 3 else 0) and pool_eq(tok_id, r_var) else 0:
                next_tok()
            else:
                ok_r = 0
            if 1 if ok_r and tok == 60 else 0:
                next_tok()
            else:
                ok_r = 0
            bd_is_id = 0
            bd_num = 0
            bd_id = -1
            if ok_r:
                if 1 if tok == 1 and (0 if tok_is_uns else 1) else 0:
                    bd_num = tok_num
                    next_tok()
                elif 1 if (1 if (1 if tok == 3 and is_sym_ptr(tok_id) == 0 else 0) and (0 if is_loc_esc(tok_id) else 1) else 0) and (0 if pool_eq(tok_id, r_var) else 1) else 0:
                    bd_is_id = 1
                    bd_id = tok_id
                    next_tok()
                else:
                    ok_r = 0
            if 1 if ok_r and tok == 59 else 0:
                next_tok()
            else:
                ok_r = 0
            if ok_r:
                if tok == 28:
                    next_tok()
                    if 1 if tok == 3 and pool_eq(tok_id, r_var) else 0:
                        next_tok()
                    else:
                        ok_r = 0
                elif 1 if tok == 3 and pool_eq(tok_id, r_var) else 0:
                    next_tok()
                    if tok == 28:
                        next_tok()
                    elif tok == 30:
                        next_tok()
                        if 1 if (1 if tok == 1 and (0 if tok_is_uns else 1) else 0) and tok_num == 1 else 0:
                            next_tok()
                        else:
                            ok_r = 0
                    elif tok == 61:
                        next_tok()
                        if 1 if tok == 3 and pool_eq(tok_id, r_var) else 0:
                            next_tok()
                        else:
                            ok_r = 0
                        if 1 if ok_r and tok == 43 else 0:
                            next_tok()
                        else:
                            ok_r = 0
                        if 1 if (1 if (1 if ok_r and tok == 1 else 0) and (0 if tok_is_uns else 1) else 0) and tok_num == 1 else 0:
                            next_tok()
                        else:
                            ok_r = 0
                    else:
                        ok_r = 0
                else:
                    ok_r = 0
            if 1 if ok_r and tok == 41 else 0:
                next_tok()
            else:
                ok_r = 0
            if ok_r:
                body_end = find_stmt_end(src_pos, tok)
                if body_end < 0:
                    ok_r = 0
                if 1 if ok_r and scan_var_modified(src_pos, body_end, r_var, bd_id if bd_is_id else -1) else 0:
                    ok_r = 0
                if 1 if ok_r and (0 if decl_in_for else 1) else 0:
                    if 0 if var_dead_in_range(body_end, fn_end_pos, r_var) else 1:
                        ok_r = 0
                    if 1 if (1 if ok_r and loop_depth > 0 else 0) and (0 if var_dead_in_range(outer_loop_start, for_start_pos, r_var) else 1) else 0:
                        ok_r = 0
            if ok_r:
                if decl_in_for:
                    add_loc(r_var, 0, 1, 0, 0)
                rec_line(st_line)
                emit_indent()
                _printf("for ")
                print_py_ident(r_var)
                _printf(" in range(")
                if 1 if (0 if st_is_id else 1) and st_num == 0 else 0:
                    if bd_is_id:
                        print_py_ident(bd_id)
                    else:
                        _printf("%d", bd_num)
                else:
                    if st_is_id:
                        print_py_ident(st_id)
                    else:
                        _printf("%d", st_num)
                    _printf(", ")
                    if bd_is_id:
                        print_py_ident(bd_id)
                    else:
                        _printf("%d", bd_num)
                _printf("):")
                nl()
                saved_ols = outer_loop_start
                if loop_depth == 0:
                    outer_loop_start = src_pos
                loop_depth += 1
                indent += 1
                parse_stmt_or_block()
                indent -= 1
                loop_depth -= 1
                outer_loop_start = saved_ols
                n_loc = saved_loc
                return
            src_pos = sp_pos
            src_line = sp_line
            tok = sp_tok
            tok_num = sp_num
            tok_id = sp_id
            tok_is_uns = sp_uns
            tok_num_str = sp_nstr
            pool_len = sp_pl
        if is_type_tok(tok):
            parse_local_decl()
        elif tok != 59:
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
        if tok != 59:
            has_cond = 1
            eu_reset()
            cond_off = parse_expr()
        expect(59)
        cond_save = _cast(_malloc(1024 * 4, 3317), _I32)
        clen = 0
        if has_cond:
            while ebuf[cond_off + clen] != 0:
                cond_save[clen] = ebuf[cond_off + clen]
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
        has_step = tok != 41
        depth = 0
        while 1 if tok != 0 and (0 if (1 if depth == 0 and tok == 41 else 0) else 1) else 0:
            if tok == 40:
                depth += 1
            elif tok == 41:
                depth -= 1
            next_tok()
        expect(41)
        has_cont = loop_body_has_continue() if has_step else 0
        if 1 if has_step and has_cont else 0:
            for_id += 1
            fid = for_id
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
                while k < clen:
                    _putchar(cond_save[k])
                    k += 1
                _printf("): break")
                nl()
            saved_ols1 = outer_loop_start
            if loop_depth == 0:
                outer_loop_start = src_pos
            loop_depth += 1
            parse_stmt_or_block()
            loop_depth -= 1
            outer_loop_start = saved_ols1
            indent -= 1
        elif has_step:
            rec_line(cond_line)
            emit_indent()
            if has_cond:
                _printf("while ")
                k = 0
                while k < clen:
                    _putchar(cond_save[k])
                    k += 1
                _putchar(58)
                nl()
            else:
                _printf("while True:")
                nl()
            saved_ols2 = outer_loop_start
            if loop_depth == 0:
                outer_loop_start = src_pos
            loop_depth += 1
            indent += 1
            parse_stmt_or_block()
            loop_depth -= 1
            outer_loop_start = saved_ols2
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
        else:
            rec_line(cond_line)
            emit_indent()
            if has_cond:
                _printf("while ")
                k = 0
                while k < clen:
                    _putchar(cond_save[k])
                    k += 1
                _putchar(58)
                nl()
            else:
                _printf("while True:")
                nl()
            saved_ols3 = outer_loop_start
            if loop_depth == 0:
                outer_loop_start = src_pos
            loop_depth += 1
            indent += 1
            parse_stmt_or_block()
            indent -= 1
            loop_depth -= 1
            outer_loop_start = saved_ols3
        _free(cond_save, 3454)
        n_loc = saved_loc
        return
    if tok == 16:
        next_tok()
        rec_line(st_line)
        emit_indent()
        if tok == 59:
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
    if tok == 17:
        next_tok()
        expect(59)
        rec_line(st_line)
        emit_indent()
        _printf("break")
        nl()
        return
    if tok == 18:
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
    any = 0
    i = 0
    while i < n_glb:
        shadowed = 0
        j = 0
        while j < nparams:
            if pool_eq(glb_name[i], pnames[j]):
                shadowed = 1
            j += 1
        if 1 if (0 if shadowed else 1) and glb_written[i] else 0:
            if 0 if any else 1:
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
    global n_loc, n_glb, n_esc, fn_has_stack, main_nparams, err_count, indent
    while tok != 0:
        is_ext = 0
        is_stat = 0
        while 1 if tok == 135 or tok == 136 else 0:
            if tok == 135:
                is_ext = 1
            if tok == 136:
                is_stat = 1
            next_tok()
        decl_line = src_line
        if 0 if is_type_tok(tok) else 1:
            err_loc()
            _fprintf(stderr, "expected type at top level, got ")
            err_tok_name(tok)
            _fprintf(stderr, "\n")
            _exit(1)
        bt = parse_base_type()
        is_ptr = 0
        while tok == 42:
            is_ptr = bt
            next_tok()
            if tok == 137:
                next_tok()
        if tok != 3:
            expect(3)
        name = tok_id
        next_tok()
        if tok == 40:
            next_tok()
            pnames = _cast(_malloc(32 * 4, 3555), _I32)
            pptr = _cast(_malloc(32 * 4, 3556), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 3557), _I32)
            nparams = 0
            if tok != 41:
                while 1:
                    pbt = 1
                    if is_type_tok(tok):
                        pbt = parse_base_type()
                    pp = 0
                    while tok == 42:
                        pp = pbt
                        next_tok()
                        if tok == 137:
                            next_tok()
                    if tok == 3:
                        check_unsigned_scalar(tok_id, pbt, pp, 0)
                        pnames[nparams] = tok_id
                        pptr[nparams] = pp
                        pbt_arr[nparams] = pbt
                        nparams += 1
                        next_tok()
                    if tok == 44:
                        next_tok()
                        continue
                    break
            expect(41)
            if tok == 59:
                next_tok()
                if 1 if in_hdr_mod >= 0 and (1 if self_mod < 0 or (0 if pool_eq(in_hdr_mod, self_mod) else 1) else 0) else 0:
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
                _free(pnames, 3597)
                _free(pptr, 3598)
                _free(pbt_arr, 3599)
                continue
            reg_fn(name, is_ptr, 1, is_stat, decl_line)
            if pool_eq_lit(name, 109, 97, 105, 110, 0, 0, 0, 0):
                main_nparams = nparams
            n_loc = 0
            if tok == 123:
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
            while i < nparams:
                if i > 0:
                    _printf(", ")
                print_py_ident(pnames[i])
                pesc = 1 if (1 if pptr[i] == 0 and is_esc_name(pnames[i]) else 0) else 0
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
                while i < nparams:
                    if 1 if pptr[i] == 0 and is_esc_name(pnames[i]) else 0:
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
            _free(pnames, 3646)
            _free(pptr, 3647)
            _free(pbt_arr, 3648)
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
            if tok == 91:
                next_tok()
                if tok != 1:
                    expect(1)
                arr_n = tok_num
                next_tok()
                expect(93)
                is_ptr = bt
            check_unsigned_scalar(name, bt, is_ptr, arr_n)
            init_val = 0
            if tok == 61:
                next_tok()
                if tok == 45:
                    next_tok()
                    init_val = -tok_num
                else:
                    init_val = tok_num
                next_tok()
            expect(59)
            if 1 if (1 if is_ext and in_hdr_mod >= 0 else 0) and (1 if self_mod < 0 or (0 if pool_eq(in_hdr_mod, self_mod) else 1) else 0) else 0:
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
            elif 0 if is_ext else 1:
                gidx = find_glb(name)
                if gidx >= 0:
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
                    if arr_n > 0:
                        _printf(" = _arr(%d, ", arr_n)
                        print_fmt_tok(bt)
                        _putchar(41)
                        nl()
                    else:
                        _printf(" = %d", init_val)
                        nl()

def emit_runtime():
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
    _printf("_ARGV = [memoryview(bytearray(os.fsencode(a) + b'\\x00')).cast('b') for a in sys.argv]\n\n")
    _printf("def _str(b):\n")
    _printf("    return memoryview(b + b'\\x00').cast('b')\n\n")
    _printf("def _i8(v):\n")
    _printf("    return ((v & 255) ^ 128) - 128\n\n")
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
    _printf("        bs.append(p[i] & 255)\n")
    _printf("        i += 1\n")
    _printf("    try:\n")
    _printf("        return open(bytes(bs), 'rb')\n")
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
    _printf("    if not isinstance(fmt, str):\n")
    _printf("        fmt = _cstr(fmt)\n")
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
    _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

def main(argc, argv):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, str_buf, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, loop_depth, outer_loop_start, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, in_sizeof, opt_trap, opt_strip
    out_mode = 0
    main_nparams = 0
    in_hdr_mod = -1
    self_mod = -1
    err_count = 0
    in_sizeof = 0
    opt_trap = 0
    opt_strip = 0
    loop_depth = 0
    outer_loop_start = 0
    opt_werror = 0
    opt_pedantic = 0
    if 1 if (1 if (1 if argc >= 2 and argv[1][0] == 45 else 0) and argv[1][1] == 45 else 0) and argv[1][2] == 101 else 0:
        emit_runtime()
        return 0
    src = _cast(_malloc(250000 * 4, 4117), _I32)
    pool = _cast(_malloc(250000 * 4, 4118), _I32)
    ebuf = _cast(_malloc(250000 * 4, 4119), _I32)
    str_buf = _cast(_malloc(16384 * 4, 4120), _I32)
    loc_name = _cast(_malloc(512 * 4, 4121), _I32)
    loc_ptr = _cast(_malloc(512 * 4, 4122), _I32)
    loc_bt = _cast(_malloc(512 * 4, 4123), _I32)
    loc_arr = _cast(_malloc(512 * 4, 4124), _I32)
    loc_esc = _cast(_malloc(512 * 4, 4125), _I32)
    glb_name = _cast(_malloc(512 * 4, 4126), _I32)
    glb_ptr = _cast(_malloc(512 * 4, 4127), _I32)
    glb_bt = _cast(_malloc(512 * 4, 4128), _I32)
    glb_arr = _cast(_malloc(512 * 4, 4129), _I32)
    glb_file = _cast(_malloc(512 * 4, 4130), _I32)
    glb_line = _cast(_malloc(512 * 4, 4131), _I32)
    glb_stat = _cast(_malloc(512 * 4, 4132), _I32)
    glb_written = _cast(_malloc(512 * 4, 4133), _I32)
    fn_name = _cast(_malloc(512 * 4, 4134), _I32)
    fn_ret = _cast(_malloc(512 * 4, 4135), _I32)
    fn_def = _cast(_malloc(512 * 4, 4136), _I32)
    fn_file = _cast(_malloc(512 * 4, 4137), _I32)
    fn_line = _cast(_malloc(512 * 4, 4138), _I32)
    fn_stat = _cast(_malloc(512 * 4, 4139), _I32)
    fn_called = _cast(_malloc(512 * 4, 4140), _I32)
    fn_cfile = _cast(_malloc(512 * 4, 4141), _I32)
    fn_cline = _cast(_malloc(512 * 4, 4142), _I32)
    esc_name = _cast(_malloc(128 * 4, 4143), _I32)
    n_esc = 0
    mac_name = _cast(_malloc(256 * 4, 4145), _I32)
    mac_val = _cast(_malloc(256 * 4, 4146), _I32)
    mac_def = _cast(_malloc(256 * 4, 4147), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 4149), _I32)
    pp_sp = 0
    ext_name = _cast(_malloc(256 * 4, 4151), _I32)
    ext_mod = _cast(_malloc(256 * 4, 4152), _I32)
    ext_ptr = _cast(_malloc(256 * 4, 4153), _I32)
    ext_bt = _cast(_malloc(256 * 4, 4154), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 4156), _I32)
    n_imp = 0
    lmap_py = _cast(_malloc(32768 * 4, 4158), _I32)
    lmap_c = _cast(_malloc(32768 * 4, 4159), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 4161), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 4163), _I32)
    eu_mod = _cast(_malloc(128 * 4, 4164), _I32)
    eu_read = _cast(_malloc(128 * 4, 4165), _I32)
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
    def_mac(m2, 850)
    m3 = pool_len
    pool[((pool_len := pool_len + 1) - 1)] = 69
    pool[((pool_len := pool_len + 1) - 1)] = 79
    pool[((pool_len := pool_len + 1) - 1)] = 70
    pool[((pool_len := pool_len + 1) - 1)] = 0
    def_mac(m3, -1)
    arg_src_idx = -1
    arg_file_idx = -1
    arg_mod_idx = -1
    ai = 1
    while ai < argc:
        if 1 if argv[ai][0] == 45 and argv[ai][1] == 45 else 0:
            if argv[ai][2] == 109:
                out_mode = 1
                if ai + 1 < argc:
                    ai += 1
                    arg_mod_idx = ai
            elif argv[ai][2] == 117:
                out_mode = 2
            elif 1 if argv[ai][2] == 115 and argv[ai][3] == 114 else 0:
                if ai + 1 < argc:
                    ai += 1
                    arg_src_idx = ai
            elif 1 if argv[ai][2] == 115 and argv[ai][3] == 116 else 0:
                opt_strip = 1
            elif argv[ai][2] == 116:
                opt_trap = 1
            elif argv[ai][2] == 87:
                opt_werror = 1
            elif argv[ai][2] == 112:
                opt_pedantic = 1
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", argv[ai])
                return 1
        elif 1 if argv[ai][0] == 45 and argv[ai][1] != 0 else 0:
            opt = argv[ai][1]
            if 1 if (1 if opt == 68 or opt == 85 else 0) or opt == 73 else 0:
                arg_i = ai
                off = 2
                if argv[ai][2] == 0:
                    if ai + 1 >= argc:
                        _fprintf(stderr, "error: missing argument after '-%c'\n", opt)
                        return 1
                    ai += 1
                    arg_i = ai
                    off = 0
                if opt == 73:
                    if n_inc < 60:
                        ds = pool_len
                        while argv[arg_i][off] != 0:
                            pool[((pool_len := pool_len + 1) - 1)] = argv[arg_i][((off := off + 1) - 1)]
                        pool[((pool_len := pool_len + 1) - 1)] = 0
                        inc_dirs[((n_inc := n_inc + 1) - 1)] = ds
                elif opt == 85:
                    ns = pool_len
                    while argv[arg_i][off] != 0:
                        pool[((pool_len := pool_len + 1) - 1)] = argv[arg_i][((off := off + 1) - 1)]
                    pool[((pool_len := pool_len + 1) - 1)] = 0
                    undef_mac(ns)
                else:
                    ns = pool_len
                    while 1 if argv[arg_i][off] != 0 and argv[arg_i][off] != 61 else 0:
                        pool[((pool_len := pool_len + 1) - 1)] = argv[arg_i][((off := off + 1) - 1)]
                    pool[((pool_len := pool_len + 1) - 1)] = 0
                    val = 1
                    if argv[arg_i][off] == 61:
                        off += 1
                        neg = 0
                        if argv[arg_i][off] == 45:
                            neg = 1
                            off += 1
                        val = 0
                        while 1 if argv[arg_i][off] >= 48 and argv[arg_i][off] <= 57 else 0:
                            val = val * 10 + (argv[arg_i][off] - 48)
                            off += 1
                        if neg:
                            val = -val
                    def_mac(ns, val)
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", argv[ai])
                return 1
        else:
            arg_file_idx = ai
        ai += 1
    if arg_mod_idx >= 0:
        self_mod = pool_len
        k = 0
        while argv[arg_mod_idx][k] != 0:
            pool[((pool_len := pool_len + 1) - 1)] = argv[arg_mod_idx][((k := k + 1) - 1)]
        pool[((pool_len := pool_len + 1) - 1)] = 0
    cur_file = pool_len
    if arg_src_idx >= 0:
        k = 0
        while argv[arg_src_idx][k] != 0:
            pool[((pool_len := pool_len + 1) - 1)] = argv[arg_src_idx][((k := k + 1) - 1)]
        pool[((pool_len := pool_len + 1) - 1)] = 0
    elif arg_file_idx >= 0:
        k = 0
        while argv[arg_file_idx][k] != 0:
            pool[((pool_len := pool_len + 1) - 1)] = argv[arg_file_idx][((k := k + 1) - 1)]
        pool[((pool_len := pool_len + 1) - 1)] = 0
    elif self_mod >= 0:
        k = self_mod
        while pool[k] != 0:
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
    if arg_file_idx >= 0:
        fp = _cast(___fopen_r(_cast(argv[arg_file_idx], 'B')), _I32)
        if fp == 0:
            _fprintf(stderr, "error: cannot open input file\n")
            return 1
        while 1:
            ch = ___fgetc(fp)
            if ch < 0:
                break
            src[((src_len := src_len + 1) - 1)] = ch
        ___fclose(fp)
    else:
        while 1:
            ch = _getchar()
            if ch < 0:
                break
            src[((src_len := src_len + 1) - 1)] = ch
    src_pos = 0
    src_line = 1
    if 1 if (1 if (1 if src_len >= 3 and src[0] == 239 else 0) and src[1] == 187 else 0) and src[2] == 191 else 0:
        src_pos = 3
    if out_mode == 0:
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
    while fi < n_fn:
        if 1 if fn_def[fi] == 0 and fn_called[fi] else 0:
            err_str(fn_cfile[fi])
            _fprintf(stderr, ":%d: error: undefined reference to '", fn_cline[fi])
            err_str(fn_name[fi])
            _fprintf(stderr, "'\n")
            err_count += 1
        fi += 1
    if err_count == 0:
        if 0 if opt_strip else 1:
            _printf("_LMAP = [")
            li = 0
            while li < n_lmap:
                if li > 0:
                    _putchar(44)
                _printf("(%d,%d)", lmap_py[li], lmap_c[li])
                li += 1
            _printf("]\n")
        if out_mode == 1:
            _printf("_EXPORTS = frozenset([")
            first_ex = 1
            fi = 0
            while fi < n_fn:
                if 1 if fn_def[fi] == 1 and (0 if fn_stat[fi] else 1) else 0:
                    if 0 if first_ex else 1:
                        _putchar(44)
                    _putchar(39)
                    print_py_ident(fn_name[fi])
                    _putchar(39)
                    first_ex = 0
                fi += 1
            gi = 0
            while gi < n_glb:
                if 0 if glb_stat[gi] else 1:
                    if 0 if first_ex else 1:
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
    _free(src, 4392)
    _free(pool, 4392)
    _free(ebuf, 4392)
    _free(str_buf, 4392)
    _free(loc_name, 4393)
    _free(loc_ptr, 4393)
    _free(loc_bt, 4393)
    _free(loc_arr, 4393)
    _free(loc_esc, 4393)
    _free(glb_name, 4394)
    _free(glb_ptr, 4394)
    _free(glb_bt, 4394)
    _free(glb_arr, 4394)
    _free(glb_file, 4394)
    _free(glb_line, 4394)
    _free(glb_stat, 4394)
    _free(glb_written, 4394)
    _free(fn_name, 4395)
    _free(fn_ret, 4395)
    _free(fn_def, 4395)
    _free(fn_file, 4395)
    _free(fn_line, 4395)
    _free(fn_stat, 4395)
    _free(fn_called, 4396)
    _free(fn_cfile, 4396)
    _free(fn_cline, 4396)
    _free(esc_name, 4396)
    _free(mac_name, 4397)
    _free(mac_val, 4397)
    _free(mac_def, 4397)
    _free(pp_active, 4397)
    _free(ext_name, 4398)
    _free(ext_mod, 4398)
    _free(ext_ptr, 4398)
    _free(ext_bt, 4398)
    _free(imp_mod, 4398)
    _free(lmap_py, 4399)
    _free(lmap_c, 4399)
    _free(inc_dirs, 4399)
    _free(eu_calls, 4399)
    _free(eu_mod, 4399)
    _free(eu_read, 4399)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(89,153),(90,154),(91,155),(92,156),(94,157),(96,158),(97,160),(99,163),(100,164),(102,165),(104,166),(106,167),(108,168),(110,169),(112,170),(114,171),(116,172),(118,173),(120,174),(122,175),(124,176),(126,177),(128,178),(130,179),(132,180),(134,181),(136,184),(138,185),(139,186),(141,189),(143,190),(144,191),(146,194),(148,195),(149,196),(150,197),(151,198),(152,199),(154,203),(156,204),(157,205),(158,206),(159,207),(160,208),(162,212),(163,213),(164,214),(165,215),(166,217),(168,218),(170,221),(171,222),(172,223),(175,226),(176,227),(177,228),(179,229),(181,230),(184,233),(185,234),(186,235),(188,236),(190,237),(192,238),(194,239),(197,242),(198,243),(199,244),(200,245),(201,246),(203,250),(204,251),(205,252),(206,253),(207,254),(209,258),(210,259),(212,260),(214,261),(216,262),(218,263),(220,264),(222,265),(224,266),(226,267),(228,268),(230,269),(232,270),(234,271),(236,272),(238,273),(240,274),(242,275),(244,276),(246,277),(248,278),(250,279),(252,280),(254,286),(255,287),(256,288),(257,289),(259,290),(260,292),(262,295),(264,296),(265,297),(267,300),(269,301),(270,302),(271,303),(272,304),(274,308),(275,309),(276,310),(277,311),(278,312),(280,316),(281,317),(282,318),(284,321),(286,322),(287,323),(288,324),(289,325),(291,327),(293,331),(295,332),(296,333),(297,334),(299,337),(300,338),(301,339),(302,340),(304,341),(305,343),(307,346),(309,347),(311,348),(312,349),(313,350),(314,351),(315,352),(316,354),(317,355),(319,359),(321,360),(323,361),(324,362),(325,363),(326,364),(327,365),(328,367),(329,368),(331,372),(332,373),(334,374),(336,375),(338,376),(342,377),(344,378),(346,379),(348,380),(350,381),(352,382),(354,383),(356,384),(358,385),(360,386),(362,387),(364,388),(366,389),(368,390),(370,391),(372,392),(374,393),(376,394),(378,395),(381,396),(383,399),(385,400),(387,401),(388,402),(389,403),(390,404),(391,405),(393,408),(395,409),(396,410),(397,411),(399,412),(400,414),(401,415),(402,416),(403,417),(404,418),(406,421),(407,422),(408,423),(409,424),(410,425),(411,426),(412,429),(413,430),(414,431),(415,433),(417,436),(418,437),(419,438),(420,439),(421,440),(422,441),(423,444),(425,445),(427,448),(428,449),(429,450),(430,451),(431,452),(433,456),(434,457),(435,458),(436,459),(437,460),(439,462),(441,466),(442,467),(443,468),(444,469),(445,470),(447,471),(448,473),(450,476),(451,477),(452,478),(453,479),(454,480),(455,481),(458,482),(461,483),(464,484),(467,485),(470,486),(471,487),(472,488),(473,489),(475,490),(476,491),(478,493),(479,495),(480,497),(482,500),(483,501),(484,502),(485,503),(487,507),(488,508),(490,509),(492,510),(494,511),(496,514),(497,515),(499,516),(501,519),(502,520),(504,521),(506,522),(508,523),(510,526),(511,527),(513,528),(515,529),(517,532),(519,533),(520,534),(521,535),(523,536),(525,537),(527,538),(529,539),(530,540),(531,541),(532,542),(533,543),(534,545),(535,547),(537,551),(538,552),(539,553),(540,554),(542,555),(543,557),(545,560),(546,561),(547,562),(549,563),(551,566),(553,567),(554,568),(555,569),(556,570),(557,571),(558,573),(559,574),(560,575),(561,576),(563,579),(564,580),(565,581),(568,584),(570,585),(573,588),(575,589),(577,590),(578,591),(579,592),(581,596),(583,597),(584,598),(585,599),(586,600),(587,601),(588,603),(589,604),(590,605),(592,608),(594,609),(595,610),(597,611),(598,612),(602,613),(603,614),(604,615),(605,616),(606,617),(607,618),(608,619),(610,622),(611,623),(612,624),(613,627),(614,629),(615,630),(616,631),(617,632),(618,633),(620,634),(621,636),(623,639),(625,640),(626,641),(627,642),(629,643),(630,644),(631,645),(633,646),(636,647),(639,648),(642,649),(645,650),(648,651),(651,652),(653,655),(655,656),(656,657),(657,658),(658,659),(659,660),(660,661),(661,662),(662,663),(663,664),(664,665),(665,666),(666,667),(667,668),(668,669),(669,670),(670,671),(671,672),(672,673),(673,674),(674,675),(675,676),(676,677),(677,679),(678,680),(680,681),(681,682),(682,683),(683,684),(684,685),(685,686),(686,687),(687,688),(688,690),(689,692),(690,693),(691,694),(692,695),(693,696),(694,698),(695,699),(696,700),(697,701),(698,702),(699,703),(700,704),(701,705),(702,706),(703,707),(704,708),(705,710),(706,711),(707,712),(709,713),(710,716),(711,717),(712,718),(713,719),(715,720),(716,722),(717,723),(718,724),(719,725),(720,726),(721,727),(722,729),(723,730),(724,732),(725,733),(726,734),(727,735),(728,736),(729,737),(730,739),(731,740),(732,743),(733,744),(734,745),(735,746),(736,747),(737,748),(739,749),(740,751),(741,752),(742,753),(743,754),(746,755),(747,756),(749,757),(750,758),(751,760),(752,761),(753,763),(754,764),(755,765),(756,766),(757,767),(759,768),(761,769),(762,770),(764,771),(765,772),(766,773),(767,775),(768,776),(769,777),(770,778),(771,779),(772,780),(773,781),(774,782),(775,784),(776,785),(777,786),(778,787),(779,788),(781,789),(782,790),(783,792),(784,793),(788,794),(791,795),(793,796),(795,797),(799,798),(801,799),(802,800),(803,801),(804,802),(808,803),(811,804),(813,805),(815,806),(816,807),(817,811),(819,814),(820,815),(822,816),(824,817),(826,818),(828,821),(829,822),(831,823),(833,824),(835,825),(837,826),(839,829),(841,830),(842,831),(843,832),(845,833),(846,835),(847,836),(848,837),(849,839),(850,840),(851,841),(852,843),(853,844),(854,845),(855,847),(856,848),(858,849),(859,851),(860,852),(861,853),(862,854),(864,855),(865,857),(867,858),(868,860),(869,863),(870,866),(871,867),(872,868),(873,869),(874,870),(875,871),(876,872),(877,873),(878,874),(879,875),(881,876),(883,879),(884,880),(885,881),(887,882),(888,885),(889,886),(890,887),(891,888),(892,889),(895,890),(896,891),(897,893),(898,894),(899,895),(900,896),(901,898),(902,899),(903,900),(904,901),(905,902),(906,906),(907,907),(908,908),(909,909),(910,910),(911,911),(913,913),(914,914),(915,916),(917,917),(919,918),(920,919),(921,920),(922,921),(923,922),(924,926),(925,927),(926,928),(927,929),(928,930),(929,931),(930,932),(931,933),(933,935),(934,936),(935,938),(936,939),(937,941),(939,942),(940,943),(941,947),(942,948),(943,949),(944,950),(945,951),(946,952),(947,954),(948,955),(949,956),(950,958),(953,959),(956,960),(959,961),(962,962),(965,963),(968,964),(971,965),(974,966),(977,967),(980,968),(983,969),(986,970),(989,971),(992,972),(995,973),(998,974),(1001,975),(1004,976),(1005,977),(1006,978),(1007,979),(1008,980),(1009,981),(1010,982),(1011,984),(1012,985),(1013,989),(1014,990),(1016,991),(1020,992),(1024,993),(1028,994),(1032,995),(1036,996),(1040,997),(1041,998),(1043,999),(1047,1000),(1051,1001),(1055,1002),(1059,1003),(1063,1004),(1067,1005),(1071,1006),(1075,1007),(1079,1008),(1083,1009),(1087,1011),(1088,1012),(1090,1015),(1091,1016),(1092,1017),(1093,1018),(1094,1019),(1095,1020),(1096,1021),(1097,1022),(1098,1023),(1099,1025),(1101,1030),(1102,1031),(1104,1032),(1106,1033),(1108,1034),(1110,1037),(1111,1038),(1113,1039),(1115,1040),(1117,1043),(1119,1044),(1120,1045),(1121,1046),(1122,1047),(1123,1048),(1125,1049),(1127,1050),(1129,1051),(1131,1052),(1133,1053),(1134,1055),(1135,1056),(1136,1057),(1137,1058),(1138,1060),(1140,1061),(1142,1062),(1144,1063),(1146,1066),(1148,1067),(1149,1068),(1150,1069),(1151,1070),(1152,1071),(1153,1072),(1155,1076),(1156,1077),(1160,1078),(1164,1079),(1168,1080),(1172,1081),(1175,1082),(1177,1085),(1178,1086),(1180,1087),(1182,1088),(1184,1089),(1186,1090),(1189,1091),(1191,1095),(1192,1096),(1193,1097),(1194,1098),(1196,1099),(1197,1101),(1199,1104),(1200,1105),(1201,1106),(1202,1107),(1204,1108),(1205,1110),(1207,1113),(1209,1114),(1210,1115),(1211,1116),(1212,1117),(1213,1118),(1214,1119),(1216,1122),(1217,1123),(1218,1124),(1219,1125),(1221,1126),(1222,1128),(1224,1131),(1225,1132),(1226,1133),(1228,1134),(1230,1137),(1231,1138),(1232,1139),(1234,1140),(1235,1141),(1237,1142),(1238,1143),(1240,1144),(1242,1147),(1243,1148),(1244,1149),(1246,1150),(1247,1151),(1249,1152),(1251,1155),(1253,1156),(1254,1157),(1255,1158),(1256,1159),(1259,1160),(1260,1161),(1261,1162),(1262,1163),(1263,1164),(1264,1165),(1265,1166),(1266,1167),(1267,1168),(1268,1169),(1271,1170),(1272,1171),(1273,1172),(1275,1173),(1276,1175),(1277,1176),(1278,1177),(1280,1178),(1282,1179),(1283,1181),(1284,1182),(1285,1183),(1286,1184),(1287,1185),(1290,1186),(1291,1188),(1293,1189),(1294,1190),(1295,1191),(1296,1193),(1297,1195),(1298,1196),(1299,1197),(1300,1198),(1301,1200),(1308,1201),(1315,1202),(1316,1203),(1321,1205),(1322,1206),(1324,1207),(1328,1209),(1329,1210),(1330,1211),(1331,1212),(1334,1214),(1335,1215),(1337,1216),(1338,1217),(1339,1218),(1341,1219),(1342,1220),(1343,1221),(1344,1222),(1345,1224),(1346,1225),(1347,1226),(1349,1227),(1350,1228),(1351,1229),(1352,1230),(1353,1233),(1354,1234),(1355,1237),(1356,1238),(1357,1240),(1358,1241),(1359,1242),(1360,1243),(1361,1245),(1362,1246),(1363,1254),(1364,1255),(1365,1256),(1366,1257),(1367,1258),(1368,1259),(1370,1260),(1371,1261),(1373,1263),(1375,1266),(1376,1267),(1377,1268),(1378,1269),(1379,1270),(1380,1271),(1383,1272),(1384,1274),(1385,1275),(1386,1276),(1387,1277),(1389,1278),(1390,1279),(1391,1280),(1392,1281),(1393,1282),(1395,1283),(1397,1284),(1399,1285),(1401,1287),(1403,1290),(1404,1292),(1405,1293),(1406,1294),(1407,1296),(1408,1297),(1409,1298),(1410,1300),(1411,1301),(1413,1304),(1414,1305),(1415,1306),(1416,1307),(1418,1308),(1419,1310),(1421,1313),(1423,1314),(1424,1315),(1425,1316),(1426,1317),(1427,1318),(1428,1319),(1429,1320),(1430,1321),(1431,1322),(1432,1323),(1433,1324),(1434,1325),(1436,1327),(1437,1328),(1438,1329),(1439,1330),(1440,1332),(1441,1333),(1442,1335),(1443,1337),(1444,1338),(1445,1339),(1446,1340),(1447,1341),(1448,1342),(1449,1343),(1450,1344),(1451,1345),(1452,1346),(1453,1347),(1455,1350),(1456,1351),(1458,1352),(1460,1353),(1462,1354),(1464,1355),(1466,1356),(1468,1357),(1469,1358),(1470,1359),(1472,1360),(1473,1362),(1475,1365),(1476,1366),(1477,1367),(1479,1368),(1480,1369),(1482,1370),(1483,1371),(1485,1372),(1487,1375),(1488,1376),(1490,1377),(1492,1378),(1494,1379),(1496,1380),(1498,1381),(1500,1382),(1502,1383),(1504,1384),(1506,1385),(1508,1386),(1510,1387),(1512,1388),(1514,1389),(1516,1390),(1518,1391),(1520,1396),(1522,1397),(1523,1398),(1524,1399),(1527,1400),(1528,1401),(1529,1402),(1530,1403),(1531,1404),(1532,1405),(1533,1406),(1534,1407),(1535,1409),(1536,1410),(1537,1411),(1538,1412),(1539,1413),(1540,1414),(1541,1415),(1542,1416),(1543,1417),(1544,1418),(1545,1420),(1546,1421),(1547,1422),(1548,1423),(1549,1424),(1550,1425),(1551,1426),(1552,1427),(1553,1428),(1554,1429),(1555,1430),(1556,1431),(1557,1432),(1558,1433),(1559,1434),(1560,1435),(1561,1436),(1562,1437),(1563,1438),(1564,1439),(1565,1440),(1566,1441),(1567,1442),(1568,1444),(1569,1445),(1570,1446),(1571,1447),(1572,1448),(1573,1450),(1574,1451),(1575,1452),(1576,1455),(1577,1456),(1578,1457),(1579,1458),(1580,1459),(1581,1460),(1582,1461),(1583,1462),(1584,1463),(1585,1464),(1586,1465),(1587,1466),(1588,1467),(1589,1468),(1591,1469),(1592,1470),(1593,1471),(1594,1472),(1595,1473),(1596,1474),(1597,1475),(1598,1476),(1599,1477),(1602,1478),(1603,1481),(1604,1482),(1605,1483),(1606,1484),(1609,1485),(1610,1488),(1611,1489),(1612,1490),(1613,1491),(1614,1492),(1615,1493),(1616,1494),(1617,1496),(1618,1497),(1619,1498),(1620,1499),(1621,1500),(1622,1502),(1624,1504),(1625,1505),(1626,1506),(1627,1507),(1628,1508),(1629,1509),(1630,1510),(1631,1511),(1632,1512),(1633,1513),(1634,1514),(1635,1515),(1636,1516),(1637,1517),(1638,1518),(1639,1519),(1640,1520),(1641,1522),(1642,1523),(1643,1524),(1644,1525),(1646,1527),(1647,1529),(1648,1530),(1649,1531),(1650,1532),(1653,1533),(1654,1534),(1655,1536),(1656,1537),(1659,1538),(1660,1540),(1661,1541),(1662,1542),(1663,1543),(1664,1544),(1665,1545),(1666,1546),(1667,1547),(1668,1548),(1669,1552),(1670,1553),(1671,1554),(1672,1555),(1673,1556),(1674,1557),(1675,1558),(1676,1559),(1677,1560),(1678,1561),(1679,1562),(1680,1563),(1683,1564),(1685,1565),(1686,1566),(1687,1567),(1689,1568),(1690,1569),(1691,1570),(1693,1571),(1694,1572),(1697,1573),(1698,1574),(1701,1575),(1703,1577),(1705,1578),(1706,1579),(1707,1580),(1708,1581),(1711,1582),(1712,1583),(1715,1584),(1716,1586),(1717,1587),(1718,1588),(1719,1589),(1720,1590),(1721,1591),(1722,1595),(1723,1596),(1724,1597),(1725,1598),(1726,1599),(1727,1600),(1728,1601),(1729,1602),(1730,1603),(1731,1604),(1732,1605),(1733,1607),(1734,1608),(1735,1609),(1736,1610),(1737,1611),(1738,1612),(1739,1613),(1741,1614),(1742,1615),(1744,1616),(1747,1617),(1749,1618),(1750,1619),(1751,1620),(1752,1621),(1753,1622),(1754,1623),(1755,1624),(1756,1626),(1757,1627),(1758,1628),(1759,1629),(1760,1630),(1761,1631),(1762,1632),(1763,1634),(1764,1635),(1765,1636),(1766,1637),(1767,1638),(1768,1642),(1769,1643),(1770,1644),(1771,1645),(1772,1646),(1776,1648),(1777,1650),(1778,1651),(1779,1652),(1780,1653),(1781,1654),(1782,1655),(1783,1656),(1785,1657),(1788,1658),(1789,1659),(1790,1660),(1791,1663),(1792,1664),(1793,1665),(1794,1666),(1795,1667),(1796,1668),(1798,1671),(1800,1672),(1801,1673),(1802,1674),(1803,1675),(1804,1676),(1805,1677),(1806,1678),(1807,1679),(1808,1680),(1809,1681),(1810,1682),(1811,1683),(1812,1684),(1813,1685),(1818,1686),(1819,1687),(1822,1688),(1824,1690),(1825,1691),(1826,1692),(1827,1693),(1828,1694),(1829,1695),(1830,1696),(1831,1697),(1832,1698),(1833,1699),(1834,1700),(1835,1701),(1837,1704),(1838,1705),(1839,1706),(1840,1707),(1841,1708),(1842,1709),(1843,1711),(1844,1712),(1845,1713),(1846,1714),(1847,1715),(1848,1716),(1849,1717),(1850,1718),(1851,1720),(1852,1721),(1853,1722),(1854,1723),(1855,1724),(1856,1725),(1857,1726),(1858,1727),(1859,1728),(1864,1729),(1865,1730),(1866,1731),(1867,1732),(1868,1733),(1869,1734),(1870,1735),(1871,1736),(1872,1737),(1874,1738),(1875,1739),(1876,1740),(1878,1742),(1879,1743),(1880,1745),(1881,1746),(1882,1747),(1883,1748),(1884,1749),(1885,1751),(1886,1752),(1888,1753),(1891,1754),(1892,1755),(1898,1756),(1901,1757),(1902,1758),(1905,1759),(1908,1760),(1909,1761),(1916,1762),(1919,1763),(1920,1764),(1924,1765),(1927,1766),(1928,1767),(1932,1768),(1936,1770),(1937,1771),(1940,1773),(1941,1774),(1942,1775),(1943,1777),(1944,1778),(1945,1779),(1946,1780),(1947,1782),(1948,1783),(1949,1784),(1950,1785),(1951,1786),(1952,1787),(1953,1788),(1954,1789),(1955,1790),(1956,1791),(1957,1792),(1958,1793),(1959,1794),(1961,1795),(1962,1796),(1963,1797),(1964,1798),(1965,1799),(1967,1800),(1968,1801),(1969,1802),(1970,1803),(1971,1805),(1972,1806),(1973,1807),(1974,1808),(1975,1809),(1976,1810),(1977,1811),(1978,1812),(1979,1814),(1980,1815),(1981,1816),(1982,1817),(1983,1818),(1984,1819),(1985,1821),(1986,1822),(1987,1823),(1988,1825),(1989,1826),(1990,1827),(1991,1828),(1992,1829),(1993,1830),(1994,1831),(1995,1832),(2000,1833),(2001,1834),(2002,1835),(2007,1836),(2009,1838),(2011,1839),(2012,1841),(2013,1842),(2014,1843),(2015,1844),(2016,1845),(2017,1847),(2018,1848),(2019,1849),(2020,1851),(2021,1852),(2022,1853),(2023,1854),(2024,1855),(2025,1856),(2026,1857),(2027,1858),(2028,1859),(2029,1860),(2030,1861),(2031,1862),(2032,1863),(2033,1864),(2034,1865),(2035,1867),(2036,1868),(2037,1869),(2038,1870),(2039,1871),(2040,1872),(2041,1873),(2042,1874),(2047,1875),(2049,1877),(2051,1878),(2052,1880),(2053,1881),(2054,1882),(2055,1883),(2056,1884),(2057,1886),(2058,1887),(2059,1888),(2060,1889),(2061,1890),(2062,1891),(2063,1892),(2064,1893),(2067,1894),(2068,1895),(2069,1896),(2070,1897),(2071,1898),(2072,1899),(2073,1901),(2074,1902),(2075,1903),(2076,1904),(2077,1905),(2078,1906),(2079,1907),(2080,1908),(2081,1909),(2082,1910),(2083,1911),(2084,1912),(2085,1913),(2086,1914),(2089,1915),(2090,1916),(2094,1917),(2095,1918),(2096,1919),(2097,1920),(2098,1921),(2099,1922),(2100,1923),(2102,1924),(2103,1925),(2106,1926),(2107,1927),(2110,1929),(2111,1930),(2112,1931),(2113,1932),(2114,1933),(2117,1934),(2118,1935),(2119,1937),(2120,1938),(2121,1939),(2122,1940),(2123,1941),(2124,1942),(2125,1944),(2127,1947),(2129,1948),(2130,1949),(2131,1950),(2132,1951),(2133,1952),(2134,1953),(2135,1954),(2136,1955),(2137,1956),(2138,1957),(2139,1958),(2140,1959),(2141,1960),(2142,1961),(2143,1962),(2146,1963),(2149,1964),(2150,1965),(2151,1966),(2152,1967),(2156,1968),(2157,1969),(2158,1970),(2161,1971),(2162,1972),(2168,1973),(2169,1974),(2171,1975),(2177,1976),(2178,1977),(2179,1978),(2181,1979),(2183,1981),(2184,1982),(2190,1983),(2191,1984),(2193,1985),(2199,1986),(2200,1987),(2201,1988),(2202,1990),(2203,1991),(2204,1992),(2205,1993),(2206,1994),(2207,1996),(2208,1997),(2209,1998),(2210,1999),(2211,2000),(2213,2003),(2215,2004),(2216,2005),(2217,2006),(2218,2007),(2219,2008),(2220,2009),(2221,2010),(2222,2011),(2223,2012),(2224,2013),(2225,2014),(2226,2015),(2227,2016),(2228,2017),(2229,2018),(2230,2019),(2231,2020),(2233,2021),(2237,2022),(2238,2023),(2239,2024),(2240,2025),(2241,2026),(2242,2027),(2243,2028),(2245,2030),(2246,2031),(2249,2032),(2252,2033),(2253,2034),(2256,2035),(2257,2036),(2261,2037),(2262,2038),(2263,2039),(2264,2040),(2265,2041),(2266,2042),(2267,2045),(2268,2046),(2269,2047),(2270,2048),(2271,2049),(2273,2052),(2275,2053),(2276,2054),(2277,2055),(2278,2056),(2279,2057),(2280,2058),(2281,2059),(2282,2060),(2283,2061),(2284,2062),(2285,2063),(2286,2064),(2287,2065),(2290,2066),(2291,2067),(2292,2068),(2293,2069),(2295,2070),(2296,2071),(2297,2072),(2299,2074),(2300,2075),(2303,2076),(2304,2077),(2307,2078),(2308,2079),(2309,2080),(2313,2081),(2314,2083),(2315,2084),(2316,2085),(2317,2086),(2318,2088),(2319,2089),(2320,2090),(2321,2091),(2322,2092),(2324,2095),(2326,2096),(2327,2097),(2328,2098),(2329,2099),(2330,2100),(2331,2101),(2332,2102),(2333,2103),(2334,2104),(2335,2105),(2336,2106),(2337,2107),(2338,2108),(2339,2109),(2340,2110),(2341,2112),(2342,2113),(2343,2114),(2345,2115),(2347,2116),(2350,2117),(2351,2118),(2352,2119),(2353,2120),(2354,2121),(2355,2122),(2356,2123),(2357,2124),(2358,2126),(2359,2127),(2360,2128),(2361,2129),(2362,2130),(2364,2133),(2366,2134),(2367,2135),(2368,2136),(2369,2137),(2370,2138),(2371,2139),(2372,2140),(2373,2141),(2374,2142),(2375,2143),(2376,2144),(2377,2145),(2378,2146),(2379,2147),(2380,2148),(2381,2150),(2382,2151),(2383,2152),(2386,2153),(2387,2154),(2388,2155),(2389,2156),(2390,2157),(2391,2158),(2392,2159),(2393,2160),(2394,2162),(2395,2163),(2396,2164),(2397,2165),(2398,2166),(2400,2169),(2402,2170),(2403,2171),(2404,2172),(2405,2173),(2406,2174),(2407,2175),(2408,2176),(2409,2177),(2410,2178),(2411,2179),(2412,2180),(2413,2181),(2414,2182),(2420,2183),(2421,2184),(2422,2185),(2428,2186),(2429,2187),(2430,2188),(2431,2189),(2432,2190),(2433,2191),(2434,2192),(2435,2194),(2436,2195),(2437,2196),(2438,2197),(2439,2198),(2441,2201),(2443,2202),(2444,2203),(2445,2204),(2446,2205),(2447,2206),(2448,2207),(2449,2208),(2450,2209),(2451,2210),(2452,2211),(2453,2212),(2454,2213),(2455,2214),(2461,2215),(2462,2216),(2463,2217),(2469,2218),(2470,2219),(2471,2220),(2472,2221),(2473,2222),(2474,2223),(2475,2224),(2476,2226),(2477,2227),(2478,2228),(2479,2229),(2480,2230),(2482,2233),(2484,2234),(2485,2235),(2486,2236),(2487,2237),(2488,2238),(2489,2239),(2490,2240),(2491,2241),(2492,2242),(2493,2243),(2494,2244),(2495,2245),(2496,2246),(2502,2247),(2503,2248),(2504,2249),(2510,2250),(2511,2251),(2512,2252),(2513,2253),(2514,2254),(2515,2255),(2516,2256),(2517,2258),(2518,2259),(2519,2260),(2520,2261),(2521,2262),(2523,2265),(2525,2266),(2526,2267),(2527,2268),(2528,2269),(2529,2270),(2530,2271),(2531,2272),(2532,2273),(2533,2274),(2534,2275),(2535,2276),(2536,2277),(2537,2278),(2538,2279),(2539,2280),(2540,2281),(2541,2282),(2542,2283),(2543,2284),(2544,2285),(2545,2286),(2546,2287),(2547,2288),(2548,2290),(2549,2291),(2550,2292),(2551,2293),(2552,2294),(2554,2297),(2556,2298),(2557,2299),(2558,2300),(2559,2301),(2560,2302),(2561,2303),(2562,2304),(2563,2305),(2564,2306),(2565,2307),(2566,2308),(2567,2309),(2568,2310),(2569,2311),(2570,2312),(2571,2313),(2572,2314),(2573,2315),(2574,2316),(2575,2317),(2576,2318),(2577,2319),(2578,2320),(2579,2322),(2580,2323),(2581,2324),(2582,2325),(2583,2326),(2585,2329),(2587,2330),(2588,2331),(2589,2332),(2590,2333),(2591,2334),(2592,2335),(2593,2336),(2594,2337),(2595,2338),(2596,2339),(2597,2340),(2598,2341),(2599,2342),(2600,2343),(2601,2344),(2602,2345),(2603,2346),(2604,2347),(2605,2348),(2606,2349),(2607,2350),(2608,2351),(2609,2352),(2610,2353),(2611,2354),(2612,2355),(2613,2356),(2614,2357),(2615,2358),(2616,2359),(2617,2361),(2618,2362),(2619,2363),(2620,2364),(2621,2365),(2623,2368),(2625,2369),(2626,2370),(2627,2371),(2628,2372),(2629,2373),(2630,2374),(2631,2375),(2632,2376),(2633,2377),(2634,2378),(2635,2379),(2636,2380),(2637,2381),(2638,2382),(2639,2383),(2640,2384),(2641,2385),(2642,2386),(2643,2387),(2644,2388),(2645,2389),(2646,2390),(2647,2391),(2648,2393),(2649,2394),(2650,2395),(2651,2396),(2652,2397),(2653,2399),(2654,2400),(2655,2401),(2656,2402),(2657,2403),(2658,2404),(2659,2407),(2660,2408),(2661,2409),(2662,2410),(2663,2411),(2664,2412),(2665,2413),(2666,2414),(2667,2415),(2668,2417),(2670,2418),(2671,2419),(2672,2420),(2673,2421),(2674,2422),(2675,2423),(2676,2424),(2677,2425),(2678,2426),(2679,2427),(2680,2428),(2681,2429),(2682,2430),(2688,2431),(2689,2432),(2690,2433),(2693,2434),(2696,2435),(2698,2436),(2699,2437),(2702,2438),(2705,2439),(2707,2440),(2708,2441),(2711,2442),(2714,2443),(2716,2444),(2717,2445),(2720,2446),(2726,2447),(2728,2448),(2729,2449),(2735,2450),(2736,2451),(2737,2452),(2739,2453),(2745,2455),(2750,2458),(2751,2459),(2753,2460),(2759,2462),(2763,2465),(2765,2467),(2766,2468),(2767,2469),(2768,2470),(2769,2471),(2770,2472),(2771,2473),(2772,2474),(2774,2475),(2775,2476),(2776,2477),(2777,2478),(2780,2479),(2781,2480),(2786,2482),(2787,2484),(2788,2485),(2791,2486),(2794,2487),(2796,2488),(2797,2489),(2800,2490),(2803,2491),(2805,2492),(2806,2493),(2809,2494),(2812,2495),(2814,2496),(2815,2497),(2818,2498),(2824,2499),(2826,2500),(2827,2501),(2833,2502),(2834,2503),(2835,2504),(2837,2505),(2843,2507),(2847,2510),(2848,2511),(2850,2512),(2856,2514),(2859,2517),(2860,2519),(2861,2520),(2862,2521),(2863,2522),(2864,2523),(2865,2524),(2866,2528),(2867,2529),(2868,2530),(2869,2531),(2870,2532),(2871,2533),(2873,2534),(2875,2535),(2876,2537),(2878,2538),(2879,2539),(2880,2540),(2881,2541),(2882,2542),(2883,2543),(2884,2544),(2885,2545),(2886,2546),(2887,2547),(2888,2548),(2890,2549),(2891,2550),(2893,2551),(2894,2552),(2895,2553),(2896,2554),(2897,2555),(2898,2556),(2899,2561),(2900,2562),(2901,2563),(2902,2564),(2903,2565),(2904,2567),(2906,2570),(2907,2571),(2909,2575),(2911,2576),(2912,2577),(2913,2578),(2914,2579),(2915,2580),(2916,2581),(2917,2582),(2918,2583),(2919,2584),(2920,2585),(2921,2586),(2922,2587),(2927,2588),(2928,2589),(2930,2590),(2931,2592),(2932,2593),(2933,2594),(2934,2595),(2935,2596),(2936,2598),(2937,2599),(2938,2600),(2939,2601),(2940,2602),(2941,2603),(2942,2606),(2943,2607),(2944,2608),(2945,2609),(2946,2610),(2947,2611),(2948,2612),(2949,2613),(2951,2614),(2952,2615),(2953,2616),(2954,2617),(2956,2618),(2959,2619),(2961,2621),(2964,2622),(2965,2624),(2966,2629),(2967,2630),(2968,2631),(2969,2632),(2970,2633),(2971,2634),(2972,2635),(2973,2636),(2974,2637),(2975,2639),(2976,2640),(2977,2641),(2978,2642),(2980,2643),(2981,2644),(2982,2645),(2983,2646),(2984,2647),(2989,2648),(2990,2649),(2993,2650),(2994,2651),(2998,2653),(3000,2656),(3001,2657),(3010,2658),(3012,2660),(3013,2661),(3022,2662),(3024,2664),(3025,2665),(3034,2666),(3036,2668),(3037,2669),(3041,2670),(3047,2671),(3049,2673),(3050,2674),(3057,2676),(3058,2677),(3067,2678),(3070,2681),(3079,2682),(3081,2684),(3082,2688),(3083,2689),(3084,2690),(3085,2691),(3086,2692),(3087,2693),(3089,2694),(3091,2695),(3092,2697),(3094,2698),(3095,2699),(3096,2700),(3097,2701),(3098,2702),(3099,2703),(3100,2704),(3101,2705),(3102,2706),(3103,2707),(3104,2708),(3105,2709),(3106,2710),(3107,2715),(3108,2716),(3109,2717),(3110,2718),(3111,2719),(3112,2722),(3113,2723),(3115,2727),(3117,2728),(3118,2729),(3119,2730),(3120,2731),(3121,2732),(3126,2733),(3128,2734),(3129,2735),(3130,2736),(3131,2737),(3132,2738),(3133,2739),(3135,2740),(3136,2741),(3137,2742),(3138,2743),(3139,2745),(3140,2746),(3141,2747),(3142,2748),(3143,2749),(3144,2750),(3145,2751),(3146,2752),(3147,2753),(3148,2754),(3149,2755),(3150,2756),(3151,2757),(3152,2758),(3153,2759),(3154,2760),(3155,2761),(3156,2762),(3157,2763),(3158,2764),(3159,2765),(3160,2766),(3165,2767),(3166,2768),(3167,2769),(3168,2770),(3169,2771),(3171,2773),(3172,2774),(3173,2775),(3174,2776),(3175,2777),(3176,2778),(3177,2780),(3178,2781),(3179,2782),(3180,2783),(3181,2784),(3182,2785),(3183,2786),(3184,2787),(3185,2788),(3186,2789),(3187,2790),(3188,2791),(3189,2792),(3190,2793),(3191,2794),(3192,2795),(3193,2796),(3194,2797),(3195,2798),(3196,2799),(3197,2800),(3198,2801),(3200,2803),(3201,2804),(3202,2805),(3204,2808),(3205,2809),(3206,2811),(3207,2812),(3210,2813),(3211,2815),(3213,2818),(3215,2819),(3216,2820),(3217,2821),(3218,2822),(3219,2823),(3222,2824),(3225,2825),(3226,2826),(3227,2828),(3228,2829),(3229,2830),(3230,2831),(3231,2833),(3232,2834),(3234,2837),(3236,2838),(3238,2839),(3240,2840),(3241,2841),(3242,2842),(3243,2843),(3244,2844),(3247,2845),(3248,2846),(3249,2847),(3251,2848),(3252,2850),(3253,2851),(3254,2852),(3256,2853),(3258,2854),(3259,2856),(3260,2857),(3261,2858),(3262,2859),(3263,2860),(3266,2861),(3267,2863),(3269,2864),(3270,2866),(3274,2867),(3278,2868),(3279,2869),(3280,2870),(3281,2871),(3282,2873),(3283,2874),(3284,2875),(3285,2876),(3287,2877),(3288,2879),(3289,2881),(3291,2884),(3292,2885),(3293,2886),(3294,2887),(3295,2888),(3296,2889),(3297,2890),(3298,2891),(3302,2893),(3303,2894),(3306,2895),(3308,2896),(3309,2898),(3310,2899),(3312,2900),(3313,2901),(3317,2903),(3319,2904),(3320,2906),(3322,2907),(3324,2908),(3325,2910),(3326,2912),(3328,2913),(3329,2914),(3330,2915),(3331,2916),(3332,2917),(3333,2918),(3337,2920),(3338,2921),(3341,2922),(3343,2923),(3344,2925),(3345,2926),(3347,2927),(3348,2928),(3352,2930),(3354,2931),(3355,2933),(3357,2934),(3359,2935),(3361,2936),(3363,2937),(3364,2939),(3366,2942),(3368,2943),(3369,2944),(3370,2945),(3371,2946),(3372,2947),(3373,2948),(3376,2949),(3377,2950),(3381,2952),(3382,2953),(3385,2954),(3387,2955),(3388,2957),(3389,2958),(3391,2959),(3392,2960),(3396,2962),(3398,2963),(3401,2965),(3402,2967),(3406,2969),(3407,2970),(3408,2971),(3412,2972),(3413,2973),(3414,2974),(3415,2975),(3417,2976),(3418,2977),(3419,2978),(3421,2979),(3422,2980),(3423,2981),(3424,2982),(3426,2983),(3428,2986),(3430,2988),(3431,2989),(3432,2990),(3434,2991),(3435,2992),(3436,2993),(3437,2994),(3438,2995),(3440,2996),(3441,2997),(3443,2998),(3444,2999),(3445,3000),(3446,3001),(3447,3002),(3449,3003),(3451,3004),(3453,3005),(3455,3008),(3458,3010),(3461,3012),(3463,3015),(3465,3016),(3466,3017),(3467,3018),(3468,3019),(3469,3020),(3470,3021),(3471,3022),(3474,3023),(3475,3024),(3479,3026),(3480,3027),(3483,3028),(3485,3029),(3486,3031),(3487,3032),(3489,3033),(3490,3034),(3494,3036),(3496,3037),(3497,3039),(3503,3040),(3509,3041),(3513,3042),(3514,3043),(3515,3044),(3517,3045),(3518,3046),(3519,3047),(3520,3048),(3521,3049),(3523,3050),(3524,3051),(3525,3052),(3526,3053),(3527,3055),(3528,3056),(3529,3058),(3530,3064),(3531,3065),(3532,3066),(3533,3067),(3534,3069),(3535,3070),(3536,3071),(3537,3072),(3538,3073),(3539,3074),(3541,3075),(3542,3077),(3543,3078),(3544,3079),(3545,3080),(3546,3081),(3547,3082),(3549,3083),(3550,3084),(3552,3085),(3553,3086),(3555,3087),(3556,3089),(3559,3090),(3560,3092),(3562,3095),(3563,3097),(3566,3098),(3567,3100),(3568,3102),(3570,3105),(3571,3106),(3572,3107),(3573,3108),(3574,3109),(3575,3110),(3576,3111),(3577,3112),(3579,3114),(3581,3118),(3583,3119),(3584,3120),(3585,3121),(3588,3122),(3591,3123),(3592,3125),(3593,3126),(3594,3127),(3595,3128),(3596,3129),(3597,3130),(3598,3131),(3599,3132),(3600,3133),(3601,3134),(3603,3135),(3604,3136),(3605,3137),(3606,3138),(3607,3139),(3608,3140),(3609,3141),(3610,3142),(3611,3143),(3612,3144),(3613,3145),(3614,3146),(3615,3147),(3616,3148),(3617,3149),(3618,3150),(3619,3151),(3620,3152),(3622,3153),(3623,3154),(3624,3155),(3625,3156),(3627,3158),(3628,3159),(3630,3160),(3631,3161),(3632,3162),(3633,3163),(3634,3166),(3635,3169),(3636,3170),(3637,3171),(3638,3172),(3639,3173),(3640,3174),(3641,3175),(3642,3176),(3643,3177),(3644,3178),(3646,3179),(3647,3180),(3648,3181),(3650,3182),(3651,3183),(3652,3184),(3653,3185),(3654,3186),(3655,3187),(3656,3188),(3657,3191),(3658,3192),(3659,3193),(3660,3194),(3661,3195),(3662,3198),(3663,3199),(3666,3200),(3669,3201),(3671,3202),(3672,3203),(3673,3204),(3676,3205),(3677,3206),(3678,3207),(3679,3208),(3680,3209),(3683,3211),(3685,3213),(3687,3214),(3688,3215),(3692,3216),(3695,3217),(3696,3218),(3699,3219),(3704,3220),(3705,3222),(3709,3223),(3713,3224),(3717,3225),(3720,3226),(3721,3227),(3724,3228),(3729,3229),(3730,3231),(3734,3232),(3735,3233),(3736,3234),(3737,3235),(3741,3236),(3742,3237),(3743,3238),(3745,3239),(3746,3240),(3747,3241),(3751,3242),(3752,3243),(3753,3244),(3757,3245),(3761,3246),(3766,3247),(3768,3248),(3769,3250),(3773,3251),(3774,3252),(3775,3253),(3777,3254),(3779,3255),(3780,3256),(3782,3257),(3784,3260),(3785,3261),(3787,3262),(3788,3263),(3789,3264),(3790,3265),(3791,3266),(3792,3267),(3793,3268),(3796,3269),(3798,3271),(3801,3272),(3802,3273),(3803,3274),(3806,3275),(3807,3277),(3809,3278),(3810,3279),(3812,3280),(3813,3281),(3814,3282),(3815,3283),(3816,3284),(3817,3285),(3818,3286),(3819,3287),(3820,3289),(3823,3290),(3826,3291),(3828,3293),(3829,3294),(3830,3295),(3831,3296),(3832,3297),(3833,3298),(3834,3299),(3835,3300),(3836,3301),(3838,3303),(3839,3306),(3840,3307),(3841,3308),(3842,3309),(3843,3310),(3844,3311),(3845,3312),(3846,3314),(3847,3317),(3848,3318),(3849,3319),(3850,3320),(3851,3321),(3852,3322),(3853,3324),(3854,3326),(3855,3329),(3856,3330),(3857,3331),(3858,3332),(3859,3333),(3860,3334),(3861,3335),(3862,3336),(3863,3337),(3864,3338),(3865,3339),(3867,3340),(3869,3341),(3870,3343),(3871,3345),(3872,3346),(3873,3347),(3874,3348),(3875,3349),(3876,3350),(3878,3351),(3879,3352),(3881,3353),(3882,3354),(3883,3355),(3885,3356),(3886,3357),(3887,3358),(3889,3359),(3890,3360),(3891,3361),(3893,3362),(3894,3364),(3895,3365),(3896,3366),(3897,3367),(3898,3368),(3899,3369),(3900,3370),(3901,3371),(3906,3372),(3908,3373),(3909,3374),(3910,3375),(3911,3376),(3912,3377),(3913,3378),(3914,3379),(3919,3380),(3921,3381),(3922,3382),(3923,3383),(3924,3384),(3925,3385),(3926,3386),(3927,3387),(3930,3388),(3932,3390),(3933,3391),(3935,3392),(3936,3393),(3937,3394),(3938,3395),(3939,3396),(3940,3397),(3941,3398),(3942,3399),(3943,3400),(3944,3401),(3945,3402),(3946,3403),(3949,3404),(3952,3406),(3954,3408),(3955,3409),(3957,3410),(3958,3411),(3959,3412),(3960,3413),(3961,3414),(3962,3416),(3963,3417),(3964,3418),(3965,3419),(3966,3420),(3967,3421),(3968,3422),(3969,3423),(3974,3424),(3976,3425),(3977,3426),(3978,3427),(3979,3428),(3980,3429),(3981,3430),(3982,3431),(3987,3432),(3989,3433),(3991,3435),(3992,3436),(3993,3437),(3994,3438),(3995,3439),(3996,3440),(3999,3441),(4002,3443),(4004,3445),(4005,3446),(4007,3447),(4008,3448),(4009,3449),(4010,3450),(4011,3451),(4012,3452),(4013,3454),(4014,3455),(4015,3456),(4016,3459),(4017,3460),(4018,3461),(4019,3462),(4020,3463),(4021,3464),(4022,3465),(4025,3467),(4026,3468),(4027,3469),(4028,3470),(4029,3471),(4030,3473),(4031,3474),(4032,3477),(4033,3478),(4034,3479),(4035,3480),(4036,3481),(4037,3482),(4039,3483),(4040,3486),(4041,3487),(4042,3488),(4043,3489),(4044,3490),(4045,3491),(4047,3492),(4048,3495),(4049,3496),(4050,3497),(4051,3498),(4052,3499),(4053,3500),(4055,3504),(4056,3505),(4057,3506),(4058,3507),(4059,3508),(4060,3509),(4061,3510),(4062,3511),(4064,3512),(4065,3514),(4066,3515),(4067,3516),(4068,3517),(4069,3518),(4071,3520),(4072,3522),(4073,3524),(4074,3526),(4077,3529),(4079,3530),(4080,3531),(4081,3532),(4082,3533),(4083,3534),(4085,3535),(4087,3536),(4088,3538),(4089,3539),(4090,3540),(4091,3541),(4092,3542),(4093,3543),(4094,3544),(4095,3546),(4096,3547),(4097,3548),(4102,3549),(4104,3550),(4105,3551),(4106,3553),(4107,3554),(4108,3555),(4109,3556),(4110,3557),(4111,3558),(4112,3559),(4113,3560),(4114,3561),(4115,3562),(4117,3563),(4118,3564),(4123,3565),(4124,3566),(4125,3567),(4126,3568),(4127,3569),(4128,3570),(4129,3571),(4130,3573),(4133,3574),(4134,3577),(4135,3580),(4136,3581),(4137,3582),(4138,3583),(4139,3584),(4140,3585),(4141,3586),(4142,3587),(4143,3588),(4144,3589),(4145,3590),(4146,3591),(4147,3592),(4148,3593),(4150,3595),(4151,3597),(4152,3598),(4153,3599),(4154,3600),(4155,3603),(4156,3604),(4158,3605),(4159,3606),(4162,3607),(4164,3608),(4165,3609),(4166,3610),(4167,3611),(4168,3612),(4169,3613),(4170,3614),(4171,3615),(4173,3616),(4174,3617),(4175,3618),(4176,3619),(4177,3621),(4179,3622),(4180,3623),(4181,3624),(4182,3625),(4183,3626),(4185,3627),(4186,3628),(4188,3629),(4189,3630),(4190,3631),(4191,3632),(4192,3633),(4193,3634),(4194,3635),(4195,3636),(4196,3637),(4197,3638),(4198,3639),(4199,3640),(4200,3641),(4202,3643),(4203,3646),(4204,3647),(4205,3648),(4206,3649),(4207,3650),(4208,3651),(4209,3652),(4210,3653),(4212,3654),(4213,3655),(4214,3656),(4216,3657),(4217,3659),(4218,3660),(4220,3663),(4221,3664),(4222,3665),(4223,3666),(4225,3667),(4226,3668),(4227,3669),(4228,3670),(4229,3672),(4230,3673),(4231,3674),(4232,3675),(4233,3676),(4237,3677),(4238,3678),(4239,3680),(4240,3681),(4241,3682),(4242,3683),(4243,3684),(4244,3685),(4245,3686),(4246,3687),(4247,3688),(4248,3689),(4249,3690),(4250,3691),(4251,3692),(4252,3693),(4253,3694),(4254,3695),(4255,3696),(4256,3697),(4257,3698),(4258,3699),(4259,3700),(4260,3701),(4262,3703),(4263,3704),(4264,3705),(4265,3706),(4266,3707),(4267,3708),(4268,3709),(4269,3710),(4270,3711),(4271,3712),(4272,3713),(4273,3714),(4274,3715),(4277,3717),(4280,3725),(4281,3726),(4282,3727),(4283,3728),(4284,3729),(4285,3730),(4286,3731),(4287,3732),(4288,3733),(4289,3734),(4290,3735),(4291,3736),(4292,3737),(4293,3738),(4294,3740),(4295,3741),(4296,3743),(4297,3744),(4298,3746),(4299,3748),(4300,3749),(4301,3750),(4302,3751),(4303,3752),(4304,3753),(4305,3754),(4306,3755),(4307,3756),(4308,3757),(4309,3758),(4310,3759),(4311,3760),(4312,3761),(4313,3762),(4314,3764),(4315,3765),(4316,3766),(4317,3767),(4318,3769),(4319,3770),(4320,3771),(4321,3772),(4322,3773),(4323,3774),(4324,3775),(4325,3776),(4326,3777),(4327,3778),(4328,3779),(4329,3780),(4330,3781),(4331,3783),(4332,3784),(4333,3785),(4334,3786),(4335,3787),(4336,3788),(4337,3789),(4338,3790),(4339,3791),(4340,3793),(4341,3794),(4342,3796),(4343,3797),(4344,3799),(4345,3800),(4346,3801),(4347,3802),(4348,3804),(4349,3805),(4350,3806),(4351,3807),(4352,3808),(4353,3809),(4354,3810),(4355,3811),(4356,3812),(4357,3814),(4358,3815),(4359,3816),(4360,3817),(4361,3819),(4362,3820),(4363,3821),(4364,3822),(4365,3823),(4366,3825),(4367,3826),(4368,3827),(4369,3828),(4370,3829),(4371,3831),(4372,3832),(4373,3833),(4374,3835),(4375,3836),(4376,3837),(4377,3838),(4378,3840),(4379,3841),(4380,3843),(4381,3844),(4382,3845),(4383,3846),(4384,3848),(4385,3849),(4386,3850),(4387,3851),(4388,3852),(4389,3853),(4390,3855),(4391,3856),(4392,3858),(4393,3859),(4394,3860),(4395,3861),(4396,3862),(4397,3863),(4398,3864),(4399,3865),(4400,3866),(4401,3867),(4402,3868),(4403,3869),(4404,3870),(4405,3871),(4406,3872),(4407,3873),(4408,3874),(4409,3875),(4410,3876),(4411,3877),(4412,3879),(4413,3880),(4414,3881),(4415,3882),(4416,3883),(4417,3884),(4418,3885),(4419,3886),(4420,3887),(4421,3889),(4422,3890),(4423,3891),(4424,3892),(4425,3893),(4426,3894),(4427,3895),(4428,3896),(4429,3897),(4430,3898),(4431,3900),(4432,3901),(4433,3902),(4434,3903),(4435,3904),(4436,3905),(4437,3906),(4438,3907),(4439,3909),(4440,3910),(4441,3911),(4442,3912),(4443,3913),(4444,3914),(4445,3915),(4446,3916),(4447,3918),(4448,3919),(4449,3920),(4450,3921),(4451,3922),(4452,3923),(4453,3925),(4454,3926),(4455,3927),(4456,3928),(4457,3929),(4458,3930),(4459,3931),(4460,3932),(4461,3933),(4462,3934),(4463,3936),(4464,3937),(4465,3938),(4466,3939),(4467,3940),(4468,3941),(4469,3942),(4470,3943),(4471,3944),(4472,3945),(4473,3946),(4474,3948),(4475,3949),(4476,3950),(4477,3951),(4478,3952),(4479,3953),(4480,3954),(4481,3955),(4482,3956),(4483,3957),(4484,3959),(4485,3960),(4486,3961),(4487,3963),(4488,3964),(4489,3966),(4490,3967),(4491,3968),(4492,3970),(4493,3971),(4494,3972),(4495,3973),(4496,3974),(4497,3975),(4498,3976),(4499,3977),(4500,3978),(4501,3980),(4502,3981),(4503,3982),(4504,3983),(4505,3984),(4506,3985),(4507,3986),(4508,3987),(4509,3988),(4510,3989),(4511,3990),(4512,3991),(4513,3992),(4514,3993),(4515,3994),(4516,3995),(4517,3996),(4518,3997),(4519,3998),(4520,3999),(4521,4000),(4522,4001),(4523,4002),(4524,4003),(4525,4004),(4526,4005),(4527,4006),(4528,4007),(4529,4008),(4530,4009),(4531,4010),(4532,4011),(4533,4012),(4534,4013),(4535,4014),(4536,4015),(4537,4016),(4538,4017),(4539,4018),(4540,4019),(4541,4020),(4542,4021),(4543,4023),(4544,4024),(4545,4025),(4546,4026),(4547,4028),(4548,4029),(4549,4030),(4550,4031),(4551,4032),(4552,4033),(4553,4034),(4554,4035),(4555,4037),(4556,4038),(4557,4039),(4558,4040),(4559,4041),(4560,4043),(4561,4044),(4562,4045),(4563,4046),(4564,4047),(4565,4048),(4566,4050),(4567,4051),(4568,4052),(4569,4053),(4570,4054),(4571,4055),(4572,4056),(4573,4057),(4574,4058),(4575,4059),(4576,4060),(4577,4061),(4578,4062),(4579,4063),(4580,4064),(4581,4065),(4582,4066),(4583,4067),(4584,4068),(4585,4069),(4586,4070),(4587,4071),(4588,4072),(4589,4073),(4590,4074),(4591,4075),(4592,4076),(4593,4077),(4594,4078),(4595,4079),(4596,4080),(4597,4081),(4598,4082),(4599,4083),(4600,4084),(4601,4085),(4602,4086),(4603,4087),(4604,4088),(4605,4089),(4606,4090),(4607,4091),(4608,4092),(4609,4093),(4610,4094),(4611,4095),(4613,4098),(4615,4099),(4616,4100),(4617,4101),(4618,4102),(4619,4103),(4620,4104),(4621,4105),(4622,4106),(4623,4107),(4624,4108),(4625,4109),(4626,4110),(4627,4112),(4628,4113),(4629,4114),(4630,4117),(4631,4118),(4632,4119),(4633,4120),(4634,4121),(4635,4122),(4636,4123),(4637,4124),(4638,4125),(4639,4126),(4640,4127),(4641,4128),(4642,4129),(4643,4130),(4644,4131),(4645,4132),(4646,4133),(4647,4134),(4648,4135),(4649,4136),(4650,4137),(4651,4138),(4652,4139),(4653,4140),(4654,4141),(4655,4142),(4656,4143),(4657,4144),(4658,4145),(4659,4146),(4660,4147),(4661,4148),(4662,4149),(4663,4150),(4664,4151),(4665,4152),(4666,4153),(4667,4154),(4668,4155),(4669,4156),(4670,4157),(4671,4158),(4672,4159),(4673,4160),(4674,4161),(4675,4162),(4676,4163),(4677,4164),(4678,4165),(4679,4166),(4680,4169),(4681,4170),(4685,4171),(4689,4172),(4693,4173),(4694,4175),(4695,4176),(4699,4177),(4703,4178),(4707,4179),(4711,4180),(4715,4181),(4716,4183),(4717,4184),(4721,4185),(4722,4187),(4723,4188),(4724,4189),(4725,4190),(4726,4191),(4727,4192),(4728,4193),(4729,4194),(4730,4195),(4733,4196),(4734,4197),(4735,4198),(4736,4199),(4739,4200),(4740,4201),(4741,4202),(4742,4203),(4743,4204),(4744,4205),(4745,4206),(4746,4207),(4748,4209),(4749,4210),(4750,4212),(4751,4213),(4752,4214),(4753,4215),(4754,4216),(4755,4217),(4756,4218),(4757,4219),(4758,4220),(4759,4222),(4760,4223),(4761,4224),(4762,4226),(4763,4227),(4764,4228),(4765,4229),(4767,4230),(4768,4231),(4769,4233),(4770,4234),(4771,4235),(4773,4236),(4774,4237),(4776,4239),(4777,4240),(4779,4241),(4780,4242),(4781,4243),(4782,4244),(4783,4245),(4784,4246),(4787,4247),(4788,4248),(4789,4249),(4790,4250),(4791,4252),(4793,4254),(4795,4257),(4796,4258),(4798,4261),(4799,4263),(4800,4266),(4801,4267),(4802,4268),(4803,4269),(4804,4270),(4805,4272),(4806,4276),(4807,4277),(4808,4278),(4809,4279),(4811,4280),(4812,4281),(4813,4282),(4814,4283),(4816,4284),(4817,4285),(4818,4286),(4819,4287),(4821,4288),(4825,4290),(4828,4291),(4831,4292),(4833,4297),(4834,4298),(4835,4299),(4836,4300),(4837,4301),(4838,4302),(4839,4304),(4840,4305),(4841,4306),(4843,4307),(4844,4309),(4846,4311),(4847,4312),(4848,4313),(4850,4314),(4851,4317),(4852,4318),(4853,4319),(4854,4320),(4855,4323),(4856,4324),(4858,4326),(4859,4327),(4860,4328),(4861,4330),(4862,4331),(4863,4332),(4864,4333),(4865,4334),(4866,4335),(4867,4337),(4868,4338),(4869,4341),(4870,4342),(4871,4343),(4872,4344),(4873,4345),(4874,4346),(4875,4347),(4876,4348),(4877,4350),(4878,4353),(4879,4354),(4880,4355),(4881,4356),(4882,4357),(4883,4358),(4885,4359),(4886,4360),(4887,4362),(4888,4365),(4889,4366),(4890,4367),(4891,4368),(4892,4369),(4893,4370),(4894,4371),(4896,4372),(4899,4373),(4900,4375),(4901,4377),(4902,4378),(4903,4379),(4904,4380),(4906,4381),(4909,4382),(4910,4384),(4911,4386),(4913,4388),(4914,4389),(4915,4392),(4919,4393),(4924,4394),(4932,4395),(4938,4396),(4942,4397),(4946,4398),(4951,4399),(4957,4400),(4959,4401)]
if __name__ == '__main__':
    _run_main(main, 2)
