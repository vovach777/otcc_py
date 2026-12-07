#!/usr/bin/env python3
import bisect, os, sys
sys.setrecursionlimit(20000)
_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'
_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'
_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, _I32: 4, _U32: 4}
stdout = 1
stderr = 2

_IN = b''
_INLEN = 0
_IPOS = 0
_OUT = bytearray()
_LINEBUF = -1
_ARGV = [memoryview(bytearray(os.fsencode(a) + b'\x00')).cast('b') for a in sys.argv]

def _str(b):
    return memoryview(b + b'\x00').cast('b')

def _i8(v):
    return ((v & 255) ^ 128) - 128

_ASAN = 1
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

def _neg(p, i):
    if isinstance(p, _Ptr):
        return i
    raise IndexError('[ASan] negative out-of-bounds memory access')

def _rd(p, i):
    if i < 0 and not isinstance(p, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer read')
    return p[i]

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
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer write')
    a[i] = v
    return v

def _ainc(a, i, d):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer access')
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
    if _IPOS >= _INLEN:
        if _LINEBUF == 1 and _OUT:
            _flush_out()
        b = sys.stdin.buffer
        _IN = b.read1(65536) if hasattr(b, 'read1') else b.read(65536)
        _INLEN = len(_IN)
        _IPOS = 0
        if _INLEN == 0:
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

def _linebuf_on():
    global _LINEBUF
    _LINEBUF = 1

def _flush_out():
    if _OUT:
        try:
            sys.stdout.buffer.write(_OUT)
            sys.stdout.buffer.flush()
        except BrokenPipeError:
            del _OUT[:]
            try:
                fd = sys.stdout.fileno()
                dn = os.open(os.devnull, os.O_WRONLY)
                os.dup2(dn, fd)
                os.close(dn)
            except Exception:
                pass
            sys.exit(141)
        del _OUT[:]

def _putchar(c):
    b = c & 255
    _OUT.append(b)
    if (_LINEBUF == 1 and b == 10) or len(_OUT) >= 65536:
        _flush_out()
    return b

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
    if (_LINEBUF == 1 and 10 in data) or len(_OUT) >= 65536:
        _flush_out()
    return len(data)

def _fprintf(stream, fmt, *args):
    data = _fmt_c(fmt, args)
    if stream == 2:
        sys.stderr.buffer.write(data)
        sys.stderr.buffer.flush()
    else:
        _OUT.extend(data)
        if (_LINEBUF == 1 and 10 in data) or len(_OUT) >= 65536:
            _flush_out()
    return len(data)

def _exit(code):
    _flush_out()
    if int(code) == 0:
        _check_leaks()
    sys.exit(int(code))

def _link(mod, name, cfile, cline):
    ex = getattr(mod, '_EXPORTS', None)
    if (ex is not None and name not in ex) or not hasattr(mod, name):
        sys.stderr.write(f"{cfile}:{cline}: link error: undefined reference to '{name}'\n")
        sys.exit(1)
    return getattr(mod, name)

def _run_main(fn, nparams):
    global _LINEBUF
    if _LINEBUF < 0:
        _LINEBUF = 1 if (hasattr(sys.stdout, 'isatty') and sys.stdout.isatty()) else 0
    try:
        rc = fn(len(_ARGV), _ARGV) if nparams == 2 else fn()
    except BaseException as e:
        if isinstance(e, SystemExit):
            raise
        if isinstance(e, KeyboardInterrupt):
            if _LINEBUF == 1:
                _flush_out()
            sys.exit(130)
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
    _flush_out()
    if isinstance(rc, int) and rc != 0:
        sys.exit(rc)
    _check_leaks()

__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_neg','_rd','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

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
nn_loc_name = 0
n_nn_loc = 0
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
expr_nonneg = 0
expr_is_var = 0
in_sizeof = 0
opt_trap = 0
opt_linebuf = 0
opt_strip = 0
opt_no_asan = 0
opt_indent = 0
opt_compact = 0
out_buf = 0
out_len = 0
cur_fn_idx = 0
fn_out_s = 0
fn_out_e = 0
fn_live = 0
cg_from = 0
cg_to = 0
n_cg = 0
def pool_eq(a, b):
    i = 0
    while 1:
        if pool[_i0 if (_i0 := a + i) >= 0 else _neg(pool, _i0)] != pool[_i0 if (_i0 := b + i) >= 0 else _neg(pool, _i0)]:
            return 0
        if pool[_i0 if (_i0 := a + i) >= 0 else _neg(pool, _i0)] == 0:
            return 1
        i += 1
    return 0

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    if pool[a if a >= 0 else _neg(pool, a)] != c0:
        return 0
    if c0 == 0:
        return 1
    if pool[_i0 if (_i0 := a + 1) >= 0 else _neg(pool, _i0)] != c1:
        return 0
    if c1 == 0:
        return 1
    if pool[_i0 if (_i0 := a + 2) >= 0 else _neg(pool, _i0)] != c2:
        return 0
    if c2 == 0:
        return 1
    if pool[_i0 if (_i0 := a + 3) >= 0 else _neg(pool, _i0)] != c3:
        return 0
    if c3 == 0:
        return 1
    if pool[_i0 if (_i0 := a + 4) >= 0 else _neg(pool, _i0)] != c4:
        return 0
    if c4 == 0:
        return 1
    if pool[_i0 if (_i0 := a + 5) >= 0 else _neg(pool, _i0)] != c5:
        return 0
    if c5 == 0:
        return 1
    if pool[_i0 if (_i0 := a + 6) >= 0 else _neg(pool, _i0)] != c6:
        return 0
    if c6 == 0:
        return 1
    if pool[_i0 if (_i0 := a + 7) >= 0 else _neg(pool, _i0)] != c7:
        return 0
    if c7 == 0:
        return 1
    if pool[_i0 if (_i0 := a + 8) >= 0 else _neg(pool, _i0)] != 0:
        return 0
    return 1

def ech(c):
    global epos
    ebuf[epos if epos >= 0 else _neg(ebuf, epos)] = c
    epos += 1

def eend():
    global epos
    ebuf[epos if epos >= 0 else _neg(ebuf, epos)] = 0
    epos += 1

def ecopy(off):
    global epos
    i = 0
    while ebuf[_i0 if (_i0 := off + i) >= 0 else _neg(ebuf, _i0)] != 0:
        ebuf[epos if epos >= 0 else _neg(ebuf, epos)] = ebuf[_i0 if (_i0 := off + i) >= 0 else _neg(ebuf, _i0)]
        epos += 1
        i += 1

def epool(off):
    global epos
    i = 0
    while pool[_i0 if (_i0 := off + i) >= 0 else _neg(pool, _i0)] != 0:
        ebuf[epos if epos >= 0 else _neg(ebuf, epos)] = pool[_i0 if (_i0 := off + i) >= 0 else _neg(pool, _i0)]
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

def o_ch(c):
    global out_len
    if opt_compact:
        out_buf[out_len if out_len >= 0 else _neg(out_buf, out_len)] = c & 255
        out_len += 1
    else:
        _putchar(c)

def o_str(s):
    i = 0
    while s[i] != 0:
        o_ch(s[i] & 255)
        i += 1

def o_int(v):
    if v < 0:
        o_ch(45)
        if v == -2147483647 - 1:
            o_str(_str(b"2147483648"))
            return
        v = -v
    if v >= 10:
        o_int(_cdiv(v, 10))
    o_ch(48 + _cmod(v, 10))

def print_ebuf(off):
    i = 0
    while ebuf[_i0 if (_i0 := off + i) >= 0 else _neg(ebuf, _i0)] != 0:
        o_ch(ebuf[_i0 if (_i0 := off + i) >= 0 else _neg(ebuf, _i0)])
        i += 1

def print_pool(off):
    i = 0
    while pool[_i0 if (_i0 := off + i) >= 0 else _neg(pool, _i0)] != 0:
        o_ch(pool[_i0 if (_i0 := off + i) >= 0 else _neg(pool, _i0)])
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
    if opt_compact:
        if 1 if out_len > 0 and out_buf[_i0 if (_i0 := out_len - 1) >= 0 else _neg(out_buf, _i0)] != 10 else 0:
            o_ch(10)
    else:
        _putchar(10)
        out_line += 1

def rec_line(c_ln):
    global n_lmap
    if 1 if n_lmap < 32760 and (1 if n_lmap == 0 or lmap_c[_i0 if (_i0 := n_lmap - 1) >= 0 else _neg(lmap_c, _i0)] != c_ln else 0) else 0:
        lmap_py[n_lmap if n_lmap >= 0 else _neg(lmap_py, n_lmap)] = out_line + 1
        lmap_c[n_lmap if n_lmap >= 0 else _neg(lmap_c, n_lmap)] = c_ln
        n_lmap += 1

def err_str(off):
    i = off
    while pool[i if i >= 0 else _neg(pool, i)] != 0:
        _fprintf(stderr, "%c", pool[i if i >= 0 else _neg(pool, i)])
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
        eu_read[_i0 if (_i0 := ((n_eu_read := n_eu_read + 1) - 1)) >= 0 else _neg(eu_read, _i0)] = name_off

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
        eu_mod[_i0 if (_i0 := ((n_eu_mod := n_eu_mod + 1) - 1)) >= 0 else _neg(eu_mod, _i0)] = name_off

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
    ext_name[n_ext if n_ext >= 0 else _neg(ext_name, n_ext)] = name_off
    ext_mod[n_ext if n_ext >= 0 else _neg(ext_mod, n_ext)] = mod_off
    ext_ptr[n_ext if n_ext >= 0 else _neg(ext_ptr, n_ext)] = is_ptr
    ext_bt[n_ext if n_ext >= 0 else _neg(ext_bt, n_ext)] = bt
    n_ext += 1

def ensure_mod_import(mod_off):
    global n_imp
    i = 0
    while i < n_imp:
        if pool_eq(imp_mod[i], mod_off):
            return
        i += 1
    imp_mod[n_imp if n_imp >= 0 else _neg(imp_mod, n_imp)] = mod_off
    n_imp += 1
    o_str(_str(b"import "))
    print_pool(mod_off)
    nl()

def e_py_ident(off):
    if 1 if find_loc(off) < 0 and find_glb(off) < 0 else 0:
        ei = find_ext(off)
        if ei >= 0:
            epool(ext_mod[ei if ei >= 0 else _neg(ext_mod, ei)])
            ech(46)
    if is_py_kw(off):
        ech(118)
        ech(95)
    epool(off)

def print_py_ident(off):
    if 1 if find_loc(off) < 0 and find_glb(off) < 0 else 0:
        ei = find_ext(off)
        if ei >= 0:
            print_pool(ext_mod[ei if ei >= 0 else _neg(ext_mod, ei)])
            o_ch(46)
    if is_py_kw(off):
        o_str(_str(b"v_"))
    print_pool(off)

def emit_indent():
    n = indent * opt_indent
    i = 0
    while i < n:
        o_ch(32)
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
    c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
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
        while 1 if src_pos < src_len and is_hex(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
            v = v * 16 + hex_val(src[src_pos if src_pos >= 0 else _neg(src, src_pos)])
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
    if 1 if i >= 0 and mac_def[i if i >= 0 else _neg(mac_def, i)] else 0:
        return 1
    return 0

def def_mac(name_off, val):
    global n_mac
    i = find_mac(name_off)
    if i >= 0:
        mac_val[i if i >= 0 else _neg(mac_val, i)] = val
        mac_def[i if i >= 0 else _neg(mac_def, i)] = 1
        return
    mac_name[n_mac if n_mac >= 0 else _neg(mac_name, n_mac)] = name_off
    mac_val[n_mac if n_mac >= 0 else _neg(mac_val, n_mac)] = val
    mac_def[n_mac if n_mac >= 0 else _neg(mac_def, n_mac)] = 1
    n_mac += 1

def undef_mac(name_off):
    i = find_mac(name_off)
    if i >= 0:
        mac_def[i if i >= 0 else _neg(mac_def, i)] = 0

def pp_skip_hspace():
    global src_pos
    while 1 if src_pos < src_len and (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 32 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 9 else 0) else 0:
        src_pos += 1

def pp_skip_line():
    global src_pos, src_line
    while 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0:
        src_pos += 1
    if src_pos < src_len:
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src_pos, pool_len
    start = pool_len
    while 1 if src_pos < src_len and (1 if is_alpha(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) or is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0) else 0:
        pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        pool_len += 1
        src_pos += 1
    pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = 0
    pool_len += 1
    return start

def pp_read_atom():
    global src_pos
    pp_skip_hspace()
    if 1 if (1 if src_pos >= src_len or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 10 else 0) or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 13 else 0:
        return 0
    neg = 0
    if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 45:
        neg = 1
        src_pos += 1
        pp_skip_hspace()
    if 1 if src_pos < src_len and is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
        v = 0
        if 1 if (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 48 and src_pos + 1 < src_len else 0) and (1 if src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 120 or src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 88 else 0) else 0:
            src_pos += 2
            while 1 if src_pos < src_len and is_hex(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                v = v * 16 + hex_val(src[src_pos if src_pos >= 0 else _neg(src, src_pos)])
                src_pos += 1
        else:
            while 1 if src_pos < src_len and is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                v = v * 10 + (src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48)
                src_pos += 1
        return -v if neg else v
    if 1 if src_pos < src_len and is_alpha(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
        id = pp_read_ident()
        idx = find_mac(id)
        v = 0
        if 1 if idx >= 0 and mac_def[idx if idx >= 0 else _neg(mac_def, idx)] else 0:
            v = mac_val[idx if idx >= 0 else _neg(mac_val, idx)]
        return -v if neg else v
    return 0

def pp_eval_if():
    global src_pos
    lhs = pp_read_atom()
    pp_skip_hspace()
    if 1 if (1 if src_pos >= src_len or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 10 else 0) or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 13 else 0:
        return lhs != 0
    c1 = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
    c2 = 0
    if src_pos + 1 < src_len:
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)]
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
    cur_act = 1 if pp_sp == 0 or pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] else 0
    if pool_eq_lit(dir, 105, 102, 100, 101, 102, 0, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = 1 if (1 if cur_act and is_mac_def(id) else 0) else 0
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 110, 100, 101, 102, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = 1 if (1 if cur_act and (0 if is_mac_def(id) else 1) else 0) else 0
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 0, 0, 0, 0, 0, 0):
        cond = pp_eval_if()
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = 1 if (1 if cur_act and cond else 0) else 0
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = pp_active[_i0 if (_i0 := pp_sp - 2) >= 0 else _neg(pp_active, _i0)] if pp_sp > 1 else 1
            pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 1 if (1 if parent and (0 if pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] else 1) else 0) else 0
    elif pool_eq_lit(dir, 101, 110, 100, 105, 102, 0, 0, 0):
        if pp_sp > 0:
            pp_sp -= 1
    elif pool_eq_lit(dir, 100, 101, 102, 105, 110, 101, 0, 0):
        if cur_act:
            pp_skip_hspace()
            id = pp_read_ident()
            pp_skip_hspace()
            val = 1
            if 1 if (1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 13 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 47 else 0:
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
            if 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 34 else 0:
                src_pos += 1
                fname = _cast(_malloc(256, 752), 'B')
                fl = 0
                while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 34 else 0) and fl < 250 else 0:
                    fname[fl] = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
                    fl += 1
                    src_pos += 1
                fname[fl] = 0
                inc_line = src_line
                if 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 34 else 0:
                    src_pos += 1
                pp_skip_line()
                base = 0
                k = 0
                while k < fl:
                    if 1 if fname[k if k >= 0 else _neg(fname, k)] == 47 or fname[k if k >= 0 else _neg(fname, k)] == 92 else 0:
                        base = k + 1
                    k += 1
                mod_off = pool_len
                k = base
                while 1 if k < fl and fname[k if k >= 0 else _neg(fname, k)] != 46 else 0:
                    pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = fname[k if k >= 0 else _neg(fname, k)]
                    pool_len += 1
                    k += 1
                pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = 0
                pool_len += 1
                hfile_off = pool_len
                k = 0
                while k < fl:
                    pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = fname[k if k >= 0 else _neg(fname, k)]
                    pool_len += 1
                    k += 1
                pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = 0
                pool_len += 1
                fp = _cast(0, _I32)
                pbuf = _cast(_malloc(512, 793), 'B')
                last_sl = -1
                k = 0
                while pool[_i0 if (_i0 := cur_file + k) >= 0 else _neg(pool, _i0)] != 0:
                    if 1 if pool[_i0 if (_i0 := cur_file + k) >= 0 else _neg(pool, _i0)] == 47 or pool[_i0 if (_i0 := cur_file + k) >= 0 else _neg(pool, _i0)] == 92 else 0:
                        last_sl = k
                    k += 1
                if 1 if last_sl >= 0 and fname[0] != 47 else 0:
                    pl = 0
                    k = 0
                    while 1 if k <= last_sl and pl < 250 else 0:
                        pbuf[_i0 if (_i0 := ((pl := pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = pool[_i0 if (_i0 := cur_file + k) >= 0 else _neg(pool, _i0)]
                        k += 1
                    k = 0
                    while 1 if k < fl and pl < 500 else 0:
                        pbuf[_i0 if (_i0 := ((pl := pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = fname[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(fname, _i0)]
                    pbuf[pl] = 0
                    fp = _cast(___fopen_r(pbuf), _I32)
                if fp == 0:
                    fp = _cast(___fopen_r(fname), _I32)
                ii = 0
                while 1 if fp == 0 and ii < n_inc else 0:
                    pl = 0
                    d = inc_dirs[ii]
                    while 1 if pool[d if d >= 0 else _neg(pool, d)] != 0 and pl < 250 else 0:
                        pbuf[_i0 if (_i0 := ((pl := pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = pool[_i0 if (_i0 := ((d := d + 1) - 1)) >= 0 else _neg(pool, _i0)]
                    if 1 if pl > 0 and pbuf[_i0 if (_i0 := pl - 1) >= 0 else _neg(pbuf, _i0)] != 47 else 0:
                        pbuf[_i0 if (_i0 := ((pl := pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = 47
                    k = 0
                    while 1 if k < fl and pl < 500 else 0:
                        pbuf[_i0 if (_i0 := ((pl := pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = fname[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(fname, _i0)]
                    pbuf[pl] = 0
                    fp = _cast(___fopen_r(pbuf), _I32)
                    ii += 1
                _free(pbuf, 824)
                _free(fname, 825)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hbuf = _cast(_malloc(131072 * 4, 833), _I32)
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
                _free(hbuf, 855)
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
    if 1 if pool[a if a >= 0 else _neg(pool, a)] != 95 or pool[_i0 if (_i0 := a + 1) >= 0 else _neg(pool, _i0)] != 95 else 0:
        return 0
    if 1 if (1 if pool[_i0 if (_i0 := a + 2) >= 0 else _neg(pool, _i0)] != 98 or pool[_i0 if (_i0 := a + 3) >= 0 else _neg(pool, _i0)] != 105 else 0) or pool[_i0 if (_i0 := a + 4) >= 0 else _neg(pool, _i0)] != 116 else 0:
        return 0
    if 1 if (1 if pool[_i0 if (_i0 := a + 5) >= 0 else _neg(pool, _i0)] != 119 or pool[_i0 if (_i0 := a + 6) >= 0 else _neg(pool, _i0)] != 105 else 0) or pool[_i0 if (_i0 := a + 7) >= 0 else _neg(pool, _i0)] != 100 else 0:
        return 0
    if 1 if (1 if pool[_i0 if (_i0 := a + 8) >= 0 else _neg(pool, _i0)] != 116 or pool[_i0 if (_i0 := a + 9) >= 0 else _neg(pool, _i0)] != 104 else 0) or pool[_i0 if (_i0 := a + 10) >= 0 else _neg(pool, _i0)] != 0 else 0:
        return 0
    return 1

def next_tok():
    global src_pos, src_line, pool_len, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, err_count
    while 1:
        while 1 if src_pos < src_len and (1 if (1 if (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 32 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 9 else 0) or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 13 else 0) or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 10 else 0) else 0:
            if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 10:
                src_line += 1
            src_pos += 1
        if src_pos >= src_len:
            tok = 0
            return
        if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 35:
            handle_pp()
            continue
        if 1 if pp_sp > 0 and (0 if pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] else 1) else 0:
            pp_skip_line()
            continue
        if 1 if (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 47 and src_pos + 1 < src_len else 0) and src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
            while 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0:
                src_pos += 1
            continue
        if 1 if (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 47 and src_pos + 1 < src_len else 0) and src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 42 and src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 47 else 0) else 1) else 0:
                if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 10:
                    src_line += 1
                src_pos += 1
            if src_pos + 1 < src_len:
                src_pos += 2
            continue
        break
    c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
    if is_digit(c):
        v = 0
        nstart = pool_len
        if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 120 or src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 88 else 0) else 0:
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 48
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 120
            src_pos += 2
            while 1 if src_pos < src_len and is_hex(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
                if v < 134217728:
                    v = v * 16 + hex_val(src[src_pos if src_pos >= 0 else _neg(src, src_pos)])
                src_pos += 1
        else:
            while 1 if src_pos < src_len and is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
                if v < 214748364:
                    v = v * 10 + (src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48)
                src_pos += 1
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
        is_u = 0
        l_cnt = 0
        while 1 if src_pos < src_len and (1 if (1 if (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 117 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 85 else 0) or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 108 else 0) or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 76 else 0) else 0:
            if 1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 117 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 85 else 0:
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
        if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 92:
            src_pos += 1
            v = parse_esc()
        else:
            v = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
            src_pos += 1
        if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 39:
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
        while 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 34 else 0:
            ch = 0
            if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 92:
                src_pos += 1
                ch = parse_esc()
            else:
                ch = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
                src_pos += 1
            str_buf[str_len if str_len >= 0 else _neg(str_buf, str_len)] = ch
            str_len += 1
        if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 34:
            src_pos += 1
        tok = 2
        return
    if is_alpha(c):
        start = pool_len
        while 1 if src_pos < src_len and (1 if is_alpha(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) or is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0) else 0:
            pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
            pool_len += 1
            src_pos += 1
        pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = 0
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
        if 1 if midx >= 0 and mac_def[midx if midx >= 0 else _neg(mac_def, midx)] else 0:
            tok = 1
            tok_num = mac_val[midx if midx >= 0 else _neg(mac_val, midx)]
            tok_is_uns = 0
            tok_num_str = -1
            return
        tok = 3
        return
    c2 = 0
    if src_pos + 1 < src_len:
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)]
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
        c3 = src[_i0 if (_i0 := src_pos + 2) >= 0 else _neg(src, _i0)]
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
        o_str(_str(b"'b'"))
    elif bt == 3:
        o_str(_str(b"'B'"))
    elif bt == 4:
        o_str(_str(b"'h'"))
    elif bt == 5:
        o_str(_str(b"'H'"))
    elif bt == 6:
        o_str(_str(b"_U32"))
    else:
        o_str(_str(b"_I32"))

def find_loc(name_off):
    i = n_loc - 1
    while i >= 0:
        if pool_eq(loc_name[i if i >= 0 else _neg(loc_name, i)], name_off):
            return i
        i -= 1
    return -1

def find_glb(name_off):
    i = n_glb - 1
    while i >= 0:
        if pool_eq(glb_name[i if i >= 0 else _neg(glb_name, i)], name_off):
            return i
        i -= 1
    return -1

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    global n_loc
    loc_name[n_loc if n_loc >= 0 else _neg(loc_name, n_loc)] = name_off
    loc_ptr[n_loc if n_loc >= 0 else _neg(loc_ptr, n_loc)] = is_ptr
    loc_bt[n_loc if n_loc >= 0 else _neg(loc_bt, n_loc)] = bt
    loc_arr[n_loc if n_loc >= 0 else _neg(loc_arr, n_loc)] = arr_n
    loc_esc[n_loc if n_loc >= 0 else _neg(loc_esc, n_loc)] = is_esc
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
        return loc_esc[idx if idx >= 0 else _neg(loc_esc, idx)]
    return 0

def get_sym_bt(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return loc_bt[idx if idx >= 0 else _neg(loc_bt, idx)]
    idx = find_glb(name_off)
    if idx >= 0:
        return glb_bt[idx if idx >= 0 else _neg(glb_bt, idx)]
    idx = find_ext(name_off)
    if idx >= 0:
        return ext_bt[idx if idx >= 0 else _neg(ext_bt, idx)]
    return 1

def get_sym_arr(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return loc_arr[idx if idx >= 0 else _neg(loc_arr, idx)]
    idx = find_glb(name_off)
    if idx >= 0:
        return glb_arr[idx if idx >= 0 else _neg(glb_arr, idx)]
    return 0

def scan_fn_body():
    global pool_len, n_esc, fn_has_stack, fn_end_pos
    n_esc = 0
    fn_has_stack = 0
    gi = 0
    while gi < n_glb:
        glb_written[gi] = 0
        gi += 1
    floc = _cast(_malloc(256 * 4, 1209), _I32)
    n_floc = 0
    p = src_pos
    depth = 1
    prev_ch = 123
    after_type = 0
    prev_incdec = 0
    while 1 if p < src_len and depth > 0 else 0:
        c = src[p if p >= 0 else _neg(src, p)]
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
            p += 2
            while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if src[p if p >= 0 else _neg(src, p)] == 42 and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] != q else 0:
                if 1 if src[p if p >= 0 else _neg(src, p)] == 92 and p + 1 < src_len else 0:
                    p += 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            prev_ch = q
            prev_incdec = 0
            continue
        if 1 if (1 if (1 if c == 43 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 43 else 0) or (1 if (1 if c == 45 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 45 else 0) else 0:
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
            if 1 if p + 1 < src_len and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 38 else 0:
                p += 2
                prev_ch = 38
                continue
            is_unary_amp = 1
            if 1 if (1 if (1 if is_alpha(prev_ch) or is_digit(prev_ch) else 0) or prev_ch == 41 else 0) or prev_ch == 93 else 0:
                is_unary_amp = 0
            p += 1
            if is_unary_amp:
                while 1 if p < src_len and (1 if src[p if p >= 0 else _neg(src, p)] == 32 or src[p if p >= 0 else _neg(src, p)] == 9 else 0) else 0:
                    p += 1
                if 1 if p < src_len and is_alpha(src[p if p >= 0 else _neg(src, p)]) else 0:
                    id_s = pool_len
                    while 1 if p < src_len and (1 if is_alpha(src[p if p >= 0 else _neg(src, p)]) or is_digit(src[p if p >= 0 else _neg(src, p)]) else 0) else 0:
                        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((p := p + 1) - 1)) >= 0 else _neg(src, _i0)]
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
                    q = p
                    while 1 if q < src_len and (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) else 0:
                        q += 1
                    if 1 if q >= src_len or src[q if q >= 0 else _neg(src, q)] != 91 else 0:
                        if 1 if (0 if is_esc_name(id_s) else 1) and n_esc < 120 else 0:
                            esc_name[_i0 if (_i0 := ((n_esc := n_esc + 1) - 1)) >= 0 else _neg(esc_name, _i0)] = id_s
                            fn_has_stack = 1
                    prev_ch = 97
                    continue
            prev_ch = 38
            continue
        if is_alpha(c):
            saved_pl = pool_len
            while 1 if p < src_len and (1 if is_alpha(src[p if p >= 0 else _neg(src, p)]) or is_digit(src[p if p >= 0 else _neg(src, p)]) else 0) else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((p := p + 1) - 1)) >= 0 else _neg(src, _i0)]
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
            is_tk = 1 if (1 if (1 if (1 if (1 if (1 if (1 if pool_eq_lit(saved_pl, 105, 110, 116, 0, 0, 0, 0, 0) or pool_eq_lit(saved_pl, 99, 104, 97, 114, 0, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 115, 104, 111, 114, 116, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 108, 111, 110, 103, 0, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 117, 110, 115, 105, 103, 110, 101, 100) else 0) or pool_eq_lit(saved_pl, 115, 105, 103, 110, 101, 100, 0, 0) else 0) or pool_eq_lit(saved_pl, 99, 111, 110, 115, 116, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 115, 116, 97, 116, 105, 99, 0, 0) else 0
            if is_tk:
                after_type = 1
                pool_len = saved_pl
            elif after_type:
                q = p
                while 1 if q < src_len and (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) else 0:
                    q += 1
                if 1 if (1 if q < src_len and src[q if q >= 0 else _neg(src, q)] != 41 else 0) and n_floc < 256 else 0:
                    floc[_i0 if (_i0 := ((n_floc := n_floc + 1) - 1)) >= 0 else _neg(floc, _i0)] = saved_pl
                else:
                    pool_len = saved_pl
            else:
                gidx = find_glb(saved_pl)
                if 1 if gidx >= 0 and glb_arr[gidx if gidx >= 0 else _neg(glb_arr, gidx)] == 0 else 0:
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
                        while 1 if q < src_len and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
                            q += 1
                        if 1 if (0 if wr else 1) and q < src_len else 0:
                            nc = src[q if q >= 0 else _neg(src, q)]
                            nc2 = src[_i0 if (_i0 := q + 1) >= 0 else _neg(src, _i0)] if q + 1 < src_len else 0
                            nc3 = src[_i0 if (_i0 := q + 2) >= 0 else _neg(src, _i0)] if q + 2 < src_len else 0
                            if 1 if nc == 61 and nc2 != 61 else 0:
                                wr = 1
                            elif 1 if (1 if nc == 43 and nc2 == 43 else 0) or (1 if nc == 45 and nc2 == 45 else 0) else 0:
                                wr = 1
                            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if nc == 43 or nc == 45 else 0) or nc == 42 else 0) or nc == 47 else 0) or nc == 37 else 0) or nc == 38 else 0) or nc == 124 else 0) or nc == 94 else 0) and nc2 == 61 else 0:
                                wr = 1
                            elif 1 if (1 if (1 if nc == 60 and nc2 == 60 else 0) or (1 if nc == 62 and nc2 == 62 else 0) else 0) and nc3 == 61 else 0:
                                wr = 1
                        if wr:
                            glb_written[gidx if gidx >= 0 else _neg(glb_written, gidx)] = 1
                pool_len = saved_pl
            prev_ch = 97
            prev_incdec = 0
            continue
        prev_ch = c
        prev_incdec = 0
        p += 1
    fn_end_pos = p
    _free(floc, 1350)

def is_nn_loc(name_off):
    i = 0
    while i < n_nn_loc:
        if pool_eq(nn_loc_name[i], name_off):
            return 1
        i += 1
    return 0

def is_nonneg_atom(q, p_end):
    global pool_len
    while 1 if q < p_end and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
        q += 1
    if q >= p_end:
        return 0
    if is_digit(src[q if q >= 0 else _neg(src, q)]):
        while 1 if q < p_end and is_digit(src[q if q >= 0 else _neg(src, q)]) else 0:
            q += 1
        while 1 if q < p_end and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
            q += 1
        if 1 if q < p_end and (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 59 or src[q if q >= 0 else _neg(src, q)] == 44 else 0) or src[q if q >= 0 else _neg(src, q)] == 41 else 0) else 0:
            return 1
        return 0
    if is_alpha(src[q if q >= 0 else _neg(src, q)]):
        spl = pool_len
        while 1 if q < p_end and (1 if is_alpha(src[q if q >= 0 else _neg(src, q)]) or is_digit(src[q if q >= 0 else _neg(src, q)]) else 0) else 0:
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((q := q + 1) - 1)) >= 0 else _neg(src, _i0)]
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
        mi = find_mac(spl)
        ok = 1 if (1 if mi >= 0 and mac_val[mi if mi >= 0 else _neg(mac_val, mi)] >= 0 else 0) else 0
        pool_len = spl
        if 0 if ok else 1:
            return 0
        while 1 if q < p_end and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
            q += 1
        if 1 if q < p_end and (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 59 or src[q if q >= 0 else _neg(src, q)] == 44 else 0) or src[q if q >= 0 else _neg(src, q)] == 41 else 0) else 0:
            return 1
    return 0

def is_nonneg_rhs(q, p_end, vname):
    global pool_len
    if is_nonneg_atom(q, p_end):
        return 1
    while 1 if q < p_end and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
        q += 1
    if 1 if q < p_end and is_alpha(src[q if q >= 0 else _neg(src, q)]) else 0:
        spl = pool_len
        while 1 if q < p_end and (1 if is_alpha(src[q if q >= 0 else _neg(src, q)]) or is_digit(src[q if q >= 0 else _neg(src, q)]) else 0) else 0:
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((q := q + 1) - 1)) >= 0 else _neg(src, _i0)]
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
        same = pool_eq(spl, vname)
        pool_len = spl
        if 0 if same else 1:
            return 0
        while 1 if q < p_end and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
            q += 1
        if 1 if (1 if q < p_end and src[q if q >= 0 else _neg(src, q)] == 43 else 0) and (1 if q + 1 >= p_end or src[_i0 if (_i0 := q + 1) >= 0 else _neg(src, _i0)] != 43 else 0) else 0:
            return is_nonneg_atom(q + 1, p_end)
    return 0

def scan_fn_nonneg(pnames, nparams):
    global pool_len, n_nn_loc
    n_nn_loc = 0
    cname = _cast(_malloc(128 * 4, 1407), _I32)
    cok = _cast(_malloc(128 * 4, 1408), _I32)
    nc = 0
    p = src_pos
    p_end = fn_end_pos
    in_int_decl = 0
    prev_dec = 0
    while p < p_end:
        c = src[p if p >= 0 else _neg(src, p)]
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
            p += 2
            while 1 if p < p_end and src[p if p >= 0 else _neg(src, p)] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 42 else 0:
            p += 2
            while 1 if p + 1 < p_end and (0 if (1 if src[p if p >= 0 else _neg(src, p)] == 42 and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < p_end:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < p_end and src[p if p >= 0 else _neg(src, p)] != q else 0:
                if 1 if src[p if p >= 0 else _neg(src, p)] == 92 and p + 1 < p_end else 0:
                    p += 2
                else:
                    p += 1
            if p < p_end:
                p += 1
            prev_dec = 0
            continue
        if 1 if (1 if c == 43 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 43 else 0:
            p += 2
            prev_dec = 0
            continue
        if 1 if (1 if c == 45 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 45 else 0:
            p += 2
            prev_dec = 1
            continue
        if 1 if (1 if (1 if (1 if c == 59 or c == 123 else 0) or c == 125 else 0) or c == 40 else 0) or c == 41 else 0:
            in_int_decl = 0
            prev_dec = 0
            p += 1
            continue
        if c == 42:
            in_int_decl = 0
            prev_dec = 0
            p += 1
            continue
        if is_alpha(c):
            spl = pool_len
            while 1 if p < p_end and (1 if is_alpha(src[p if p >= 0 else _neg(src, p)]) or is_digit(src[p if p >= 0 else _neg(src, p)]) else 0) else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((p := p + 1) - 1)) >= 0 else _neg(src, _i0)]
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
            if pool_eq_lit(spl, 105, 110, 116, 0, 0, 0, 0, 0):
                pool_len = spl
                q = p
                while 1 if q < p_end and (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) else 0:
                    q += 1
                if 1 if (1 if q < p_end and src[q if q >= 0 else _neg(src, q)] != 41 else 0) and src[q if q >= 0 else _neg(src, q)] != 42 else 0:
                    in_int_decl = 1
                prev_dec = 0
                continue
            if 1 if (1 if (1 if (1 if (1 if (1 if (1 if pool_eq_lit(spl, 99, 104, 97, 114, 0, 0, 0, 0) or pool_eq_lit(spl, 115, 104, 111, 114, 116, 0, 0, 0) else 0) or pool_eq_lit(spl, 108, 111, 110, 103, 0, 0, 0, 0) else 0) or pool_eq_lit(spl, 117, 110, 115, 105, 103, 110, 101, 100) else 0) or pool_eq_lit(spl, 115, 105, 103, 110, 101, 100, 0, 0) else 0) or pool_eq_lit(spl, 118, 111, 105, 100, 0, 0, 0, 0) else 0) or pool_eq_lit(spl, 99, 111, 110, 115, 116, 0, 0, 0) else 0) or pool_eq_lit(spl, 115, 116, 97, 116, 105, 99, 0, 0) else 0:
                pool_len = spl
                in_int_decl = 0
                prev_dec = 0
                continue
            if in_int_decl:
                q = p
                while 1 if q < p_end and (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) else 0:
                    q += 1
                is_p = 0
                pi = 0
                while pi < nparams:
                    if pool_eq(pnames[pi], spl):
                        is_p = 1
                    pi += 1
                dup = -1
                ci = 0
                while ci < nc:
                    if pool_eq(cname[ci], spl):
                        dup = ci
                    ci += 1
                if 1 if (1 if (0 if is_p else 1) and (0 if is_esc_name(spl) else 1) else 0) and (1 if q >= p_end or src[q if q >= 0 else _neg(src, q)] != 91 else 0) else 0:
                    ok_init = 1
                    if 1 if (1 if q < p_end and src[q if q >= 0 else _neg(src, q)] == 61 else 0) and (1 if q + 1 >= p_end or src[_i0 if (_i0 := q + 1) >= 0 else _neg(src, _i0)] != 61 else 0) else 0:
                        ok_init = is_nonneg_atom(q + 1, p_end)
                    if dup >= 0:
                        if 0 if ok_init else 1:
                            cok[dup if dup >= 0 else _neg(cok, dup)] = 0
                        pool_len = spl
                    elif nc < 128:
                        cname[nc] = spl
                        cok[nc] = ok_init
                        nc += 1
                    else:
                        pool_len = spl
                else:
                    if dup >= 0:
                        cok[dup if dup >= 0 else _neg(cok, dup)] = 0
                    pool_len = spl
                if 1 if q < p_end and src[q if q >= 0 else _neg(src, q)] == 61 else 0:
                    in_int_decl = 0
                prev_dec = 0
                continue
            ci = 0
            while ci < nc:
                if 1 if cok[ci] and pool_eq(cname[ci], spl) else 0:
                    if prev_dec:
                        cok[ci] = 0
                        break
                    q = p
                    while 1 if q < p_end and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
                        q += 1
                    if q < p_end:
                        nc1 = src[q if q >= 0 else _neg(src, q)]
                        nc2 = src[_i0 if (_i0 := q + 1) >= 0 else _neg(src, _i0)] if q + 1 < p_end else 0
                        nc3 = src[_i0 if (_i0 := q + 2) >= 0 else _neg(src, _i0)] if q + 2 < p_end else 0
                        if 1 if nc1 == 45 and nc2 == 45 else 0:
                            cok[ci] = 0
                        elif 1 if nc1 == 43 and nc2 == 43 else 0:
                            pass
                        elif 1 if nc1 == 43 and nc2 == 61 else 0:
                            if 0 if is_nonneg_atom(q + 2, p_end) else 1:
                                cok[ci] = 0
                        elif 1 if nc1 == 61 and nc2 != 61 else 0:
                            if 0 if is_nonneg_rhs(q + 1, p_end, cname[ci]) else 1:
                                cok[ci] = 0
                        elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if nc1 == 45 or nc1 == 42 else 0) or nc1 == 47 else 0) or nc1 == 37 else 0) or nc1 == 38 else 0) or nc1 == 124 else 0) or nc1 == 94 else 0) and nc2 == 61 else 0:
                            cok[ci] = 0
                        elif 1 if (1 if (1 if nc1 == 60 and nc2 == 60 else 0) or (1 if nc1 == 62 and nc2 == 62 else 0) else 0) and nc3 == 61 else 0:
                            cok[ci] = 0
                    break
                ci += 1
            pool_len = spl
            prev_dec = 0
            continue
        prev_dec = 0
        p += 1
    ci = 0
    while ci < nc:
        if 1 if (1 if cok[ci] and (0 if is_esc_name(cname[ci]) else 1) else 0) and n_nn_loc < 128 else 0:
            nn_loc_name[_i0 if (_i0 := ((n_nn_loc := n_nn_loc + 1) - 1)) >= 0 else _neg(nn_loc_name, _i0)] = cname[ci]
        ci += 1
    _free(cname, 1539)
    _free(cok, 1540)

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
        fn_ret[i if i >= 0 else _neg(fn_ret, i)] = ret_kind
        if def_kind == 1:
            if fn_def[i if i >= 0 else _neg(fn_def, i)] == 1:
                err_str(cur_file)
                _fprintf(stderr, ":%d: error: redefinition of '", dline)
                err_str(name_off)
                _fprintf(stderr, "'\n")
                err_str(fn_file[i if i >= 0 else _neg(fn_file, i)])
                _fprintf(stderr, ":%d: note: previous definition is here\n", fn_line[i if i >= 0 else _neg(fn_line, i)])
                err_count += 1
            else:
                fn_def[i if i >= 0 else _neg(fn_def, i)] = 1
                fn_file[i if i >= 0 else _neg(fn_file, i)] = cur_file
                fn_line[i if i >= 0 else _neg(fn_line, i)] = dline
                fn_stat[i if i >= 0 else _neg(fn_stat, i)] = is_stat
        elif 1 if def_kind == 2 and fn_def[i if i >= 0 else _neg(fn_def, i)] == 0 else 0:
            fn_def[i if i >= 0 else _neg(fn_def, i)] = 2
        return i
    fn_name[n_fn if n_fn >= 0 else _neg(fn_name, n_fn)] = name_off
    fn_ret[n_fn if n_fn >= 0 else _neg(fn_ret, n_fn)] = ret_kind
    fn_def[n_fn if n_fn >= 0 else _neg(fn_def, n_fn)] = def_kind
    fn_file[n_fn if n_fn >= 0 else _neg(fn_file, n_fn)] = cur_file
    fn_line[n_fn if n_fn >= 0 else _neg(fn_line, n_fn)] = dline
    fn_stat[n_fn if n_fn >= 0 else _neg(fn_stat, n_fn)] = is_stat
    fn_called[n_fn if n_fn >= 0 else _neg(fn_called, n_fn)] = 0
    fn_cfile[n_fn if n_fn >= 0 else _neg(fn_cfile, n_fn)] = cur_file
    fn_cline[n_fn if n_fn >= 0 else _neg(fn_cline, n_fn)] = dline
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if pool[name_off if name_off >= 0 else _neg(pool, name_off)] == 95 and pool[_i0 if (_i0 := name_off + 1) >= 0 else _neg(pool, _i0)] == 95 else 0) and pool[_i0 if (_i0 := name_off + 2) >= 0 else _neg(pool, _i0)] == 102 else 0) and pool[_i0 if (_i0 := name_off + 3) >= 0 else _neg(pool, _i0)] == 111 else 0) and pool[_i0 if (_i0 := name_off + 4) >= 0 else _neg(pool, _i0)] == 112 else 0) and pool[_i0 if (_i0 := name_off + 5) >= 0 else _neg(pool, _i0)] == 101 else 0) and pool[_i0 if (_i0 := name_off + 6) >= 0 else _neg(pool, _i0)] == 110 else 0) and pool[_i0 if (_i0 := name_off + 7) >= 0 else _neg(pool, _i0)] == 95 else 0) and pool[_i0 if (_i0 := name_off + 8) >= 0 else _neg(pool, _i0)] == 114 else 0) and pool[_i0 if (_i0 := name_off + 9) >= 0 else _neg(pool, _i0)] == 0 else 0:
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
        return loc_ptr[idx if idx >= 0 else _neg(loc_ptr, idx)]
    idx = find_glb(name_off)
    if idx >= 0:
        return glb_ptr[idx if idx >= 0 else _neg(glb_ptr, idx)]
    idx = find_ext(name_off)
    if idx >= 0:
        return ext_ptr[idx if idx >= 0 else _neg(ext_ptr, idx)]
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if pool[name_off if name_off >= 0 else _neg(pool, name_off)] == 95 and pool[_i0 if (_i0 := name_off + 1) >= 0 else _neg(pool, _i0)] == 95 else 0) and pool[_i0 if (_i0 := name_off + 2) >= 0 else _neg(pool, _i0)] == 102 else 0) and pool[_i0 if (_i0 := name_off + 3) >= 0 else _neg(pool, _i0)] == 111 else 0) and pool[_i0 if (_i0 := name_off + 4) >= 0 else _neg(pool, _i0)] == 112 else 0) and pool[_i0 if (_i0 := name_off + 5) >= 0 else _neg(pool, _i0)] == 101 else 0) and pool[_i0 if (_i0 := name_off + 6) >= 0 else _neg(pool, _i0)] == 110 else 0) and pool[_i0 if (_i0 := name_off + 7) >= 0 else _neg(pool, _i0)] == 95 else 0) and pool[_i0 if (_i0 := name_off + 8) >= 0 else _neg(pool, _i0)] == 114 else 0) and pool[_i0 if (_i0 := name_off + 9) >= 0 else _neg(pool, _i0)] == 0 else 0:
        return 1
    return 0

def parse_primary():
    global n_eu_calls, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var, n_cg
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
        expr_nonneg = 1 if (1 if tok_num_str >= 0 or tok_num >= 0 else 0) else 0
        expr_is_var = 0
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
        expr_nonneg = 0
        expr_is_var = 0
        next_tok()
        return s
    if tok == 40:
        next_tok()
        cur = parse_expr()
        ip = expr_is_ptr
        iu = expr_is_u32
        isz = expr_sz
        iprec = expr_prec
        inn = expr_nonneg
        ivar = expr_is_var
        expect(41)
        while tok == 91:
            next_tok()
            idx = parse_expr()
            idx_nn = expr_nonneg
            expect(93)
            nxt = epos
            if 1 if (0 if opt_no_asan else 1) and (0 if idx_nn else 1) else 0:
                e_s4(95, 114, 100, 40)
                ecopy(cur)
                ech(44)
                ech(32)
                ecopy(idx)
                ech(41)
            else:
                ecopy_p(cur, iprec, 100)
                ech(91)
                ecopy(idx)
                ech(93)
            eend()
            cur = nxt
            iprec = 100
            isz = bt_size(ip) if (1 if ip >= 1 and ip <= 6 else 0) else 4
            iu = 1 if ip == 6 else 0
            inn = 1 if (1 if (1 if ip == 3 or ip == 5 else 0) or ip == 6 else 0) else 0
            ivar = 0
            ip = 0
        expr_is_ptr = ip
        expr_is_u32 = iu
        expr_sz = isz
        expr_prec = iprec
        expr_nonneg = inn
        expr_is_var = ivar
        return cur
    if tok == 3:
        name = tok_id
        next_tok()
        if tok == 40:
            call_line = src_line
            prev_calls = n_eu_calls
            next_tok()
            args = _cast(_malloc(32 * 4, 1717), _I32)
            arg_precs = _cast(_malloc(32 * 4, 1718), _I32)
            nargs = 0
            is_pf = pool_eq_lit(name, 112, 114, 105, 110, 116, 102, 0, 0)
            is_fpf = pool_eq_lit(name, 102, 112, 114, 105, 110, 116, 102, 0)
            if tok != 41:
                while 1:
                    if 1 if (1 if (1 if (1 if is_pf and nargs == 0 else 0) or (1 if is_fpf and nargs == 1 else 0) else 0) and tok == 2 else 0) and str_is_plain_ascii() else 0:
                        q = src_pos
                        while 1 if q < src_len and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
                            q += 1
                        if 1 if q < src_len and (1 if src[q if q >= 0 else _neg(src, q)] == 44 or src[q if q >= 0 else _neg(src, q)] == 41 else 0) else 0:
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
                if 1 if fidx >= 0 and (0 if fn_called[fidx if fidx >= 0 else _neg(fn_called, fidx)] else 1) else 0:
                    fn_called[fidx if fidx >= 0 else _neg(fn_called, fidx)] = 1
                    fn_cfile[fidx if fidx >= 0 else _neg(fn_cfile, fidx)] = cur_file
                    fn_cline[fidx if fidx >= 0 else _neg(fn_cline, fidx)] = call_line
                if 1 if (1 if (1 if opt_compact and fidx >= 0 else 0) and cur_fn_idx >= 0 else 0) and n_cg < 8192 else 0:
                    cg_from[n_cg if n_cg >= 0 else _neg(cg_from, n_cg)] = cur_fn_idx
                    cg_to[n_cg if n_cg >= 0 else _neg(cg_to, n_cg)] = fidx
                    n_cg += 1
                if 1 if opt_pedantic and eu_has(eu_calls, prev_calls, name) else 0:
                    warn_loc()
                    _fprintf(stderr, "unsequenced side effects: '")
                    err_str(name)
                    _fprintf(stderr, "' called twice; evaluation order is unspecified in C\n")
                if n_eu_calls < 120:
                    eu_calls[_i0 if (_i0 := ((n_eu_calls := n_eu_calls + 1) - 1)) >= 0 else _neg(eu_calls, _i0)] = name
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
                _free(args, 1777)
                _free(arg_precs, 1778)
                expr_is_ptr = 0
                expr_is_u32 = 0
                expr_sz = 4
                expr_prec = 100
                expr_nonneg = 1
                expr_is_var = 0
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
            if 1 if is_mem_fn(name) and (0 if opt_no_asan else 1) else 0:
                if nargs > 0:
                    ech(44)
                    ech(32)
                e_int(src_line)
            ech(41)
            eend()
            _free(args, 1807)
            _free(arg_precs, 1808)
            expr_is_ptr = get_fn_ret(name)
            expr_is_u32 = 0
            expr_sz = 8 if expr_is_ptr else 4
            expr_prec = 100
            expr_nonneg = 0
            expr_is_var = 0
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
            expr_nonneg = 0
            expr_is_var = 0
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
                idx_nn = expr_nonneg
                idx_var = expr_is_var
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
                    expr_nonneg = 1 if (1 if depth == 1 and (1 if (1 if apk == 3 or apk == 5 else 0) or apk == 6 else 0) else 0) else 0
                    expr_is_var = 0
                    return s
                nxt = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if idx_nn else 1) else 0:
                    if depth == 1:
                        ecopy(cur)
                        ech(91)
                        if idx_var:
                            ecopy(idx)
                            e_s6(32, 105, 102, 32, 0, 0)
                            ecopy(idx)
                            e_s6(32, 62, 61, 32, 48, 32)
                            e_s6(101, 108, 115, 101, 32, 95)
                            e_s4(110, 101, 103, 40)
                            ecopy(cur)
                            ech(44)
                            ech(32)
                            ecopy(idx)
                            ech(41)
                        else:
                            e_s6(95, 105, 48, 32, 105, 102)
                            e_s6(32, 40, 95, 105, 48, 32)
                            e_s4(58, 61, 32, 0)
                            ecopy(idx)
                            e_s6(41, 32, 62, 61, 32, 48)
                            e_s6(32, 101, 108, 115, 101, 32)
                            e_s6(95, 110, 101, 103, 40, 0)
                            ecopy(cur)
                            e_s6(44, 32, 95, 105, 48, 41)
                        ech(93)
                    else:
                        e_s4(95, 114, 100, 40)
                        ecopy(cur)
                        ech(44)
                        ech(32)
                        ecopy(idx)
                        ech(41)
                else:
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
            expr_nonneg = 1 if (1 if depth == 1 and (1 if (1 if apk == 3 or apk == 5 else 0) or apk == 6 else 0) else 0) else 0
            expr_is_var = 0
            return cur
        eu_note_read(name)
        s = epos
        lesc = is_loc_esc(name)
        if lesc:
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
        expr_is_var = 1 if (1 if (0 if lesc else 1) and spk == 0 else 0) else 0
        expr_nonneg = 1 if (1 if (1 if (1 if (0 if lesc else 1) and spk == 0 else 0) and find_loc(name) >= 0 else 0) and is_nn_loc(name) else 0) else 0
        return s
    err_loc()
    _fprintf(stderr, "unexpected ")
    err_tok_name(tok)
    _fprintf(stderr, " in expression\n")
    _exit(1)
    return 0

def parse_unary():
    global src_pos, src_line, pool_len, epos, tok, tok_is_uns, tok_num_str, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var, in_sizeof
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
        expr_nonneg = 1
        expr_is_var = 0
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
            ann = expr_nonneg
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
                expr_nonneg = 0
                return s
            if bt == 3:
                ecopy_p(a, aprec, 8)
                e_s6(32, 38, 32, 50, 53, 53)
                expr_is_u32 = 0
                expr_sz = 1
                expr_prec = 8
                expr_nonneg = 1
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
                expr_nonneg = 0
            elif bt == 5:
                ecopy_p(a, aprec, 8)
                e_s6(32, 38, 32, 54, 53, 53)
                e_s4(51, 53, 0, 0)
                expr_is_u32 = 0
                expr_sz = 2
                expr_prec = 8
                expr_nonneg = 1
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
                expr_nonneg = 0
            elif bt == 6:
                e_s4(95, 117, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
                expr_is_u32 = 1
                expr_sz = 4
                expr_prec = 100
                expr_nonneg = 1
            elif bt == 1:
                e_s4(95, 105, 51, 50)
                ech(40)
                ecopy(a)
                ech(41)
                expr_is_u32 = 0
                expr_sz = 4
                expr_prec = 100
                expr_nonneg = 0
            else:
                ecopy(a)
                expr_is_u32 = 0
                expr_sz = 4
                expr_prec = aprec
                expr_nonneg = ann
            eend()
            expr_is_ptr = 0
            expr_is_var = 0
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
        expr_nonneg = au
        expr_is_var = 0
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
        expr_nonneg = 1
        expr_is_var = 0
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
        expr_nonneg = au
        expr_is_var = 0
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
        expr_nonneg = 1 if (1 if (1 if ap == 3 or ap == 5 else 0) or ap == 6 else 0) else 0
        expr_is_var = 0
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
        expr_nonneg = 0
        expr_is_var = 0
        return s
    return parse_primary()

def parse_mul():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_unary()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    while 1 if (1 if tok == 42 or tok == 47 else 0) or tok == 37 else 0:
        op = tok
        next_tok()
        b = parse_unary()
        ru = expr_is_u32
        rprec = expr_prec
        rnn = expr_nonneg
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
        lnn = 1 if (1 if is_u or (1 if lnn and rnn else 0) else 0) else 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_add():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_mul()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    while 1 if tok == 43 or tok == 45 else 0:
        op = tok
        next_tok()
        b = parse_mul()
        rp = expr_is_ptr
        ru = expr_is_u32
        rprec = expr_prec
        rnn = expr_nonneg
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
            lnn = 0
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
            lnn = 1 if (1 if is_u or (1 if (1 if op == 43 and lnn else 0) and rnn else 0) else 0) else 0
            expr_is_var = 0
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_shift():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_add()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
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
        lnn = 1 if (1 if lu or lnn else 0) else 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_rel():
    global err_count, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
    if lprec == 5:
        expr_nonneg = 1
        expr_is_var = 0
    return a

def parse_eq():
    global err_count, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
    if lprec == 5:
        expr_nonneg = 1
        expr_is_var = 0
    return a

def parse_bitand():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_eq()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    while tok == 38:
        next_tok()
        b = parse_eq()
        ru = expr_is_u32
        rprec = expr_prec
        rnn = expr_nonneg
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
        lnn = 1 if (1 if (1 if is_u or lnn else 0) or rnn else 0) else 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_bitxor():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitand()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    while tok == 94:
        next_tok()
        b = parse_bitand()
        ru = expr_is_u32
        rprec = expr_prec
        rnn = expr_nonneg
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
        lnn = 1 if (1 if is_u or (1 if lnn and rnn else 0) else 0) else 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_bitor():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitxor()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    while tok == 124:
        next_tok()
        b = parse_bitxor()
        ru = expr_is_u32
        rprec = expr_prec
        rnn = expr_nonneg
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
        lnn = 1 if (1 if is_u or (1 if lnn and rnn else 0) else 0) else 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_and():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitor()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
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
        lnn = 1
        expr_is_var = 0
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_or():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_and()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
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
        lnn = 1
        expr_is_var = 0
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_ternary():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    c = parse_or()
    lp = expr_is_ptr
    lu = expr_is_u32
    lsz = expr_sz
    cprec = expr_prec
    cnn = expr_nonneg
    if tok == 63:
        next_tok()
        eu_reset()
        tv = parse_expr()
        tp = expr_is_ptr
        tu = expr_is_u32
        tsz = expr_sz
        tprec = expr_prec
        tnn = expr_nonneg
        expect(58)
        eu_reset()
        fv = parse_ternary()
        fu = expr_is_u32
        fprec = expr_prec
        fnn = expr_nonneg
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
        expr_nonneg = 1 if (1 if tnn and fnn else 0) else 0
        expr_is_var = 0
        return s
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = cprec
    expr_nonneg = cnn
    return c

def parse_assign():
    global src_pos, src_line, pool_len, epos, tok, tok_id, n_eu_mod, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
            expr_nonneg = 0
            expr_is_var = 0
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
                eu_mod[_i0 if (_i0 := ((n_eu_mod := n_eu_mod + 1) - 1)) >= 0 else _neg(eu_mod, _i0)] = name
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
            expr_nonneg = 0
            expr_is_var = 0
            return s
        if tok == 91:
            after_br = src_pos
            depth = 1
            p = src_pos
            while 1 if p < src_len and depth > 0 else 0:
                if src[p if p >= 0 else _neg(src, p)] == 91:
                    depth += 1
                elif src[p if p >= 0 else _neg(src, p)] == 93:
                    depth -= 1
                p += 1
            while 1 if p < src_len and (1 if src[p if p >= 0 else _neg(src, p)] == 32 or src[p if p >= 0 else _neg(src, p)] == 9 else 0) else 0:
                p += 1
            if 1 if (1 if p < src_len and src[p if p >= 0 else _neg(src, p)] == 61 else 0) and (1 if p + 1 >= src_len or src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] != 61 else 0) else 0:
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
                expr_nonneg = 0
                expr_is_var = 0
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
                o_ch(40)
                print_ebuf(lhs)
                o_ch(41)
            else:
                print_ebuf(lhs)
            o_str(_str(b"[0] = "))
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
                    o_str(_str(b"[0]"))
                if do_t:
                    o_str(_str(b" = _chk32("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    if is_inc:
                        o_str(_str(b" + 1)"))
                    else:
                        o_str(_str(b" - 1)"))
                else:
                    if is_inc:
                        o_str(_str(b" += 1"))
                    else:
                        o_str(_str(b" -= 1"))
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
                o_str(_str(b"[0]"))
            lpk = is_sym_ptr(name)
            do_t = 1 if (1 if opt_trap and lpk == 0 else 0) else 0
            if op == 61:
                if 1 if (1 if lpk >= 1 and lpk <= 6 else 0) and expr_is_ptr != lpk else 0:
                    o_str(_str(b" = _cast("))
                    print_ebuf(rhs)
                    o_str(_str(b", "))
                    print_fmt_tok(lpk)
                    o_ch(41)
                elif 1 if lpk == 0 and get_sym_bt(name) == 2 else 0:
                    o_str(_str(b" = _i8("))
                    print_ebuf(rhs)
                    o_ch(41)
                elif 1 if lpk == 0 and ru else 0:
                    o_str(_str(b" = _i32("))
                    print_ebuf(rhs)
                    o_ch(41)
                else:
                    o_str(_str(b" = "))
                    print_ebuf(rhs)
            elif op == 30:
                if do_t:
                    o_str(_str(b" = _chk32("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    print_ebuf(rhs)
                    o_ch(41)
                else:
                    o_str(_str(b" += "))
                    print_ebuf(rhs)
            elif op == 31:
                if do_t:
                    o_str(_str(b" = _chk32("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    print_ebuf(rhs)
                    o_ch(41)
                else:
                    o_str(_str(b" -= "))
                    print_ebuf(rhs)
            elif op == 32:
                if do_t:
                    o_str(_str(b" = _chk32("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    print_ebuf(rhs)
                    o_ch(41)
                else:
                    o_str(_str(b" *= "))
                    print_ebuf(rhs)
            elif op == 33:
                if do_t:
                    o_str(_str(b" = _chk32(_cdiv("))
                else:
                    o_str(_str(b" = _cdiv("))
                print_py_ident(name)
                if lesc:
                    o_str(_str(b"[0]"))
                o_str(_str(b", "))
                print_ebuf(rhs)
                o_ch(41)
                if do_t:
                    o_ch(41)
            elif op == 34:
                o_str(_str(b" = _cmod("))
                print_py_ident(name)
                if lesc:
                    o_str(_str(b"[0]"))
                o_str(_str(b", "))
                print_ebuf(rhs)
                o_ch(41)
            elif op == 35:
                if do_t:
                    o_str(_str(b" = _shl32("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs)
                    o_ch(41)
                else:
                    o_str(_str(b" <<= "))
                    print_ebuf(rhs)
            else:
                if do_t:
                    o_str(_str(b" = _shr32("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs)
                    o_ch(41)
                else:
                    o_str(_str(b" >>= "))
                    print_ebuf(rhs)
            return
        if tok == 91:
            after_br = src_pos
            depth = 1
            p = src_pos
            while 1 if p < src_len and depth > 0 else 0:
                if src[p if p >= 0 else _neg(src, p)] == 91:
                    depth += 1
                elif src[p if p >= 0 else _neg(src, p)] == 93:
                    depth -= 1
                p += 1
            while 1 if p < src_len and (1 if src[p if p >= 0 else _neg(src, p)] == 32 or src[p if p >= 0 else _neg(src, p)] == 9 else 0) else 0:
                p += 1
            if 1 if (1 if p < src_len and src[p if p >= 0 else _neg(src, p)] == 61 else 0) and (1 if p + 1 >= src_len or src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] != 61 else 0) else 0:
                src_pos = after_br
                next_tok()
                idx = parse_expr()
                idx_nn = expr_nonneg
                idx_var = expr_is_var
                expect(93)
                expect(61)
                rhs = parse_assign()
                print_py_ident(name)
                o_ch(91)
                if 1 if (0 if opt_no_asan else 1) and (0 if idx_nn else 1) else 0:
                    if idx_var:
                        print_ebuf(idx)
                        o_str(_str(b" if "))
                        print_ebuf(idx)
                        o_str(_str(b" >= 0 else _neg("))
                        print_py_ident(name)
                        o_str(_str(b", "))
                        print_ebuf(idx)
                        o_ch(41)
                    else:
                        o_str(_str(b"_i0 if (_i0 := "))
                        print_ebuf(idx)
                        o_str(_str(b") >= 0 else _neg("))
                        print_py_ident(name)
                        o_str(_str(b", _i0)"))
                else:
                    print_ebuf(idx)
                o_str(_str(b"] = "))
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
            o_str(_str(b" = _arr("))
            o_int(arr_n)
            o_str(_str(b", "))
            print_fmt_tok(bt)
            if 0 if opt_no_asan else 1:
                o_str(_str(b"); _stk.append("))
                print_py_ident(name)
                o_ch(41)
            else:
                o_ch(41)
            nl()
        elif is_esc:
            if tok == 61:
                next_tok()
                init = parse_assign()
                iu = expr_is_u32
                o_str(_str(b" = _slot("))
                print_fmt_tok(bt)
                o_str(_str(b", "))
                if iu:
                    o_str(_str(b"_i32("))
                    print_ebuf(init)
                    o_ch(41)
                else:
                    print_ebuf(init)
                if 0 if opt_no_asan else 1:
                    o_str(_str(b"); _stk.append("))
                    print_py_ident(name)
                    o_ch(41)
                else:
                    o_ch(41)
                nl()
            else:
                o_str(_str(b" = _slot("))
                print_fmt_tok(bt)
                if 0 if opt_no_asan else 1:
                    o_str(_str(b", 0); _stk.append("))
                    print_py_ident(name)
                    o_ch(41)
                else:
                    o_str(_str(b", 0)"))
                nl()
        elif tok == 61:
            next_tok()
            eu_reset()
            init = parse_assign()
            iu = expr_is_u32
            if 1 if (1 if pk >= 1 and pk <= 6 else 0) and expr_is_ptr != pk else 0:
                o_str(_str(b" = _cast("))
                print_ebuf(init)
                o_str(_str(b", "))
                print_fmt_tok(pk)
                o_ch(41)
                nl()
            elif 1 if pk == 0 and bt == 2 else 0:
                o_str(_str(b" = _i8("))
                print_ebuf(init)
                o_ch(41)
                nl()
            elif 1 if pk == 0 and iu else 0:
                o_str(_str(b" = _i32("))
                print_ebuf(init)
                o_ch(41)
                nl()
            else:
                o_str(_str(b" = "))
                print_ebuf(init)
                nl()
        else:
            o_str(_str(b" = 0"))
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
        o_str(_str(b"pass"))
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
        c = src[p if p >= 0 else _neg(src, p)]
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
            p += 2
            while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if src[p if p >= 0 else _neg(src, p)] == 42 and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] != q else 0:
                if 1 if src[p if p >= 0 else _neg(src, p)] == 92 and p + 1 < src_len else 0:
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
            while 1 if p < src_len and (1 if is_alpha(src[p if p >= 0 else _neg(src, p)]) or is_digit(src[p if p >= 0 else _neg(src, p)]) else 0) else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((p := p + 1) - 1)) >= 0 else _neg(src, _i0)]
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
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
            c = src[p if p >= 0 else _neg(src, p)]
            if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
                p += 2
                while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] != 10 else 0:
                    p += 1
                continue
            if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 42 else 0:
                p += 2
                while 1 if p + 1 < src_len and (0 if (1 if src[p if p >= 0 else _neg(src, p)] == 42 and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0) else 1) else 0:
                    p += 1
                if p + 1 < src_len:
                    p += 2
                continue
            if 1 if c == 34 or c == 39 else 0:
                q = c
                p += 1
                while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] != q else 0:
                    if 1 if src[p if p >= 0 else _neg(src, p)] == 92 and p + 1 < src_len else 0:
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
        c = src[p if p >= 0 else _neg(src, p)]
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
            p += 2
            while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if src[p if p >= 0 else _neg(src, p)] == 42 and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] != q else 0:
                if 1 if src[p if p >= 0 else _neg(src, p)] == 92 and p + 1 < src_len else 0:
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
        c = src[p if p >= 0 else _neg(src, p)]
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
            p += 2
            while 1 if p < p_end and src[p if p >= 0 else _neg(src, p)] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 42 else 0:
            p += 2
            while 1 if p + 1 < p_end and (0 if (1 if src[p if p >= 0 else _neg(src, p)] == 42 and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < p_end:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < p_end and src[p if p >= 0 else _neg(src, p)] != q else 0:
                if 1 if src[p if p >= 0 else _neg(src, p)] == 92 and p + 1 < p_end else 0:
                    p += 2
                else:
                    p += 1
            if p < p_end:
                p += 1
            prev_ch = q
            prev_incdec = 0
            continue
        if 1 if (1 if (1 if c == 43 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 43 else 0) or (1 if (1 if c == 45 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 45 else 0) else 0:
            p += 2
            prev_ch = c
            prev_incdec = 1
            continue
        if c == 38:
            prev_incdec = 0
            if 1 if p + 1 < p_end and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 38 else 0:
                p += 2
                prev_ch = 38
                continue
            is_u = 0 if (1 if (1 if (1 if is_alpha(prev_ch) or is_digit(prev_ch) else 0) or prev_ch == 41 else 0) or prev_ch == 93 else 0) else 1
            p += 1
            if is_u:
                while 1 if p < p_end and (1 if src[p if p >= 0 else _neg(src, p)] == 32 or src[p if p >= 0 else _neg(src, p)] == 9 else 0) else 0:
                    p += 1
                if 1 if p < p_end and is_alpha(src[p if p >= 0 else _neg(src, p)]) else 0:
                    spl = pool_len
                    while 1 if p < p_end and (1 if is_alpha(src[p if p >= 0 else _neg(src, p)]) or is_digit(src[p if p >= 0 else _neg(src, p)]) else 0) else 0:
                        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((p := p + 1) - 1)) >= 0 else _neg(src, _i0)]
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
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
            while 1 if p < p_end and (1 if is_alpha(src[p if p >= 0 else _neg(src, p)]) or is_digit(src[p if p >= 0 else _neg(src, p)]) else 0) else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((p := p + 1) - 1)) >= 0 else _neg(src, _i0)]
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
            hit = 1 if pool_eq(spl, v1) or (1 if v2 >= 0 and pool_eq(spl, v2) else 0) else 0
            pool_len = spl
            if hit:
                if prev_incdec:
                    return 1
                q = p
                while 1 if q < p_end and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
                    q += 1
                if q < p_end:
                    nc = src[q if q >= 0 else _neg(src, q)]
                    nc2 = src[_i0 if (_i0 := q + 1) >= 0 else _neg(src, _i0)] if q + 1 < p_end else 0
                    nc3 = src[_i0 if (_i0 := q + 2) >= 0 else _neg(src, _i0)] if q + 2 < p_end else 0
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
        c = src[p if p >= 0 else _neg(src, p)]
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
            p += 2
            while 1 if p < p_end and src[p if p >= 0 else _neg(src, p)] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 42 else 0:
            p += 2
            while 1 if p + 1 < p_end and (0 if (1 if src[p if p >= 0 else _neg(src, p)] == 42 and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < p_end:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < p_end and src[p if p >= 0 else _neg(src, p)] != q else 0:
                if 1 if src[p if p >= 0 else _neg(src, p)] == 92 and p + 1 < p_end else 0:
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
            while 1 if p < p_end and (1 if is_alpha(src[p if p >= 0 else _neg(src, p)]) or is_digit(src[p if p >= 0 else _neg(src, p)]) else 0) else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((p := p + 1) - 1)) >= 0 else _neg(src, _i0)]
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
            if 1 if (1 if depth == 0 and uncond else 0) and pool_eq_lit(spl, 102, 111, 114, 0, 0, 0, 0, 0) else 0:
                pool_len = spl
                q = p
                while 1 if q < p_end and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
                    q += 1
                if 1 if q < p_end and src[q if q >= 0 else _neg(src, q)] == 40 else 0:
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
                    while 1 if q < p_end and (1 if (1 if (1 if src[q if q >= 0 else _neg(src, q)] == 32 or src[q if q >= 0 else _neg(src, q)] == 9 else 0) or src[q if q >= 0 else _neg(src, q)] == 10 else 0) or src[q if q >= 0 else _neg(src, q)] == 13 else 0) else 0:
                        q += 1
                    if 1 if (1 if q < p_end and src[q if q >= 0 else _neg(src, q)] == 61 else 0) and (1 if q + 1 >= p_end or src[_i0 if (_i0 := q + 1) >= 0 else _neg(src, _i0)] != 61 else 0) else 0:
                        r = q + 1
                        rhs_ok = 1
                        while 1 if r < p_end and src[r if r >= 0 else _neg(src, r)] != 59 else 0:
                            if is_alpha(src[r if r >= 0 else _neg(src, r)]):
                                rpl = pool_len
                                while 1 if r < p_end and (1 if is_alpha(src[r if r >= 0 else _neg(src, r)]) or is_digit(src[r if r >= 0 else _neg(src, r)]) else 0) else 0:
                                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((r := r + 1) - 1)) >= 0 else _neg(src, _i0)]
                                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
                                if pool_eq(rpl, vname):
                                    rhs_ok = 0
                                pool_len = rpl
                                if 0 if rhs_ok else 1:
                                    break
                                continue
                            if 1 if src[r if r >= 0 else _neg(src, r)] == 123 or src[r if r >= 0 else _neg(src, r)] == 125 else 0:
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
        o_str(_str(b"pass"))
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
        o_str(_str(b"if "))
        print_ebuf(cond)
        o_ch(58)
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
                o_str(_str(b"elif "))
                print_ebuf(c2)
                o_ch(58)
                nl()
                epos = 0
                indent += 1
                parse_stmt_or_block()
                indent -= 1
            else:
                emit_indent()
                o_str(_str(b"else:"))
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
        o_str(_str(b"while "))
        print_ebuf(cond)
        o_ch(58)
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
                o_str(_str(b"for "))
                print_py_ident(r_var)
                o_str(_str(b" in range("))
                if 1 if (0 if st_is_id else 1) and st_num == 0 else 0:
                    if bd_is_id:
                        print_py_ident(bd_id)
                    else:
                        o_int(bd_num)
                else:
                    if st_is_id:
                        print_py_ident(st_id)
                    else:
                        o_int(st_num)
                    o_str(_str(b", "))
                    if bd_is_id:
                        print_py_ident(bd_id)
                    else:
                        o_int(bd_num)
                o_str(_str(b"):"))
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
        cond_save = _cast(_malloc(1024 * 4, 3731), _I32)
        clen = 0
        if has_cond:
            while ebuf[_i0 if (_i0 := cond_off + clen) >= 0 else _neg(ebuf, _i0)] != 0:
                cond_save[clen] = ebuf[_i0 if (_i0 := cond_off + clen) >= 0 else _neg(ebuf, _i0)]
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
            o_str(_str(b"_f"))
            o_int(fid)
            o_str(_str(b" = True"))
            nl()
            emit_indent()
            o_str(_str(b"while True:"))
            nl()
            indent += 1
            emit_indent()
            o_str(_str(b"if _f"))
            o_int(fid)
            o_ch(58)
            nl()
            indent += 1
            emit_indent()
            o_str(_str(b"_f"))
            o_int(fid)
            o_str(_str(b" = False"))
            nl()
            indent -= 1
            emit_indent()
            o_str(_str(b"else:"))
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
                o_str(_str(b"if not ("))
                k = 0
                while k < clen:
                    o_ch(cond_save[k])
                    k += 1
                o_str(_str(b"): break"))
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
                o_str(_str(b"while "))
                k = 0
                while k < clen:
                    o_ch(cond_save[k])
                    k += 1
                o_ch(58)
                nl()
            else:
                o_str(_str(b"while True:"))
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
                o_str(_str(b"while "))
                k = 0
                while k < clen:
                    o_ch(cond_save[k])
                    k += 1
                o_ch(58)
                nl()
            else:
                o_str(_str(b"while True:"))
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
        _free(cond_save, 3868)
        n_loc = saved_loc
        return
    if tok == 16:
        next_tok()
        rec_line(st_line)
        emit_indent()
        if tok == 59:
            next_tok()
            o_str(_str(b"return"))
            nl()
        else:
            v = parse_expr()
            expect(59)
            o_str(_str(b"return "))
            print_ebuf(v)
            nl()
        epos = 0
        return
    if tok == 17:
        next_tok()
        expect(59)
        rec_line(st_line)
        emit_indent()
        o_str(_str(b"break"))
        nl()
        return
    if tok == 18:
        next_tok()
        expect(59)
        rec_line(st_line)
        emit_indent()
        o_str(_str(b"continue"))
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
                o_str(_str(b"global "))
                any = 1
            else:
                o_str(_str(b", "))
            print_py_ident(glb_name[i])
        i += 1
    if any:
        nl()

def parse_program():
    global n_loc, n_glb, n_esc, n_nn_loc, fn_has_stack, main_nparams, err_count, indent, cur_fn_idx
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
            pnames = _cast(_malloc(32 * 4, 3969), _I32)
            pptr = _cast(_malloc(32 * 4, 3970), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 3971), _I32)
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
                    o_str(_str(b" = _link("))
                    print_pool(in_hdr_mod)
                    o_str(_str(b", '"))
                    print_py_ident(name)
                    o_str(_str(b"', '"))
                    print_pool(cur_file)
                    o_str(_str(b"', "))
                    o_int(decl_line)
                    o_ch(41)
                    nl()
                else:
                    reg_fn(name, is_ptr, 0, is_stat, decl_line)
                _free(pnames, 4011)
                _free(pptr, 4012)
                _free(pbt_arr, 4013)
                continue
            this_fi = reg_fn(name, is_ptr, 1, is_stat, decl_line)
            cur_fn_idx = this_fi
            if opt_compact:
                fn_out_s[this_fi if this_fi >= 0 else _neg(fn_out_s, this_fi)] = out_len
            if pool_eq_lit(name, 109, 97, 105, 110, 0, 0, 0, 0):
                main_nparams = nparams
            n_loc = 0
            if tok == 123:
                scan_fn_body()
                scan_fn_nonneg(pnames, nparams)
            else:
                n_esc = 0
                n_nn_loc = 0
                fn_has_stack = 0
            has_stk = fn_has_stack
            rec_line(src_line)
            o_str(_str(b"def "))
            print_py_ident(name)
            o_ch(40)
            i = 0
            while i < nparams:
                if i > 0:
                    o_str(_str(b", "))
                print_py_ident(pnames[i])
                pesc = 1 if (1 if pptr[i] == 0 and is_esc_name(pnames[i]) else 0) else 0
                add_loc(pnames[i], pptr[i], pbt_arr[i], 0, pesc)
                i += 1
            o_str(_str(b"):"))
            nl()
            indent = 1
            emit_globals_decl(pnames, nparams)
            use_stk = 1 if (1 if has_stk and (0 if opt_no_asan else 1) else 0) else 0
            if use_stk:
                emit_indent()
                o_str(_str(b"_stk = []"))
                nl()
                emit_indent()
                o_str(_str(b"try:"))
                nl()
                indent += 1
            if has_stk:
                i = 0
                while i < nparams:
                    if 1 if pptr[i] == 0 and is_esc_name(pnames[i]) else 0:
                        emit_indent()
                        print_py_ident(pnames[i])
                        o_str(_str(b" = _slot("))
                        print_fmt_tok(pbt_arr[i])
                        o_str(_str(b", "))
                        print_py_ident(pnames[i])
                        if use_stk:
                            o_str(_str(b"); _stk.append("))
                            print_py_ident(pnames[i])
                            o_ch(41)
                            nl()
                        else:
                            o_ch(41)
                            nl()
                    i += 1
            _free(pnames, 4069)
            _free(pptr, 4070)
            _free(pbt_arr, 4071)
            parse_block()
            if use_stk:
                indent -= 1
                emit_indent()
                o_str(_str(b"finally:"))
                nl()
                indent += 1
                emit_indent()
                o_str(_str(b"for _v in _stk: _v.release()"))
                nl()
                indent -= 1
            indent = 0
            nl()
            if opt_compact:
                fn_out_e[this_fi if this_fi >= 0 else _neg(fn_out_e, this_fi)] = out_len
            cur_fn_idx = -1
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
                o_str(_str(b"_link("))
                print_pool(in_hdr_mod)
                o_str(_str(b", '"))
                print_py_ident(name)
                o_str(_str(b"', '"))
                print_pool(cur_file)
                o_str(_str(b"', "))
                o_int(decl_line)
                o_ch(41)
                nl()
                add_ext(name, in_hdr_mod, is_ptr, bt)
            elif 0 if is_ext else 1:
                gidx = find_glb(name)
                if gidx >= 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: redefinition of '", decl_line)
                    err_str(name)
                    _fprintf(stderr, "'\n")
                    err_str(glb_file[gidx if gidx >= 0 else _neg(glb_file, gidx)])
                    _fprintf(stderr, ":%d: note: previous definition is here\n", glb_line[gidx if gidx >= 0 else _neg(glb_line, gidx)])
                    err_count += 1
                else:
                    glb_name[n_glb if n_glb >= 0 else _neg(glb_name, n_glb)] = name
                    glb_ptr[n_glb if n_glb >= 0 else _neg(glb_ptr, n_glb)] = is_ptr
                    glb_bt[n_glb if n_glb >= 0 else _neg(glb_bt, n_glb)] = bt
                    glb_arr[n_glb if n_glb >= 0 else _neg(glb_arr, n_glb)] = arr_n
                    glb_file[n_glb if n_glb >= 0 else _neg(glb_file, n_glb)] = cur_file
                    glb_line[n_glb if n_glb >= 0 else _neg(glb_line, n_glb)] = decl_line
                    glb_stat[n_glb if n_glb >= 0 else _neg(glb_stat, n_glb)] = is_stat
                    n_glb += 1
                    print_py_ident(name)
                    if arr_n > 0:
                        o_str(_str(b" = _arr("))
                        o_int(arr_n)
                        o_str(_str(b", "))
                        print_fmt_tok(bt)
                        o_ch(41)
                        nl()
                    else:
                        o_str(_str(b" = "))
                        o_int(init_val)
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
    _printf("_IN = b''\n")
    _printf("_INLEN = 0\n")
    _printf("_IPOS = 0\n")
    _printf("_OUT = bytearray()\n")
    _printf("_LINEBUF = -1\n")
    _printf("_ARGV = [memoryview(bytearray(os.fsencode(a) + b'\\x00')).cast('b') for a in sys.argv]\n\n")
    _printf("def _str(b):\n")
    _printf("    return memoryview(b + b'\\x00').cast('b')\n\n")
    _printf("def _i8(v):\n")
    _printf("    return ((v & 255) ^ 128) - 128\n\n")
    _printf("_ASAN = %d\n", 0 if opt_no_asan else 1)
    if 0 if opt_no_asan else 1:
        _printf("_LIVE = {}\n\n")
    else:
        _printf("\n")
    _printf("class _Ptr:\n")
    _printf("    __slots__ = ('b', 'o')\n")
    _printf("    def __init__(self, b, o):\n")
    _printf("        self.b = b\n")
    _printf("        self.o = o\n")
    if 0 if opt_no_asan else 1:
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
        _printf("def _neg(p, i):\n")
        _printf("    if isinstance(p, _Ptr):\n")
        _printf("        return i\n")
        _printf("    raise IndexError('[ASan] negative out-of-bounds memory access')\n\n")
        _printf("def _rd(p, i):\n")
        _printf("    if i < 0 and not isinstance(p, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer read')\n")
        _printf("    return p[i]\n\n")
    else:
        _printf("    def __getitem__(self, i):\n")
        _printf("        return self.b[self.o + i]\n")
        _printf("    def __setitem__(self, i, v):\n")
        _printf("        self.b[self.o + i] = v\n\n")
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
    if 0 if opt_no_asan else 1:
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
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer write')\n")
    _printf("    a[i] = v\n")
    _printf("    return v\n\n")
    _printf("def _ainc(a, i, d):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = old + d\n")
    _printf("    return old\n\n")
    _printf("def _arr(n, fmt):\n")
    _printf("    return memoryview(bytearray(n * _FMTSZ[fmt])).cast(fmt)\n\n")
    _printf("def _slot(fmt, v=0):\n")
    _printf("    mv = _arr(1, fmt)\n")
    _printf("    mv[0] = v\n")
    _printf("    return mv\n\n")
    if 0 if opt_no_asan else 1:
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
    else:
        _printf("def _malloc(n, _ln=0):\n")
        _printf("    return memoryview(bytearray((n + 3) & ~3 if n > 0 else 0)).cast(_I32)\n\n")
        _printf("def _calloc(n, sz, _ln=0):\n")
        _printf("    return _malloc(n * sz)\n\n")
        _printf("def _free(p, _ln=0):\n")
        _printf("    pass\n\n")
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
    _printf("    if _IPOS >= _INLEN:\n")
    _printf("        if _LINEBUF == 1 and _OUT:\n")
    _printf("            _flush_out()\n")
    _printf("        b = sys.stdin.buffer\n")
    _printf("        _IN = b.read1(65536) if hasattr(b, 'read1') else b.read(65536)\n")
    _printf("        _INLEN = len(_IN)\n")
    _printf("        _IPOS = 0\n")
    _printf("        if _INLEN == 0:\n")
    _printf("            return -1\n")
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
    _printf("def _linebuf_on():\n")
    _printf("    global _LINEBUF\n")
    _printf("    _LINEBUF = 1\n\n")
    _printf("def _flush_out():\n")
    _printf("    if _OUT:\n")
    _printf("        try:\n")
    _printf("            sys.stdout.buffer.write(_OUT)\n")
    _printf("            sys.stdout.buffer.flush()\n")
    _printf("        except BrokenPipeError:\n")
    _printf("            del _OUT[:]\n")
    _printf("            try:\n")
    _printf("                fd = sys.stdout.fileno()\n")
    _printf("                dn = os.open(os.devnull, os.O_WRONLY)\n")
    _printf("                os.dup2(dn, fd)\n")
    _printf("                os.close(dn)\n")
    _printf("            except Exception:\n")
    _printf("                pass\n")
    _printf("            sys.exit(141)\n")
    _printf("        del _OUT[:]\n\n")
    _printf("def _putchar(c):\n")
    _printf("    b = c & 255\n")
    _printf("    _OUT.append(b)\n")
    _printf("    if (_LINEBUF == 1 and b == 10) or len(_OUT) >= 65536:\n")
    _printf("        _flush_out()\n")
    _printf("    return b\n\n")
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
    _printf("    if (_LINEBUF == 1 and 10 in data) or len(_OUT) >= 65536:\n")
    _printf("        _flush_out()\n")
    _printf("    return len(data)\n\n")
    _printf("def _fprintf(stream, fmt, *args):\n")
    _printf("    data = _fmt_c(fmt, args)\n")
    _printf("    if stream == 2:\n")
    _printf("        sys.stderr.buffer.write(data)\n")
    _printf("        sys.stderr.buffer.flush()\n")
    _printf("    else:\n")
    _printf("        _OUT.extend(data)\n")
    _printf("        if (_LINEBUF == 1 and 10 in data) or len(_OUT) >= 65536:\n")
    _printf("            _flush_out()\n")
    _printf("    return len(data)\n\n")
    _printf("def _exit(code):\n")
    _printf("    _flush_out()\n")
    if 0 if opt_no_asan else 1:
        _printf("    if int(code) == 0:\n")
        _printf("        _check_leaks()\n")
    _printf("    sys.exit(int(code))\n\n")
    _printf("def _link(mod, name, cfile, cline):\n")
    _printf("    ex = getattr(mod, '_EXPORTS', None)\n")
    _printf("    if (ex is not None and name not in ex) or not hasattr(mod, name):\n")
    _printf("        sys.stderr.write(f\"{cfile}:{cline}: link error: undefined reference to '{name}'\\n\")\n")
    _printf("        sys.exit(1)\n")
    _printf("    return getattr(mod, name)\n\n")
    _printf("def _run_main(fn, nparams):\n")
    _printf("    global _LINEBUF\n")
    _printf("    if _LINEBUF < 0:\n")
    _printf("        _LINEBUF = 1 if (hasattr(sys.stdout, 'isatty') and sys.stdout.isatty()) else 0\n")
    _printf("    try:\n")
    _printf("        rc = fn(len(_ARGV), _ARGV) if nparams == 2 else fn()\n")
    _printf("    except BaseException as e:\n")
    _printf("        if isinstance(e, SystemExit):\n")
    _printf("            raise\n")
    _printf("        if isinstance(e, KeyboardInterrupt):\n")
    _printf("            if _LINEBUF == 1:\n")
    _printf("                _flush_out()\n")
    _printf("            sys.exit(130)\n")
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
    _printf("    _flush_out()\n")
    _printf("    if isinstance(rc, int) and rc != 0:\n")
    _printf("        sys.exit(rc)\n")
    if 0 if opt_no_asan else 1:
        _printf("    _check_leaks()\n\n")
        _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_neg','_rd','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_Ptr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

def is_pos_dead(pos):
    i = 0
    while i < n_fn:
        if 1 if fn_out_s[i] >= 0 and (0 if fn_live[i] else 1) else 0:
            if 1 if pos >= fn_out_s[i] and pos < fn_out_e[i] else 0:
                return fn_out_e[i]
        i += 1
    return -1

def obuf_has_live(sym):
    slen = 0
    while sym[slen] != 0:
        slen += 1
    p = 0
    while p < out_len:
        skip = is_pos_dead(p)
        if skip >= 0:
            p = skip
            continue
        if p + slen <= out_len:
            ok = 1
            if 1 if p > 0 and (1 if is_alpha(out_buf[_i0 if (_i0 := p - 1) >= 0 else _neg(out_buf, _i0)]) or is_digit(out_buf[_i0 if (_i0 := p - 1) >= 0 else _neg(out_buf, _i0)]) else 0) else 0:
                ok = 0
            if 1 if (1 if ok and p + slen < out_len else 0) and (1 if is_alpha(out_buf[_i0 if (_i0 := p + slen) >= 0 else _neg(out_buf, _i0)]) or is_digit(out_buf[_i0 if (_i0 := p + slen) >= 0 else _neg(out_buf, _i0)]) else 0) else 0:
                ok = 0
            if ok:
                k = 0
                while k < slen:
                    if out_buf[_i0 if (_i0 := p + k) >= 0 else _neg(out_buf, _i0)] & 255 != sym[k] & 255:
                        ok = 0
                        break
                    k += 1
                if ok:
                    return 1
        p += 1
    return 0

def dump_live_obuf():
    p = 0
    while p < out_len:
        skip = is_pos_dead(p)
        if skip >= 0:
            p = skip
            continue
        _putchar(out_buf[p if p >= 0 else _neg(out_buf, p)] & 255)
        p += 1

def compute_fn_live():
    i = 0
    while i < n_fn:
        fn_live[i] = 0
        i += 1
    i = 0
    while i < n_fn:
        if out_mode == 1:
            if 1 if fn_def[i] == 1 and (0 if fn_stat[i] else 1) else 0:
                fn_live[i] = 1
        else:
            if 1 if fn_def[i] == 1 and pool_eq_lit(fn_name[i], 109, 97, 105, 110, 0, 0, 0, 0) else 0:
                fn_live[i] = 1
        i += 1
    changed = 1
    while changed:
        changed = 0
        e = 0
        while e < n_cg:
            a = cg_from[e]
            b = cg_to[e]
            if 1 if fn_live[a if a >= 0 else _neg(fn_live, a)] and (0 if fn_live[b if b >= 0 else _neg(fn_live, b)] else 1) else 0:
                fn_live[b if b >= 0 else _neg(fn_live, b)] = 1
                changed = 1
            e += 1

def emit_compact_runtime():
    u_str = obuf_has_live(_str(b"_str"))
    u_i8 = obuf_has_live(_str(b"_i8"))
    u_ptr = 1 if (1 if obuf_has_live(_str(b"_Ptr")) or obuf_has_live(_str(b"_padd")) else 0) else 0
    u_cast = obuf_has_live(_str(b"_cast"))
    u_u32 = obuf_has_live(_str(b"_u32"))
    u_i32 = obuf_has_live(_str(b"_i32"))
    u_cdiv = obuf_has_live(_str(b"_cdiv"))
    u_cmod = obuf_has_live(_str(b"_cmod"))
    u_aset = obuf_has_live(_str(b"_aset"))
    u_ainc = obuf_has_live(_str(b"_ainc"))
    u_arr = obuf_has_live(_str(b"_arr"))
    u_slot = obuf_has_live(_str(b"_slot"))
    u_malloc = obuf_has_live(_str(b"_malloc"))
    u_calloc = obuf_has_live(_str(b"_calloc"))
    u_free = obuf_has_live(_str(b"_free"))
    u_memcpy = obuf_has_live(_str(b"_memcpy"))
    u_memmove = obuf_has_live(_str(b"_memmove"))
    u_memset = obuf_has_live(_str(b"_memset"))
    u_getchar = obuf_has_live(_str(b"_getchar"))
    u_atoi = obuf_has_live(_str(b"_atoi"))
    u_fopen = obuf_has_live(_str(b"___fopen_r"))
    u_fgetc = obuf_has_live(_str(b"___fgetc"))
    u_fclose = obuf_has_live(_str(b"___fclose"))
    u_putchar = obuf_has_live(_str(b"_putchar"))
    u_printf = obuf_has_live(_str(b"_printf"))
    u_fprintf = obuf_has_live(_str(b"_fprintf"))
    u_exit = obuf_has_live(_str(b"_exit"))
    u_argv = 1 if (1 if obuf_has_live(_str(b"_ARGV")) or main_nparams == 2 else 0) else 0
    u_stdout = obuf_has_live(_str(b"stdout"))
    u_stderr = obuf_has_live(_str(b"stderr"))
    u_mv_cast = 0
    u_bview = 0
    u_cstr = 0
    u_fmt_c = 0
    u_out = 0
    u_fmtsz = 0
    u_i32f = 0
    if u_calloc:
        u_malloc = 1
    if u_slot:
        u_arr = 1
    if u_cast:
        u_mv_cast = 1
        u_ptr = 1
    if 1 if (1 if u_memcpy or u_memmove else 0) or u_memset else 0:
        u_bview = 1
        u_ptr = 1
    if 1 if u_printf or u_fprintf else 0:
        u_fmt_c = 1
        u_cstr = 1
        u_out = 1
    if 1 if (1 if u_putchar or u_exit else 0) or opt_linebuf else 0:
        u_out = 1
    if u_arr:
        u_fmtsz = 1
    if 1 if (1 if (1 if u_fmtsz or u_malloc else 0) or obuf_has_live(_str(b"_I32")) else 0) or obuf_has_live(_str(b"_U32")) else 0:
        u_i32f = 1
    _printf("#!/usr/bin/env python3\n")
    if 1 if u_out or u_argv else 0:
        _printf("import os,sys\n")
    else:
        _printf("import sys\n")
    _printf("sys.setrecursionlimit(20000)\n")
    if u_i32f:
        _printf("_I32='i' if memoryview(bytearray(4)).cast('i').itemsize==4 else 'l'\n")
        _printf("_U32='I' if memoryview(bytearray(4)).cast('I').itemsize==4 else 'L'\n")
    if u_fmtsz:
        _printf("_FMTSZ={'b':1,'B':1,'h':2,'H':2,_I32:4,_U32:4}\n")
    if u_stdout:
        _printf("stdout=1\n")
    if u_stderr:
        _printf("stderr=2\n")
    if u_getchar:
        _printf("_IN=b''\n_INLEN=0\n_IPOS=0\n")
    if u_out:
        _printf("_OUT=bytearray()\n_LINEBUF=-1\n")
    if u_argv:
        _printf("_ARGV=[memoryview(bytearray(os.fsencode(a)+b'\\x00')).cast('b') for a in sys.argv]\n")
    if u_str:
        _printf("def _str(b):return memoryview(b+b'\\x00').cast('b')\n")
    if u_i8:
        _printf("def _i8(v):return((v&255)^128)-128\n")
    if u_ptr:
        _printf("class _Ptr:\n __slots__=('b','o')\n def __init__(s,b,o):s.b=b;s.o=o\n def __getitem__(s,i):return s.b[s.o+i]\n def __setitem__(s,i,v):s.b[s.o+i]=v\n")
        _printf("def _padd(p,k):return _Ptr(p.b,p.o+k) if isinstance(p,_Ptr) else _Ptr(p,k)\n")
    if u_mv_cast:
        _printf("def _mv_cast(m,f):\n if m.format==f:return m\n if m.format=='B' or f=='B':return m.cast(f)\n t=m.cast('B');r=t.cast(f);t.release();return r\n")
    if u_cast:
        _printf("def _cast(p,f):\n if isinstance(p,_Ptr):m=p.b;n=_mv_cast(m,f);return _Ptr(n,p.o*m.itemsize//n.itemsize)\n return _mv_cast(p,f) if isinstance(p,memoryview) else p\n")
    if u_u32:
        _printf("def _u32(v):return v&4294967295\n")
    if u_i32:
        _printf("def _i32(v):return((v&4294967295)^2147483648)-2147483648\n")
    if u_cdiv:
        _printf("def _cdiv(a,b):\n if a>=0 and b>0:return a//b\n q=a//b;return q+1 if q<0 and a%%b else q\n")
    if u_cmod:
        _printf("def _cmod(a,b):\n if a>=0 and b>0:return a%%b\n r=a%%b;return r-b if r and((a<0)!=(b<0)) else r\n")
    if u_aset:
        _printf("def _aset(a,i,v):a[i]=v;return v\n")
    if u_ainc:
        _printf("def _ainc(a,i,d):o=a[i];a[i]=o+d;return o\n")
    if u_arr:
        _printf("def _arr(n,f):return memoryview(bytearray(n*_FMTSZ[f])).cast(f)\n")
    if u_slot:
        _printf("def _slot(f,v=0):m=_arr(1,f);m[0]=v;return m\n")
    if u_malloc:
        _printf("def _malloc(n):return memoryview(bytearray((n+3)&~3 if n>0 else 0)).cast(_I32)\n")
    if u_calloc:
        _printf("def _calloc(n,s):return _malloc(n*s)\n")
    if u_free:
        _printf("def _free(p):pass\n")
    if u_bview:
        _printf("def _bview(p):\n if isinstance(p,_Ptr):m=p.b;o=p.o*m.itemsize;return(m,o,0) if m.format=='B' else(m.cast('B'),o,1)\n return(p,0,0) if p.format=='B' else(p.cast('B'),0,1)\n")
    if u_memcpy:
        _printf("def _memcpy(d,s,n):\n if n>0:\n  db,do,dr=_bview(d);sb,so,sr=_bview(s);db[do:do+n]=sb[so:so+n]\n  if dr:db.release()\n  if sr:sb.release()\n return d\n")
    if u_memmove:
        _printf("def _memmove(d,s,n):\n if n>0:\n  db,do,dr=_bview(d);sb,so,sr=_bview(s);db[do:do+n]=bytes(sb[so:so+n])\n  if dr:db.release()\n  if sr:sb.release()\n return d\n")
    if u_memset:
        _printf("def _memset(d,c,n):\n if n>0:\n  db,do,dr=_bview(d);db[do:do+n]=bytes([c&255])*n\n  if dr:db.release()\n return d\n")
    if u_out:
        _printf("def _flush_out():\n if _OUT:\n  try:sys.stdout.buffer.write(_OUT);sys.stdout.buffer.flush()\n  except BrokenPipeError:\n   del _OUT[:]\n   try:fd=sys.stdout.fileno();dn=os.open(os.devnull,os.O_WRONLY);os.dup2(dn,fd);os.close(dn)\n   except Exception:pass\n   sys.exit(141)\n  del _OUT[:]\n")
    if u_getchar:
        _printf("def _getchar():\n global _IN,_INLEN,_IPOS\n if _IPOS>=_INLEN:\n")
        if u_out:
            _printf("  if _LINEBUF==1 and _OUT:_flush_out()\n")
        _printf("  b=sys.stdin.buffer;_IN=b.read1(65536) if hasattr(b,'read1') else b.read(65536);_INLEN=len(_IN);_IPOS=0\n  if _INLEN==0:return -1\n c=_IN[_IPOS];_IPOS+=1;return c\n")
    if u_atoi:
        _printf("def _atoi(p):\n i=0\n while p[i] in(32,9,10,13):i+=1\n s=1\n if p[i]==45:s=-1;i+=1\n elif p[i]==43:i+=1\n v=0\n while 48<=p[i]<=57:v=v*10+p[i]-48;i+=1\n return s*v\n")
    if u_fopen:
        _printf("def ___fopen_r(p):\n b=bytearray();i=0\n while p[i]:b.append(p[i]&255);i+=1\n try:return open(bytes(b),'rb')\n except OSError:return 0\n")
    if u_fgetc:
        _printf("def ___fgetc(f):b=f.read(1);return b[0] if b else -1\n")
    if u_fclose:
        _printf("def ___fclose(f):f.close()\n")
    if u_putchar:
        _printf("def _putchar(c):\n b=c&255;_OUT.append(b)\n if(_LINEBUF==1 and b==10)or len(_OUT)>=65536:_flush_out()\n return b\n")
    if u_cstr:
        _printf("def _cstr(x):\n if isinstance(x,str):return x\n b=bytearray();i=0\n while x[i]:b.append(x[i]&255);i+=1\n return b.decode('latin1')\n")
    if u_fmt_c:
        _printf("def _fmt_c(f,a):\n if not isinstance(f,str):f=_cstr(f)\n ai=0;i=0;n=len(f);o=[]\n while i<n:\n  if f[i]=='%%' and i+1<n:\n   c=f[i+1]\n   if c=='%%':o.append('%%');i+=2;continue\n   if c in('d','i'):o.append(str(int(a[ai])));ai+=1;i+=2;continue\n   if c=='u':o.append(str(int(a[ai])&4294967295));ai+=1;i+=2;continue\n   if c=='x':o.append(format(int(a[ai])&4294967295,'x'));ai+=1;i+=2;continue\n   if c=='s':o.append(_cstr(a[ai]));ai+=1;i+=2;continue\n   if c=='c':o.append(chr(int(a[ai])&255));ai+=1;i+=2;continue\n  o.append(f[i]);i+=1\n return''.join(o).encode('latin1')\n")
    if u_printf:
        _printf("def _printf(f,*a):\n d=_fmt_c(f,a);_OUT.extend(d)\n if(_LINEBUF==1 and 10 in d)or len(_OUT)>=65536:_flush_out()\n return len(d)\n")
    if u_fprintf:
        _printf("def _fprintf(s,f,*a):\n d=_fmt_c(f,a)\n if s==2:sys.stderr.buffer.write(d);sys.stderr.buffer.flush()\n else:\n  _OUT.extend(d)\n  if(_LINEBUF==1 and 10 in d)or len(_OUT)>=65536:_flush_out()\n return len(d)\n")
    if u_exit:
        _printf("def _exit(c):_flush_out();sys.exit(int(c))\n")
    return u_out

def main(argc, argv):
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, str_buf, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, nn_loc_name, n_nn_loc, loop_depth, outer_loop_start, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, cur_fn_idx, fn_out_s, fn_out_e, fn_live, cg_from, cg_to, n_cg
    out_mode = 0
    main_nparams = 0
    in_hdr_mod = -1
    self_mod = -1
    err_count = 0
    in_sizeof = 0
    opt_trap = 0
    opt_linebuf = 0
    opt_strip = 0
    loop_depth = 0
    outer_loop_start = 0
    opt_werror = 0
    opt_pedantic = 0
    opt_no_asan = 0
    opt_indent = 4
    opt_compact = 0
    cur_fn_idx = -1
    out_len = 0
    n_cg = 0
    if 1 if (1 if (1 if argc >= 2 and argv[1][0] == 45 else 0) and argv[1][1] == 45 else 0) and argv[1][2] == 101 else 0:
        ei = 2
        while ei < argc:
            if 1 if (1 if argv[ei][0] == 45 and argv[ei][1] == 45 else 0) and argv[ei][2] == 110 else 0:
                opt_no_asan = 1
            ei += 1
        emit_runtime()
        return 0
    src = _cast(_malloc(250000 * 4, 4834), _I32)
    pool = _cast(_malloc(250000 * 4, 4835), _I32)
    ebuf = _cast(_malloc(250000 * 4, 4836), _I32)
    str_buf = _cast(_malloc(16384 * 4, 4837), _I32)
    loc_name = _cast(_malloc(512 * 4, 4838), _I32)
    loc_ptr = _cast(_malloc(512 * 4, 4839), _I32)
    loc_bt = _cast(_malloc(512 * 4, 4840), _I32)
    loc_arr = _cast(_malloc(512 * 4, 4841), _I32)
    loc_esc = _cast(_malloc(512 * 4, 4842), _I32)
    glb_name = _cast(_malloc(512 * 4, 4843), _I32)
    glb_ptr = _cast(_malloc(512 * 4, 4844), _I32)
    glb_bt = _cast(_malloc(512 * 4, 4845), _I32)
    glb_arr = _cast(_malloc(512 * 4, 4846), _I32)
    glb_file = _cast(_malloc(512 * 4, 4847), _I32)
    glb_line = _cast(_malloc(512 * 4, 4848), _I32)
    glb_stat = _cast(_malloc(512 * 4, 4849), _I32)
    glb_written = _cast(_malloc(512 * 4, 4850), _I32)
    fn_name = _cast(_malloc(512 * 4, 4851), _I32)
    fn_ret = _cast(_malloc(512 * 4, 4852), _I32)
    fn_def = _cast(_malloc(512 * 4, 4853), _I32)
    fn_file = _cast(_malloc(512 * 4, 4854), _I32)
    fn_line = _cast(_malloc(512 * 4, 4855), _I32)
    fn_stat = _cast(_malloc(512 * 4, 4856), _I32)
    fn_called = _cast(_malloc(512 * 4, 4857), _I32)
    fn_cfile = _cast(_malloc(512 * 4, 4858), _I32)
    fn_cline = _cast(_malloc(512 * 4, 4859), _I32)
    esc_name = _cast(_malloc(128 * 4, 4860), _I32)
    n_esc = 0
    nn_loc_name = _cast(_malloc(128 * 4, 4862), _I32)
    n_nn_loc = 0
    mac_name = _cast(_malloc(256 * 4, 4864), _I32)
    mac_val = _cast(_malloc(256 * 4, 4865), _I32)
    mac_def = _cast(_malloc(256 * 4, 4866), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 4868), _I32)
    pp_sp = 0
    ext_name = _cast(_malloc(256 * 4, 4870), _I32)
    ext_mod = _cast(_malloc(256 * 4, 4871), _I32)
    ext_ptr = _cast(_malloc(256 * 4, 4872), _I32)
    ext_bt = _cast(_malloc(256 * 4, 4873), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 4875), _I32)
    n_imp = 0
    lmap_py = _cast(_malloc(32768 * 4, 4877), _I32)
    lmap_c = _cast(_malloc(32768 * 4, 4878), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 4880), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 4882), _I32)
    eu_mod = _cast(_malloc(128 * 4, 4883), _I32)
    eu_read = _cast(_malloc(128 * 4, 4884), _I32)
    eu_reset()
    m1 = pool_len
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 79
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 84
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 67
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 67
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 80
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 89
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
    def_mac(m1, 8)
    m2 = pool_len
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 79
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 84
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 67
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 67
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 80
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 89
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 86
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 69
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 82
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 83
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 73
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 79
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 78
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 95
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
    def_mac(m2, 880)
    m3 = pool_len
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 69
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 79
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 70
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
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
            elif argv[ai][2] == 108:
                opt_linebuf = 1
            elif 1 if argv[ai][2] == 99 and argv[ai][3] == 111 else 0:
                opt_compact = 1
            elif 1 if (1 if (1 if argv[ai][2] == 110 and argv[ai][3] == 111 else 0) and argv[ai][4] == 45 else 0) and argv[ai][5] == 97 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if argv[ai][2] == 105 and argv[ai][3] == 110 else 0) and argv[ai][4] == 100 else 0) and argv[ai][5] == 101 else 0) and argv[ai][6] == 110 else 0) and argv[ai][7] == 116 else 0) and argv[ai][8] == 61 else 0:
                iv = 0
                k = 9
                if 1 if _rd(argv[ai], k) < 48 or _rd(argv[ai], k) > 57 else 0:
                    _fprintf(stderr, "error: invalid --indent value '%s'\n", argv[ai])
                    return 1
                while 1 if _rd(argv[ai], k) >= 48 and _rd(argv[ai], k) <= 57 else 0:
                    iv = iv * 10 + (_rd(argv[ai], k) - 48)
                    k += 1
                if 1 if _rd(argv[ai], k) != 0 or iv < 1 else 0:
                    _fprintf(stderr, "error: --indent must be >= 1\n")
                    return 1
                opt_indent = iv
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
                        while argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 0:
                            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = _rd(argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)], ((off := off + 1) - 1))
                        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
                        inc_dirs[_i0 if (_i0 := ((n_inc := n_inc + 1) - 1)) >= 0 else _neg(inc_dirs, _i0)] = ds
                elif opt == 85:
                    ns = pool_len
                    while argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 0:
                        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = _rd(argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)], ((off := off + 1) - 1))
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
                    undef_mac(ns)
                else:
                    ns = pool_len
                    while 1 if argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 0 and argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 61 else 0:
                        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = _rd(argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)], ((off := off + 1) - 1))
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
                    val = 1
                    if argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] == 61:
                        off += 1
                        neg = 0
                        if argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] == 45:
                            neg = 1
                            off += 1
                        val = 0
                        while 1 if argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] >= 48 and argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] <= 57 else 0:
                            val = val * 10 + (argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] - 48)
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
        while _rd(argv[arg_mod_idx if arg_mod_idx >= 0 else _neg(argv, arg_mod_idx)], k) != 0:
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = _rd(argv[arg_mod_idx if arg_mod_idx >= 0 else _neg(argv, arg_mod_idx)], ((k := k + 1) - 1))
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
    cur_file = pool_len
    if arg_src_idx >= 0:
        k = 0
        while _rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], k) != 0:
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = _rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], ((k := k + 1) - 1))
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
    elif arg_file_idx >= 0:
        k = 0
        while _rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], k) != 0:
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = _rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], ((k := k + 1) - 1))
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
    elif self_mod >= 0:
        k = self_mod
        while pool[k if k >= 0 else _neg(pool, k)] != 0:
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = pool[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(pool, _i0)]
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 46
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 99
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
    else:
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 60
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 115
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 116
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 100
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 105
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 110
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 62
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
    src_len = 0
    if arg_file_idx >= 0:
        fp = _cast(___fopen_r(_cast(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], 'B')), _I32)
        if fp == 0:
            _fprintf(stderr, "error: cannot open input file\n")
            return 1
        while 1:
            ch = ___fgetc(fp)
            if ch < 0:
                break
            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = ch
        ___fclose(fp)
    else:
        while 1:
            ch = _getchar()
            if ch < 0:
                break
            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = ch
    src_pos = 0
    src_line = 1
    if 1 if (1 if (1 if src_len >= 3 and src[0] == 239 else 0) and src[1] == 187 else 0) and src[2] == 191 else 0:
        src_pos = 3
    if opt_compact:
        opt_strip = 1
        opt_no_asan = 1
        opt_trap = 0
        opt_indent = 1
        out_buf = _cast(_malloc(1024 * 1024, 5069), 'B')
        fn_out_s = _cast(_malloc(512 * 4, 5070), _I32)
        fn_out_e = _cast(_malloc(512 * 4, 5071), _I32)
        fn_live = _cast(_malloc(512 * 4, 5072), _I32)
        cg_from = _cast(_malloc(8192 * 4, 5073), _I32)
        cg_to = _cast(_malloc(8192 * 4, 5074), _I32)
        ci = 0
        while ci < 512:
            fn_out_s[ci] = -1
            fn_out_e[ci] = -1
            fn_live[ci] = 0
            ci += 1
    else:
        if out_mode == 0:
            emit_runtime()
        else:
            _printf("#!/usr/bin/env python3\n")
            _printf("import sys\n")
            _printf("from otcc_rt import *\n")
            _printf("if _ASAN != %d:\n", 0 if opt_no_asan else 1)
            _printf("    raise RuntimeError('otcc_rt.py ASan mode mismatch; rebuild otcc_rt.py with matching --no-asan')\n\n")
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
        if opt_compact:
            compute_fn_live()
            c_uout = 0
            if out_mode == 0:
                c_uout = emit_compact_runtime()
            else:
                _printf("#!/usr/bin/env python3\nimport sys\nfrom otcc_rt import *\n")
                c_uout = 1
            dump_live_obuf()
            if out_mode == 1:
                saved_c = opt_compact
                opt_compact = 0
                _printf("_EXPORTS=frozenset([")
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
                opt_compact = saved_c
            else:
                _printf("if __name__=='__main__':\n")
                if out_mode == 2:
                    if opt_linebuf:
                        _printf(" _linebuf_on()\n")
                    _printf(" _run_main(main,%d)\n", main_nparams)
                else:
                    if c_uout:
                        if opt_linebuf:
                            _printf(" _LINEBUF=1\n")
                        else:
                            _printf(" _LINEBUF=1 if hasattr(sys.stdout,'isatty') and sys.stdout.isatty() else 0\n")
                    _printf(" try:\n")
                    if main_nparams == 2:
                        _printf("  _r=main(len(_ARGV),_ARGV)\n")
                    else:
                        _printf("  _r=main()\n")
                    if c_uout:
                        _printf(" except KeyboardInterrupt:\n  if _LINEBUF==1:_flush_out()\n  sys.exit(130)\n _flush_out()\n")
                    else:
                        _printf(" except KeyboardInterrupt:sys.exit(130)\n")
                    _printf(" if isinstance(_r,int) and _r:sys.exit(_r)\n")
        else:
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
            if out_mode != 1:
                _printf("if __name__ == '__main__':\n")
                if opt_linebuf:
                    _printf("    _linebuf_on()\n")
                _printf("    _run_main(main, %d)\n", main_nparams)
    if opt_compact:
        _free(out_buf, 5208)
        _free(fn_out_s, 5208)
        _free(fn_out_e, 5208)
        _free(fn_live, 5208)
        _free(cg_from, 5208)
        _free(cg_to, 5208)
    _free(src, 5209)
    _free(pool, 5209)
    _free(ebuf, 5209)
    _free(str_buf, 5209)
    _free(loc_name, 5210)
    _free(loc_ptr, 5210)
    _free(loc_bt, 5210)
    _free(loc_arr, 5210)
    _free(loc_esc, 5210)
    _free(glb_name, 5211)
    _free(glb_ptr, 5211)
    _free(glb_bt, 5211)
    _free(glb_arr, 5211)
    _free(glb_file, 5211)
    _free(glb_line, 5211)
    _free(glb_stat, 5211)
    _free(glb_written, 5211)
    _free(fn_name, 5212)
    _free(fn_ret, 5212)
    _free(fn_def, 5212)
    _free(fn_file, 5212)
    _free(fn_line, 5212)
    _free(fn_stat, 5212)
    _free(fn_called, 5213)
    _free(fn_cfile, 5213)
    _free(fn_cline, 5213)
    _free(esc_name, 5213)
    _free(nn_loc_name, 5213)
    _free(mac_name, 5214)
    _free(mac_val, 5214)
    _free(mac_def, 5214)
    _free(pp_active, 5214)
    _free(ext_name, 5215)
    _free(ext_mod, 5215)
    _free(ext_ptr, 5215)
    _free(ext_bt, 5215)
    _free(imp_mod, 5215)
    _free(lmap_py, 5216)
    _free(lmap_c, 5216)
    _free(inc_dirs, 5216)
    _free(eu_calls, 5216)
    _free(eu_mod, 5216)
    _free(eu_read, 5216)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(106,170),(107,171),(108,172),(109,173),(111,174),(113,175),(114,177),(116,180),(117,181),(119,182),(121,183),(123,184),(125,185),(127,186),(129,187),(131,188),(133,189),(135,190),(137,191),(139,192),(141,193),(143,194),(145,195),(147,196),(149,197),(151,198),(153,201),(155,202),(156,203),(158,206),(160,207),(161,208),(163,211),(165,212),(166,213),(167,214),(168,215),(169,216),(171,220),(173,221),(174,222),(175,223),(176,224),(177,225),(179,229),(180,230),(181,231),(182,232),(183,234),(185,235),(187,238),(188,239),(189,240),(192,243),(193,244),(194,245),(196,246),(198,247),(201,250),(202,251),(203,252),(205,253),(207,254),(209,255),(211,256),(214,259),(216,260),(217,261),(218,262),(220,264),(222,268),(223,269),(224,270),(225,271),(226,272),(228,276),(229,277),(230,278),(231,279),(234,280),(235,282),(237,283),(239,286),(240,287),(241,288),(242,289),(243,290),(245,294),(246,295),(247,296),(248,297),(249,298),(251,302),(252,303),(254,304),(256,305),(258,306),(260,307),(262,308),(264,309),(266,310),(268,311),(270,312),(272,313),(274,314),(276,315),(278,316),(280,317),(282,318),(284,319),(286,320),(288,321),(290,322),(292,323),(294,324),(296,330),(297,331),(298,332),(299,333),(301,334),(302,336),(304,339),(306,340),(307,341),(310,343),(311,344),(313,348),(315,349),(316,350),(317,351),(318,352),(320,356),(321,357),(322,358),(323,359),(324,360),(326,364),(327,365),(328,366),(330,369),(332,370),(333,371),(334,372),(335,373),(337,375),(339,379),(341,380),(342,381),(343,382),(345,385),(346,386),(347,387),(348,388),(350,389),(351,391),(353,394),(355,395),(357,396),(358,397),(359,398),(360,399),(361,400),(362,402),(363,403),(365,407),(367,408),(369,409),(370,410),(371,411),(372,412),(373,413),(374,415),(375,416),(377,420),(378,421),(380,422),(382,423),(384,424),(388,425),(390,426),(392,427),(394,428),(396,429),(398,430),(400,431),(402,432),(404,433),(406,434),(408,435),(410,436),(412,437),(414,438),(416,439),(418,440),(420,441),(422,442),(424,443),(427,444),(429,447),(431,448),(433,449),(434,450),(435,451),(436,452),(437,453),(439,456),(441,457),(442,458),(443,459),(445,460),(446,462),(447,463),(448,464),(449,465),(450,466),(452,469),(453,470),(454,471),(455,472),(456,473),(457,474),(458,477),(459,478),(460,479),(461,481),(463,484),(464,485),(465,486),(466,487),(467,488),(468,489),(469,492),(471,493),(473,496),(474,497),(475,498),(476,499),(477,500),(478,501),(480,505),(481,506),(482,507),(483,508),(484,509),(486,511),(488,515),(489,516),(490,517),(491,518),(492,519),(494,520),(495,522),(497,525),(498,526),(499,527),(500,528),(501,529),(502,530),(505,531),(508,532),(511,533),(514,534),(517,535),(518,536),(519,537),(520,538),(522,539),(523,540),(525,542),(526,544),(527,546),(529,549),(530,550),(531,551),(532,552),(534,556),(535,557),(537,558),(539,559),(541,560),(543,563),(544,564),(546,565),(548,568),(549,569),(551,570),(553,571),(555,572),(557,575),(558,576),(560,577),(562,578),(564,581),(566,582),(567,583),(568,584),(570,585),(572,586),(574,587),(576,588),(577,589),(578,590),(579,591),(580,592),(581,594),(582,596),(584,600),(585,601),(586,602),(587,603),(589,604),(590,606),(592,609),(593,610),(594,611),(596,612),(598,615),(600,616),(601,617),(602,618),(603,619),(604,620),(605,622),(606,623),(607,624),(608,625),(610,628),(611,629),(612,630),(615,633),(617,634),(620,637),(622,638),(624,639),(625,640),(626,641),(628,645),(630,646),(631,647),(632,648),(633,649),(634,650),(635,652),(636,653),(637,654),(639,657),(641,658),(642,659),(644,660),(645,661),(649,662),(650,663),(651,664),(652,665),(653,666),(654,667),(655,668),(657,671),(658,672),(659,673),(660,676),(661,678),(662,679),(663,680),(664,681),(665,682),(667,683),(668,685),(670,688),(672,689),(673,690),(674,691),(676,692),(677,693),(678,694),(680,695),(683,696),(686,697),(689,698),(692,699),(695,700),(698,701),(700,704),(702,705),(703,706),(704,707),(705,708),(706,709),(707,710),(708,711),(709,712),(710,713),(711,714),(712,715),(713,716),(714,717),(715,718),(716,719),(717,720),(718,721),(719,722),(720,723),(721,724),(722,725),(723,726),(724,728),(725,729),(727,730),(728,731),(729,732),(730,733),(731,734),(732,735),(733,736),(734,737),(735,739),(736,741),(737,742),(738,743),(739,744),(740,745),(741,747),(742,748),(743,749),(744,750),(745,751),(746,752),(747,753),(748,754),(749,755),(750,756),(751,757),(752,759),(753,760),(754,761),(756,762),(757,765),(758,766),(759,767),(760,768),(762,769),(763,771),(764,772),(765,773),(766,774),(767,775),(768,776),(769,778),(770,779),(771,781),(772,782),(773,783),(774,784),(775,785),(776,786),(777,788),(778,789),(779,792),(780,793),(781,794),(782,795),(783,796),(784,797),(786,798),(787,800),(788,801),(789,802),(790,803),(793,804),(794,805),(796,806),(797,807),(798,809),(799,810),(800,812),(801,813),(802,814),(803,815),(804,816),(806,817),(808,818),(809,819),(811,820),(812,821),(813,822),(814,824),(815,825),(816,826),(817,827),(818,828),(819,829),(820,830),(821,831),(822,833),(823,834),(824,835),(825,836),(826,837),(828,838),(829,839),(830,841),(831,842),(835,843),(838,844),(840,845),(842,846),(846,847),(848,848),(849,849),(850,850),(851,851),(855,852),(858,853),(860,854),(862,855),(863,856),(864,860),(866,863),(867,864),(869,865),(871,866),(873,867),(875,870),(876,871),(878,872),(880,873),(882,874),(884,875),(886,878),(888,879),(889,880),(890,881),(892,882),(893,884),(894,885),(895,886),(896,888),(897,889),(898,890),(899,892),(900,893),(901,894),(902,896),(903,897),(905,898),(906,900),(907,901),(908,902),(909,903),(911,904),(912,906),(914,907),(915,909),(916,912),(917,915),(918,916),(919,917),(920,918),(921,919),(922,920),(923,921),(924,922),(925,923),(926,924),(928,925),(930,928),(931,929),(932,930),(934,931),(935,934),(936,935),(937,936),(938,937),(939,938),(942,939),(943,940),(944,942),(945,943),(946,944),(947,945),(948,947),(949,948),(950,949),(951,950),(952,951),(953,955),(954,956),(955,957),(956,958),(957,959),(958,960),(960,962),(961,963),(962,965),(964,966),(966,967),(967,968),(968,969),(969,970),(970,971),(971,975),(972,976),(973,977),(974,978),(975,979),(976,980),(977,981),(978,982),(980,984),(981,985),(982,987),(983,988),(984,990),(986,991),(987,992),(988,996),(989,997),(990,998),(991,999),(992,1000),(993,1001),(994,1003),(995,1004),(996,1005),(997,1007),(1000,1008),(1003,1009),(1006,1010),(1009,1011),(1012,1012),(1015,1013),(1018,1014),(1021,1015),(1024,1016),(1027,1017),(1030,1018),(1033,1019),(1036,1020),(1039,1021),(1042,1022),(1045,1023),(1048,1024),(1051,1025),(1052,1026),(1053,1027),(1054,1028),(1055,1029),(1056,1030),(1057,1031),(1058,1033),(1059,1034),(1060,1038),(1061,1039),(1063,1040),(1067,1041),(1071,1042),(1075,1043),(1079,1044),(1083,1045),(1087,1046),(1088,1047),(1090,1048),(1094,1049),(1098,1050),(1102,1051),(1106,1052),(1110,1053),(1114,1054),(1118,1055),(1122,1056),(1126,1057),(1130,1058),(1134,1060),(1135,1061),(1137,1064),(1138,1065),(1139,1066),(1140,1067),(1141,1068),(1142,1069),(1143,1070),(1144,1071),(1145,1072),(1146,1074),(1148,1079),(1149,1080),(1151,1081),(1153,1082),(1155,1083),(1157,1086),(1158,1087),(1160,1088),(1162,1089),(1164,1092),(1166,1093),(1167,1094),(1168,1095),(1169,1096),(1170,1097),(1172,1098),(1174,1099),(1176,1100),(1178,1101),(1180,1102),(1181,1104),(1182,1105),(1183,1106),(1184,1107),(1185,1109),(1187,1110),(1189,1111),(1191,1112),(1193,1115),(1195,1116),(1196,1117),(1197,1118),(1198,1119),(1199,1120),(1200,1121),(1202,1125),(1203,1126),(1207,1127),(1211,1128),(1215,1129),(1219,1130),(1222,1131),(1224,1134),(1225,1135),(1227,1136),(1229,1137),(1231,1138),(1233,1139),(1236,1140),(1238,1144),(1239,1145),(1240,1146),(1241,1147),(1243,1148),(1244,1150),(1246,1153),(1247,1154),(1248,1155),(1249,1156),(1251,1157),(1252,1159),(1254,1162),(1256,1163),(1257,1164),(1258,1165),(1259,1166),(1260,1167),(1261,1168),(1263,1171),(1264,1172),(1265,1173),(1266,1174),(1268,1175),(1269,1177),(1271,1180),(1272,1181),(1273,1182),(1275,1183),(1277,1186),(1278,1187),(1279,1188),(1281,1189),(1282,1190),(1284,1191),(1285,1192),(1287,1193),(1289,1196),(1290,1197),(1291,1198),(1293,1199),(1294,1200),(1296,1201),(1298,1204),(1300,1205),(1301,1206),(1302,1207),(1303,1208),(1306,1209),(1307,1210),(1308,1211),(1309,1212),(1310,1213),(1311,1214),(1312,1215),(1313,1216),(1314,1217),(1315,1218),(1318,1219),(1319,1220),(1320,1221),(1322,1222),(1323,1224),(1324,1225),(1325,1226),(1327,1227),(1329,1228),(1330,1230),(1331,1231),(1332,1232),(1333,1233),(1334,1234),(1337,1235),(1338,1237),(1340,1238),(1341,1239),(1342,1240),(1343,1242),(1344,1244),(1345,1245),(1346,1246),(1347,1247),(1348,1249),(1355,1250),(1362,1251),(1363,1252),(1368,1254),(1369,1255),(1371,1256),(1375,1258),(1376,1259),(1377,1260),(1378,1261),(1381,1263),(1382,1264),(1384,1265),(1385,1266),(1386,1267),(1388,1268),(1389,1269),(1390,1270),(1391,1271),(1392,1273),(1393,1274),(1394,1275),(1396,1276),(1397,1277),(1398,1278),(1399,1279),(1400,1282),(1401,1283),(1402,1286),(1403,1287),(1404,1289),(1405,1290),(1406,1291),(1407,1292),(1408,1294),(1409,1295),(1410,1303),(1411,1304),(1412,1305),(1413,1306),(1414,1307),(1415,1308),(1417,1309),(1418,1310),(1420,1312),(1422,1315),(1423,1316),(1424,1317),(1425,1318),(1426,1319),(1427,1320),(1430,1321),(1431,1323),(1432,1324),(1433,1325),(1434,1326),(1436,1327),(1437,1328),(1438,1329),(1439,1330),(1440,1331),(1442,1332),(1444,1333),(1446,1334),(1448,1336),(1450,1339),(1451,1341),(1452,1342),(1453,1343),(1454,1345),(1455,1346),(1456,1347),(1457,1349),(1458,1350),(1460,1353),(1461,1354),(1462,1355),(1463,1356),(1465,1357),(1466,1359),(1468,1363),(1470,1364),(1472,1365),(1474,1366),(1475,1367),(1477,1368),(1479,1369),(1481,1370),(1482,1372),(1483,1373),(1484,1374),(1486,1375),(1487,1376),(1488,1377),(1489,1378),(1490,1379),(1492,1380),(1494,1381),(1496,1383),(1498,1387),(1500,1388),(1502,1389),(1504,1390),(1505,1391),(1506,1392),(1508,1393),(1509,1394),(1510,1395),(1511,1396),(1513,1397),(1515,1398),(1516,1399),(1517,1402),(1519,1405),(1521,1406),(1522,1407),(1523,1408),(1524,1409),(1525,1410),(1526,1411),(1527,1412),(1528,1413),(1529,1414),(1530,1415),(1531,1416),(1534,1417),(1535,1418),(1539,1420),(1540,1421),(1543,1422),(1545,1423),(1546,1425),(1547,1426),(1549,1427),(1550,1428),(1554,1430),(1556,1431),(1558,1433),(1559,1434),(1562,1436),(1563,1437),(1566,1439),(1567,1440),(1571,1442),(1572,1443),(1576,1445),(1577,1446),(1578,1447),(1580,1448),(1581,1449),(1582,1450),(1583,1451),(1584,1452),(1586,1453),(1588,1454),(1590,1456),(1591,1464),(1592,1465),(1595,1467),(1596,1468),(1597,1469),(1599,1470),(1600,1471),(1601,1472),(1605,1473),(1606,1474),(1607,1475),(1611,1476),(1612,1477),(1613,1478),(1614,1479),(1615,1481),(1616,1482),(1618,1483),(1619,1484),(1620,1485),(1621,1486),(1622,1487),(1624,1489),(1626,1492),(1628,1493),(1629,1496),(1630,1497),(1631,1499),(1633,1501),(1634,1502),(1635,1503),(1636,1504),(1639,1505),(1640,1506),(1642,1507),(1643,1508),(1644,1509),(1645,1510),(1646,1511),(1648,1512),(1650,1513),(1651,1514),(1653,1515),(1654,1516),(1656,1517),(1657,1518),(1658,1519),(1659,1520),(1660,1523),(1661,1525),(1662,1527),(1663,1528),(1665,1530),(1667,1532),(1668,1533),(1669,1534),(1670,1535),(1671,1537),(1672,1539),(1673,1540),(1675,1543),(1676,1544),(1677,1545),(1678,1546),(1680,1547),(1681,1549),(1683,1552),(1685,1553),(1686,1554),(1687,1555),(1688,1556),(1689,1557),(1690,1558),(1691,1559),(1692,1560),(1693,1561),(1694,1562),(1695,1563),(1696,1564),(1698,1566),(1699,1567),(1700,1568),(1701,1569),(1702,1571),(1703,1572),(1704,1574),(1705,1576),(1706,1577),(1707,1578),(1708,1579),(1709,1580),(1710,1581),(1711,1582),(1712,1583),(1713,1584),(1714,1585),(1715,1586),(1717,1589),(1718,1590),(1720,1591),(1722,1592),(1724,1593),(1726,1594),(1728,1595),(1730,1596),(1731,1597),(1732,1598),(1734,1599),(1735,1601),(1737,1604),(1738,1605),(1739,1606),(1741,1607),(1742,1608),(1744,1609),(1745,1610),(1747,1611),(1749,1614),(1750,1615),(1752,1616),(1754,1617),(1756,1618),(1758,1619),(1760,1620),(1762,1621),(1764,1622),(1766,1623),(1768,1624),(1770,1625),(1772,1626),(1774,1627),(1776,1628),(1778,1629),(1780,1630),(1782,1635),(1784,1636),(1785,1637),(1786,1638),(1789,1639),(1790,1640),(1791,1641),(1792,1642),(1793,1643),(1794,1644),(1795,1645),(1796,1646),(1797,1647),(1798,1648),(1799,1650),(1800,1651),(1801,1652),(1802,1653),(1803,1654),(1804,1655),(1805,1656),(1806,1657),(1807,1658),(1808,1659),(1809,1660),(1810,1661),(1811,1663),(1812,1664),(1813,1665),(1814,1666),(1815,1667),(1816,1668),(1817,1669),(1818,1670),(1819,1671),(1820,1672),(1821,1673),(1822,1674),(1823,1675),(1824,1676),(1825,1677),(1826,1678),(1827,1679),(1828,1680),(1829,1681),(1830,1682),(1832,1683),(1833,1684),(1835,1686),(1836,1687),(1837,1688),(1838,1689),(1839,1691),(1840,1692),(1841,1693),(1842,1694),(1843,1695),(1844,1696),(1845,1697),(1846,1698),(1847,1700),(1848,1701),(1849,1702),(1850,1703),(1851,1704),(1852,1705),(1853,1706),(1854,1708),(1855,1709),(1856,1710),(1857,1713),(1858,1714),(1859,1715),(1860,1716),(1861,1717),(1862,1718),(1863,1719),(1864,1720),(1865,1721),(1866,1722),(1867,1723),(1868,1724),(1869,1725),(1870,1726),(1872,1727),(1873,1728),(1874,1729),(1875,1730),(1876,1731),(1877,1732),(1878,1733),(1879,1734),(1880,1735),(1883,1736),(1884,1739),(1885,1740),(1886,1741),(1887,1742),(1890,1743),(1891,1746),(1892,1747),(1893,1748),(1894,1749),(1895,1750),(1896,1751),(1897,1752),(1898,1754),(1899,1755),(1900,1756),(1901,1757),(1902,1759),(1903,1760),(1904,1761),(1905,1762),(1906,1763),(1907,1765),(1909,1767),(1910,1768),(1911,1769),(1912,1770),(1913,1771),(1914,1772),(1915,1773),(1916,1774),(1917,1775),(1918,1776),(1919,1777),(1920,1778),(1921,1779),(1922,1780),(1923,1781),(1924,1782),(1925,1783),(1926,1784),(1927,1785),(1928,1787),(1929,1788),(1930,1789),(1931,1790),(1933,1792),(1934,1794),(1935,1795),(1936,1796),(1937,1797),(1940,1798),(1941,1799),(1942,1801),(1943,1802),(1946,1803),(1947,1805),(1948,1806),(1949,1807),(1950,1808),(1951,1809),(1952,1810),(1953,1811),(1954,1812),(1955,1813),(1956,1814),(1957,1815),(1958,1819),(1959,1820),(1960,1821),(1961,1822),(1962,1823),(1963,1824),(1964,1825),(1965,1826),(1966,1827),(1967,1828),(1968,1829),(1969,1830),(1972,1831),(1974,1832),(1975,1833),(1976,1834),(1978,1835),(1979,1836),(1980,1837),(1982,1838),(1983,1839),(1986,1840),(1987,1841),(1990,1842),(1992,1844),(1994,1845),(1995,1846),(1996,1847),(1997,1848),(2000,1849),(2001,1850),(2004,1851),(2005,1853),(2006,1854),(2007,1855),(2008,1856),(2009,1857),(2010,1858),(2011,1859),(2012,1860),(2013,1864),(2014,1865),(2015,1866),(2016,1867),(2017,1868),(2018,1869),(2019,1870),(2020,1871),(2021,1872),(2022,1873),(2023,1874),(2024,1875),(2025,1876),(2026,1878),(2027,1879),(2028,1880),(2029,1881),(2030,1882),(2031,1883),(2032,1884),(2034,1885),(2035,1886),(2037,1887),(2040,1888),(2042,1889),(2043,1890),(2044,1891),(2045,1892),(2046,1893),(2047,1894),(2048,1895),(2049,1896),(2050,1897),(2051,1899),(2052,1900),(2053,1901),(2054,1902),(2055,1903),(2056,1904),(2057,1905),(2058,1906),(2059,1907),(2060,1908),(2061,1909),(2062,1910),(2063,1911),(2064,1912),(2066,1913),(2067,1914),(2069,1916),(2070,1917),(2071,1918),(2072,1919),(2073,1920),(2074,1921),(2075,1922),(2076,1923),(2077,1924),(2078,1926),(2080,1928),(2081,1929),(2082,1930),(2084,1931),(2085,1932),(2087,1935),(2088,1936),(2089,1937),(2090,1938),(2091,1940),(2092,1941),(2093,1943),(2094,1944),(2095,1945),(2096,1946),(2097,1947),(2098,1948),(2099,1949),(2100,1953),(2101,1954),(2102,1955),(2103,1956),(2104,1957),(2105,1958),(2109,1960),(2110,1962),(2111,1963),(2112,1964),(2113,1965),(2114,1966),(2115,1967),(2116,1968),(2118,1969),(2121,1970),(2122,1971),(2123,1972),(2124,1973),(2125,1974),(2126,1977),(2127,1978),(2128,1979),(2129,1980),(2130,1981),(2131,1982),(2133,1985),(2135,1986),(2136,1987),(2137,1988),(2138,1989),(2139,1990),(2140,1991),(2141,1992),(2142,1993),(2143,1994),(2144,1995),(2145,1996),(2146,1997),(2147,1998),(2148,1999),(2153,2000),(2154,2001),(2157,2002),(2159,2004),(2160,2005),(2161,2006),(2162,2007),(2163,2008),(2164,2009),(2165,2010),(2166,2011),(2167,2012),(2168,2013),(2169,2014),(2170,2015),(2172,2018),(2173,2019),(2174,2020),(2175,2021),(2176,2022),(2177,2023),(2178,2025),(2179,2026),(2180,2027),(2181,2028),(2182,2029),(2183,2030),(2184,2031),(2185,2032),(2186,2033),(2187,2034),(2188,2036),(2189,2037),(2190,2038),(2191,2039),(2192,2040),(2193,2041),(2194,2042),(2195,2043),(2196,2044),(2201,2045),(2202,2046),(2203,2047),(2204,2048),(2205,2049),(2206,2050),(2207,2051),(2208,2052),(2209,2053),(2210,2054),(2212,2055),(2213,2056),(2214,2057),(2216,2059),(2217,2060),(2218,2062),(2219,2063),(2220,2064),(2221,2065),(2222,2066),(2223,2067),(2224,2069),(2225,2070),(2227,2071),(2231,2072),(2232,2073),(2238,2074),(2242,2075),(2243,2076),(2246,2077),(2250,2078),(2251,2079),(2258,2080),(2262,2081),(2263,2082),(2267,2083),(2271,2084),(2272,2085),(2276,2086),(2281,2088),(2282,2089),(2286,2091),(2287,2092),(2288,2093),(2289,2094),(2290,2096),(2291,2097),(2292,2098),(2293,2099),(2294,2101),(2295,2102),(2296,2103),(2297,2104),(2298,2105),(2299,2106),(2300,2107),(2301,2108),(2302,2109),(2303,2110),(2304,2111),(2305,2112),(2306,2113),(2308,2114),(2309,2115),(2310,2116),(2311,2117),(2312,2118),(2314,2119),(2315,2120),(2316,2121),(2317,2122),(2318,2124),(2319,2125),(2320,2126),(2321,2127),(2322,2128),(2323,2129),(2324,2130),(2325,2131),(2326,2133),(2327,2134),(2328,2135),(2329,2136),(2330,2137),(2331,2138),(2332,2140),(2333,2141),(2334,2142),(2335,2144),(2336,2145),(2337,2146),(2338,2147),(2339,2148),(2340,2149),(2341,2150),(2342,2151),(2347,2152),(2348,2153),(2349,2154),(2354,2155),(2356,2157),(2358,2158),(2359,2160),(2360,2161),(2361,2162),(2362,2163),(2363,2164),(2364,2165),(2365,2166),(2366,2168),(2367,2169),(2368,2170),(2369,2172),(2370,2173),(2371,2174),(2372,2175),(2373,2176),(2374,2177),(2375,2178),(2376,2179),(2377,2180),(2378,2181),(2379,2182),(2380,2183),(2381,2184),(2382,2185),(2383,2186),(2384,2187),(2385,2188),(2386,2190),(2387,2191),(2388,2192),(2389,2193),(2390,2194),(2391,2195),(2392,2196),(2393,2197),(2398,2198),(2400,2200),(2402,2201),(2403,2203),(2404,2204),(2405,2205),(2406,2206),(2407,2207),(2408,2208),(2409,2209),(2410,2211),(2411,2212),(2412,2213),(2413,2214),(2414,2215),(2415,2216),(2416,2217),(2417,2218),(2420,2219),(2421,2220),(2422,2221),(2423,2222),(2424,2223),(2425,2224),(2426,2225),(2427,2226),(2428,2228),(2429,2229),(2430,2230),(2431,2231),(2432,2232),(2433,2233),(2434,2234),(2435,2235),(2436,2236),(2437,2237),(2438,2238),(2439,2239),(2440,2240),(2441,2241),(2444,2242),(2445,2243),(2449,2244),(2450,2245),(2451,2246),(2452,2247),(2453,2248),(2454,2249),(2455,2250),(2457,2251),(2458,2252),(2461,2253),(2462,2254),(2465,2256),(2466,2257),(2467,2258),(2468,2259),(2469,2260),(2472,2261),(2473,2262),(2474,2264),(2475,2265),(2476,2266),(2477,2267),(2478,2268),(2479,2269),(2480,2270),(2481,2271),(2482,2273),(2484,2276),(2486,2277),(2487,2278),(2488,2279),(2489,2280),(2490,2281),(2491,2282),(2492,2283),(2493,2284),(2494,2285),(2495,2286),(2496,2287),(2497,2288),(2498,2289),(2499,2290),(2500,2291),(2501,2292),(2502,2293),(2505,2294),(2508,2295),(2509,2296),(2510,2297),(2511,2298),(2515,2299),(2516,2300),(2517,2301),(2520,2302),(2521,2303),(2527,2304),(2528,2305),(2530,2306),(2536,2307),(2537,2308),(2538,2309),(2540,2310),(2542,2312),(2543,2313),(2549,2314),(2550,2315),(2552,2316),(2558,2317),(2559,2318),(2560,2319),(2561,2321),(2562,2322),(2563,2323),(2564,2324),(2565,2325),(2566,2326),(2567,2327),(2568,2329),(2569,2330),(2570,2331),(2571,2332),(2572,2333),(2573,2334),(2575,2337),(2577,2338),(2578,2339),(2579,2340),(2580,2341),(2581,2342),(2582,2343),(2583,2344),(2584,2345),(2585,2346),(2586,2347),(2587,2348),(2588,2349),(2589,2350),(2590,2351),(2591,2352),(2592,2353),(2593,2354),(2594,2355),(2595,2356),(2597,2357),(2601,2358),(2602,2359),(2603,2360),(2604,2361),(2605,2362),(2606,2363),(2607,2364),(2608,2365),(2610,2367),(2611,2368),(2614,2369),(2617,2370),(2618,2371),(2621,2372),(2622,2373),(2626,2374),(2627,2375),(2628,2376),(2629,2377),(2630,2378),(2631,2379),(2632,2380),(2633,2381),(2634,2384),(2635,2385),(2636,2386),(2637,2387),(2638,2388),(2639,2389),(2641,2392),(2643,2393),(2644,2394),(2645,2395),(2646,2396),(2647,2397),(2648,2398),(2649,2399),(2650,2400),(2651,2401),(2652,2402),(2653,2403),(2654,2404),(2655,2405),(2656,2406),(2659,2407),(2660,2408),(2661,2409),(2662,2410),(2664,2411),(2665,2412),(2666,2413),(2668,2415),(2669,2416),(2672,2417),(2673,2418),(2676,2419),(2677,2420),(2678,2421),(2682,2422),(2683,2424),(2684,2425),(2685,2426),(2686,2427),(2687,2428),(2688,2429),(2689,2431),(2690,2432),(2691,2433),(2692,2434),(2693,2435),(2694,2436),(2696,2439),(2698,2440),(2699,2441),(2700,2442),(2701,2443),(2702,2444),(2703,2445),(2704,2446),(2705,2447),(2706,2448),(2707,2449),(2708,2450),(2709,2451),(2710,2452),(2711,2453),(2712,2454),(2713,2456),(2714,2457),(2715,2458),(2717,2459),(2719,2460),(2722,2461),(2723,2462),(2724,2463),(2725,2464),(2726,2465),(2727,2466),(2728,2467),(2729,2468),(2730,2470),(2731,2471),(2732,2472),(2733,2473),(2734,2474),(2737,2475),(2739,2478),(2741,2479),(2742,2480),(2743,2481),(2744,2482),(2745,2483),(2746,2484),(2747,2485),(2748,2486),(2749,2487),(2750,2488),(2751,2489),(2752,2490),(2753,2491),(2754,2492),(2755,2493),(2756,2495),(2757,2496),(2758,2497),(2761,2498),(2762,2499),(2763,2500),(2764,2501),(2765,2502),(2766,2503),(2767,2504),(2768,2505),(2769,2507),(2770,2508),(2771,2509),(2772,2510),(2773,2511),(2776,2512),(2778,2515),(2780,2516),(2781,2517),(2782,2518),(2783,2519),(2784,2520),(2785,2521),(2786,2522),(2787,2523),(2788,2524),(2789,2525),(2790,2526),(2791,2527),(2792,2528),(2793,2529),(2794,2530),(2800,2531),(2801,2532),(2802,2533),(2808,2534),(2809,2535),(2810,2536),(2811,2537),(2812,2538),(2813,2539),(2814,2540),(2815,2541),(2816,2542),(2817,2544),(2818,2545),(2819,2546),(2820,2547),(2821,2548),(2822,2549),(2824,2552),(2826,2553),(2827,2554),(2828,2555),(2829,2556),(2830,2557),(2831,2558),(2832,2559),(2833,2560),(2834,2561),(2835,2562),(2836,2563),(2837,2564),(2838,2565),(2839,2566),(2840,2567),(2846,2568),(2847,2569),(2848,2570),(2854,2571),(2855,2572),(2856,2573),(2857,2574),(2858,2575),(2859,2576),(2860,2577),(2861,2578),(2862,2579),(2863,2581),(2864,2582),(2865,2583),(2866,2584),(2867,2585),(2868,2586),(2870,2589),(2872,2590),(2873,2591),(2874,2592),(2875,2593),(2876,2594),(2877,2595),(2878,2596),(2879,2597),(2880,2598),(2881,2599),(2882,2600),(2883,2601),(2884,2602),(2885,2603),(2886,2604),(2892,2605),(2893,2606),(2894,2607),(2900,2608),(2901,2609),(2902,2610),(2903,2611),(2904,2612),(2905,2613),(2906,2614),(2907,2615),(2908,2616),(2909,2618),(2910,2619),(2911,2620),(2912,2621),(2913,2622),(2914,2623),(2916,2626),(2918,2627),(2919,2628),(2920,2629),(2921,2630),(2922,2631),(2923,2632),(2924,2633),(2925,2634),(2926,2635),(2927,2636),(2928,2637),(2929,2638),(2930,2639),(2931,2640),(2932,2641),(2933,2642),(2934,2643),(2935,2644),(2936,2645),(2937,2646),(2938,2647),(2939,2648),(2940,2649),(2941,2650),(2942,2651),(2943,2652),(2944,2654),(2945,2655),(2946,2656),(2947,2657),(2948,2658),(2949,2659),(2951,2662),(2953,2663),(2954,2664),(2955,2665),(2956,2666),(2957,2667),(2958,2668),(2959,2669),(2960,2670),(2961,2671),(2962,2672),(2963,2673),(2964,2674),(2965,2675),(2966,2676),(2967,2677),(2968,2678),(2969,2679),(2970,2680),(2971,2681),(2972,2682),(2973,2683),(2974,2684),(2975,2685),(2976,2686),(2977,2687),(2978,2688),(2979,2690),(2980,2691),(2981,2692),(2982,2693),(2983,2694),(2984,2695),(2986,2698),(2988,2699),(2989,2700),(2990,2701),(2991,2702),(2992,2703),(2993,2704),(2994,2705),(2995,2706),(2996,2707),(2997,2708),(2998,2709),(2999,2710),(3000,2711),(3001,2712),(3002,2713),(3003,2714),(3004,2715),(3005,2716),(3006,2717),(3007,2718),(3008,2719),(3009,2720),(3010,2721),(3011,2722),(3012,2723),(3013,2724),(3014,2725),(3015,2726),(3016,2727),(3017,2728),(3018,2729),(3019,2730),(3020,2731),(3021,2732),(3022,2733),(3023,2735),(3024,2736),(3025,2737),(3026,2738),(3027,2739),(3028,2740),(3030,2743),(3032,2744),(3033,2745),(3034,2746),(3035,2747),(3036,2748),(3037,2749),(3038,2750),(3039,2751),(3040,2752),(3041,2753),(3042,2754),(3043,2755),(3044,2756),(3045,2757),(3046,2758),(3047,2759),(3048,2760),(3049,2761),(3050,2762),(3051,2763),(3052,2764),(3053,2765),(3054,2766),(3055,2767),(3056,2768),(3057,2770),(3058,2771),(3059,2772),(3060,2773),(3061,2774),(3062,2776),(3063,2777),(3064,2778),(3065,2779),(3066,2780),(3067,2781),(3068,2784),(3069,2785),(3070,2786),(3071,2787),(3072,2788),(3073,2789),(3074,2790),(3075,2791),(3076,2792),(3077,2794),(3079,2795),(3080,2796),(3081,2797),(3082,2798),(3083,2799),(3084,2800),(3085,2801),(3086,2802),(3087,2803),(3088,2804),(3089,2805),(3090,2806),(3091,2807),(3097,2808),(3098,2809),(3099,2810),(3102,2811),(3105,2812),(3107,2813),(3108,2814),(3111,2815),(3114,2816),(3116,2817),(3117,2818),(3120,2819),(3123,2820),(3125,2821),(3126,2822),(3129,2823),(3135,2824),(3137,2825),(3138,2826),(3144,2827),(3145,2828),(3146,2829),(3148,2830),(3154,2832),(3159,2835),(3160,2836),(3162,2837),(3168,2839),(3172,2842),(3174,2844),(3175,2845),(3176,2846),(3177,2847),(3178,2848),(3179,2849),(3180,2850),(3181,2851),(3183,2852),(3184,2853),(3185,2854),(3186,2855),(3189,2856),(3190,2857),(3195,2859),(3196,2861),(3197,2862),(3200,2863),(3203,2864),(3205,2865),(3206,2866),(3209,2867),(3212,2868),(3214,2869),(3215,2870),(3218,2871),(3221,2872),(3223,2873),(3224,2874),(3227,2875),(3233,2876),(3235,2877),(3236,2878),(3242,2879),(3243,2880),(3244,2881),(3246,2882),(3252,2884),(3256,2887),(3257,2888),(3259,2889),(3265,2891),(3268,2894),(3269,2896),(3270,2897),(3271,2898),(3272,2899),(3273,2900),(3274,2901),(3275,2902),(3276,2903),(3277,2907),(3278,2908),(3279,2909),(3280,2910),(3281,2911),(3282,2912),(3284,2913),(3286,2914),(3287,2916),(3289,2917),(3290,2918),(3291,2919),(3292,2920),(3293,2921),(3294,2922),(3295,2923),(3296,2924),(3297,2925),(3298,2926),(3299,2927),(3301,2928),(3302,2929),(3304,2930),(3305,2931),(3306,2932),(3307,2933),(3308,2934),(3309,2935),(3310,2936),(3311,2937),(3312,2942),(3313,2943),(3314,2944),(3315,2945),(3316,2946),(3317,2948),(3319,2951),(3320,2952),(3322,2956),(3324,2957),(3325,2958),(3326,2959),(3327,2960),(3328,2961),(3329,2962),(3330,2963),(3331,2964),(3332,2965),(3333,2966),(3334,2967),(3335,2968),(3340,2969),(3341,2970),(3343,2971),(3344,2973),(3345,2974),(3346,2975),(3347,2976),(3348,2977),(3349,2979),(3350,2980),(3351,2981),(3352,2982),(3353,2983),(3354,2984),(3355,2987),(3356,2988),(3357,2989),(3358,2990),(3359,2991),(3360,2992),(3361,2993),(3362,2994),(3364,2995),(3365,2996),(3366,2997),(3367,2998),(3369,2999),(3372,3000),(3374,3002),(3377,3003),(3378,3005),(3379,3010),(3380,3011),(3381,3012),(3382,3013),(3383,3014),(3384,3015),(3385,3016),(3386,3017),(3387,3018),(3388,3020),(3389,3021),(3390,3022),(3391,3023),(3393,3024),(3394,3025),(3395,3026),(3396,3027),(3397,3028),(3402,3029),(3403,3030),(3406,3031),(3407,3032),(3411,3034),(3413,3037),(3414,3038),(3423,3039),(3425,3041),(3426,3042),(3435,3043),(3437,3045),(3438,3046),(3447,3047),(3449,3049),(3450,3050),(3454,3051),(3460,3052),(3462,3054),(3463,3055),(3470,3057),(3471,3058),(3480,3059),(3483,3062),(3492,3063),(3494,3065),(3495,3069),(3496,3070),(3497,3071),(3498,3072),(3499,3073),(3500,3074),(3502,3075),(3504,3076),(3505,3078),(3507,3079),(3508,3080),(3509,3081),(3510,3082),(3511,3083),(3512,3084),(3513,3085),(3514,3086),(3515,3087),(3516,3088),(3517,3089),(3518,3090),(3519,3091),(3520,3092),(3521,3093),(3522,3094),(3523,3095),(3524,3096),(3525,3097),(3526,3098),(3527,3099),(3529,3101),(3530,3102),(3531,3103),(3532,3104),(3533,3105),(3535,3108),(3536,3110),(3537,3111),(3538,3112),(3539,3117),(3540,3118),(3541,3119),(3542,3120),(3543,3121),(3544,3124),(3545,3125),(3547,3129),(3549,3130),(3550,3131),(3551,3132),(3552,3133),(3553,3134),(3558,3135),(3560,3136),(3561,3137),(3562,3138),(3563,3139),(3564,3140),(3565,3141),(3567,3142),(3568,3143),(3569,3144),(3570,3145),(3571,3147),(3572,3148),(3573,3149),(3574,3150),(3575,3151),(3576,3152),(3577,3153),(3578,3154),(3581,3155),(3582,3156),(3583,3157),(3584,3158),(3585,3159),(3587,3161),(3588,3163),(3589,3164),(3590,3165),(3591,3166),(3592,3167),(3593,3168),(3594,3169),(3595,3170),(3596,3171),(3597,3172),(3602,3173),(3603,3174),(3604,3175),(3605,3176),(3606,3177),(3608,3179),(3609,3181),(3611,3183),(3612,3184),(3613,3185),(3614,3186),(3615,3187),(3616,3188),(3618,3190),(3619,3192),(3620,3194),(3621,3195),(3622,3196),(3623,3197),(3624,3198),(3625,3199),(3626,3200),(3627,3201),(3628,3202),(3629,3203),(3630,3204),(3631,3205),(3632,3206),(3633,3207),(3634,3208),(3635,3209),(3636,3210),(3637,3211),(3638,3212),(3639,3213),(3640,3214),(3641,3215),(3643,3217),(3644,3218),(3645,3219),(3647,3222),(3648,3223),(3649,3225),(3650,3226),(3653,3227),(3654,3229),(3656,3232),(3658,3233),(3659,3234),(3660,3235),(3661,3236),(3662,3237),(3665,3238),(3668,3239),(3669,3240),(3670,3242),(3671,3243),(3672,3244),(3673,3245),(3674,3247),(3675,3248),(3677,3251),(3679,3252),(3681,3253),(3683,3254),(3684,3255),(3685,3256),(3686,3257),(3687,3258),(3690,3259),(3691,3260),(3692,3261),(3694,3262),(3695,3264),(3696,3265),(3697,3266),(3699,3267),(3701,3268),(3702,3270),(3703,3271),(3704,3272),(3705,3273),(3706,3274),(3709,3275),(3710,3277),(3712,3278),(3713,3280),(3717,3281),(3721,3282),(3722,3283),(3723,3284),(3724,3285),(3725,3287),(3726,3288),(3727,3289),(3728,3290),(3730,3291),(3731,3293),(3732,3295),(3734,3298),(3735,3299),(3736,3300),(3737,3301),(3738,3302),(3739,3303),(3740,3304),(3741,3305),(3745,3307),(3746,3308),(3749,3309),(3751,3310),(3752,3312),(3753,3313),(3755,3314),(3756,3315),(3760,3317),(3762,3318),(3763,3320),(3765,3321),(3767,3322),(3768,3324),(3769,3326),(3771,3327),(3772,3328),(3773,3329),(3774,3330),(3775,3331),(3776,3332),(3780,3334),(3781,3335),(3784,3336),(3786,3337),(3787,3339),(3788,3340),(3790,3341),(3791,3342),(3795,3344),(3797,3345),(3798,3347),(3800,3348),(3802,3349),(3804,3350),(3806,3351),(3807,3353),(3809,3356),(3811,3357),(3812,3358),(3813,3359),(3814,3360),(3815,3361),(3816,3362),(3819,3363),(3820,3364),(3824,3366),(3825,3367),(3828,3368),(3830,3369),(3831,3371),(3832,3372),(3834,3373),(3835,3374),(3839,3376),(3841,3377),(3844,3379),(3845,3381),(3849,3383),(3850,3384),(3851,3385),(3855,3386),(3856,3387),(3857,3388),(3858,3389),(3860,3390),(3861,3391),(3862,3392),(3864,3393),(3865,3394),(3866,3395),(3867,3396),(3869,3397),(3871,3400),(3873,3402),(3874,3403),(3875,3404),(3877,3405),(3878,3406),(3879,3407),(3880,3408),(3881,3409),(3883,3410),(3884,3411),(3886,3412),(3887,3413),(3888,3414),(3889,3415),(3890,3416),(3892,3417),(3894,3418),(3896,3419),(3898,3422),(3901,3424),(3904,3426),(3906,3429),(3908,3430),(3909,3431),(3910,3432),(3911,3433),(3912,3434),(3913,3435),(3914,3436),(3917,3437),(3918,3438),(3922,3440),(3923,3441),(3926,3442),(3928,3443),(3929,3445),(3930,3446),(3932,3447),(3933,3448),(3937,3450),(3939,3451),(3940,3453),(3946,3454),(3952,3455),(3956,3456),(3957,3457),(3958,3458),(3960,3459),(3961,3460),(3962,3461),(3963,3462),(3964,3463),(3966,3464),(3967,3465),(3968,3466),(3969,3467),(3970,3469),(3971,3470),(3972,3472),(3973,3478),(3974,3479),(3975,3480),(3976,3481),(3977,3483),(3978,3484),(3979,3485),(3980,3486),(3981,3487),(3982,3488),(3984,3489),(3985,3491),(3986,3492),(3987,3493),(3988,3494),(3989,3495),(3990,3496),(3992,3497),(3993,3498),(3995,3499),(3996,3500),(3998,3501),(3999,3503),(4002,3504),(4003,3506),(4005,3509),(4006,3511),(4009,3512),(4010,3514),(4011,3516),(4013,3519),(4014,3520),(4015,3521),(4016,3522),(4017,3523),(4018,3524),(4019,3525),(4020,3526),(4022,3528),(4024,3532),(4026,3533),(4027,3534),(4028,3535),(4031,3536),(4034,3537),(4035,3539),(4036,3540),(4037,3541),(4038,3542),(4039,3543),(4040,3544),(4041,3545),(4042,3546),(4043,3547),(4044,3548),(4046,3549),(4047,3550),(4048,3551),(4049,3552),(4050,3553),(4051,3554),(4052,3555),(4053,3556),(4054,3557),(4055,3558),(4056,3559),(4057,3560),(4058,3561),(4059,3562),(4060,3563),(4061,3564),(4062,3565),(4063,3566),(4065,3567),(4066,3568),(4067,3569),(4068,3570),(4070,3572),(4071,3573),(4073,3574),(4074,3575),(4075,3576),(4076,3577),(4077,3580),(4078,3583),(4079,3584),(4080,3585),(4081,3586),(4082,3587),(4083,3588),(4084,3589),(4085,3590),(4086,3591),(4087,3592),(4089,3593),(4090,3594),(4091,3595),(4093,3596),(4094,3597),(4095,3598),(4096,3599),(4097,3600),(4098,3601),(4099,3602),(4100,3605),(4101,3606),(4102,3607),(4103,3608),(4104,3609),(4105,3612),(4106,3613),(4109,3614),(4112,3615),(4114,3616),(4115,3617),(4116,3618),(4119,3619),(4120,3620),(4121,3621),(4122,3622),(4123,3623),(4126,3625),(4128,3627),(4130,3628),(4131,3629),(4135,3630),(4138,3631),(4139,3632),(4142,3633),(4147,3634),(4148,3636),(4152,3637),(4156,3638),(4160,3639),(4163,3640),(4164,3641),(4167,3642),(4172,3643),(4173,3645),(4177,3646),(4178,3647),(4179,3648),(4180,3649),(4184,3650),(4185,3651),(4186,3652),(4188,3653),(4189,3654),(4190,3655),(4194,3656),(4195,3657),(4196,3658),(4200,3659),(4204,3660),(4209,3661),(4211,3662),(4212,3664),(4216,3665),(4217,3666),(4218,3667),(4220,3668),(4222,3669),(4223,3670),(4225,3671),(4227,3674),(4228,3675),(4230,3676),(4231,3677),(4232,3678),(4233,3679),(4234,3680),(4235,3681),(4236,3682),(4239,3683),(4241,3685),(4244,3686),(4245,3687),(4246,3688),(4249,3689),(4250,3691),(4252,3692),(4253,3693),(4255,3694),(4256,3695),(4257,3696),(4258,3697),(4259,3698),(4260,3699),(4261,3700),(4262,3701),(4263,3703),(4266,3704),(4269,3705),(4271,3707),(4272,3708),(4273,3709),(4274,3710),(4275,3711),(4276,3712),(4277,3713),(4278,3714),(4279,3715),(4281,3717),(4282,3720),(4283,3721),(4284,3722),(4285,3723),(4286,3724),(4287,3725),(4288,3726),(4289,3728),(4290,3731),(4291,3732),(4292,3733),(4293,3734),(4294,3735),(4295,3736),(4296,3738),(4297,3740),(4298,3743),(4299,3744),(4300,3745),(4301,3746),(4302,3747),(4303,3748),(4304,3749),(4305,3750),(4306,3751),(4307,3752),(4308,3753),(4310,3754),(4312,3755),(4313,3757),(4314,3759),(4315,3760),(4316,3761),(4317,3762),(4318,3763),(4319,3764),(4323,3765),(4324,3766),(4326,3767),(4327,3768),(4328,3769),(4332,3770),(4333,3771),(4334,3772),(4338,3773),(4339,3774),(4340,3775),(4342,3776),(4343,3778),(4344,3779),(4345,3780),(4346,3781),(4347,3782),(4348,3783),(4349,3784),(4350,3785),(4355,3786),(4357,3787),(4358,3788),(4359,3789),(4360,3790),(4361,3791),(4362,3792),(4363,3793),(4368,3794),(4370,3795),(4371,3796),(4372,3797),(4373,3798),(4374,3799),(4375,3800),(4376,3801),(4379,3802),(4381,3804),(4382,3805),(4384,3806),(4385,3807),(4386,3808),(4387,3809),(4388,3810),(4389,3811),(4390,3812),(4391,3813),(4392,3814),(4393,3815),(4394,3816),(4395,3817),(4398,3818),(4401,3820),(4403,3822),(4404,3823),(4406,3824),(4407,3825),(4408,3826),(4409,3827),(4410,3828),(4411,3830),(4412,3831),(4413,3832),(4414,3833),(4415,3834),(4416,3835),(4417,3836),(4418,3837),(4423,3838),(4425,3839),(4426,3840),(4427,3841),(4428,3842),(4429,3843),(4430,3844),(4431,3845),(4436,3846),(4438,3847),(4440,3849),(4441,3850),(4442,3851),(4443,3852),(4444,3853),(4445,3854),(4448,3855),(4451,3857),(4453,3859),(4454,3860),(4456,3861),(4457,3862),(4458,3863),(4459,3864),(4460,3865),(4461,3866),(4462,3868),(4463,3869),(4464,3870),(4465,3873),(4466,3874),(4467,3875),(4468,3876),(4469,3877),(4470,3878),(4471,3879),(4474,3881),(4475,3882),(4476,3883),(4477,3884),(4478,3885),(4479,3887),(4480,3888),(4481,3891),(4482,3892),(4483,3893),(4484,3894),(4485,3895),(4486,3896),(4488,3897),(4489,3900),(4490,3901),(4491,3902),(4492,3903),(4493,3904),(4494,3905),(4496,3906),(4497,3909),(4498,3910),(4499,3911),(4500,3912),(4501,3913),(4502,3914),(4504,3918),(4505,3919),(4506,3920),(4507,3921),(4508,3922),(4509,3923),(4510,3924),(4511,3925),(4513,3926),(4514,3928),(4515,3929),(4516,3930),(4517,3931),(4518,3932),(4520,3934),(4521,3936),(4522,3938),(4523,3940),(4526,3943),(4528,3944),(4529,3945),(4530,3946),(4531,3947),(4532,3948),(4534,3949),(4536,3950),(4537,3952),(4538,3953),(4539,3954),(4540,3955),(4541,3956),(4542,3957),(4543,3958),(4544,3960),(4545,3961),(4546,3962),(4551,3963),(4553,3964),(4554,3965),(4555,3967),(4556,3968),(4557,3969),(4558,3970),(4559,3971),(4560,3972),(4561,3973),(4562,3974),(4563,3975),(4564,3976),(4566,3977),(4567,3978),(4572,3979),(4573,3980),(4574,3981),(4575,3982),(4576,3983),(4577,3984),(4578,3985),(4579,3987),(4582,3988),(4583,3991),(4584,3994),(4585,3995),(4586,3996),(4587,3997),(4588,3998),(4589,3999),(4590,4000),(4591,4001),(4592,4002),(4593,4003),(4594,4004),(4595,4005),(4596,4006),(4599,4007),(4601,4009),(4602,4011),(4603,4012),(4604,4013),(4605,4014),(4606,4017),(4607,4018),(4608,4019),(4610,4020),(4612,4021),(4613,4022),(4617,4023),(4620,4024),(4621,4025),(4622,4026),(4623,4027),(4624,4028),(4625,4029),(4626,4030),(4627,4031),(4629,4032),(4630,4033),(4631,4034),(4632,4035),(4633,4037),(4635,4038),(4636,4039),(4637,4040),(4638,4041),(4639,4042),(4640,4043),(4642,4044),(4643,4045),(4645,4046),(4646,4048),(4647,4049),(4648,4050),(4649,4051),(4650,4052),(4651,4053),(4652,4054),(4653,4055),(4654,4056),(4655,4057),(4656,4058),(4657,4059),(4658,4060),(4659,4061),(4662,4063),(4664,4066),(4665,4069),(4666,4070),(4667,4071),(4668,4072),(4669,4073),(4670,4074),(4671,4075),(4672,4076),(4674,4077),(4675,4078),(4676,4079),(4678,4080),(4679,4082),(4680,4083),(4681,4084),(4683,4085),(4685,4088),(4686,4089),(4687,4090),(4688,4091),(4690,4092),(4691,4093),(4692,4094),(4693,4095),(4694,4097),(4695,4098),(4696,4099),(4697,4100),(4698,4101),(4702,4102),(4703,4103),(4704,4105),(4705,4106),(4706,4107),(4707,4108),(4708,4109),(4709,4110),(4710,4111),(4711,4112),(4712,4113),(4713,4114),(4716,4115),(4717,4116),(4718,4117),(4719,4118),(4720,4119),(4721,4120),(4722,4121),(4723,4122),(4724,4123),(4725,4124),(4726,4125),(4727,4126),(4729,4128),(4730,4129),(4731,4130),(4732,4131),(4733,4132),(4734,4133),(4735,4134),(4736,4135),(4737,4136),(4738,4137),(4739,4138),(4742,4139),(4743,4140),(4746,4142),(4750,4150),(4751,4151),(4752,4152),(4753,4153),(4754,4154),(4755,4155),(4756,4156),(4757,4157),(4758,4158),(4759,4159),(4760,4160),(4761,4161),(4762,4162),(4763,4163),(4764,4164),(4765,4166),(4766,4167),(4767,4169),(4768,4170),(4769,4172),(4770,4173),(4771,4174),(4773,4176),(4774,4179),(4775,4180),(4776,4181),(4777,4182),(4778,4183),(4779,4184),(4780,4185),(4781,4186),(4782,4187),(4783,4188),(4784,4189),(4785,4190),(4786,4191),(4787,4192),(4788,4193),(4789,4194),(4790,4196),(4791,4197),(4792,4198),(4793,4199),(4794,4201),(4795,4202),(4796,4203),(4797,4204),(4799,4206),(4800,4207),(4801,4208),(4802,4209),(4803,4212),(4804,4213),(4805,4214),(4806,4215),(4807,4217),(4808,4218),(4809,4219),(4810,4220),(4811,4221),(4812,4222),(4813,4223),(4814,4224),(4815,4225),(4816,4226),(4817,4227),(4818,4228),(4819,4229),(4820,4231),(4821,4233),(4822,4234),(4823,4235),(4824,4236),(4825,4237),(4826,4238),(4827,4239),(4828,4240),(4829,4241),(4830,4243),(4831,4244),(4832,4246),(4833,4247),(4834,4249),(4835,4250),(4836,4251),(4837,4252),(4838,4254),(4839,4255),(4840,4256),(4841,4257),(4842,4258),(4843,4259),(4844,4260),(4845,4261),(4846,4262),(4847,4264),(4848,4265),(4849,4266),(4850,4267),(4851,4269),(4852,4270),(4853,4271),(4854,4272),(4855,4273),(4856,4275),(4857,4276),(4858,4277),(4859,4278),(4860,4279),(4861,4281),(4862,4282),(4863,4283),(4864,4284),(4865,4286),(4866,4287),(4867,4289),(4868,4290),(4869,4291),(4870,4292),(4871,4294),(4872,4295),(4873,4296),(4874,4298),(4875,4299),(4876,4301),(4877,4302),(4878,4303),(4879,4304),(4880,4306),(4881,4307),(4882,4308),(4883,4309),(4884,4310),(4885,4311),(4886,4312),(4887,4314),(4888,4315),(4889,4317),(4890,4318),(4891,4319),(4892,4320),(4893,4321),(4894,4322),(4895,4323),(4896,4324),(4897,4325),(4898,4326),(4899,4327),(4900,4328),(4901,4329),(4902,4330),(4903,4331),(4904,4332),(4905,4333),(4906,4334),(4907,4335),(4908,4336),(4909,4338),(4910,4339),(4911,4340),(4912,4341),(4913,4342),(4914,4343),(4915,4344),(4916,4345),(4917,4346),(4919,4348),(4920,4349),(4921,4351),(4922,4352),(4923,4354),(4924,4355),(4925,4358),(4926,4359),(4927,4360),(4928,4361),(4929,4362),(4930,4363),(4931,4364),(4932,4365),(4933,4366),(4934,4367),(4935,4369),(4936,4370),(4937,4371),(4938,4372),(4939,4373),(4940,4374),(4941,4375),(4942,4376),(4943,4378),(4944,4379),(4945,4380),(4946,4381),(4947,4382),(4948,4383),(4949,4384),(4950,4385),(4951,4387),(4952,4388),(4953,4389),(4954,4390),(4955,4391),(4956,4392),(4957,4394),(4958,4395),(4959,4396),(4960,4397),(4961,4398),(4962,4399),(4963,4400),(4964,4401),(4965,4402),(4966,4403),(4967,4404),(4968,4405),(4969,4406),(4970,4407),(4971,4409),(4972,4410),(4973,4411),(4974,4412),(4975,4413),(4976,4414),(4977,4415),(4978,4416),(4979,4417),(4980,4418),(4981,4419),(4982,4421),(4983,4422),(4984,4423),(4985,4424),(4986,4425),(4987,4426),(4988,4427),(4989,4428),(4990,4429),(4991,4430),(4992,4432),(4993,4433),(4994,4434),(4995,4436),(4996,4437),(4997,4439),(4998,4440),(4999,4441),(5000,4443),(5001,4444),(5002,4445),(5003,4446),(5004,4447),(5005,4448),(5006,4449),(5007,4450),(5008,4451),(5009,4452),(5010,4453),(5011,4454),(5012,4455),(5013,4456),(5014,4457),(5015,4458),(5016,4460),(5017,4461),(5018,4462),(5019,4463),(5020,4464),(5021,4465),(5022,4467),(5023,4468),(5024,4469),(5025,4470),(5026,4471),(5027,4472),(5028,4473),(5029,4474),(5030,4475),(5031,4477),(5032,4478),(5033,4479),(5034,4480),(5035,4481),(5036,4482),(5037,4483),(5038,4484),(5039,4485),(5040,4486),(5041,4487),(5042,4488),(5043,4489),(5044,4490),(5045,4491),(5046,4492),(5047,4493),(5048,4494),(5049,4495),(5050,4496),(5051,4497),(5052,4498),(5053,4499),(5054,4500),(5055,4501),(5056,4502),(5057,4503),(5058,4504),(5059,4505),(5060,4506),(5061,4507),(5062,4508),(5063,4509),(5064,4510),(5065,4511),(5066,4512),(5067,4513),(5068,4514),(5069,4515),(5070,4516),(5071,4517),(5072,4518),(5073,4520),(5074,4521),(5075,4522),(5076,4523),(5077,4524),(5078,4525),(5079,4527),(5080,4528),(5081,4529),(5082,4530),(5083,4531),(5084,4532),(5085,4533),(5086,4534),(5087,4535),(5088,4536),(5089,4538),(5090,4539),(5091,4540),(5092,4541),(5093,4542),(5094,4544),(5095,4546),(5096,4547),(5097,4548),(5098,4549),(5099,4550),(5100,4551),(5101,4553),(5102,4554),(5103,4555),(5104,4556),(5105,4557),(5106,4558),(5107,4559),(5108,4560),(5109,4561),(5110,4562),(5111,4563),(5112,4564),(5113,4565),(5114,4566),(5115,4567),(5116,4568),(5117,4569),(5118,4570),(5119,4571),(5120,4572),(5121,4573),(5122,4574),(5123,4575),(5124,4576),(5125,4577),(5126,4578),(5127,4579),(5128,4580),(5129,4581),(5130,4582),(5131,4583),(5132,4584),(5133,4585),(5134,4586),(5135,4587),(5136,4588),(5137,4589),(5138,4590),(5139,4591),(5140,4592),(5141,4593),(5142,4594),(5143,4595),(5144,4596),(5145,4597),(5146,4598),(5147,4599),(5148,4600),(5149,4601),(5150,4602),(5151,4603),(5152,4604),(5153,4605),(5154,4606),(5156,4608),(5157,4609),(5159,4614),(5160,4615),(5161,4616),(5162,4617),(5163,4618),(5165,4620),(5166,4622),(5168,4625),(5169,4626),(5170,4627),(5172,4628),(5173,4629),(5174,4630),(5175,4631),(5178,4632),(5179,4633),(5180,4634),(5182,4635),(5184,4636),(5185,4637),(5186,4638),(5187,4639),(5190,4640),(5191,4642),(5193,4645),(5194,4647),(5196,4650),(5197,4651),(5198,4652),(5199,4653),(5200,4654),(5203,4655),(5204,4656),(5206,4660),(5207,4661),(5208,4662),(5211,4663),(5212,4664),(5213,4665),(5214,4666),(5217,4668),(5219,4670),(5220,4672),(5221,4673),(5222,4674),(5223,4675),(5224,4676),(5225,4677),(5226,4678),(5227,4679),(5228,4680),(5229,4681),(5230,4683),(5232,4688),(5233,4689),(5234,4690),(5235,4691),(5236,4692),(5237,4693),(5238,4694),(5239,4695),(5240,4696),(5241,4697),(5242,4698),(5243,4699),(5244,4700),(5245,4701),(5246,4702),(5247,4703),(5248,4704),(5249,4705),(5250,4706),(5251,4707),(5252,4708),(5253,4709),(5254,4710),(5255,4711),(5256,4712),(5257,4713),(5258,4714),(5259,4715),(5260,4716),(5261,4717),(5262,4718),(5263,4720),(5264,4721),(5265,4722),(5266,4723),(5267,4724),(5268,4725),(5269,4726),(5270,4728),(5272,4729),(5274,4730),(5277,4731),(5280,4732),(5284,4733),(5286,4734),(5288,4735),(5290,4737),(5291,4738),(5294,4739),(5295,4740),(5296,4741),(5297,4742),(5298,4743),(5299,4745),(5301,4746),(5303,4747),(5305,4748),(5307,4749),(5309,4750),(5311,4751),(5313,4752),(5315,4753),(5316,4754),(5317,4755),(5318,4757),(5319,4758),(5320,4760),(5321,4761),(5322,4763),(5324,4764),(5326,4765),(5328,4766),(5330,4767),(5332,4768),(5334,4769),(5336,4770),(5338,4771),(5340,4772),(5342,4773),(5344,4774),(5345,4775),(5346,4777),(5348,4778),(5350,4779),(5352,4780),(5353,4781),(5354,4783),(5355,4784),(5356,4785),(5358,4786),(5359,4788),(5361,4789),(5363,4790),(5365,4791),(5367,4792),(5369,4793),(5371,4794),(5372,4795),(5373,4797),(5375,4798),(5377,4799),(5379,4800),(5381,4803),(5383,4804),(5384,4805),(5385,4806),(5386,4807),(5387,4808),(5388,4809),(5389,4810),(5390,4811),(5391,4812),(5392,4813),(5393,4814),(5394,4815),(5395,4816),(5396,4818),(5397,4819),(5398,4820),(5399,4821),(5400,4822),(5401,4823),(5402,4824),(5403,4825),(5404,4826),(5405,4827),(5407,4828),(5408,4830),(5409,4831),(5410,4834),(5411,4835),(5412,4836),(5413,4837),(5414,4838),(5415,4839),(5416,4840),(5417,4841),(5418,4842),(5419,4843),(5420,4844),(5421,4845),(5422,4846),(5423,4847),(5424,4848),(5425,4849),(5426,4850),(5427,4851),(5428,4852),(5429,4853),(5430,4854),(5431,4855),(5432,4856),(5433,4857),(5434,4858),(5435,4859),(5436,4860),(5437,4861),(5438,4862),(5439,4863),(5440,4864),(5441,4865),(5442,4866),(5443,4867),(5444,4868),(5445,4869),(5446,4870),(5447,4871),(5448,4872),(5449,4873),(5450,4874),(5451,4875),(5452,4876),(5453,4877),(5454,4878),(5455,4879),(5456,4880),(5457,4881),(5458,4882),(5459,4883),(5460,4884),(5461,4885),(5462,4888),(5463,4889),(5467,4890),(5471,4891),(5475,4892),(5476,4894),(5477,4895),(5481,4896),(5485,4897),(5489,4898),(5493,4899),(5497,4900),(5498,4902),(5499,4903),(5503,4904),(5504,4906),(5505,4907),(5506,4908),(5507,4909),(5508,4910),(5509,4911),(5510,4912),(5511,4913),(5512,4914),(5515,4915),(5516,4916),(5517,4917),(5518,4918),(5521,4919),(5522,4920),(5523,4921),(5524,4922),(5525,4923),(5526,4924),(5527,4925),(5528,4926),(5529,4927),(5530,4928),(5531,4929),(5532,4930),(5533,4931),(5534,4932),(5535,4933),(5536,4934),(5537,4935),(5538,4936),(5539,4937),(5540,4938),(5541,4940),(5542,4941),(5543,4942),(5544,4944),(5545,4945),(5546,4946),(5547,4948),(5549,4950),(5550,4951),(5551,4953),(5552,4954),(5553,4955),(5554,4956),(5555,4957),(5556,4958),(5557,4959),(5558,4960),(5559,4961),(5560,4963),(5561,4964),(5562,4965),(5563,4967),(5564,4968),(5565,4969),(5566,4970),(5568,4971),(5569,4972),(5570,4974),(5571,4975),(5572,4976),(5574,4977),(5575,4978),(5577,4980),(5578,4981),(5580,4982),(5581,4983),(5582,4984),(5583,4985),(5584,4986),(5585,4987),(5588,4988),(5589,4989),(5590,4990),(5591,4991),(5592,4993),(5594,4995),(5596,4998),(5597,4999),(5599,5002),(5600,5004),(5601,5007),(5602,5008),(5603,5009),(5604,5010),(5605,5011),(5606,5013),(5607,5017),(5608,5018),(5609,5019),(5610,5020),(5612,5021),(5613,5022),(5614,5023),(5615,5024),(5617,5025),(5618,5026),(5619,5027),(5620,5028),(5622,5029),(5626,5031),(5629,5032),(5632,5033),(5634,5038),(5635,5039),(5636,5040),(5637,5041),(5638,5042),(5639,5043),(5640,5045),(5641,5046),(5642,5047),(5644,5048),(5645,5050),(5647,5052),(5648,5053),(5649,5054),(5651,5055),(5652,5058),(5653,5059),(5654,5060),(5655,5061),(5656,5064),(5657,5065),(5658,5066),(5659,5067),(5660,5068),(5661,5069),(5662,5070),(5663,5071),(5664,5072),(5665,5073),(5666,5074),(5667,5075),(5668,5076),(5674,5078),(5675,5079),(5677,5081),(5678,5082),(5679,5083),(5680,5084),(5681,5085),(5682,5087),(5683,5088),(5684,5089),(5685,5090),(5686,5092),(5687,5093),(5688,5095),(5689,5096),(5690,5099),(5691,5100),(5692,5101),(5693,5102),(5694,5103),(5695,5104),(5696,5105),(5697,5106),(5698,5108),(5699,5111),(5700,5112),(5701,5113),(5702,5114),(5703,5115),(5704,5116),(5706,5118),(5707,5119),(5708,5121),(5709,5122),(5710,5123),(5711,5124),(5712,5125),(5713,5126),(5714,5127),(5715,5128),(5716,5129),(5717,5130),(5719,5131),(5722,5132),(5723,5134),(5724,5136),(5725,5137),(5726,5138),(5727,5139),(5729,5140),(5732,5141),(5733,5143),(5734,5145),(5735,5146),(5737,5148),(5738,5149),(5739,5150),(5741,5151),(5743,5153),(5744,5154),(5747,5155),(5748,5157),(5749,5158),(5752,5159),(5753,5160),(5756,5161),(5757,5162),(5759,5166),(5760,5167),(5761,5168),(5762,5169),(5763,5170),(5765,5171),(5766,5172),(5767,5174),(5768,5177),(5769,5178),(5770,5179),(5771,5180),(5772,5181),(5773,5182),(5774,5183),(5776,5184),(5779,5185),(5780,5187),(5781,5189),(5782,5190),(5783,5191),(5784,5192),(5786,5193),(5789,5194),(5790,5196),(5791,5198),(5792,5201),(5793,5202),(5794,5203),(5796,5204),(5797,5208),(5804,5209),(5808,5210),(5813,5211),(5821,5212),(5827,5213),(5832,5214),(5836,5215),(5841,5216),(5847,5217),(5849,5218)]
if __name__ == '__main__':
    _run_main(main, 2)
