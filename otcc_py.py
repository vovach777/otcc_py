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
pp_allow_undef = 0
pp_err = 0
pp_report_err = 0
pp_eval_live = 0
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
        if v == -2147483647 - 1:
            ech(50)
            ech(49)
            ech(52)
            ech(55)
            ech(52)
            ech(56)
            ech(51)
            ech(54)
            ech(52)
            ech(56)
            return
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

def pp_fail(msg):
    global pp_err, err_count
    if pp_err:
        return
    pp_err = 1
    if pp_report_err:
        err_loc()
        _fprintf(stderr, "%s\n", msg)
        err_count += 1

def pp_skip_hws():
    global src_pos, src_line
    while src_pos < src_len:
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        if 1 if c == 32 or c == 9 else 0:
            src_pos += 1
            continue
        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 10 else 0:
            src_pos += 2
            src_line += 1
            continue
        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 13 else 0) and src[_i0 if (_i0 := src_pos + 2) >= 0 else _neg(src, _i0)] == 10 else 0:
            src_pos += 3
            src_line += 1
            continue
        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 42 and src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 47 else 0) else 1) else 0:
                if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 10:
                    src_line += 1
                src_pos += 1
            if src_pos + 1 < src_len:
                src_pos += 2
            else:
                src_pos = src_len
                pp_fail(_str(b"unterminated comment in preprocessor directive"))
                return
            continue
        break

def pp_at_eol():
    if src_pos >= src_len:
        return 1
    c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
    if 1 if c == 10 or c == 13 else 0:
        return 1
    if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
        return 1
    return 0

def pp_e_prim():
    global src_pos, pool_len, pp_err, err_count
    pp_skip_hws()
    if pp_err:
        return 0
    if pp_at_eol():
        pp_fail(_str(b"unexpected end of preprocessor expression"))
        return 0
    c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
    if c == 40:
        src_pos += 1
        v = pp_e_tern()
        if pp_err:
            return 0
        pp_skip_hws()
        if 1 if pp_at_eol() or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 41 else 0:
            pp_fail(_str(b"expected ')' in preprocessor expression"))
            return 0
        src_pos += 1
        return v
    if c == 39:
        src_pos += 1
        if pp_at_eol():
            pp_fail(_str(b"unterminated character literal in preprocessor expression"))
            return 0
        v = 0
        if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 92:
            src_pos += 1
            if pp_at_eol():
                pp_fail(_str(b"unterminated escape in character literal"))
                return 0
            v = parse_esc()
        else:
            v = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
            src_pos += 1
        if 1 if src_pos >= src_len or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 39 else 0:
            pp_fail(_str(b"invalid character literal in preprocessor expression"))
            return 0
        src_pos += 1
        if 1 if v >= 128 and v < 256 else 0:
            v = v - 256
        return v
    if is_digit(c):
        v = 0
        if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 120 or src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 88 else 0) else 0:
            src_pos += 2
            if 1 if src_pos >= src_len or (0 if is_hex(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 1) else 0:
                pp_fail(_str(b"invalid hex literal in preprocessor expression"))
                return 0
            while 1 if src_pos < src_len and is_hex(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                v = v * 16 + hex_val(src[src_pos if src_pos >= 0 else _neg(src, src_pos)])
                src_pos += 1
        elif c == 48:
            while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] >= 48 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] <= 55 else 0:
                v = v * 8 + (src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48)
                src_pos += 1
            if 1 if src_pos < src_len and (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 56 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 57 else 0) else 0:
                pp_fail(_str(b"invalid octal literal in preprocessor expression"))
                return 0
        else:
            while 1 if src_pos < src_len and is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                v = v * 10 + (src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48)
                src_pos += 1
        u_cnt = 0
        l_cnt = 0
        while 1 if src_pos < src_len and (1 if (1 if (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 117 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 85 else 0) or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 108 else 0) or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 76 else 0) else 0:
            if 1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 117 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 85 else 0:
                u_cnt += 1
            else:
                l_cnt += 1
            src_pos += 1
        if 1 if u_cnt > 1 or l_cnt >= 2 else 0:
            pp_fail(_str(b"unsupported integer literal suffix in preprocessor expression"))
            return 0
        if 1 if src_pos < src_len and (1 if (1 if is_alpha(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) or is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0) or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 46 else 0) else 0:
            pp_fail(_str(b"invalid number literal in preprocessor expression"))
            return 0
        return v
    if is_alpha(c):
        spl = pool_len
        id = pp_read_ident()
        if 1 if pp_allow_undef and pool_eq_lit(id, 100, 101, 102, 105, 110, 101, 100, 0) else 0:
            pool_len = spl
            pp_skip_hws()
            has_p = 0
            if 1 if (0 if pp_at_eol() else 1) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 40 else 0:
                has_p = 1
                src_pos += 1
                pp_skip_hws()
            if 1 if pp_at_eol() or (0 if is_alpha(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 1) else 0:
                pp_fail(_str(b"expected macro name after 'defined'"))
                return 0
            mid = pp_read_ident()
            res = is_mac_def(mid)
            pool_len = spl
            if has_p:
                pp_skip_hws()
                if 1 if pp_at_eol() or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 41 else 0:
                    pp_fail(_str(b"expected ')' after defined(NAME)"))
                    return 0
                src_pos += 1
            return res
        idx = find_mac(id)
        if 1 if idx >= 0 and mac_def[idx if idx >= 0 else _neg(mac_def, idx)] else 0:
            val = mac_val[idx if idx >= 0 else _neg(mac_val, idx)]
            pool_len = spl
            return val
        if pp_allow_undef:
            pool_len = spl
            return 0
        if 0 if pp_err else 1:
            pp_err = 1
            if pp_report_err:
                err_loc()
                _fprintf(stderr, "undefined macro '")
                err_str(id)
                _fprintf(stderr, "' in #define expression\n")
                err_count += 1
        pool_len = spl
        return 0
    pp_fail(_str(b"unexpected token in preprocessor expression"))
    return 0

def pp_e_un():
    global src_pos
    pp_skip_hws()
    if pp_err:
        return 0
    if pp_at_eol():
        pp_fail(_str(b"unexpected end of preprocessor expression"))
        return 0
    c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
    if c == 45:
        src_pos += 1
        return -pp_e_un()
    if c == 43:
        src_pos += 1
        return pp_e_un()
    if c == 126:
        src_pos += 1
        return ~pp_e_un()
    if c == 33:
        src_pos += 1
        return 0 if pp_e_un() else 1
    return pp_e_prim()

def pp_e_mul():
    global src_pos
    v = pp_e_un()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        if 1 if (1 if c == 42 or c == 47 else 0) or c == 37 else 0:
            src_pos += 1
            r = pp_e_un()
            if pp_err:
                return 0
            if c == 42:
                v = v * r
            else:
                if r == 0:
                    if pp_eval_live:
                        pp_fail(_str(b"division by zero in preprocessor expression"))
                        return 0
                    v = 0
                elif 1 if v == -2147483647 - 1 and r == -1 else 0:
                    v = v if c == 47 else 0
                else:
                    v = _cdiv(v, r) if c == 47 else _cmod(v, r)
        else:
            break
    return v

def pp_e_add():
    global src_pos
    v = pp_e_mul()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        if 1 if c == 43 or c == 45 else 0:
            src_pos += 1
            r = pp_e_mul()
            if pp_err:
                return 0
            v = v + r if c == 43 else v - r
        else:
            break
    return v

def pp_e_shift():
    global src_pos
    v = pp_e_add()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 60 and c2 == 60 else 0:
            src_pos += 2
            r = pp_e_add()
            if pp_err:
                return 0
            v = v << r
        elif 1 if c == 62 and c2 == 62 else 0:
            src_pos += 2
            r = pp_e_add()
            if pp_err:
                return 0
            v = v >> r
        else:
            break
    return v

def pp_e_rel():
    global src_pos
    v = pp_e_shift()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 60 and c2 == 61 else 0:
            src_pos += 2
            v = 1 if v <= pp_e_shift() else 0
        elif 1 if c == 62 and c2 == 61 else 0:
            src_pos += 2
            v = 1 if v >= pp_e_shift() else 0
        elif 1 if c == 60 and c2 != 60 else 0:
            src_pos += 1
            v = 1 if v < pp_e_shift() else 0
        elif 1 if c == 62 and c2 != 62 else 0:
            src_pos += 1
            v = 1 if v > pp_e_shift() else 0
        else:
            break
    return v

def pp_e_eq():
    global src_pos
    v = pp_e_rel()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 61 and c2 == 61 else 0:
            src_pos += 2
            v = 1 if v == pp_e_rel() else 0
        elif 1 if c == 33 and c2 == 61 else 0:
            src_pos += 2
            v = 1 if v != pp_e_rel() else 0
        else:
            break
    return v

def pp_e_band():
    global src_pos
    v = pp_e_eq()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 38 and c2 != 38 else 0:
            src_pos += 1
            v = v & pp_e_eq()
        else:
            break
    return v

def pp_e_bxor():
    global src_pos
    v = pp_e_band()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 94:
            src_pos += 1
            v = v ^ pp_e_band()
        else:
            break
    return v

def pp_e_bor():
    global src_pos
    v = pp_e_bxor()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 124 and c2 != 124 else 0:
            src_pos += 1
            v = v | pp_e_bxor()
        else:
            break
    return v

def pp_e_land():
    global src_pos, pp_eval_live
    v = pp_e_bor()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 38 and c2 == 38 else 0:
            src_pos += 2
            saved = pp_eval_live
            if 0 if v else 1:
                pp_eval_live = 0
            r = pp_e_bor()
            pp_eval_live = saved
            v = 1 if (1 if v and r else 0) else 0
        else:
            break
    return v

def pp_e_lor():
    global src_pos, pp_eval_live
    v = pp_e_land()
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 124 and c2 == 124 else 0:
            src_pos += 2
            saved = pp_eval_live
            if v:
                pp_eval_live = 0
            r = pp_e_land()
            pp_eval_live = saved
            v = 1 if (1 if v or r else 0) else 0
        else:
            break
    return v

def pp_e_tern():
    global src_pos, pp_eval_live
    v = pp_e_lor()
    if pp_err:
        return 0
    pp_skip_hws()
    if 1 if (0 if pp_at_eol() else 1) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 63 else 0:
        src_pos += 1
        saved = pp_eval_live
        if 0 if v else 1:
            pp_eval_live = 0
        t = pp_e_tern()
        pp_eval_live = saved
        if pp_err:
            return 0
        pp_skip_hws()
        if 1 if pp_at_eol() or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 58 else 0:
            pp_fail(_str(b"expected ':' in ternary preprocessor expression"))
            return 0
        src_pos += 1
        if v:
            pp_eval_live = 0
        f = pp_e_tern()
        pp_eval_live = saved
        return t if v else f
    return v

def pp_eval_if():
    global pp_allow_undef, pp_err, pp_report_err, pp_eval_live
    pp_allow_undef = 1
    pp_err = 0
    pp_report_err = 1
    pp_eval_live = 1
    v = pp_e_tern()
    if 0 if pp_err else 1:
        pp_skip_hws()
        if 0 if pp_at_eol() else 1:
            pp_fail(_str(b"unexpected trailing tokens in #if expression"))
    return v != 0

def pp_eval_def_body(id, report):
    global pp_allow_undef, pp_err, pp_report_err, pp_eval_live, err_count
    pp_allow_undef = 0
    pp_err = 0
    pp_report_err = report
    pp_eval_live = 1
    pp_skip_hws()
    if pp_at_eol():
        pp_fail(_str(b"empty preprocessor expression"))
        return 0
    val = 0
    if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 40:
        val = pp_e_prim()
    else:
        val = pp_e_un()
    if 0 if pp_err else 1:
        pp_skip_hws()
        if 0 if pp_at_eol() else 1:
            pp_err = 1
            if report:
                err_loc()
                _fprintf(stderr, "unparenthesized expression in #define '")
                err_str(id)
                _fprintf(stderr, "' (wrap in (...) or unsupported macro body)\n")
                err_count += 1
            return 0
    return val

def handle_pp():
    global src, src_pos, src_len, src_line, pool_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, pp_sp, pp_err, pp_report_err, in_hdr_mod, cur_file, err_count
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
        cond = 0
        if cur_act:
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
            if 1 if pp_at_eol() or (0 if is_alpha(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 1) else 0:
                err_loc()
                _fprintf(stderr, "expected macro name after '#define'\n")
                err_count += 1
            else:
                id = pp_read_ident()
                if 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 40 else 0:
                    err_loc()
                    _fprintf(stderr, "function-like macro '")
                    err_str(id)
                    _fprintf(stderr, "' is not supported\n")
                    err_count += 1
                else:
                    pp_err = 0
                    pp_report_err = 1
                    pp_skip_hws()
                    if 0 if pp_err else 1:
                        if pp_at_eol():
                            def_mac(id, 1)
                        else:
                            val = pp_eval_def_body(id, 1)
                            if 0 if pp_err else 1:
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
                fname = _cast(_malloc(256, 1235), 'B')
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
                pbuf = _cast(_malloc(512, 1276), 'B')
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
                _free(pbuf, 1307)
                _free(fname, 1308)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hbuf = _cast(_malloc(131072 * 4, 1316), _I32)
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
                _free(hbuf, 1338)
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
    floc = _cast(_malloc(256 * 4, 1692), _I32)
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
    _free(floc, 1833)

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
        ok = 1 if (1 if (1 if mi >= 0 and mac_def[mi if mi >= 0 else _neg(mac_def, mi)] else 0) and mac_val[mi if mi >= 0 else _neg(mac_val, mi)] >= 0 else 0) else 0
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
    cname = _cast(_malloc(128 * 4, 1890), _I32)
    cok = _cast(_malloc(128 * 4, 1891), _I32)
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
    _free(cname, 2022)
    _free(cok, 2023)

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
            args = _cast(_malloc(32 * 4, 2200), _I32)
            arg_precs = _cast(_malloc(32 * 4, 2201), _I32)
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
                _free(args, 2260)
                _free(arg_precs, 2261)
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
            _free(args, 2290)
            _free(arg_precs, 2291)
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
        cond_save = _cast(_malloc(1024 * 4, 4214), _I32)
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
        _free(cond_save, 4351)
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
            pnames = _cast(_malloc(32 * 4, 4452), _I32)
            pptr = _cast(_malloc(32 * 4, 4453), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 4454), _I32)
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
                _free(pnames, 4494)
                _free(pptr, 4495)
                _free(pbt_arr, 4496)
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
            _free(pnames, 4552)
            _free(pptr, 4553)
            _free(pbt_arr, 4554)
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
    src = _cast(_malloc(250000 * 4, 5317), _I32)
    pool = _cast(_malloc(250000 * 4, 5318), _I32)
    ebuf = _cast(_malloc(250000 * 4, 5319), _I32)
    str_buf = _cast(_malloc(16384 * 4, 5320), _I32)
    loc_name = _cast(_malloc(512 * 4, 5321), _I32)
    loc_ptr = _cast(_malloc(512 * 4, 5322), _I32)
    loc_bt = _cast(_malloc(512 * 4, 5323), _I32)
    loc_arr = _cast(_malloc(512 * 4, 5324), _I32)
    loc_esc = _cast(_malloc(512 * 4, 5325), _I32)
    glb_name = _cast(_malloc(512 * 4, 5326), _I32)
    glb_ptr = _cast(_malloc(512 * 4, 5327), _I32)
    glb_bt = _cast(_malloc(512 * 4, 5328), _I32)
    glb_arr = _cast(_malloc(512 * 4, 5329), _I32)
    glb_file = _cast(_malloc(512 * 4, 5330), _I32)
    glb_line = _cast(_malloc(512 * 4, 5331), _I32)
    glb_stat = _cast(_malloc(512 * 4, 5332), _I32)
    glb_written = _cast(_malloc(512 * 4, 5333), _I32)
    fn_name = _cast(_malloc(512 * 4, 5334), _I32)
    fn_ret = _cast(_malloc(512 * 4, 5335), _I32)
    fn_def = _cast(_malloc(512 * 4, 5336), _I32)
    fn_file = _cast(_malloc(512 * 4, 5337), _I32)
    fn_line = _cast(_malloc(512 * 4, 5338), _I32)
    fn_stat = _cast(_malloc(512 * 4, 5339), _I32)
    fn_called = _cast(_malloc(512 * 4, 5340), _I32)
    fn_cfile = _cast(_malloc(512 * 4, 5341), _I32)
    fn_cline = _cast(_malloc(512 * 4, 5342), _I32)
    esc_name = _cast(_malloc(128 * 4, 5343), _I32)
    n_esc = 0
    nn_loc_name = _cast(_malloc(128 * 4, 5345), _I32)
    n_nn_loc = 0
    mac_name = _cast(_malloc(256 * 4, 5347), _I32)
    mac_val = _cast(_malloc(256 * 4, 5348), _I32)
    mac_def = _cast(_malloc(256 * 4, 5349), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 5351), _I32)
    pp_sp = 0
    ext_name = _cast(_malloc(256 * 4, 5353), _I32)
    ext_mod = _cast(_malloc(256 * 4, 5354), _I32)
    ext_ptr = _cast(_malloc(256 * 4, 5355), _I32)
    ext_bt = _cast(_malloc(256 * 4, 5356), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 5358), _I32)
    n_imp = 0
    lmap_py = _cast(_malloc(32768 * 4, 5360), _I32)
    lmap_c = _cast(_malloc(32768 * 4, 5361), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 5363), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 5365), _I32)
    eu_mod = _cast(_malloc(128 * 4, 5366), _I32)
    eu_read = _cast(_malloc(128 * 4, 5367), _I32)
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
    def_mac(m2, 890)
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
                    nlen = 0
                    bad_name = 0
                    while 1 if argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 0 and argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 61 else 0:
                        ch = argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] & 255
                        if 1 if nlen == 0 and (0 if is_alpha(ch) else 1) else 0:
                            bad_name = 1
                        if 1 if (1 if nlen > 0 and (0 if is_alpha(ch) else 1) else 0) and (0 if is_digit(ch) else 1) else 0:
                            bad_name = 1
                        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = ch
                        nlen += 1
                        off += 1
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
                    if 1 if nlen == 0 or bad_name else 0:
                        _fprintf(stderr, "error: invalid -D macro name '%s'\n", argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)])
                        return 1
                    val = 1
                    if argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] == 61:
                        off += 1
                        src_len = 0
                        while argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 0:
                            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] & 255
                            off += 1
                        src_pos = 0
                        src_line = 1
                        val = pp_eval_def_body(ns, 0)
                        if pp_err:
                            _fprintf(stderr, "error: invalid -D expression '%s'\n", argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)])
                            return 1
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
        out_buf = _cast(_malloc(1024 * 1024, 5569), 'B')
        fn_out_s = _cast(_malloc(512 * 4, 5570), _I32)
        fn_out_e = _cast(_malloc(512 * 4, 5571), _I32)
        fn_live = _cast(_malloc(512 * 4, 5572), _I32)
        cg_from = _cast(_malloc(8192 * 4, 5573), _I32)
        cg_to = _cast(_malloc(8192 * 4, 5574), _I32)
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
        _free(out_buf, 5708)
        _free(fn_out_s, 5708)
        _free(fn_out_e, 5708)
        _free(fn_live, 5708)
        _free(cg_from, 5708)
        _free(cg_to, 5708)
    _free(src, 5709)
    _free(pool, 5709)
    _free(ebuf, 5709)
    _free(str_buf, 5709)
    _free(loc_name, 5710)
    _free(loc_ptr, 5710)
    _free(loc_bt, 5710)
    _free(loc_arr, 5710)
    _free(loc_esc, 5710)
    _free(glb_name, 5711)
    _free(glb_ptr, 5711)
    _free(glb_bt, 5711)
    _free(glb_arr, 5711)
    _free(glb_file, 5711)
    _free(glb_line, 5711)
    _free(glb_stat, 5711)
    _free(glb_written, 5711)
    _free(fn_name, 5712)
    _free(fn_ret, 5712)
    _free(fn_def, 5712)
    _free(fn_file, 5712)
    _free(fn_line, 5712)
    _free(fn_stat, 5712)
    _free(fn_called, 5713)
    _free(fn_cfile, 5713)
    _free(fn_cline, 5713)
    _free(esc_name, 5713)
    _free(nn_loc_name, 5713)
    _free(mac_name, 5714)
    _free(mac_val, 5714)
    _free(mac_def, 5714)
    _free(pp_active, 5714)
    _free(ext_name, 5715)
    _free(ext_mod, 5715)
    _free(ext_ptr, 5715)
    _free(ext_bt, 5715)
    _free(imp_mod, 5715)
    _free(lmap_py, 5716)
    _free(lmap_c, 5716)
    _free(inc_dirs, 5716)
    _free(eu_calls, 5716)
    _free(eu_mod, 5716)
    _free(eu_read, 5716)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(110,174),(111,175),(112,176),(113,177),(115,178),(117,179),(118,181),(120,184),(121,185),(123,186),(125,187),(127,188),(129,189),(131,190),(133,191),(135,192),(137,193),(139,194),(141,195),(143,196),(145,197),(147,198),(149,199),(151,200),(153,201),(155,202),(157,205),(159,206),(160,207),(162,210),(164,211),(165,212),(167,215),(169,216),(170,217),(171,218),(172,219),(173,220),(175,224),(177,225),(178,226),(179,227),(180,228),(181,229),(183,233),(184,234),(185,235),(186,236),(187,237),(192,238),(197,239),(198,241),(199,243),(201,244),(203,247),(204,248),(205,249),(208,252),(209,253),(210,254),(212,255),(214,256),(217,259),(218,260),(219,261),(221,262),(223,263),(225,264),(227,265),(230,268),(232,269),(233,270),(234,271),(236,273),(238,277),(239,278),(240,279),(241,280),(242,281),(244,285),(245,286),(246,287),(247,288),(250,289),(251,291),(253,292),(255,295),(256,296),(257,297),(258,298),(259,299),(261,303),(262,304),(263,305),(264,306),(265,307),(267,311),(268,312),(270,313),(272,314),(274,315),(276,316),(278,317),(280,318),(282,319),(284,320),(286,321),(288,322),(290,323),(292,324),(294,325),(296,326),(298,327),(300,328),(302,329),(304,330),(306,331),(308,332),(310,333),(312,339),(313,340),(314,341),(315,342),(317,343),(318,345),(320,348),(322,349),(323,350),(326,352),(327,353),(329,357),(331,358),(332,359),(333,360),(334,361),(336,365),(337,366),(338,367),(339,368),(340,369),(342,373),(343,374),(344,375),(346,378),(348,379),(349,380),(350,381),(351,382),(353,384),(355,388),(357,389),(358,390),(359,391),(361,394),(362,395),(363,396),(364,397),(366,398),(367,400),(369,403),(371,404),(373,405),(374,406),(375,407),(376,408),(377,409),(378,411),(379,412),(381,416),(383,417),(385,418),(386,419),(387,420),(388,421),(389,422),(390,424),(391,425),(393,429),(394,430),(396,431),(398,432),(400,433),(404,434),(406,435),(408,436),(410,437),(412,438),(414,439),(416,440),(418,441),(420,442),(422,443),(424,444),(426,445),(428,446),(430,447),(432,448),(434,449),(436,450),(438,451),(440,452),(443,453),(445,456),(447,457),(449,458),(450,459),(451,460),(452,461),(453,462),(455,465),(457,466),(458,467),(459,468),(461,469),(462,471),(463,472),(464,473),(465,474),(466,475),(468,478),(469,479),(470,480),(471,481),(472,482),(473,483),(474,486),(475,487),(476,488),(477,490),(479,493),(480,494),(481,495),(482,496),(483,497),(484,498),(485,501),(487,502),(489,505),(490,506),(491,507),(492,508),(493,509),(494,510),(496,514),(497,515),(498,516),(499,517),(500,518),(502,520),(504,524),(505,525),(506,526),(507,527),(508,528),(510,529),(511,531),(513,534),(514,535),(515,536),(516,537),(517,538),(518,539),(521,540),(524,541),(527,542),(530,543),(533,544),(534,545),(535,546),(536,547),(538,548),(539,549),(541,551),(542,553),(543,555),(545,558),(546,559),(547,560),(548,561),(550,565),(551,566),(553,567),(555,568),(557,569),(559,572),(560,573),(562,574),(564,577),(565,578),(567,579),(569,580),(571,581),(573,584),(574,585),(576,586),(578,587),(580,590),(582,591),(583,592),(584,593),(586,594),(588,595),(590,596),(592,597),(593,598),(594,599),(595,600),(596,601),(597,603),(598,605),(600,609),(601,610),(602,611),(603,612),(605,613),(606,615),(608,618),(609,619),(610,620),(612,621),(614,624),(616,625),(617,626),(618,627),(619,628),(620,629),(621,631),(622,632),(623,633),(624,634),(626,637),(627,638),(628,639),(631,642),(633,643),(636,646),(638,647),(640,648),(641,649),(642,650),(644,654),(646,655),(647,656),(648,657),(649,658),(650,659),(651,661),(652,662),(653,663),(655,666),(657,667),(659,668),(660,669),(661,670),(662,671),(663,672),(665,676),(667,677),(668,678),(669,679),(670,680),(671,681),(672,683),(673,684),(674,685),(675,686),(676,688),(677,689),(678,690),(679,691),(680,693),(681,694),(682,695),(683,696),(685,697),(686,699),(687,700),(689,702),(690,703),(691,704),(692,706),(693,708),(695,712),(696,713),(698,714),(699,715),(701,716),(703,717),(705,722),(707,723),(708,724),(710,725),(711,726),(712,727),(713,729),(714,730),(715,731),(716,732),(717,733),(719,734),(720,735),(721,736),(722,737),(723,739),(724,740),(725,742),(726,743),(727,744),(728,745),(729,746),(730,748),(731,749),(732,750),(733,751),(734,752),(735,753),(736,755),(738,757),(739,758),(740,760),(741,761),(742,762),(743,764),(744,765),(746,766),(747,768),(748,769),(749,770),(750,771),(751,772),(752,773),(753,774),(754,776),(755,777),(756,778),(757,780),(758,781),(759,782),(760,783),(761,785),(762,786),(763,787),(765,790),(766,791),(767,792),(768,795),(769,796),(770,797),(771,798),(774,799),(775,800),(776,802),(777,803),(778,804),(779,806),(780,807),(781,808),(782,810),(783,812),(784,813),(785,814),(786,815),(787,816),(788,817),(789,818),(790,819),(791,820),(792,821),(793,822),(794,824),(795,825),(796,826),(797,828),(798,829),(799,830),(800,831),(801,832),(802,833),(803,834),(804,835),(805,837),(806,839),(807,841),(808,842),(809,843),(810,844),(811,845),(812,847),(813,848),(814,849),(815,851),(816,852),(817,853),(818,854),(819,855),(820,856),(821,857),(822,858),(823,861),(824,862),(825,864),(826,865),(828,868),(830,869),(831,870),(833,871),(834,872),(835,873),(836,875),(837,876),(840,877),(843,878),(846,879),(849,880),(851,883),(853,884),(854,885),(855,886),(856,887),(858,888),(859,889),(860,890),(861,891),(862,892),(864,893),(865,894),(867,896),(868,897),(869,898),(870,899),(871,901),(872,902),(873,903),(875,905),(877,909),(878,912),(880,915),(882,916),(883,917),(884,918),(885,919),(887,920),(888,921),(889,922),(890,923),(891,924),(893,925),(895,927),(896,930),(898,933),(900,934),(901,935),(902,936),(903,937),(905,938),(906,939),(907,940),(908,941),(909,942),(910,943),(912,944),(913,945),(914,946),(915,947),(916,948),(918,949),(920,951),(921,954),(923,957),(925,958),(926,959),(927,960),(928,961),(930,962),(931,963),(932,964),(933,965),(934,966),(935,967),(936,968),(937,969),(938,970),(939,971),(940,972),(941,973),(942,974),(943,975),(945,977),(946,980),(948,983),(950,984),(951,985),(952,986),(953,987),(955,988),(956,989),(957,990),(958,991),(959,992),(960,993),(961,994),(962,995),(964,997),(965,1000),(967,1003),(969,1004),(970,1005),(971,1006),(972,1007),(974,1008),(975,1009),(976,1010),(977,1011),(978,1012),(980,1014),(981,1017),(983,1020),(985,1021),(986,1022),(987,1023),(988,1024),(990,1025),(991,1026),(992,1027),(994,1029),(995,1032),(997,1035),(999,1036),(1000,1037),(1001,1038),(1002,1039),(1004,1040),(1005,1041),(1006,1042),(1007,1043),(1008,1044),(1010,1046),(1011,1049),(1013,1052),(1015,1053),(1016,1054),(1017,1055),(1018,1056),(1020,1057),(1021,1058),(1022,1059),(1023,1060),(1024,1061),(1025,1062),(1027,1063),(1028,1064),(1029,1065),(1031,1067),(1032,1070),(1034,1073),(1036,1074),(1037,1075),(1038,1076),(1039,1077),(1041,1078),(1042,1079),(1043,1080),(1044,1081),(1045,1082),(1046,1083),(1048,1084),(1049,1085),(1050,1086),(1052,1088),(1053,1091),(1055,1094),(1057,1095),(1058,1096),(1060,1097),(1061,1098),(1062,1099),(1063,1100),(1064,1101),(1066,1102),(1067,1103),(1068,1104),(1070,1105),(1071,1106),(1072,1107),(1073,1108),(1074,1110),(1075,1111),(1077,1112),(1078,1113),(1079,1114),(1080,1116),(1082,1119),(1084,1120),(1085,1121),(1086,1122),(1087,1123),(1088,1124),(1089,1125),(1090,1126),(1091,1127),(1092,1128),(1093,1131),(1095,1134),(1097,1135),(1098,1136),(1099,1137),(1100,1138),(1101,1139),(1102,1140),(1103,1141),(1104,1142),(1105,1144),(1106,1145),(1107,1146),(1109,1148),(1110,1150),(1111,1151),(1112,1152),(1113,1153),(1114,1154),(1115,1155),(1116,1156),(1117,1157),(1118,1158),(1119,1159),(1120,1161),(1121,1164),(1123,1167),(1125,1168),(1126,1169),(1127,1170),(1128,1171),(1129,1172),(1130,1173),(1131,1174),(1132,1175),(1133,1176),(1134,1177),(1135,1178),(1136,1179),(1137,1180),(1138,1181),(1139,1182),(1140,1183),(1141,1184),(1143,1185),(1144,1186),(1145,1187),(1146,1188),(1147,1189),(1148,1190),(1149,1192),(1150,1193),(1152,1194),(1153,1195),(1154,1196),(1155,1197),(1156,1198),(1157,1199),(1158,1200),(1160,1202),(1161,1203),(1162,1204),(1163,1205),(1164,1206),(1165,1207),(1166,1208),(1168,1210),(1169,1211),(1170,1212),(1171,1213),(1172,1214),(1173,1215),(1175,1217),(1176,1218),(1178,1224),(1179,1225),(1180,1226),(1181,1227),(1182,1228),(1183,1230),(1184,1231),(1185,1232),(1186,1233),(1187,1234),(1188,1235),(1189,1236),(1190,1237),(1191,1238),(1192,1239),(1193,1240),(1194,1242),(1195,1243),(1196,1244),(1198,1245),(1199,1248),(1200,1249),(1201,1250),(1202,1251),(1204,1252),(1205,1254),(1206,1255),(1207,1256),(1208,1257),(1209,1258),(1210,1259),(1211,1261),(1212,1262),(1213,1264),(1214,1265),(1215,1266),(1216,1267),(1217,1268),(1218,1269),(1219,1271),(1220,1272),(1221,1275),(1222,1276),(1223,1277),(1224,1278),(1225,1279),(1226,1280),(1228,1281),(1229,1283),(1230,1284),(1231,1285),(1232,1286),(1235,1287),(1236,1288),(1238,1289),(1239,1290),(1240,1292),(1241,1293),(1242,1295),(1243,1296),(1244,1297),(1245,1298),(1246,1299),(1248,1300),(1250,1301),(1251,1302),(1253,1303),(1254,1304),(1255,1305),(1256,1307),(1257,1308),(1258,1309),(1259,1310),(1260,1311),(1261,1312),(1262,1313),(1263,1314),(1264,1316),(1265,1317),(1266,1318),(1267,1319),(1268,1320),(1270,1321),(1271,1322),(1272,1324),(1273,1325),(1277,1326),(1280,1327),(1282,1328),(1284,1329),(1288,1330),(1290,1331),(1291,1332),(1292,1333),(1293,1334),(1297,1335),(1300,1336),(1302,1337),(1304,1338),(1305,1339),(1306,1343),(1308,1346),(1309,1347),(1311,1348),(1313,1349),(1315,1350),(1317,1353),(1318,1354),(1320,1355),(1322,1356),(1324,1357),(1326,1358),(1328,1361),(1330,1362),(1331,1363),(1332,1364),(1334,1365),(1335,1367),(1336,1368),(1337,1369),(1338,1371),(1339,1372),(1340,1373),(1341,1375),(1342,1376),(1343,1377),(1344,1379),(1345,1380),(1347,1381),(1348,1383),(1349,1384),(1350,1385),(1351,1386),(1353,1387),(1354,1389),(1356,1390),(1357,1392),(1358,1395),(1359,1398),(1360,1399),(1361,1400),(1362,1401),(1363,1402),(1364,1403),(1365,1404),(1366,1405),(1367,1406),(1368,1407),(1370,1408),(1372,1411),(1373,1412),(1374,1413),(1376,1414),(1377,1417),(1378,1418),(1379,1419),(1380,1420),(1381,1421),(1384,1422),(1385,1423),(1386,1425),(1387,1426),(1388,1427),(1389,1428),(1390,1430),(1391,1431),(1392,1432),(1393,1433),(1394,1434),(1395,1438),(1396,1439),(1397,1440),(1398,1441),(1399,1442),(1400,1443),(1402,1445),(1403,1446),(1404,1448),(1406,1449),(1408,1450),(1409,1451),(1410,1452),(1411,1453),(1412,1454),(1413,1458),(1414,1459),(1415,1460),(1416,1461),(1417,1462),(1418,1463),(1419,1464),(1420,1465),(1422,1467),(1423,1468),(1424,1470),(1425,1471),(1426,1473),(1428,1474),(1429,1475),(1430,1479),(1431,1480),(1432,1481),(1433,1482),(1434,1483),(1435,1484),(1436,1486),(1437,1487),(1438,1488),(1439,1490),(1442,1491),(1445,1492),(1448,1493),(1451,1494),(1454,1495),(1457,1496),(1460,1497),(1463,1498),(1466,1499),(1469,1500),(1472,1501),(1475,1502),(1478,1503),(1481,1504),(1484,1505),(1487,1506),(1490,1507),(1493,1508),(1494,1509),(1495,1510),(1496,1511),(1497,1512),(1498,1513),(1499,1514),(1500,1516),(1501,1517),(1502,1521),(1503,1522),(1505,1523),(1509,1524),(1513,1525),(1517,1526),(1521,1527),(1525,1528),(1529,1529),(1530,1530),(1532,1531),(1536,1532),(1540,1533),(1544,1534),(1548,1535),(1552,1536),(1556,1537),(1560,1538),(1564,1539),(1568,1540),(1572,1541),(1576,1543),(1577,1544),(1579,1547),(1580,1548),(1581,1549),(1582,1550),(1583,1551),(1584,1552),(1585,1553),(1586,1554),(1587,1555),(1588,1557),(1590,1562),(1591,1563),(1593,1564),(1595,1565),(1597,1566),(1599,1569),(1600,1570),(1602,1571),(1604,1572),(1606,1575),(1608,1576),(1609,1577),(1610,1578),(1611,1579),(1612,1580),(1614,1581),(1616,1582),(1618,1583),(1620,1584),(1622,1585),(1623,1587),(1624,1588),(1625,1589),(1626,1590),(1627,1592),(1629,1593),(1631,1594),(1633,1595),(1635,1598),(1637,1599),(1638,1600),(1639,1601),(1640,1602),(1641,1603),(1642,1604),(1644,1608),(1645,1609),(1649,1610),(1653,1611),(1657,1612),(1661,1613),(1664,1614),(1666,1617),(1667,1618),(1669,1619),(1671,1620),(1673,1621),(1675,1622),(1678,1623),(1680,1627),(1681,1628),(1682,1629),(1683,1630),(1685,1631),(1686,1633),(1688,1636),(1689,1637),(1690,1638),(1691,1639),(1693,1640),(1694,1642),(1696,1645),(1698,1646),(1699,1647),(1700,1648),(1701,1649),(1702,1650),(1703,1651),(1705,1654),(1706,1655),(1707,1656),(1708,1657),(1710,1658),(1711,1660),(1713,1663),(1714,1664),(1715,1665),(1717,1666),(1719,1669),(1720,1670),(1721,1671),(1723,1672),(1724,1673),(1726,1674),(1727,1675),(1729,1676),(1731,1679),(1732,1680),(1733,1681),(1735,1682),(1736,1683),(1738,1684),(1740,1687),(1742,1688),(1743,1689),(1744,1690),(1745,1691),(1748,1692),(1749,1693),(1750,1694),(1751,1695),(1752,1696),(1753,1697),(1754,1698),(1755,1699),(1756,1700),(1757,1701),(1760,1702),(1761,1703),(1762,1704),(1764,1705),(1765,1707),(1766,1708),(1767,1709),(1769,1710),(1771,1711),(1772,1713),(1773,1714),(1774,1715),(1775,1716),(1776,1717),(1779,1718),(1780,1720),(1782,1721),(1783,1722),(1784,1723),(1785,1725),(1786,1727),(1787,1728),(1788,1729),(1789,1730),(1790,1732),(1797,1733),(1804,1734),(1805,1735),(1810,1737),(1811,1738),(1813,1739),(1817,1741),(1818,1742),(1819,1743),(1820,1744),(1823,1746),(1824,1747),(1826,1748),(1827,1749),(1828,1750),(1830,1751),(1831,1752),(1832,1753),(1833,1754),(1834,1756),(1835,1757),(1836,1758),(1838,1759),(1839,1760),(1840,1761),(1841,1762),(1842,1765),(1843,1766),(1844,1769),(1845,1770),(1846,1772),(1847,1773),(1848,1774),(1849,1775),(1850,1777),(1851,1778),(1852,1786),(1853,1787),(1854,1788),(1855,1789),(1856,1790),(1857,1791),(1859,1792),(1860,1793),(1862,1795),(1864,1798),(1865,1799),(1866,1800),(1867,1801),(1868,1802),(1869,1803),(1872,1804),(1873,1806),(1874,1807),(1875,1808),(1876,1809),(1878,1810),(1879,1811),(1880,1812),(1881,1813),(1882,1814),(1884,1815),(1886,1816),(1888,1817),(1890,1819),(1892,1822),(1893,1824),(1894,1825),(1895,1826),(1896,1828),(1897,1829),(1898,1830),(1899,1832),(1900,1833),(1902,1836),(1903,1837),(1904,1838),(1905,1839),(1907,1840),(1908,1842),(1910,1846),(1912,1847),(1914,1848),(1916,1849),(1917,1850),(1919,1851),(1921,1852),(1923,1853),(1924,1855),(1925,1856),(1926,1857),(1928,1858),(1929,1859),(1930,1860),(1931,1861),(1932,1862),(1934,1863),(1936,1864),(1938,1866),(1940,1870),(1942,1871),(1944,1872),(1946,1873),(1947,1874),(1948,1875),(1950,1876),(1951,1877),(1952,1878),(1953,1879),(1955,1880),(1957,1881),(1958,1882),(1959,1885),(1961,1888),(1963,1889),(1964,1890),(1965,1891),(1966,1892),(1967,1893),(1968,1894),(1969,1895),(1970,1896),(1971,1897),(1972,1898),(1973,1899),(1976,1900),(1977,1901),(1981,1903),(1982,1904),(1985,1905),(1987,1906),(1988,1908),(1989,1909),(1991,1910),(1992,1911),(1996,1913),(1998,1914),(2000,1916),(2001,1917),(2004,1919),(2005,1920),(2008,1922),(2009,1923),(2013,1925),(2014,1926),(2018,1928),(2019,1929),(2020,1930),(2022,1931),(2023,1932),(2024,1933),(2025,1934),(2026,1935),(2028,1936),(2030,1937),(2032,1939),(2033,1947),(2034,1948),(2037,1950),(2038,1951),(2039,1952),(2041,1953),(2042,1954),(2043,1955),(2047,1956),(2048,1957),(2049,1958),(2053,1959),(2054,1960),(2055,1961),(2056,1962),(2057,1964),(2058,1965),(2060,1966),(2061,1967),(2062,1968),(2063,1969),(2064,1970),(2066,1972),(2068,1975),(2070,1976),(2071,1979),(2072,1980),(2073,1982),(2075,1984),(2076,1985),(2077,1986),(2078,1987),(2081,1988),(2082,1989),(2084,1990),(2085,1991),(2086,1992),(2087,1993),(2088,1994),(2090,1995),(2092,1996),(2093,1997),(2095,1998),(2096,1999),(2098,2000),(2099,2001),(2100,2002),(2101,2003),(2102,2006),(2103,2008),(2104,2010),(2105,2011),(2107,2013),(2109,2015),(2110,2016),(2111,2017),(2112,2018),(2113,2020),(2114,2022),(2115,2023),(2117,2026),(2118,2027),(2119,2028),(2120,2029),(2122,2030),(2123,2032),(2125,2035),(2127,2036),(2128,2037),(2129,2038),(2130,2039),(2131,2040),(2132,2041),(2133,2042),(2134,2043),(2135,2044),(2136,2045),(2137,2046),(2138,2047),(2140,2049),(2141,2050),(2142,2051),(2143,2052),(2144,2054),(2145,2055),(2146,2057),(2147,2059),(2148,2060),(2149,2061),(2150,2062),(2151,2063),(2152,2064),(2153,2065),(2154,2066),(2155,2067),(2156,2068),(2157,2069),(2159,2072),(2160,2073),(2162,2074),(2164,2075),(2166,2076),(2168,2077),(2170,2078),(2172,2079),(2173,2080),(2174,2081),(2176,2082),(2177,2084),(2179,2087),(2180,2088),(2181,2089),(2183,2090),(2184,2091),(2186,2092),(2187,2093),(2189,2094),(2191,2097),(2192,2098),(2194,2099),(2196,2100),(2198,2101),(2200,2102),(2202,2103),(2204,2104),(2206,2105),(2208,2106),(2210,2107),(2212,2108),(2214,2109),(2216,2110),(2218,2111),(2220,2112),(2222,2113),(2224,2118),(2226,2119),(2227,2120),(2228,2121),(2231,2122),(2232,2123),(2233,2124),(2234,2125),(2235,2126),(2236,2127),(2237,2128),(2238,2129),(2239,2130),(2240,2131),(2241,2133),(2242,2134),(2243,2135),(2244,2136),(2245,2137),(2246,2138),(2247,2139),(2248,2140),(2249,2141),(2250,2142),(2251,2143),(2252,2144),(2253,2146),(2254,2147),(2255,2148),(2256,2149),(2257,2150),(2258,2151),(2259,2152),(2260,2153),(2261,2154),(2262,2155),(2263,2156),(2264,2157),(2265,2158),(2266,2159),(2267,2160),(2268,2161),(2269,2162),(2270,2163),(2271,2164),(2272,2165),(2274,2166),(2275,2167),(2277,2169),(2278,2170),(2279,2171),(2280,2172),(2281,2174),(2282,2175),(2283,2176),(2284,2177),(2285,2178),(2286,2179),(2287,2180),(2288,2181),(2289,2183),(2290,2184),(2291,2185),(2292,2186),(2293,2187),(2294,2188),(2295,2189),(2296,2191),(2297,2192),(2298,2193),(2299,2196),(2300,2197),(2301,2198),(2302,2199),(2303,2200),(2304,2201),(2305,2202),(2306,2203),(2307,2204),(2308,2205),(2309,2206),(2310,2207),(2311,2208),(2312,2209),(2314,2210),(2315,2211),(2316,2212),(2317,2213),(2318,2214),(2319,2215),(2320,2216),(2321,2217),(2322,2218),(2325,2219),(2326,2222),(2327,2223),(2328,2224),(2329,2225),(2332,2226),(2333,2229),(2334,2230),(2335,2231),(2336,2232),(2337,2233),(2338,2234),(2339,2235),(2340,2237),(2341,2238),(2342,2239),(2343,2240),(2344,2242),(2345,2243),(2346,2244),(2347,2245),(2348,2246),(2349,2248),(2351,2250),(2352,2251),(2353,2252),(2354,2253),(2355,2254),(2356,2255),(2357,2256),(2358,2257),(2359,2258),(2360,2259),(2361,2260),(2362,2261),(2363,2262),(2364,2263),(2365,2264),(2366,2265),(2367,2266),(2368,2267),(2369,2268),(2370,2270),(2371,2271),(2372,2272),(2373,2273),(2375,2275),(2376,2277),(2377,2278),(2378,2279),(2379,2280),(2382,2281),(2383,2282),(2384,2284),(2385,2285),(2388,2286),(2389,2288),(2390,2289),(2391,2290),(2392,2291),(2393,2292),(2394,2293),(2395,2294),(2396,2295),(2397,2296),(2398,2297),(2399,2298),(2400,2302),(2401,2303),(2402,2304),(2403,2305),(2404,2306),(2405,2307),(2406,2308),(2407,2309),(2408,2310),(2409,2311),(2410,2312),(2411,2313),(2414,2314),(2416,2315),(2417,2316),(2418,2317),(2420,2318),(2421,2319),(2422,2320),(2424,2321),(2425,2322),(2428,2323),(2429,2324),(2432,2325),(2434,2327),(2436,2328),(2437,2329),(2438,2330),(2439,2331),(2442,2332),(2443,2333),(2446,2334),(2447,2336),(2448,2337),(2449,2338),(2450,2339),(2451,2340),(2452,2341),(2453,2342),(2454,2343),(2455,2347),(2456,2348),(2457,2349),(2458,2350),(2459,2351),(2460,2352),(2461,2353),(2462,2354),(2463,2355),(2464,2356),(2465,2357),(2466,2358),(2467,2359),(2468,2361),(2469,2362),(2470,2363),(2471,2364),(2472,2365),(2473,2366),(2474,2367),(2476,2368),(2477,2369),(2479,2370),(2482,2371),(2484,2372),(2485,2373),(2486,2374),(2487,2375),(2488,2376),(2489,2377),(2490,2378),(2491,2379),(2492,2380),(2493,2382),(2494,2383),(2495,2384),(2496,2385),(2497,2386),(2498,2387),(2499,2388),(2500,2389),(2501,2390),(2502,2391),(2503,2392),(2504,2393),(2505,2394),(2506,2395),(2508,2396),(2509,2397),(2511,2399),(2512,2400),(2513,2401),(2514,2402),(2515,2403),(2516,2404),(2517,2405),(2518,2406),(2519,2407),(2520,2409),(2522,2411),(2523,2412),(2524,2413),(2526,2414),(2527,2415),(2529,2418),(2530,2419),(2531,2420),(2532,2421),(2533,2423),(2534,2424),(2535,2426),(2536,2427),(2537,2428),(2538,2429),(2539,2430),(2540,2431),(2541,2432),(2542,2436),(2543,2437),(2544,2438),(2545,2439),(2546,2440),(2547,2441),(2551,2443),(2552,2445),(2553,2446),(2554,2447),(2555,2448),(2556,2449),(2557,2450),(2558,2451),(2560,2452),(2563,2453),(2564,2454),(2565,2455),(2566,2456),(2567,2457),(2568,2460),(2569,2461),(2570,2462),(2571,2463),(2572,2464),(2573,2465),(2575,2468),(2577,2469),(2578,2470),(2579,2471),(2580,2472),(2581,2473),(2582,2474),(2583,2475),(2584,2476),(2585,2477),(2586,2478),(2587,2479),(2588,2480),(2589,2481),(2590,2482),(2595,2483),(2596,2484),(2599,2485),(2601,2487),(2602,2488),(2603,2489),(2604,2490),(2605,2491),(2606,2492),(2607,2493),(2608,2494),(2609,2495),(2610,2496),(2611,2497),(2612,2498),(2614,2501),(2615,2502),(2616,2503),(2617,2504),(2618,2505),(2619,2506),(2620,2508),(2621,2509),(2622,2510),(2623,2511),(2624,2512),(2625,2513),(2626,2514),(2627,2515),(2628,2516),(2629,2517),(2630,2519),(2631,2520),(2632,2521),(2633,2522),(2634,2523),(2635,2524),(2636,2525),(2637,2526),(2638,2527),(2643,2528),(2644,2529),(2645,2530),(2646,2531),(2647,2532),(2648,2533),(2649,2534),(2650,2535),(2651,2536),(2652,2537),(2654,2538),(2655,2539),(2656,2540),(2658,2542),(2659,2543),(2660,2545),(2661,2546),(2662,2547),(2663,2548),(2664,2549),(2665,2550),(2666,2552),(2667,2553),(2669,2554),(2673,2555),(2674,2556),(2680,2557),(2684,2558),(2685,2559),(2688,2560),(2692,2561),(2693,2562),(2700,2563),(2704,2564),(2705,2565),(2709,2566),(2713,2567),(2714,2568),(2718,2569),(2723,2571),(2724,2572),(2728,2574),(2729,2575),(2730,2576),(2731,2577),(2732,2579),(2733,2580),(2734,2581),(2735,2582),(2736,2584),(2737,2585),(2738,2586),(2739,2587),(2740,2588),(2741,2589),(2742,2590),(2743,2591),(2744,2592),(2745,2593),(2746,2594),(2747,2595),(2748,2596),(2750,2597),(2751,2598),(2752,2599),(2753,2600),(2754,2601),(2756,2602),(2757,2603),(2758,2604),(2759,2605),(2760,2607),(2761,2608),(2762,2609),(2763,2610),(2764,2611),(2765,2612),(2766,2613),(2767,2614),(2768,2616),(2769,2617),(2770,2618),(2771,2619),(2772,2620),(2773,2621),(2774,2623),(2775,2624),(2776,2625),(2777,2627),(2778,2628),(2779,2629),(2780,2630),(2781,2631),(2782,2632),(2783,2633),(2784,2634),(2789,2635),(2790,2636),(2791,2637),(2796,2638),(2798,2640),(2800,2641),(2801,2643),(2802,2644),(2803,2645),(2804,2646),(2805,2647),(2806,2648),(2807,2649),(2808,2651),(2809,2652),(2810,2653),(2811,2655),(2812,2656),(2813,2657),(2814,2658),(2815,2659),(2816,2660),(2817,2661),(2818,2662),(2819,2663),(2820,2664),(2821,2665),(2822,2666),(2823,2667),(2824,2668),(2825,2669),(2826,2670),(2827,2671),(2828,2673),(2829,2674),(2830,2675),(2831,2676),(2832,2677),(2833,2678),(2834,2679),(2835,2680),(2840,2681),(2842,2683),(2844,2684),(2845,2686),(2846,2687),(2847,2688),(2848,2689),(2849,2690),(2850,2691),(2851,2692),(2852,2694),(2853,2695),(2854,2696),(2855,2697),(2856,2698),(2857,2699),(2858,2700),(2859,2701),(2862,2702),(2863,2703),(2864,2704),(2865,2705),(2866,2706),(2867,2707),(2868,2708),(2869,2709),(2870,2711),(2871,2712),(2872,2713),(2873,2714),(2874,2715),(2875,2716),(2876,2717),(2877,2718),(2878,2719),(2879,2720),(2880,2721),(2881,2722),(2882,2723),(2883,2724),(2886,2725),(2887,2726),(2891,2727),(2892,2728),(2893,2729),(2894,2730),(2895,2731),(2896,2732),(2897,2733),(2899,2734),(2900,2735),(2903,2736),(2904,2737),(2907,2739),(2908,2740),(2909,2741),(2910,2742),(2911,2743),(2914,2744),(2915,2745),(2916,2747),(2917,2748),(2918,2749),(2919,2750),(2920,2751),(2921,2752),(2922,2753),(2923,2754),(2924,2756),(2926,2759),(2928,2760),(2929,2761),(2930,2762),(2931,2763),(2932,2764),(2933,2765),(2934,2766),(2935,2767),(2936,2768),(2937,2769),(2938,2770),(2939,2771),(2940,2772),(2941,2773),(2942,2774),(2943,2775),(2944,2776),(2947,2777),(2950,2778),(2951,2779),(2952,2780),(2953,2781),(2957,2782),(2958,2783),(2959,2784),(2962,2785),(2963,2786),(2969,2787),(2970,2788),(2972,2789),(2978,2790),(2979,2791),(2980,2792),(2982,2793),(2984,2795),(2985,2796),(2991,2797),(2992,2798),(2994,2799),(3000,2800),(3001,2801),(3002,2802),(3003,2804),(3004,2805),(3005,2806),(3006,2807),(3007,2808),(3008,2809),(3009,2810),(3010,2812),(3011,2813),(3012,2814),(3013,2815),(3014,2816),(3015,2817),(3017,2820),(3019,2821),(3020,2822),(3021,2823),(3022,2824),(3023,2825),(3024,2826),(3025,2827),(3026,2828),(3027,2829),(3028,2830),(3029,2831),(3030,2832),(3031,2833),(3032,2834),(3033,2835),(3034,2836),(3035,2837),(3036,2838),(3037,2839),(3039,2840),(3043,2841),(3044,2842),(3045,2843),(3046,2844),(3047,2845),(3048,2846),(3049,2847),(3050,2848),(3052,2850),(3053,2851),(3056,2852),(3059,2853),(3060,2854),(3063,2855),(3064,2856),(3068,2857),(3069,2858),(3070,2859),(3071,2860),(3072,2861),(3073,2862),(3074,2863),(3075,2864),(3076,2867),(3077,2868),(3078,2869),(3079,2870),(3080,2871),(3081,2872),(3083,2875),(3085,2876),(3086,2877),(3087,2878),(3088,2879),(3089,2880),(3090,2881),(3091,2882),(3092,2883),(3093,2884),(3094,2885),(3095,2886),(3096,2887),(3097,2888),(3098,2889),(3101,2890),(3102,2891),(3103,2892),(3104,2893),(3106,2894),(3107,2895),(3108,2896),(3110,2898),(3111,2899),(3114,2900),(3115,2901),(3118,2902),(3119,2903),(3120,2904),(3124,2905),(3125,2907),(3126,2908),(3127,2909),(3128,2910),(3129,2911),(3130,2912),(3131,2914),(3132,2915),(3133,2916),(3134,2917),(3135,2918),(3136,2919),(3138,2922),(3140,2923),(3141,2924),(3142,2925),(3143,2926),(3144,2927),(3145,2928),(3146,2929),(3147,2930),(3148,2931),(3149,2932),(3150,2933),(3151,2934),(3152,2935),(3153,2936),(3154,2937),(3155,2939),(3156,2940),(3157,2941),(3159,2942),(3161,2943),(3164,2944),(3165,2945),(3166,2946),(3167,2947),(3168,2948),(3169,2949),(3170,2950),(3171,2951),(3172,2953),(3173,2954),(3174,2955),(3175,2956),(3176,2957),(3179,2958),(3181,2961),(3183,2962),(3184,2963),(3185,2964),(3186,2965),(3187,2966),(3188,2967),(3189,2968),(3190,2969),(3191,2970),(3192,2971),(3193,2972),(3194,2973),(3195,2974),(3196,2975),(3197,2976),(3198,2978),(3199,2979),(3200,2980),(3203,2981),(3204,2982),(3205,2983),(3206,2984),(3207,2985),(3208,2986),(3209,2987),(3210,2988),(3211,2990),(3212,2991),(3213,2992),(3214,2993),(3215,2994),(3218,2995),(3220,2998),(3222,2999),(3223,3000),(3224,3001),(3225,3002),(3226,3003),(3227,3004),(3228,3005),(3229,3006),(3230,3007),(3231,3008),(3232,3009),(3233,3010),(3234,3011),(3235,3012),(3236,3013),(3242,3014),(3243,3015),(3244,3016),(3250,3017),(3251,3018),(3252,3019),(3253,3020),(3254,3021),(3255,3022),(3256,3023),(3257,3024),(3258,3025),(3259,3027),(3260,3028),(3261,3029),(3262,3030),(3263,3031),(3264,3032),(3266,3035),(3268,3036),(3269,3037),(3270,3038),(3271,3039),(3272,3040),(3273,3041),(3274,3042),(3275,3043),(3276,3044),(3277,3045),(3278,3046),(3279,3047),(3280,3048),(3281,3049),(3282,3050),(3288,3051),(3289,3052),(3290,3053),(3296,3054),(3297,3055),(3298,3056),(3299,3057),(3300,3058),(3301,3059),(3302,3060),(3303,3061),(3304,3062),(3305,3064),(3306,3065),(3307,3066),(3308,3067),(3309,3068),(3310,3069),(3312,3072),(3314,3073),(3315,3074),(3316,3075),(3317,3076),(3318,3077),(3319,3078),(3320,3079),(3321,3080),(3322,3081),(3323,3082),(3324,3083),(3325,3084),(3326,3085),(3327,3086),(3328,3087),(3334,3088),(3335,3089),(3336,3090),(3342,3091),(3343,3092),(3344,3093),(3345,3094),(3346,3095),(3347,3096),(3348,3097),(3349,3098),(3350,3099),(3351,3101),(3352,3102),(3353,3103),(3354,3104),(3355,3105),(3356,3106),(3358,3109),(3360,3110),(3361,3111),(3362,3112),(3363,3113),(3364,3114),(3365,3115),(3366,3116),(3367,3117),(3368,3118),(3369,3119),(3370,3120),(3371,3121),(3372,3122),(3373,3123),(3374,3124),(3375,3125),(3376,3126),(3377,3127),(3378,3128),(3379,3129),(3380,3130),(3381,3131),(3382,3132),(3383,3133),(3384,3134),(3385,3135),(3386,3137),(3387,3138),(3388,3139),(3389,3140),(3390,3141),(3391,3142),(3393,3145),(3395,3146),(3396,3147),(3397,3148),(3398,3149),(3399,3150),(3400,3151),(3401,3152),(3402,3153),(3403,3154),(3404,3155),(3405,3156),(3406,3157),(3407,3158),(3408,3159),(3409,3160),(3410,3161),(3411,3162),(3412,3163),(3413,3164),(3414,3165),(3415,3166),(3416,3167),(3417,3168),(3418,3169),(3419,3170),(3420,3171),(3421,3173),(3422,3174),(3423,3175),(3424,3176),(3425,3177),(3426,3178),(3428,3181),(3430,3182),(3431,3183),(3432,3184),(3433,3185),(3434,3186),(3435,3187),(3436,3188),(3437,3189),(3438,3190),(3439,3191),(3440,3192),(3441,3193),(3442,3194),(3443,3195),(3444,3196),(3445,3197),(3446,3198),(3447,3199),(3448,3200),(3449,3201),(3450,3202),(3451,3203),(3452,3204),(3453,3205),(3454,3206),(3455,3207),(3456,3208),(3457,3209),(3458,3210),(3459,3211),(3460,3212),(3461,3213),(3462,3214),(3463,3215),(3464,3216),(3465,3218),(3466,3219),(3467,3220),(3468,3221),(3469,3222),(3470,3223),(3472,3226),(3474,3227),(3475,3228),(3476,3229),(3477,3230),(3478,3231),(3479,3232),(3480,3233),(3481,3234),(3482,3235),(3483,3236),(3484,3237),(3485,3238),(3486,3239),(3487,3240),(3488,3241),(3489,3242),(3490,3243),(3491,3244),(3492,3245),(3493,3246),(3494,3247),(3495,3248),(3496,3249),(3497,3250),(3498,3251),(3499,3253),(3500,3254),(3501,3255),(3502,3256),(3503,3257),(3504,3259),(3505,3260),(3506,3261),(3507,3262),(3508,3263),(3509,3264),(3510,3267),(3511,3268),(3512,3269),(3513,3270),(3514,3271),(3515,3272),(3516,3273),(3517,3274),(3518,3275),(3519,3277),(3521,3278),(3522,3279),(3523,3280),(3524,3281),(3525,3282),(3526,3283),(3527,3284),(3528,3285),(3529,3286),(3530,3287),(3531,3288),(3532,3289),(3533,3290),(3539,3291),(3540,3292),(3541,3293),(3544,3294),(3547,3295),(3549,3296),(3550,3297),(3553,3298),(3556,3299),(3558,3300),(3559,3301),(3562,3302),(3565,3303),(3567,3304),(3568,3305),(3571,3306),(3577,3307),(3579,3308),(3580,3309),(3586,3310),(3587,3311),(3588,3312),(3590,3313),(3596,3315),(3601,3318),(3602,3319),(3604,3320),(3610,3322),(3614,3325),(3616,3327),(3617,3328),(3618,3329),(3619,3330),(3620,3331),(3621,3332),(3622,3333),(3623,3334),(3625,3335),(3626,3336),(3627,3337),(3628,3338),(3631,3339),(3632,3340),(3637,3342),(3638,3344),(3639,3345),(3642,3346),(3645,3347),(3647,3348),(3648,3349),(3651,3350),(3654,3351),(3656,3352),(3657,3353),(3660,3354),(3663,3355),(3665,3356),(3666,3357),(3669,3358),(3675,3359),(3677,3360),(3678,3361),(3684,3362),(3685,3363),(3686,3364),(3688,3365),(3694,3367),(3698,3370),(3699,3371),(3701,3372),(3707,3374),(3710,3377),(3711,3379),(3712,3380),(3713,3381),(3714,3382),(3715,3383),(3716,3384),(3717,3385),(3718,3386),(3719,3390),(3720,3391),(3721,3392),(3722,3393),(3723,3394),(3724,3395),(3726,3396),(3728,3397),(3729,3399),(3731,3400),(3732,3401),(3733,3402),(3734,3403),(3735,3404),(3736,3405),(3737,3406),(3738,3407),(3739,3408),(3740,3409),(3741,3410),(3743,3411),(3744,3412),(3746,3413),(3747,3414),(3748,3415),(3749,3416),(3750,3417),(3751,3418),(3752,3419),(3753,3420),(3754,3425),(3755,3426),(3756,3427),(3757,3428),(3758,3429),(3759,3431),(3761,3434),(3762,3435),(3764,3439),(3766,3440),(3767,3441),(3768,3442),(3769,3443),(3770,3444),(3771,3445),(3772,3446),(3773,3447),(3774,3448),(3775,3449),(3776,3450),(3777,3451),(3782,3452),(3783,3453),(3785,3454),(3786,3456),(3787,3457),(3788,3458),(3789,3459),(3790,3460),(3791,3462),(3792,3463),(3793,3464),(3794,3465),(3795,3466),(3796,3467),(3797,3470),(3798,3471),(3799,3472),(3800,3473),(3801,3474),(3802,3475),(3803,3476),(3804,3477),(3806,3478),(3807,3479),(3808,3480),(3809,3481),(3811,3482),(3814,3483),(3816,3485),(3819,3486),(3820,3488),(3821,3493),(3822,3494),(3823,3495),(3824,3496),(3825,3497),(3826,3498),(3827,3499),(3828,3500),(3829,3501),(3830,3503),(3831,3504),(3832,3505),(3833,3506),(3835,3507),(3836,3508),(3837,3509),(3838,3510),(3839,3511),(3844,3512),(3845,3513),(3848,3514),(3849,3515),(3853,3517),(3855,3520),(3856,3521),(3865,3522),(3867,3524),(3868,3525),(3877,3526),(3879,3528),(3880,3529),(3889,3530),(3891,3532),(3892,3533),(3896,3534),(3902,3535),(3904,3537),(3905,3538),(3912,3540),(3913,3541),(3922,3542),(3925,3545),(3934,3546),(3936,3548),(3937,3552),(3938,3553),(3939,3554),(3940,3555),(3941,3556),(3942,3557),(3944,3558),(3946,3559),(3947,3561),(3949,3562),(3950,3563),(3951,3564),(3952,3565),(3953,3566),(3954,3567),(3955,3568),(3956,3569),(3957,3570),(3958,3571),(3959,3572),(3960,3573),(3961,3574),(3962,3575),(3963,3576),(3964,3577),(3965,3578),(3966,3579),(3967,3580),(3968,3581),(3969,3582),(3971,3584),(3972,3585),(3973,3586),(3974,3587),(3975,3588),(3977,3591),(3978,3593),(3979,3594),(3980,3595),(3981,3600),(3982,3601),(3983,3602),(3984,3603),(3985,3604),(3986,3607),(3987,3608),(3989,3612),(3991,3613),(3992,3614),(3993,3615),(3994,3616),(3995,3617),(4000,3618),(4002,3619),(4003,3620),(4004,3621),(4005,3622),(4006,3623),(4007,3624),(4009,3625),(4010,3626),(4011,3627),(4012,3628),(4013,3630),(4014,3631),(4015,3632),(4016,3633),(4017,3634),(4018,3635),(4019,3636),(4020,3637),(4023,3638),(4024,3639),(4025,3640),(4026,3641),(4027,3642),(4029,3644),(4030,3646),(4031,3647),(4032,3648),(4033,3649),(4034,3650),(4035,3651),(4036,3652),(4037,3653),(4038,3654),(4039,3655),(4044,3656),(4045,3657),(4046,3658),(4047,3659),(4048,3660),(4050,3662),(4051,3664),(4053,3666),(4054,3667),(4055,3668),(4056,3669),(4057,3670),(4058,3671),(4060,3673),(4061,3675),(4062,3677),(4063,3678),(4064,3679),(4065,3680),(4066,3681),(4067,3682),(4068,3683),(4069,3684),(4070,3685),(4071,3686),(4072,3687),(4073,3688),(4074,3689),(4075,3690),(4076,3691),(4077,3692),(4078,3693),(4079,3694),(4080,3695),(4081,3696),(4082,3697),(4083,3698),(4085,3700),(4086,3701),(4087,3702),(4089,3705),(4090,3706),(4091,3708),(4092,3709),(4095,3710),(4096,3712),(4098,3715),(4100,3716),(4101,3717),(4102,3718),(4103,3719),(4104,3720),(4107,3721),(4110,3722),(4111,3723),(4112,3725),(4113,3726),(4114,3727),(4115,3728),(4116,3730),(4117,3731),(4119,3734),(4121,3735),(4123,3736),(4125,3737),(4126,3738),(4127,3739),(4128,3740),(4129,3741),(4132,3742),(4133,3743),(4134,3744),(4136,3745),(4137,3747),(4138,3748),(4139,3749),(4141,3750),(4143,3751),(4144,3753),(4145,3754),(4146,3755),(4147,3756),(4148,3757),(4151,3758),(4152,3760),(4154,3761),(4155,3763),(4159,3764),(4163,3765),(4164,3766),(4165,3767),(4166,3768),(4167,3770),(4168,3771),(4169,3772),(4170,3773),(4172,3774),(4173,3776),(4174,3778),(4176,3781),(4177,3782),(4178,3783),(4179,3784),(4180,3785),(4181,3786),(4182,3787),(4183,3788),(4187,3790),(4188,3791),(4191,3792),(4193,3793),(4194,3795),(4195,3796),(4197,3797),(4198,3798),(4202,3800),(4204,3801),(4205,3803),(4207,3804),(4209,3805),(4210,3807),(4211,3809),(4213,3810),(4214,3811),(4215,3812),(4216,3813),(4217,3814),(4218,3815),(4222,3817),(4223,3818),(4226,3819),(4228,3820),(4229,3822),(4230,3823),(4232,3824),(4233,3825),(4237,3827),(4239,3828),(4240,3830),(4242,3831),(4244,3832),(4246,3833),(4248,3834),(4249,3836),(4251,3839),(4253,3840),(4254,3841),(4255,3842),(4256,3843),(4257,3844),(4258,3845),(4261,3846),(4262,3847),(4266,3849),(4267,3850),(4270,3851),(4272,3852),(4273,3854),(4274,3855),(4276,3856),(4277,3857),(4281,3859),(4283,3860),(4286,3862),(4287,3864),(4291,3866),(4292,3867),(4293,3868),(4297,3869),(4298,3870),(4299,3871),(4300,3872),(4302,3873),(4303,3874),(4304,3875),(4306,3876),(4307,3877),(4308,3878),(4309,3879),(4311,3880),(4313,3883),(4315,3885),(4316,3886),(4317,3887),(4319,3888),(4320,3889),(4321,3890),(4322,3891),(4323,3892),(4325,3893),(4326,3894),(4328,3895),(4329,3896),(4330,3897),(4331,3898),(4332,3899),(4334,3900),(4336,3901),(4338,3902),(4340,3905),(4343,3907),(4346,3909),(4348,3912),(4350,3913),(4351,3914),(4352,3915),(4353,3916),(4354,3917),(4355,3918),(4356,3919),(4359,3920),(4360,3921),(4364,3923),(4365,3924),(4368,3925),(4370,3926),(4371,3928),(4372,3929),(4374,3930),(4375,3931),(4379,3933),(4381,3934),(4382,3936),(4388,3937),(4394,3938),(4398,3939),(4399,3940),(4400,3941),(4402,3942),(4403,3943),(4404,3944),(4405,3945),(4406,3946),(4408,3947),(4409,3948),(4410,3949),(4411,3950),(4412,3952),(4413,3953),(4414,3955),(4415,3961),(4416,3962),(4417,3963),(4418,3964),(4419,3966),(4420,3967),(4421,3968),(4422,3969),(4423,3970),(4424,3971),(4426,3972),(4427,3974),(4428,3975),(4429,3976),(4430,3977),(4431,3978),(4432,3979),(4434,3980),(4435,3981),(4437,3982),(4438,3983),(4440,3984),(4441,3986),(4444,3987),(4445,3989),(4447,3992),(4448,3994),(4451,3995),(4452,3997),(4453,3999),(4455,4002),(4456,4003),(4457,4004),(4458,4005),(4459,4006),(4460,4007),(4461,4008),(4462,4009),(4464,4011),(4466,4015),(4468,4016),(4469,4017),(4470,4018),(4473,4019),(4476,4020),(4477,4022),(4478,4023),(4479,4024),(4480,4025),(4481,4026),(4482,4027),(4483,4028),(4484,4029),(4485,4030),(4486,4031),(4488,4032),(4489,4033),(4490,4034),(4491,4035),(4492,4036),(4493,4037),(4494,4038),(4495,4039),(4496,4040),(4497,4041),(4498,4042),(4499,4043),(4500,4044),(4501,4045),(4502,4046),(4503,4047),(4504,4048),(4505,4049),(4507,4050),(4508,4051),(4509,4052),(4510,4053),(4512,4055),(4513,4056),(4515,4057),(4516,4058),(4517,4059),(4518,4060),(4519,4063),(4520,4066),(4521,4067),(4522,4068),(4523,4069),(4524,4070),(4525,4071),(4526,4072),(4527,4073),(4528,4074),(4529,4075),(4531,4076),(4532,4077),(4533,4078),(4535,4079),(4536,4080),(4537,4081),(4538,4082),(4539,4083),(4540,4084),(4541,4085),(4542,4088),(4543,4089),(4544,4090),(4545,4091),(4546,4092),(4547,4095),(4548,4096),(4551,4097),(4554,4098),(4556,4099),(4557,4100),(4558,4101),(4561,4102),(4562,4103),(4563,4104),(4564,4105),(4565,4106),(4568,4108),(4570,4110),(4572,4111),(4573,4112),(4577,4113),(4580,4114),(4581,4115),(4584,4116),(4589,4117),(4590,4119),(4594,4120),(4598,4121),(4602,4122),(4605,4123),(4606,4124),(4609,4125),(4614,4126),(4615,4128),(4619,4129),(4620,4130),(4621,4131),(4622,4132),(4626,4133),(4627,4134),(4628,4135),(4630,4136),(4631,4137),(4632,4138),(4636,4139),(4637,4140),(4638,4141),(4642,4142),(4646,4143),(4651,4144),(4653,4145),(4654,4147),(4658,4148),(4659,4149),(4660,4150),(4662,4151),(4664,4152),(4665,4153),(4667,4154),(4669,4157),(4670,4158),(4672,4159),(4673,4160),(4674,4161),(4675,4162),(4676,4163),(4677,4164),(4678,4165),(4681,4166),(4683,4168),(4686,4169),(4687,4170),(4688,4171),(4691,4172),(4692,4174),(4694,4175),(4695,4176),(4697,4177),(4698,4178),(4699,4179),(4700,4180),(4701,4181),(4702,4182),(4703,4183),(4704,4184),(4705,4186),(4708,4187),(4711,4188),(4713,4190),(4714,4191),(4715,4192),(4716,4193),(4717,4194),(4718,4195),(4719,4196),(4720,4197),(4721,4198),(4723,4200),(4724,4203),(4725,4204),(4726,4205),(4727,4206),(4728,4207),(4729,4208),(4730,4209),(4731,4211),(4732,4214),(4733,4215),(4734,4216),(4735,4217),(4736,4218),(4737,4219),(4738,4221),(4739,4223),(4740,4226),(4741,4227),(4742,4228),(4743,4229),(4744,4230),(4745,4231),(4746,4232),(4747,4233),(4748,4234),(4749,4235),(4750,4236),(4752,4237),(4754,4238),(4755,4240),(4756,4242),(4757,4243),(4758,4244),(4759,4245),(4760,4246),(4761,4247),(4765,4248),(4766,4249),(4768,4250),(4769,4251),(4770,4252),(4774,4253),(4775,4254),(4776,4255),(4780,4256),(4781,4257),(4782,4258),(4784,4259),(4785,4261),(4786,4262),(4787,4263),(4788,4264),(4789,4265),(4790,4266),(4791,4267),(4792,4268),(4797,4269),(4799,4270),(4800,4271),(4801,4272),(4802,4273),(4803,4274),(4804,4275),(4805,4276),(4810,4277),(4812,4278),(4813,4279),(4814,4280),(4815,4281),(4816,4282),(4817,4283),(4818,4284),(4821,4285),(4823,4287),(4824,4288),(4826,4289),(4827,4290),(4828,4291),(4829,4292),(4830,4293),(4831,4294),(4832,4295),(4833,4296),(4834,4297),(4835,4298),(4836,4299),(4837,4300),(4840,4301),(4843,4303),(4845,4305),(4846,4306),(4848,4307),(4849,4308),(4850,4309),(4851,4310),(4852,4311),(4853,4313),(4854,4314),(4855,4315),(4856,4316),(4857,4317),(4858,4318),(4859,4319),(4860,4320),(4865,4321),(4867,4322),(4868,4323),(4869,4324),(4870,4325),(4871,4326),(4872,4327),(4873,4328),(4878,4329),(4880,4330),(4882,4332),(4883,4333),(4884,4334),(4885,4335),(4886,4336),(4887,4337),(4890,4338),(4893,4340),(4895,4342),(4896,4343),(4898,4344),(4899,4345),(4900,4346),(4901,4347),(4902,4348),(4903,4349),(4904,4351),(4905,4352),(4906,4353),(4907,4356),(4908,4357),(4909,4358),(4910,4359),(4911,4360),(4912,4361),(4913,4362),(4916,4364),(4917,4365),(4918,4366),(4919,4367),(4920,4368),(4921,4370),(4922,4371),(4923,4374),(4924,4375),(4925,4376),(4926,4377),(4927,4378),(4928,4379),(4930,4380),(4931,4383),(4932,4384),(4933,4385),(4934,4386),(4935,4387),(4936,4388),(4938,4389),(4939,4392),(4940,4393),(4941,4394),(4942,4395),(4943,4396),(4944,4397),(4946,4401),(4947,4402),(4948,4403),(4949,4404),(4950,4405),(4951,4406),(4952,4407),(4953,4408),(4955,4409),(4956,4411),(4957,4412),(4958,4413),(4959,4414),(4960,4415),(4962,4417),(4963,4419),(4964,4421),(4965,4423),(4968,4426),(4970,4427),(4971,4428),(4972,4429),(4973,4430),(4974,4431),(4976,4432),(4978,4433),(4979,4435),(4980,4436),(4981,4437),(4982,4438),(4983,4439),(4984,4440),(4985,4441),(4986,4443),(4987,4444),(4988,4445),(4993,4446),(4995,4447),(4996,4448),(4997,4450),(4998,4451),(4999,4452),(5000,4453),(5001,4454),(5002,4455),(5003,4456),(5004,4457),(5005,4458),(5006,4459),(5008,4460),(5009,4461),(5014,4462),(5015,4463),(5016,4464),(5017,4465),(5018,4466),(5019,4467),(5020,4468),(5021,4470),(5024,4471),(5025,4474),(5026,4477),(5027,4478),(5028,4479),(5029,4480),(5030,4481),(5031,4482),(5032,4483),(5033,4484),(5034,4485),(5035,4486),(5036,4487),(5037,4488),(5038,4489),(5041,4490),(5043,4492),(5044,4494),(5045,4495),(5046,4496),(5047,4497),(5048,4500),(5049,4501),(5050,4502),(5052,4503),(5054,4504),(5055,4505),(5059,4506),(5062,4507),(5063,4508),(5064,4509),(5065,4510),(5066,4511),(5067,4512),(5068,4513),(5069,4514),(5071,4515),(5072,4516),(5073,4517),(5074,4518),(5075,4520),(5077,4521),(5078,4522),(5079,4523),(5080,4524),(5081,4525),(5082,4526),(5084,4527),(5085,4528),(5087,4529),(5088,4531),(5089,4532),(5090,4533),(5091,4534),(5092,4535),(5093,4536),(5094,4537),(5095,4538),(5096,4539),(5097,4540),(5098,4541),(5099,4542),(5100,4543),(5101,4544),(5104,4546),(5106,4549),(5107,4552),(5108,4553),(5109,4554),(5110,4555),(5111,4556),(5112,4557),(5113,4558),(5114,4559),(5116,4560),(5117,4561),(5118,4562),(5120,4563),(5121,4565),(5122,4566),(5123,4567),(5125,4568),(5127,4571),(5128,4572),(5129,4573),(5130,4574),(5132,4575),(5133,4576),(5134,4577),(5135,4578),(5136,4580),(5137,4581),(5138,4582),(5139,4583),(5140,4584),(5144,4585),(5145,4586),(5146,4588),(5147,4589),(5148,4590),(5149,4591),(5150,4592),(5151,4593),(5152,4594),(5153,4595),(5154,4596),(5155,4597),(5158,4598),(5159,4599),(5160,4600),(5161,4601),(5162,4602),(5163,4603),(5164,4604),(5165,4605),(5166,4606),(5167,4607),(5168,4608),(5169,4609),(5171,4611),(5172,4612),(5173,4613),(5174,4614),(5175,4615),(5176,4616),(5177,4617),(5178,4618),(5179,4619),(5180,4620),(5181,4621),(5184,4622),(5185,4623),(5188,4625),(5192,4633),(5193,4634),(5194,4635),(5195,4636),(5196,4637),(5197,4638),(5198,4639),(5199,4640),(5200,4641),(5201,4642),(5202,4643),(5203,4644),(5204,4645),(5205,4646),(5206,4647),(5207,4649),(5208,4650),(5209,4652),(5210,4653),(5211,4655),(5212,4656),(5213,4657),(5215,4659),(5216,4662),(5217,4663),(5218,4664),(5219,4665),(5220,4666),(5221,4667),(5222,4668),(5223,4669),(5224,4670),(5225,4671),(5226,4672),(5227,4673),(5228,4674),(5229,4675),(5230,4676),(5231,4677),(5232,4679),(5233,4680),(5234,4681),(5235,4682),(5236,4684),(5237,4685),(5238,4686),(5239,4687),(5241,4689),(5242,4690),(5243,4691),(5244,4692),(5245,4695),(5246,4696),(5247,4697),(5248,4698),(5249,4700),(5250,4701),(5251,4702),(5252,4703),(5253,4704),(5254,4705),(5255,4706),(5256,4707),(5257,4708),(5258,4709),(5259,4710),(5260,4711),(5261,4712),(5262,4714),(5263,4716),(5264,4717),(5265,4718),(5266,4719),(5267,4720),(5268,4721),(5269,4722),(5270,4723),(5271,4724),(5272,4726),(5273,4727),(5274,4729),(5275,4730),(5276,4732),(5277,4733),(5278,4734),(5279,4735),(5280,4737),(5281,4738),(5282,4739),(5283,4740),(5284,4741),(5285,4742),(5286,4743),(5287,4744),(5288,4745),(5289,4747),(5290,4748),(5291,4749),(5292,4750),(5293,4752),(5294,4753),(5295,4754),(5296,4755),(5297,4756),(5298,4758),(5299,4759),(5300,4760),(5301,4761),(5302,4762),(5303,4764),(5304,4765),(5305,4766),(5306,4767),(5307,4769),(5308,4770),(5309,4772),(5310,4773),(5311,4774),(5312,4775),(5313,4777),(5314,4778),(5315,4779),(5316,4781),(5317,4782),(5318,4784),(5319,4785),(5320,4786),(5321,4787),(5322,4789),(5323,4790),(5324,4791),(5325,4792),(5326,4793),(5327,4794),(5328,4795),(5329,4797),(5330,4798),(5331,4800),(5332,4801),(5333,4802),(5334,4803),(5335,4804),(5336,4805),(5337,4806),(5338,4807),(5339,4808),(5340,4809),(5341,4810),(5342,4811),(5343,4812),(5344,4813),(5345,4814),(5346,4815),(5347,4816),(5348,4817),(5349,4818),(5350,4819),(5351,4821),(5352,4822),(5353,4823),(5354,4824),(5355,4825),(5356,4826),(5357,4827),(5358,4828),(5359,4829),(5361,4831),(5362,4832),(5363,4834),(5364,4835),(5365,4837),(5366,4838),(5367,4841),(5368,4842),(5369,4843),(5370,4844),(5371,4845),(5372,4846),(5373,4847),(5374,4848),(5375,4849),(5376,4850),(5377,4852),(5378,4853),(5379,4854),(5380,4855),(5381,4856),(5382,4857),(5383,4858),(5384,4859),(5385,4861),(5386,4862),(5387,4863),(5388,4864),(5389,4865),(5390,4866),(5391,4867),(5392,4868),(5393,4870),(5394,4871),(5395,4872),(5396,4873),(5397,4874),(5398,4875),(5399,4877),(5400,4878),(5401,4879),(5402,4880),(5403,4881),(5404,4882),(5405,4883),(5406,4884),(5407,4885),(5408,4886),(5409,4887),(5410,4888),(5411,4889),(5412,4890),(5413,4892),(5414,4893),(5415,4894),(5416,4895),(5417,4896),(5418,4897),(5419,4898),(5420,4899),(5421,4900),(5422,4901),(5423,4902),(5424,4904),(5425,4905),(5426,4906),(5427,4907),(5428,4908),(5429,4909),(5430,4910),(5431,4911),(5432,4912),(5433,4913),(5434,4915),(5435,4916),(5436,4917),(5437,4919),(5438,4920),(5439,4922),(5440,4923),(5441,4924),(5442,4926),(5443,4927),(5444,4928),(5445,4929),(5446,4930),(5447,4931),(5448,4932),(5449,4933),(5450,4934),(5451,4935),(5452,4936),(5453,4937),(5454,4938),(5455,4939),(5456,4940),(5457,4941),(5458,4943),(5459,4944),(5460,4945),(5461,4946),(5462,4947),(5463,4948),(5464,4950),(5465,4951),(5466,4952),(5467,4953),(5468,4954),(5469,4955),(5470,4956),(5471,4957),(5472,4958),(5473,4960),(5474,4961),(5475,4962),(5476,4963),(5477,4964),(5478,4965),(5479,4966),(5480,4967),(5481,4968),(5482,4969),(5483,4970),(5484,4971),(5485,4972),(5486,4973),(5487,4974),(5488,4975),(5489,4976),(5490,4977),(5491,4978),(5492,4979),(5493,4980),(5494,4981),(5495,4982),(5496,4983),(5497,4984),(5498,4985),(5499,4986),(5500,4987),(5501,4988),(5502,4989),(5503,4990),(5504,4991),(5505,4992),(5506,4993),(5507,4994),(5508,4995),(5509,4996),(5510,4997),(5511,4998),(5512,4999),(5513,5000),(5514,5001),(5515,5003),(5516,5004),(5517,5005),(5518,5006),(5519,5007),(5520,5008),(5521,5010),(5522,5011),(5523,5012),(5524,5013),(5525,5014),(5526,5015),(5527,5016),(5528,5017),(5529,5018),(5530,5019),(5531,5021),(5532,5022),(5533,5023),(5534,5024),(5535,5025),(5536,5027),(5537,5029),(5538,5030),(5539,5031),(5540,5032),(5541,5033),(5542,5034),(5543,5036),(5544,5037),(5545,5038),(5546,5039),(5547,5040),(5548,5041),(5549,5042),(5550,5043),(5551,5044),(5552,5045),(5553,5046),(5554,5047),(5555,5048),(5556,5049),(5557,5050),(5558,5051),(5559,5052),(5560,5053),(5561,5054),(5562,5055),(5563,5056),(5564,5057),(5565,5058),(5566,5059),(5567,5060),(5568,5061),(5569,5062),(5570,5063),(5571,5064),(5572,5065),(5573,5066),(5574,5067),(5575,5068),(5576,5069),(5577,5070),(5578,5071),(5579,5072),(5580,5073),(5581,5074),(5582,5075),(5583,5076),(5584,5077),(5585,5078),(5586,5079),(5587,5080),(5588,5081),(5589,5082),(5590,5083),(5591,5084),(5592,5085),(5593,5086),(5594,5087),(5595,5088),(5596,5089),(5598,5091),(5599,5092),(5601,5097),(5602,5098),(5603,5099),(5604,5100),(5605,5101),(5607,5103),(5608,5105),(5610,5108),(5611,5109),(5612,5110),(5614,5111),(5615,5112),(5616,5113),(5617,5114),(5620,5115),(5621,5116),(5622,5117),(5624,5118),(5626,5119),(5627,5120),(5628,5121),(5629,5122),(5632,5123),(5633,5125),(5635,5128),(5636,5130),(5638,5133),(5639,5134),(5640,5135),(5641,5136),(5642,5137),(5645,5138),(5646,5139),(5648,5143),(5649,5144),(5650,5145),(5653,5146),(5654,5147),(5655,5148),(5656,5149),(5659,5151),(5661,5153),(5662,5155),(5663,5156),(5664,5157),(5665,5158),(5666,5159),(5667,5160),(5668,5161),(5669,5162),(5670,5163),(5671,5164),(5672,5166),(5674,5171),(5675,5172),(5676,5173),(5677,5174),(5678,5175),(5679,5176),(5680,5177),(5681,5178),(5682,5179),(5683,5180),(5684,5181),(5685,5182),(5686,5183),(5687,5184),(5688,5185),(5689,5186),(5690,5187),(5691,5188),(5692,5189),(5693,5190),(5694,5191),(5695,5192),(5696,5193),(5697,5194),(5698,5195),(5699,5196),(5700,5197),(5701,5198),(5702,5199),(5703,5200),(5704,5201),(5705,5203),(5706,5204),(5707,5205),(5708,5206),(5709,5207),(5710,5208),(5711,5209),(5712,5211),(5714,5212),(5716,5213),(5719,5214),(5722,5215),(5726,5216),(5728,5217),(5730,5218),(5732,5220),(5733,5221),(5736,5222),(5737,5223),(5738,5224),(5739,5225),(5740,5226),(5741,5228),(5743,5229),(5745,5230),(5747,5231),(5749,5232),(5751,5233),(5753,5234),(5755,5235),(5757,5236),(5758,5237),(5759,5238),(5760,5240),(5761,5241),(5762,5243),(5763,5244),(5764,5246),(5766,5247),(5768,5248),(5770,5249),(5772,5250),(5774,5251),(5776,5252),(5778,5253),(5780,5254),(5782,5255),(5784,5256),(5786,5257),(5787,5258),(5788,5260),(5790,5261),(5792,5262),(5794,5263),(5795,5264),(5796,5266),(5797,5267),(5798,5268),(5800,5269),(5801,5271),(5803,5272),(5805,5273),(5807,5274),(5809,5275),(5811,5276),(5813,5277),(5814,5278),(5815,5280),(5817,5281),(5819,5282),(5821,5283),(5823,5286),(5825,5287),(5826,5288),(5827,5289),(5828,5290),(5829,5291),(5830,5292),(5831,5293),(5832,5294),(5833,5295),(5834,5296),(5835,5297),(5836,5298),(5837,5299),(5838,5301),(5839,5302),(5840,5303),(5841,5304),(5842,5305),(5843,5306),(5844,5307),(5845,5308),(5846,5309),(5847,5310),(5849,5311),(5850,5313),(5851,5314),(5852,5317),(5853,5318),(5854,5319),(5855,5320),(5856,5321),(5857,5322),(5858,5323),(5859,5324),(5860,5325),(5861,5326),(5862,5327),(5863,5328),(5864,5329),(5865,5330),(5866,5331),(5867,5332),(5868,5333),(5869,5334),(5870,5335),(5871,5336),(5872,5337),(5873,5338),(5874,5339),(5875,5340),(5876,5341),(5877,5342),(5878,5343),(5879,5344),(5880,5345),(5881,5346),(5882,5347),(5883,5348),(5884,5349),(5885,5350),(5886,5351),(5887,5352),(5888,5353),(5889,5354),(5890,5355),(5891,5356),(5892,5357),(5893,5358),(5894,5359),(5895,5360),(5896,5361),(5897,5362),(5898,5363),(5899,5364),(5900,5365),(5901,5366),(5902,5367),(5903,5368),(5904,5371),(5905,5372),(5909,5373),(5913,5374),(5917,5375),(5918,5377),(5919,5378),(5923,5379),(5927,5380),(5931,5381),(5935,5382),(5939,5383),(5940,5385),(5941,5386),(5945,5387),(5946,5389),(5947,5390),(5948,5391),(5949,5392),(5950,5393),(5951,5394),(5952,5395),(5953,5396),(5954,5397),(5957,5398),(5958,5399),(5959,5400),(5960,5401),(5963,5402),(5964,5403),(5965,5404),(5966,5405),(5967,5406),(5968,5407),(5969,5408),(5970,5409),(5971,5410),(5972,5411),(5973,5412),(5974,5413),(5975,5414),(5976,5415),(5977,5416),(5978,5417),(5979,5418),(5980,5419),(5981,5420),(5982,5421),(5983,5423),(5984,5424),(5985,5425),(5986,5427),(5987,5428),(5988,5429),(5989,5431),(5991,5433),(5992,5434),(5993,5436),(5994,5437),(5995,5438),(5996,5439),(5997,5440),(5998,5441),(5999,5442),(6000,5443),(6001,5444),(6002,5446),(6003,5447),(6004,5448),(6005,5450),(6006,5451),(6007,5452),(6008,5453),(6010,5454),(6011,5455),(6012,5457),(6013,5458),(6014,5459),(6016,5460),(6017,5461),(6019,5463),(6020,5464),(6021,5465),(6022,5466),(6023,5467),(6024,5468),(6026,5469),(6028,5470),(6029,5471),(6030,5472),(6031,5474),(6032,5475),(6033,5476),(6034,5477),(6035,5479),(6036,5480),(6037,5481),(6038,5482),(6039,5483),(6040,5484),(6041,5485),(6042,5487),(6043,5488),(6044,5489),(6045,5490),(6046,5491),(6047,5492),(6048,5495),(6050,5498),(6051,5499),(6053,5502),(6054,5504),(6055,5507),(6056,5508),(6057,5509),(6058,5510),(6059,5511),(6060,5513),(6061,5517),(6062,5518),(6063,5519),(6064,5520),(6066,5521),(6067,5522),(6068,5523),(6069,5524),(6071,5525),(6072,5526),(6073,5527),(6074,5528),(6076,5529),(6080,5531),(6083,5532),(6086,5533),(6088,5538),(6089,5539),(6090,5540),(6091,5541),(6092,5542),(6093,5543),(6094,5545),(6095,5546),(6096,5547),(6098,5548),(6099,5550),(6101,5552),(6102,5553),(6103,5554),(6105,5555),(6106,5558),(6107,5559),(6108,5560),(6109,5561),(6110,5564),(6111,5565),(6112,5566),(6113,5567),(6114,5568),(6115,5569),(6116,5570),(6117,5571),(6118,5572),(6119,5573),(6120,5574),(6121,5575),(6122,5576),(6128,5578),(6129,5579),(6131,5581),(6132,5582),(6133,5583),(6134,5584),(6135,5585),(6136,5587),(6137,5588),(6138,5589),(6139,5590),(6140,5592),(6141,5593),(6142,5595),(6143,5596),(6144,5599),(6145,5600),(6146,5601),(6147,5602),(6148,5603),(6149,5604),(6150,5605),(6151,5606),(6152,5608),(6153,5611),(6154,5612),(6155,5613),(6156,5614),(6157,5615),(6158,5616),(6160,5618),(6161,5619),(6162,5621),(6163,5622),(6164,5623),(6165,5624),(6166,5625),(6167,5626),(6168,5627),(6169,5628),(6170,5629),(6171,5630),(6173,5631),(6176,5632),(6177,5634),(6178,5636),(6179,5637),(6180,5638),(6181,5639),(6183,5640),(6186,5641),(6187,5643),(6188,5645),(6189,5646),(6191,5648),(6192,5649),(6193,5650),(6195,5651),(6197,5653),(6198,5654),(6201,5655),(6202,5657),(6203,5658),(6206,5659),(6207,5660),(6210,5661),(6211,5662),(6213,5666),(6214,5667),(6215,5668),(6216,5669),(6217,5670),(6219,5671),(6220,5672),(6221,5674),(6222,5677),(6223,5678),(6224,5679),(6225,5680),(6226,5681),(6227,5682),(6228,5683),(6230,5684),(6233,5685),(6234,5687),(6235,5689),(6236,5690),(6237,5691),(6238,5692),(6240,5693),(6243,5694),(6244,5696),(6245,5698),(6246,5701),(6247,5702),(6248,5703),(6250,5704),(6251,5708),(6258,5709),(6262,5710),(6267,5711),(6275,5712),(6281,5713),(6286,5714),(6290,5715),(6295,5716),(6301,5717),(6303,5718)]
if __name__ == '__main__':
    _run_main(main, 2)
