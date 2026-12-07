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
mac_body = 0
mac_blen = 0
mac_def = 0
mac_busy = 0
n_mac = 0
pp_active = 0
pp_taken = 0
pp_sp = 0
pp_allow_undef = 0
pp_err = 0
pp_report_err = 0
pp_eval_live = 0
pp_uns = 0
cur_in_pool = 0
cur_mac = 0
in_is_pool = 0
in_pos = 0
in_end = 0
in_mac = 0
in_sp = 0
ft_mode = 0
ft_tok = 0
ft_num = 0
ft_id = 0
ft_uns = 0
ft_nstr = 0
ft_line = 0
n_ft = 0
ft_pos = 0
ft_sbuf = 0
ft_slen = 0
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

def in_ch(p):
    return pool[p if p >= 0 else _neg(pool, p)] if cur_in_pool else src[p if p >= 0 else _neg(src, p)]

def parse_esc():
    global src_pos
    c = in_ch(src_pos)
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
        while 1 if src_pos < src_len and is_hex(in_ch(src_pos)) else 0:
            v = v * 16 + hex_val(in_ch(src_pos))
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

def def_mac_text(name_off, body_off, body_len):
    global n_mac, err_count
    i = find_mac(name_off)
    if i >= 0:
        mac_body[i if i >= 0 else _neg(mac_body, i)] = body_off
        mac_blen[i if i >= 0 else _neg(mac_blen, i)] = body_len
        mac_def[i if i >= 0 else _neg(mac_def, i)] = 1
        return
    if n_mac >= 510:
        err_loc()
        _fprintf(stderr, "too many macros\n")
        err_count += 1
        return
    mac_name[n_mac if n_mac >= 0 else _neg(mac_name, n_mac)] = name_off
    mac_body[n_mac if n_mac >= 0 else _neg(mac_body, n_mac)] = body_off
    mac_blen[n_mac if n_mac >= 0 else _neg(mac_blen, n_mac)] = body_len
    mac_def[n_mac if n_mac >= 0 else _neg(mac_def, n_mac)] = 1
    mac_busy[n_mac if n_mac >= 0 else _neg(mac_busy, n_mac)] = 0
    n_mac += 1

def def_mac_cstr(name, body):
    global pool_len
    ns = pool_len
    i = 0
    while name[i] != 0:
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = name[i] & 255
        i += 1
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
    bs = pool_len
    bl = 0
    while body[bl] != 0:
        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = body[bl] & 255
        bl += 1
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
    def_mac_text(ns, bs, bl)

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
    global src_pos, pool_len, pp_uns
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
        pp_uns = 0
        return v
    if is_digit(c):
        v = 0
        is_hex_lit = 0
        hi_bit = 0
        if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 120 or src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] == 88 else 0) else 0:
            is_hex_lit = 1
            src_pos += 2
            if 1 if src_pos >= src_len or (0 if is_hex(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 1) else 0:
                pp_fail(_str(b"invalid hex literal in preprocessor expression"))
                return 0
            while 1 if src_pos < src_len and is_hex(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                d = hex_val(src[src_pos if src_pos >= 0 else _neg(src, src_pos)])
                v = _i32(_u32(_u32(v) << 4) | _u32(d))
                src_pos += 1
            if _u32(v) >= 0x80000000:
                hi_bit = 1
        elif c == 48:
            is_hex_lit = 1
            while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] >= 48 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] <= 55 else 0:
                d = src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48
                v = _i32(_u32(_u32(v) << 3) | _u32(d))
                src_pos += 1
            if 1 if src_pos < src_len and (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 56 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 57 else 0) else 0:
                pp_fail(_str(b"invalid octal literal in preprocessor expression"))
                return 0
            if _u32(v) >= 0x80000000:
                hi_bit = 1
        else:
            while 1 if src_pos < src_len and is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                d = src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48
                v = _i32(_u32(_u32(_u32(v) * 10) + _u32(d)))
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
        pp_uns = 1 if (1 if u_cnt > 0 or (1 if is_hex_lit and hi_bit else 0) else 0) else 0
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
            pp_uns = 0
            return res
        pool_len = spl
        pp_uns = 0
        return 0
    pp_fail(_str(b"unexpected token in preprocessor expression"))
    return 0

def pp_e_un():
    global src_pos, pp_uns
    pp_skip_hws()
    if pp_err:
        return 0
    if pp_at_eol():
        pp_fail(_str(b"unexpected end of preprocessor expression"))
        return 0
    c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
    if c == 45:
        src_pos += 1
        v = pp_e_un()
        if pp_uns:
            return _i32(_u32(0 - _u32(v)))
        return -v
    if c == 43:
        src_pos += 1
        return pp_e_un()
    if c == 126:
        src_pos += 1
        return ~pp_e_un()
    if c == 33:
        src_pos += 1
        v = pp_e_un()
        pp_uns = 0
        return 0 if v else 1
    return pp_e_prim()

def pp_e_mul():
    global src_pos, pp_uns
    v = pp_e_un()
    vu = pp_uns
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        if 1 if (1 if c == 42 or c == 47 else 0) or c == 37 else 0:
            src_pos += 1
            r = pp_e_un()
            ru = pp_uns
            if pp_err:
                return 0
            u = 1 if (1 if vu or ru else 0) else 0
            if c == 42:
                if u:
                    v = _i32(_u32(_u32(v) * _u32(r)))
                else:
                    v = v * r
            else:
                if r == 0:
                    if pp_eval_live:
                        pp_fail(_str(b"division by zero in preprocessor expression"))
                        return 0
                    v = 0
                elif u:
                    v = _i32(_cdiv(_u32(v), _u32(r))) if c == 47 else _i32(_cmod(_u32(v), _u32(r)))
                elif 1 if v == -2147483647 - 1 and r == -1 else 0:
                    v = v if c == 47 else 0
                else:
                    v = _cdiv(v, r) if c == 47 else _cmod(v, r)
            vu = u
        else:
            break
    pp_uns = vu
    return v

def pp_e_add():
    global src_pos, pp_uns
    v = pp_e_mul()
    vu = pp_uns
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        if 1 if c == 43 or c == 45 else 0:
            src_pos += 1
            r = pp_e_mul()
            ru = pp_uns
            if pp_err:
                return 0
            u = 1 if (1 if vu or ru else 0) else 0
            if u:
                v = _i32(_u32(_u32(v) + _u32(r))) if c == 43 else _i32(_u32(_u32(v) - _u32(r)))
            else:
                v = v + r if c == 43 else v - r
            vu = u
        else:
            break
    pp_uns = vu
    return v

def pp_e_shift():
    global src_pos, pp_uns
    v = pp_e_add()
    vu = pp_uns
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
            if vu:
                v = _i32(_u32(_u32(v) << r))
            else:
                v = v << r
        elif 1 if c == 62 and c2 == 62 else 0:
            src_pos += 2
            r = pp_e_add()
            if pp_err:
                return 0
            if vu:
                v = _i32(_u32(v) >> r)
            else:
                v = v >> r
        else:
            break
    pp_uns = vu
    return v

def pp_e_rel():
    global src_pos, pp_uns
    v = pp_e_shift()
    vu = pp_uns
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        op = 0
        if 1 if c == 60 and c2 == 61 else 0:
            src_pos += 2
            op = 1
        elif 1 if c == 62 and c2 == 61 else 0:
            src_pos += 2
            op = 2
        elif 1 if c == 60 and c2 != 60 else 0:
            src_pos += 1
            op = 3
        elif 1 if c == 62 and c2 != 62 else 0:
            src_pos += 1
            op = 4
        else:
            break
        r = pp_e_shift()
        u = 1 if (1 if vu or pp_uns else 0) else 0
        if u:
            if op == 1:
                v = 1 if _u32(v) <= _u32(r) else 0
            elif op == 2:
                v = 1 if _u32(v) >= _u32(r) else 0
            elif op == 3:
                v = 1 if _u32(v) < _u32(r) else 0
            else:
                v = 1 if _u32(v) > _u32(r) else 0
        else:
            if op == 1:
                v = 1 if v <= r else 0
            elif op == 2:
                v = 1 if v >= r else 0
            elif op == 3:
                v = 1 if v < r else 0
            else:
                v = 1 if v > r else 0
        vu = 0
    pp_uns = vu
    return v

def pp_e_eq():
    global src_pos, pp_uns
    v = pp_e_rel()
    vu = pp_uns
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 61 and c2 == 61 else 0:
            src_pos += 2
            r = pp_e_rel()
            v = 1 if _u32(v) == _u32(r) else 0
            vu = 0
        elif 1 if c == 33 and c2 == 61 else 0:
            src_pos += 2
            r = pp_e_rel()
            v = 1 if _u32(v) != _u32(r) else 0
            vu = 0
        else:
            break
    pp_uns = vu
    return v

def pp_e_band():
    global src_pos, pp_uns
    v = pp_e_eq()
    vu = pp_uns
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 38 and c2 != 38 else 0:
            src_pos += 1
            r = pp_e_eq()
            vu = 1 if (1 if vu or pp_uns else 0) else 0
            v = v & r
        else:
            break
    pp_uns = vu
    return v

def pp_e_bxor():
    global src_pos, pp_uns
    v = pp_e_band()
    vu = pp_uns
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 94:
            src_pos += 1
            r = pp_e_band()
            vu = 1 if (1 if vu or pp_uns else 0) else 0
            v = v ^ r
        else:
            break
    pp_uns = vu
    return v

def pp_e_bor():
    global src_pos, pp_uns
    v = pp_e_bxor()
    vu = pp_uns
    while 0 if pp_err else 1:
        pp_skip_hws()
        if pp_at_eol():
            break
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
        c2 = src[_i0 if (_i0 := src_pos + 1) >= 0 else _neg(src, _i0)] if src_pos + 1 < src_len else 0
        if 1 if c == 124 and c2 != 124 else 0:
            src_pos += 1
            r = pp_e_bxor()
            vu = 1 if (1 if vu or pp_uns else 0) else 0
            v = v | r
        else:
            break
    pp_uns = vu
    return v

def pp_e_land():
    global src_pos, pp_eval_live, pp_uns
    v = pp_e_bor()
    vu = pp_uns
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
            vu = 0
        else:
            break
    pp_uns = vu
    return v

def pp_e_lor():
    global src_pos, pp_eval_live, pp_uns
    v = pp_e_land()
    vu = pp_uns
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
            vu = 0
        else:
            break
    pp_uns = vu
    return v

def pp_e_tern():
    global src_pos, pp_eval_live, pp_uns
    v = pp_e_lor()
    vu = pp_uns
    if pp_err:
        return 0
    pp_skip_hws()
    if 1 if (0 if pp_at_eol() else 1) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 63 else 0:
        src_pos += 1
        saved = pp_eval_live
        if 0 if v else 1:
            pp_eval_live = 0
        t = pp_e_tern()
        tu = pp_uns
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
        fu = pp_uns
        pp_eval_live = saved
        pp_uns = 1 if (1 if tu or fu else 0) else 0
        return t if v else f
    pp_uns = vu
    return v

def pp_expand_buf(buf, start, end, out, ol):
    global pool_len
    i = start
    while 1 if i < end and ol < 16000 else 0:
        c = buf[i if i >= 0 else _neg(buf, i)]
        if 1 if c == 39 or c == 34 else 0:
            q = c
            out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = c
            i += 1
            while 1 if i < end and ol < 16000 else 0:
                ch = buf[_i0 if (_i0 := ((i := i + 1) - 1)) >= 0 else _neg(buf, _i0)]
                out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = ch
                if 1 if (1 if ch == 92 and i < end else 0) and ol < 16000 else 0:
                    out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = buf[_i0 if (_i0 := ((i := i + 1) - 1)) >= 0 else _neg(buf, _i0)]
                elif ch == q:
                    break
            continue
        if is_alpha(c):
            spl = pool_len
            v_is = i
            while 1 if i < end and (1 if is_alpha(buf[i if i >= 0 else _neg(buf, i)]) or is_digit(buf[i if i >= 0 else _neg(buf, i)]) else 0) else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = buf[_i0 if (_i0 := ((i := i + 1) - 1)) >= 0 else _neg(buf, _i0)]
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
            if pool_eq_lit(spl, 100, 101, 102, 105, 110, 101, 100, 0):
                pool_len = spl
                k = v_is
                while 1 if k < i and ol < 16000 else 0:
                    out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = buf[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(buf, _i0)]
                while 1 if (1 if i < end and (1 if buf[i if i >= 0 else _neg(buf, i)] == 32 or buf[i if i >= 0 else _neg(buf, i)] == 9 else 0) else 0) and ol < 16000 else 0:
                    out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = buf[_i0 if (_i0 := ((i := i + 1) - 1)) >= 0 else _neg(buf, _i0)]
                if 1 if (1 if i < end and buf[i if i >= 0 else _neg(buf, i)] == 40 else 0) and ol < 16000 else 0:
                    out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = buf[_i0 if (_i0 := ((i := i + 1) - 1)) >= 0 else _neg(buf, _i0)]
                    while 1 if (1 if i < end and (1 if buf[i if i >= 0 else _neg(buf, i)] == 32 or buf[i if i >= 0 else _neg(buf, i)] == 9 else 0) else 0) and ol < 16000 else 0:
                        out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = buf[_i0 if (_i0 := ((i := i + 1) - 1)) >= 0 else _neg(buf, _i0)]
                while 1 if (1 if i < end and (1 if is_alpha(buf[i if i >= 0 else _neg(buf, i)]) or is_digit(buf[i if i >= 0 else _neg(buf, i)]) else 0) else 0) and ol < 16000 else 0:
                    out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = buf[_i0 if (_i0 := ((i := i + 1) - 1)) >= 0 else _neg(buf, _i0)]
                continue
            midx = find_mac(spl)
            pool_len = spl
            if 1 if (1 if midx >= 0 and mac_def[midx if midx >= 0 else _neg(mac_def, midx)] else 0) and (0 if mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] else 1) else 0:
                mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] = 1
                if 1 if ol > 0 and ol < 16000 else 0:
                    out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = 32
                ol = pp_expand_buf(pool, mac_body[midx if midx >= 0 else _neg(mac_body, midx)], mac_body[midx if midx >= 0 else _neg(mac_body, midx)] + mac_blen[midx if midx >= 0 else _neg(mac_blen, midx)], out, ol)
                if ol < 16000:
                    out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = 32
                mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] = 0
            else:
                k = v_is
                while 1 if k < i and ol < 16000 else 0:
                    out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = buf[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(buf, _i0)]
            continue
        out[_i0 if (_i0 := ((ol := ol + 1) - 1)) >= 0 else _neg(out, _i0)] = c
        i += 1
    return ol

def pp_eval_if():
    global src, src_pos, src_len, src_line, pp_allow_undef, pp_err, pp_report_err, pp_eval_live, pp_uns, cur_in_pool
    if_raw = _cast(_malloc(4096 * 4, 1283), _I32)
    rlen = 0
    pp_err = 0
    pp_report_err = 1
    pp_skip_hws()
    while 1 if (1 if (0 if pp_err else 1) and (0 if pp_at_eol() else 1) else 0) and rlen < 4000 else 0:
        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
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
                if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = 32
            else:
                src_pos = src_len
                pp_fail(_str(b"unterminated comment in #if"))
            continue
        if 1 if c == 39 or c == 34 else 0:
            q = c
            if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = c
            src_pos += 1
            while 1 if (1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 13 else 0) and rlen < 4000 else 0:
                ch = src[_i0 if (_i0 := ((src_pos := src_pos + 1) - 1)) >= 0 else _neg(src, _i0)]
                if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = ch
                if 1 if (1 if (1 if ch == 92 and src_pos < src_len else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0) and rlen < 4000 else 0:
                    if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = src[_i0 if (_i0 := ((src_pos := src_pos + 1) - 1)) >= 0 else _neg(src, _i0)]
                elif ch == q:
                    break
            continue
        if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = c
        src_pos += 1
    if_exp = _cast(_malloc(16384 * 4, 1323), _I32)
    olen = 0
    if 0 if pp_err else 1:
        olen = pp_expand_buf(if_raw, 0, rlen, if_exp, 0)
    s_src = src
    s_pos = src_pos
    s_len = src_len
    s_cip = cur_in_pool
    src = if_exp
    src_pos = 0
    src_len = olen
    cur_in_pool = 0
    pp_allow_undef = 1
    pp_eval_live = 1
    pp_uns = 0
    v = 0
    if 0 if pp_err else 1:
        v = pp_e_tern()
        if 0 if pp_err else 1:
            pp_skip_hws()
            if 0 if pp_at_eol() else 1:
                pp_fail(_str(b"unexpected trailing tokens in #if expression"))
    src = s_src
    src_pos = s_pos
    src_len = s_len
    cur_in_pool = s_cip
    _free(if_raw, 1344)
    _free(if_exp, 1345)
    return v != 0

def handle_pp():
    global src, src_pos, src_len, src_line, pool_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, pp_sp, pp_err, pp_report_err, in_hdr_mod, cur_file, err_count
    src_pos += 1
    pp_skip_hspace()
    dir = pp_read_ident()
    cur_act = 1 if pp_sp == 0 or pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] else 0
    if pool_eq_lit(dir, 105, 102, 100, 101, 102, 0, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        a = 1 if (1 if cur_act and is_mac_def(id) else 0) else 0
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = a
        pp_taken[pp_sp if pp_sp >= 0 else _neg(pp_taken, pp_sp)] = a
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 110, 100, 101, 102, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        a = 1 if (1 if cur_act and (0 if is_mac_def(id) else 1) else 0) else 0
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = a
        pp_taken[pp_sp if pp_sp >= 0 else _neg(pp_taken, pp_sp)] = a
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 0, 0, 0, 0, 0, 0):
        cond = 0
        if cur_act:
            cond = pp_eval_if()
        a = 1 if (1 if cur_act and cond else 0) else 0
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = a
        pp_taken[pp_sp if pp_sp >= 0 else _neg(pp_taken, pp_sp)] = a
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 105, 102, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = pp_active[_i0 if (_i0 := pp_sp - 2) >= 0 else _neg(pp_active, _i0)] if pp_sp > 1 else 1
            if 1 if parent and (0 if pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] else 1) else 0:
                cond = pp_eval_if()
                pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 1 if cond else 0
                if cond:
                    pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] = 1
            else:
                pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 0
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = pp_active[_i0 if (_i0 := pp_sp - 2) >= 0 else _neg(pp_active, _i0)] if pp_sp > 1 else 1
            pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 1 if (1 if parent and (0 if pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] else 1) else 0) else 0
            pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] = 1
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
                    bs = pool_len
                    while 1 if (0 if pp_err else 1) and (0 if pp_at_eol() else 1) else 0:
                        c = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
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
                                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 32
                            else:
                                src_pos = src_len
                                pp_fail(_str(b"unterminated comment in #define"))
                            continue
                        if 1 if c == 39 or c == 34 else 0:
                            q = c
                            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = c
                            src_pos += 1
                            while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 13 else 0:
                                ch = src[_i0 if (_i0 := ((src_pos := src_pos + 1) - 1)) >= 0 else _neg(src, _i0)]
                                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = ch
                                if 1 if (1 if ch == 92 and src_pos < src_len else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0:
                                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = src[_i0 if (_i0 := ((src_pos := src_pos + 1) - 1)) >= 0 else _neg(src, _i0)]
                                elif ch == q:
                                    break
                            continue
                        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = c
                        src_pos += 1
                    while 1 if pool_len > bs and (1 if pool[_i0 if (_i0 := pool_len - 1) >= 0 else _neg(pool, _i0)] == 32 or pool[_i0 if (_i0 := pool_len - 1) >= 0 else _neg(pool, _i0)] == 9 else 0) else 0:
                        pool_len -= 1
                    bl = pool_len - bs
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
                    if 0 if pp_err else 1:
                        def_mac_text(id, bs, bl)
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
                fname = _cast(_malloc(256, 1467), 'B')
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
                pbuf = _cast(_malloc(512, 1508), 'B')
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
                _free(pbuf, 1539)
                _free(fname, 1540)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hbuf = _cast(_malloc(131072 * 4, 1548), _I32)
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
                _free(hbuf, 1570)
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

def ft_load(idx):
    global src_line, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str
    tok = ft_tok[idx if idx >= 0 else _neg(ft_tok, idx)]
    src_line = ft_line[idx if idx >= 0 else _neg(ft_line, idx)]
    if tok == 2:
        off = ft_id[idx if idx >= 0 else _neg(ft_id, idx)]
        str_len = ft_num[idx if idx >= 0 else _neg(ft_num, idx)]
        k = 0
        while k < str_len:
            str_buf[k] = ft_sbuf[_i0 if (_i0 := off + k) >= 0 else _neg(ft_sbuf, _i0)]
            k += 1
        tok_num = 0
        tok_id = 0
        tok_is_uns = 0
        tok_num_str = -1
    else:
        tok_num = ft_num[idx if idx >= 0 else _neg(ft_num, idx)]
        tok_id = ft_id[idx if idx >= 0 else _neg(ft_id, idx)]
        tok_is_uns = ft_uns[idx if idx >= 0 else _neg(ft_uns, idx)]
        tok_num_str = ft_nstr[idx if idx >= 0 else _neg(ft_nstr, idx)]

def ft_restore(pos):
    global ft_pos
    ft_pos = pos
    ft_load(pos - 1)

def next_tok():
    global src_pos, src_len, src_line, pool_len, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, cur_in_pool, cur_mac, in_sp, ft_pos, err_count
    if ft_mode:
        if ft_pos < n_ft:
            ft_load(ft_pos)
            ft_pos += 1
        else:
            tok = 0
        return
    while 1:
        while 1:
            while 1 if src_pos < src_len and (1 if (1 if (1 if in_ch(src_pos) == 32 or in_ch(src_pos) == 9 else 0) or in_ch(src_pos) == 13 else 0) or in_ch(src_pos) == 10 else 0) else 0:
                if 1 if in_ch(src_pos) == 10 and in_sp == 0 else 0:
                    src_line += 1
                src_pos += 1
            if src_pos >= src_len:
                if in_sp > 0:
                    mac_busy[cur_mac if cur_mac >= 0 else _neg(mac_busy, cur_mac)] = 0
                    in_sp -= 1
                    cur_in_pool = in_is_pool[in_sp if in_sp >= 0 else _neg(in_is_pool, in_sp)]
                    src_pos = in_pos[in_sp if in_sp >= 0 else _neg(in_pos, in_sp)]
                    src_len = in_end[in_sp if in_sp >= 0 else _neg(in_end, in_sp)]
                    cur_mac = in_mac[in_sp if in_sp >= 0 else _neg(in_mac, in_sp)]
                    continue
                tok = 0
                return
            if 1 if in_sp == 0 and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 35 else 0:
                handle_pp()
                continue
            if 1 if (1 if in_sp == 0 and pp_sp > 0 else 0) and (0 if pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] else 1) else 0:
                pp_skip_line()
                continue
            if 1 if (1 if in_ch(src_pos) == 47 and src_pos + 1 < src_len else 0) and in_ch(src_pos + 1) == 47 else 0:
                while 1 if src_pos < src_len and in_ch(src_pos) != 10 else 0:
                    src_pos += 1
                continue
            if 1 if (1 if in_ch(src_pos) == 47 and src_pos + 1 < src_len else 0) and in_ch(src_pos + 1) == 42 else 0:
                src_pos += 2
                while 1 if src_pos + 1 < src_len and (0 if (1 if in_ch(src_pos) == 42 and in_ch(src_pos + 1) == 47 else 0) else 1) else 0:
                    if 1 if in_ch(src_pos) == 10 and in_sp == 0 else 0:
                        src_line += 1
                    src_pos += 1
                if src_pos + 1 < src_len:
                    src_pos += 2
                continue
            break
        c = in_ch(src_pos)
        if is_digit(c):
            v = 0
            nstart = pool_len
            if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if in_ch(src_pos + 1) == 120 or in_ch(src_pos + 1) == 88 else 0) else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 48
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 120
                src_pos += 2
                while 1 if src_pos < src_len and is_hex(in_ch(src_pos)) else 0:
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = in_ch(src_pos)
                    if v < 134217728:
                        v = v * 16 + hex_val(in_ch(src_pos))
                    src_pos += 1
            elif 1 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and in_ch(src_pos + 1) >= 48 else 0) and in_ch(src_pos + 1) <= 55 else 0:
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 48
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 111
                src_pos += 1
                while 1 if (1 if src_pos < src_len and in_ch(src_pos) >= 48 else 0) and in_ch(src_pos) <= 55 else 0:
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = in_ch(src_pos)
                    if v < 268435456:
                        v = v * 8 + (in_ch(src_pos) - 48)
                    src_pos += 1
            else:
                while 1 if src_pos < src_len and is_digit(in_ch(src_pos)) else 0:
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = in_ch(src_pos)
                    if v < 214748364:
                        v = v * 10 + (in_ch(src_pos) - 48)
                    src_pos += 1
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
            is_u = 0
            l_cnt = 0
            while 1 if src_pos < src_len and (1 if (1 if (1 if in_ch(src_pos) == 117 or in_ch(src_pos) == 85 else 0) or in_ch(src_pos) == 108 else 0) or in_ch(src_pos) == 76 else 0) else 0:
                if 1 if in_ch(src_pos) == 117 or in_ch(src_pos) == 85 else 0:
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
            if in_ch(src_pos) == 92:
                src_pos += 1
                v = parse_esc()
            else:
                v = in_ch(src_pos)
                src_pos += 1
            if 1 if src_pos < src_len and in_ch(src_pos) == 39 else 0:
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
            while 1 if src_pos < src_len and in_ch(src_pos) != 34 else 0:
                ch = 0
                if in_ch(src_pos) == 92:
                    src_pos += 1
                    ch = parse_esc()
                else:
                    ch = in_ch(src_pos)
                    src_pos += 1
                str_buf[str_len if str_len >= 0 else _neg(str_buf, str_len)] = ch
                str_len += 1
            if 1 if src_pos < src_len and in_ch(src_pos) == 34 else 0:
                src_pos += 1
            tok = 2
            return
        if is_alpha(c):
            start = pool_len
            while 1 if src_pos < src_len and (1 if is_alpha(in_ch(src_pos)) or is_digit(in_ch(src_pos)) else 0) else 0:
                pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = in_ch(src_pos)
                pool_len += 1
                src_pos += 1
            pool[pool_len if pool_len >= 0 else _neg(pool, pool_len)] = 0
            pool_len += 1
            midx = find_mac(start)
            if 1 if (1 if midx >= 0 and mac_def[midx if midx >= 0 else _neg(mac_def, midx)] else 0) and (0 if mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] else 1) else 0:
                pool_len = start
                if in_sp >= 32:
                    err_loc()
                    _fprintf(stderr, "macro expansion nesting too deep\n")
                    err_count += 1
                    tok = 0
                    return
                in_is_pool[in_sp if in_sp >= 0 else _neg(in_is_pool, in_sp)] = cur_in_pool
                in_pos[in_sp if in_sp >= 0 else _neg(in_pos, in_sp)] = src_pos
                in_end[in_sp if in_sp >= 0 else _neg(in_end, in_sp)] = src_len
                in_mac[in_sp if in_sp >= 0 else _neg(in_mac, in_sp)] = cur_mac
                in_sp += 1
                mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] = 1
                cur_in_pool = 1
                src_pos = mac_body[midx if midx >= 0 else _neg(mac_body, midx)]
                src_len = mac_body[midx if midx >= 0 else _neg(mac_body, midx)] + mac_blen[midx if midx >= 0 else _neg(mac_blen, midx)]
                cur_mac = midx
                continue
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
            tok = 3
            return
        c2 = 0
        if src_pos + 1 < src_len:
            c2 = in_ch(src_pos + 1)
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
            c3 = in_ch(src_pos + 2)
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
        return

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

def record_fn_tokens():
    global fn_end_pos, n_ft, ft_slen
    n_ft = 0
    ft_slen = 0
    depth = 0
    while tok != 0:
        if n_ft >= 65530:
            err_loc()
            _fprintf(stderr, "function body too large\n")
            _exit(1)
        ft_tok[n_ft if n_ft >= 0 else _neg(ft_tok, n_ft)] = tok
        ft_line[n_ft if n_ft >= 0 else _neg(ft_line, n_ft)] = src_line
        if tok == 2:
            ft_id[n_ft if n_ft >= 0 else _neg(ft_id, n_ft)] = ft_slen
            ft_num[n_ft if n_ft >= 0 else _neg(ft_num, n_ft)] = str_len
            ft_uns[n_ft if n_ft >= 0 else _neg(ft_uns, n_ft)] = 0
            ft_nstr[n_ft if n_ft >= 0 else _neg(ft_nstr, n_ft)] = -1
            k = 0
            while 1 if k < str_len and ft_slen < 131070 else 0:
                ft_sbuf[_i0 if (_i0 := ((ft_slen := ft_slen + 1) - 1)) >= 0 else _neg(ft_sbuf, _i0)] = str_buf[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(str_buf, _i0)]
        else:
            ft_num[n_ft if n_ft >= 0 else _neg(ft_num, n_ft)] = tok_num
            ft_id[n_ft if n_ft >= 0 else _neg(ft_id, n_ft)] = tok_id
            ft_uns[n_ft if n_ft >= 0 else _neg(ft_uns, n_ft)] = tok_is_uns
            ft_nstr[n_ft if n_ft >= 0 else _neg(ft_nstr, n_ft)] = tok_num_str
        n_ft += 1
        if tok == 123:
            depth += 1
        elif tok == 125:
            depth -= 1
            if depth == 0:
                break
        next_tok()
    fn_end_pos = n_ft - 1

def scan_fn_body():
    global n_esc, fn_has_stack
    n_esc = 0
    fn_has_stack = 0
    gi = 0
    while gi < n_glb:
        glb_written[gi] = 0
        gi += 1
    floc = _cast(_malloc(256 * 4, 2033), _I32)
    n_floc = 0
    k = 1
    k_end = fn_end_pos
    prev_t = 123
    after_type = 0
    while k < k_end:
        t = ft_tok[k]
        if 1 if (1 if (1 if (1 if (1 if t == 123 or t == 125 else 0) or t == 59 else 0) or t == 40 else 0) or t == 41 else 0) or t == 61 else 0:
            after_type = 0
            prev_t = t
            k += 1
            continue
        if t == 91:
            if after_type:
                fn_has_stack = 1
            prev_t = t
            k += 1
            continue
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if t == 10 or t == 130 else 0) or t == 131 else 0) or t == 132 else 0) or t == 133 else 0) or t == 136 else 0) or t == 137 else 0) or t == 138 else 0:
            after_type = 1
            prev_t = t
            k += 1
            continue
        if t == 38:
            is_u = 0 if (1 if (1 if (1 if prev_t == 3 or prev_t == 1 else 0) or prev_t == 41 else 0) or prev_t == 93 else 0) else 1
            if 1 if (1 if is_u and k + 1 < k_end else 0) and ft_tok[k + 1] == 3 else 0:
                id_s = ft_id[k + 1]
                if 1 if k + 2 >= k_end or ft_tok[k + 2] != 91 else 0:
                    if 1 if (0 if is_esc_name(id_s) else 1) and n_esc < 120 else 0:
                        esc_name[_i0 if (_i0 := ((n_esc := n_esc + 1) - 1)) >= 0 else _neg(esc_name, _i0)] = id_s
                        fn_has_stack = 1
                prev_t = 3
                k += 2
                continue
            prev_t = 38
            k += 1
            continue
        if t == 3:
            id_s = ft_id[k]
            if after_type:
                if 1 if (1 if k + 1 >= k_end or ft_tok[k + 1] != 41 else 0) and n_floc < 256 else 0:
                    floc[_i0 if (_i0 := ((n_floc := n_floc + 1) - 1)) >= 0 else _neg(floc, _i0)] = id_s
            else:
                gidx = find_glb(id_s)
                if 1 if gidx >= 0 and glb_arr[gidx if gidx >= 0 else _neg(glb_arr, gidx)] == 0 else 0:
                    is_fl = 0
                    fi = 0
                    while fi < n_floc:
                        if pool_eq(floc[fi], id_s):
                            is_fl = 1
                            break
                        fi += 1
                    if 0 if is_fl else 1:
                        wr = 1 if (1 if prev_t == 28 or prev_t == 29 else 0) else 0
                        if 1 if (0 if wr else 1) and k + 1 < k_end else 0:
                            nt = ft_tok[k + 1]
                            if 1 if nt == 61 or (1 if nt >= 28 and nt <= 36 else 0) else 0:
                                wr = 1
                            elif 1 if (1 if (1 if (1 if nt == 38 or nt == 124 else 0) or nt == 94 else 0) and k + 2 < k_end else 0) and ft_tok[k + 2] == 61 else 0:
                                wr = 1
                        if wr:
                            glb_written[gidx if gidx >= 0 else _neg(glb_written, gidx)] = 1
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    _free(floc, 2110)

def is_nn_loc(name_off):
    i = 0
    while i < n_nn_loc:
        if pool_eq(nn_loc_name[i], name_off):
            return 1
        i += 1
    return 0

def is_nonneg_atom_tok(q, p_end):
    np = 0
    while 1 if q < p_end and ft_tok[q if q >= 0 else _neg(ft_tok, q)] == 40 else 0:
        np += 1
        q += 1
    if 1 if (1 if q >= p_end or ft_tok[q if q >= 0 else _neg(ft_tok, q)] != 1 else 0) or ft_num[q if q >= 0 else _neg(ft_num, q)] < 0 else 0:
        return 0
    q += 1
    while np > 0:
        if 1 if q >= p_end or ft_tok[q if q >= 0 else _neg(ft_tok, q)] != 41 else 0:
            return 0
        q += 1
        np -= 1
    if 1 if q < p_end and (1 if (1 if ft_tok[q if q >= 0 else _neg(ft_tok, q)] == 59 or ft_tok[q if q >= 0 else _neg(ft_tok, q)] == 44 else 0) or ft_tok[q if q >= 0 else _neg(ft_tok, q)] == 41 else 0) else 0:
        return 1
    return 0

def is_nonneg_rhs_tok(q, p_end, vname):
    if is_nonneg_atom_tok(q, p_end):
        return 1
    if 1 if (1 if q < p_end and ft_tok[q if q >= 0 else _neg(ft_tok, q)] == 3 else 0) and pool_eq(ft_id[q if q >= 0 else _neg(ft_id, q)], vname) else 0:
        if 1 if q + 1 < p_end and ft_tok[_i0 if (_i0 := q + 1) >= 0 else _neg(ft_tok, _i0)] == 43 else 0:
            return is_nonneg_atom_tok(q + 2, p_end)
    return 0

def scan_fn_nonneg(pnames, nparams):
    global n_nn_loc
    n_nn_loc = 0
    cname = _cast(_malloc(128 * 4, 2149), _I32)
    cok = _cast(_malloc(128 * 4, 2150), _I32)
    nc = 0
    k = 1
    k_end = fn_end_pos
    in_int_decl = 0
    prev_t = 123
    while k < k_end:
        t = ft_tok[k]
        if 1 if (1 if (1 if (1 if (1 if t == 59 or t == 123 else 0) or t == 125 else 0) or t == 40 else 0) or t == 41 else 0) or t == 42 else 0:
            in_int_decl = 0
            prev_t = t
            k += 1
            continue
        if t == 10:
            if 1 if (1 if k + 1 < k_end and ft_tok[k + 1] != 41 else 0) and ft_tok[k + 1] != 42 else 0:
                in_int_decl = 1
            prev_t = t
            k += 1
            continue
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if t == 11 or t == 130 else 0) or t == 131 else 0) or t == 132 else 0) or t == 133 else 0) or t == 136 else 0) or t == 137 else 0) or t == 138 else 0:
            in_int_decl = 0
            prev_t = t
            k += 1
            continue
        if t == 3:
            id_s = ft_id[k]
            if in_int_decl:
                is_p = 0
                pi = 0
                while pi < nparams:
                    if pool_eq(pnames[pi], id_s):
                        is_p = 1
                    pi += 1
                dup = -1
                ci = 0
                while ci < nc:
                    if pool_eq(cname[ci], id_s):
                        dup = ci
                    ci += 1
                if 1 if (1 if (0 if is_p else 1) and (0 if is_esc_name(id_s) else 1) else 0) and (1 if k + 1 >= k_end or ft_tok[k + 1] != 91 else 0) else 0:
                    ok_init = 1
                    if 1 if k + 1 < k_end and ft_tok[k + 1] == 61 else 0:
                        ok_init = is_nonneg_atom_tok(k + 2, k_end)
                    if dup >= 0:
                        if 0 if ok_init else 1:
                            cok[dup if dup >= 0 else _neg(cok, dup)] = 0
                    elif nc < 128:
                        cname[nc] = id_s
                        cok[nc] = ok_init
                        nc += 1
                else:
                    if dup >= 0:
                        cok[dup if dup >= 0 else _neg(cok, dup)] = 0
                if 1 if k + 1 < k_end and ft_tok[k + 1] == 61 else 0:
                    in_int_decl = 0
                prev_t = 3
                k += 1
                continue
            ci = 0
            while ci < nc:
                if 1 if cok[ci] and pool_eq(cname[ci], id_s) else 0:
                    if prev_t == 29:
                        cok[ci] = 0
                        break
                    if k + 1 < k_end:
                        nt = ft_tok[k + 1]
                        if nt == 29:
                            cok[ci] = 0
                        elif nt == 28:
                            pass
                        elif nt == 30:
                            if 0 if is_nonneg_atom_tok(k + 2, k_end) else 1:
                                cok[ci] = 0
                        elif nt == 61:
                            if 0 if is_nonneg_rhs_tok(k + 2, k_end, cname[ci]) else 1:
                                cok[ci] = 0
                        elif 1 if nt >= 31 and nt <= 36 else 0:
                            cok[ci] = 0
                        elif 1 if (1 if (1 if (1 if nt == 38 or nt == 124 else 0) or nt == 94 else 0) and k + 2 < k_end else 0) and ft_tok[k + 2] == 61 else 0:
                            cok[ci] = 0
                    break
                ci += 1
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    ci = 0
    while ci < nc:
        if 1 if (1 if cok[ci] and (0 if is_esc_name(cname[ci]) else 1) else 0) and n_nn_loc < 128 else 0:
            nn_loc_name[_i0 if (_i0 := ((n_nn_loc := n_nn_loc + 1) - 1)) >= 0 else _neg(nn_loc_name, _i0)] = cname[ci]
        ci += 1
    _free(cname, 2241)
    _free(cok, 2242)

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
            args = _cast(_malloc(32 * 4, 2419), _I32)
            arg_precs = _cast(_malloc(32 * 4, 2420), _I32)
            nargs = 0
            is_pf = pool_eq_lit(name, 112, 114, 105, 110, 116, 102, 0, 0)
            is_fpf = pool_eq_lit(name, 102, 112, 114, 105, 110, 116, 102, 0)
            if tok != 41:
                while 1:
                    if 1 if (1 if (1 if (1 if is_pf and nargs == 0 else 0) or (1 if is_fpf and nargs == 1 else 0) else 0) and tok == 2 else 0) and str_is_plain_ascii() else 0:
                        if 1 if ft_pos < n_ft and (1 if ft_tok[ft_pos if ft_pos >= 0 else _neg(ft_tok, ft_pos)] == 44 or ft_tok[ft_pos if ft_pos >= 0 else _neg(ft_tok, ft_pos)] == 41 else 0) else 0:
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
                _free(args, 2477)
                _free(arg_precs, 2478)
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
            _free(args, 2507)
            _free(arg_precs, 2508)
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
    global epos, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var, in_sizeof
    if tok == 134:
        next_tok()
        sz = 4
        if tok == 40:
            saved_ft = ft_pos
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
                ft_restore(saved_ft)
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
        saved_ft = ft_pos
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
        ft_restore(saved_ft)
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
    global epos, n_eu_mod, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, expr_is_var
    if tok == 42:
        saved_ft = ft_pos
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
        ft_restore(saved_ft)
        epos = saved_epos
    if tok == 3:
        saved_ft = ft_pos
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
            depth = 1
            p = ft_pos
            while 1 if p < n_ft and depth > 0 else 0:
                if ft_tok[p if p >= 0 else _neg(ft_tok, p)] == 91:
                    depth += 1
                elif ft_tok[p if p >= 0 else _neg(ft_tok, p)] == 93:
                    depth -= 1
                p += 1
            if 1 if p < n_ft and ft_tok[p if p >= 0 else _neg(ft_tok, p)] == 61 else 0:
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
        ft_restore(saved_ft)
    return parse_ternary()

def parse_expr():
    return parse_assign()

def emit_expr_stmt_body():
    global epos
    if tok == 42:
        saved_ft = ft_pos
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
        ft_restore(saved_ft)
        epos = saved_epos
    if tok == 3:
        saved_ft = ft_pos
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
            depth = 1
            p = ft_pos
            while 1 if p < n_ft and depth > 0 else 0:
                if ft_tok[p if p >= 0 else _neg(ft_tok, p)] == 91:
                    depth += 1
                elif ft_tok[p if p >= 0 else _neg(ft_tok, p)] == 93:
                    depth -= 1
                p += 1
            if 1 if p < n_ft and ft_tok[p if p >= 0 else _neg(ft_tok, p)] == 61 else 0:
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
        ft_restore(saved_ft)
    e = parse_expr()
    print_ebuf(e)

def pc_prim():
    if tok == 40:
        next_tok()
        v = pc_bor()
        expect(41)
        return v
    if tok != 1:
        expect(1)
    v = tok_num
    next_tok()
    return v

def pc_un():
    if tok == 45:
        next_tok()
        return -pc_un()
    if tok == 43:
        next_tok()
        return pc_un()
    if tok == 126:
        next_tok()
        return ~pc_un()
    if tok == 33:
        next_tok()
        return 0 if pc_un() else 1
    return pc_prim()

def pc_mul():
    v = pc_un()
    while 1 if (1 if tok == 42 or tok == 47 else 0) or tok == 37 else 0:
        op = tok
        next_tok()
        r = pc_un()
        if op == 42:
            v = v * r
        elif r != 0:
            v = _cdiv(v, r) if op == 47 else _cmod(v, r)
    return v

def pc_add():
    v = pc_mul()
    while 1 if tok == 43 or tok == 45 else 0:
        op = tok
        next_tok()
        r = pc_mul()
        v = v + r if op == 43 else v - r
    return v

def pc_shift():
    v = pc_add()
    while 1 if tok == 26 or tok == 27 else 0:
        op = tok
        next_tok()
        r = pc_add()
        v = v << r if op == 26 else v >> r
    return v

def pc_bor():
    v = pc_shift()
    while 1 if (1 if tok == 38 or tok == 94 else 0) or tok == 124 else 0:
        op = tok
        next_tok()
        r = pc_shift()
        if op == 38:
            v = v & r
        elif op == 94:
            v = v ^ r
        else:
            v = v | r
    return v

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
            arr_n = pc_bor()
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
    if 1 if (1 if (1 if tok == 18 or tok == 12 else 0) or tok == 14 else 0) or tok == 15 else 0:
        return 1
    if tok != 123:
        return 0
    p = ft_pos
    depth = 1
    while 1 if p < n_ft and depth > 0 else 0:
        t = ft_tok[p if p >= 0 else _neg(ft_tok, p)]
        if t == 123:
            depth += 1
        elif t == 125:
            depth -= 1
        elif t == 18:
            return 1
        p += 1
    return 0

def find_stmt_end(start_p, first_tok):
    if first_tok == 123:
        p = start_p
        depth = 1
        while 1 if p < n_ft and depth > 0 else 0:
            if ft_tok[p if p >= 0 else _neg(ft_tok, p)] == 123:
                depth += 1
            elif ft_tok[p if p >= 0 else _neg(ft_tok, p)] == 125:
                depth -= 1
            p += 1
        return p if depth == 0 else -1
    if 1 if (1 if first_tok == 12 or first_tok == 14 else 0) or first_tok == 15 else 0:
        return -1
    p = start_p
    pdepth = 0
    while p < n_ft:
        t = ft_tok[p if p >= 0 else _neg(ft_tok, p)]
        if t == 40:
            pdepth += 1
        elif t == 41:
            pdepth -= 1
        elif 1 if t == 59 and pdepth == 0 else 0:
            return p + 1
        elif 1 if t == 123 or t == 125 else 0:
            return -1
        p += 1
    return -1

def scan_var_modified(p_start, p_end, v1, v2):
    p = p_start
    prev_t = 123
    while p < p_end:
        t = ft_tok[p if p >= 0 else _neg(ft_tok, p)]
        if t == 38:
            is_u = 0 if (1 if (1 if (1 if prev_t == 3 or prev_t == 1 else 0) or prev_t == 41 else 0) or prev_t == 93 else 0) else 1
            if 1 if (1 if is_u and p + 1 < p_end else 0) and ft_tok[_i0 if (_i0 := p + 1) >= 0 else _neg(ft_tok, _i0)] == 3 else 0:
                id_s = ft_id[_i0 if (_i0 := p + 1) >= 0 else _neg(ft_id, _i0)]
                if 1 if pool_eq(id_s, v1) or (1 if v2 >= 0 and pool_eq(id_s, v2) else 0) else 0:
                    return 1
                prev_t = 3
                p += 2
                continue
            prev_t = 38
            p += 1
            continue
        if t == 3:
            id_s = ft_id[p if p >= 0 else _neg(ft_id, p)]
            if 1 if pool_eq(id_s, v1) or (1 if v2 >= 0 and pool_eq(id_s, v2) else 0) else 0:
                if 1 if prev_t == 28 or prev_t == 29 else 0:
                    return 1
                if p + 1 < p_end:
                    nt = ft_tok[_i0 if (_i0 := p + 1) >= 0 else _neg(ft_tok, _i0)]
                    if 1 if nt == 61 or (1 if nt >= 28 and nt <= 36 else 0) else 0:
                        return 1
                    if 1 if (1 if (1 if (1 if nt == 38 or nt == 124 else 0) or nt == 94 else 0) and p + 2 < p_end else 0) and ft_tok[_i0 if (_i0 := p + 2) >= 0 else _neg(ft_tok, _i0)] == 61 else 0:
                        return 1
            prev_t = 3
            p += 1
            continue
        prev_t = t
        p += 1
    return 0

def var_dead_in_range(p_start, p_end, vname):
    p = p_start
    depth = 0
    uncond = 1
    in_for_init = 0
    while p < p_end:
        t = ft_tok[p if p >= 0 else _neg(ft_tok, p)]
        if t == 123:
            depth += 1
            uncond = 0
            in_for_init = 0
            p += 1
            continue
        if t == 125:
            depth -= 1
            uncond = 0
            in_for_init = 0
            p += 1
            continue
        if t == 59:
            in_for_init = 0
            p += 1
            continue
        if 1 if (1 if depth == 0 and uncond else 0) and t == 15 else 0:
            if 1 if p + 1 < p_end and ft_tok[_i0 if (_i0 := p + 1) >= 0 else _neg(ft_tok, _i0)] == 40 else 0:
                p += 2
                in_for_init = 1
                continue
            uncond = 0
            p += 1
            continue
        if 1 if t >= 12 and t <= 18 else 0:
            uncond = 0
            in_for_init = 0
            p += 1
            continue
        if t == 3:
            if pool_eq(ft_id[p if p >= 0 else _neg(ft_id, p)], vname):
                if 1 if (1 if (1 if depth == 0 and uncond else 0) and p + 1 < p_end else 0) and ft_tok[_i0 if (_i0 := p + 1) >= 0 else _neg(ft_tok, _i0)] == 61 else 0:
                    r = p + 2
                    rhs_ok = 1
                    while 1 if r < p_end and ft_tok[r if r >= 0 else _neg(ft_tok, r)] != 59 else 0:
                        if 1 if ft_tok[r if r >= 0 else _neg(ft_tok, r)] == 3 and pool_eq(ft_id[r if r >= 0 else _neg(ft_id, r)], vname) else 0:
                            rhs_ok = 0
                            break
                        if 1 if ft_tok[r if r >= 0 else _neg(ft_tok, r)] == 123 or ft_tok[r if r >= 0 else _neg(ft_tok, r)] == 125 else 0:
                            rhs_ok = 0
                            break
                        r += 1
                    if rhs_ok:
                        return 1
                return 0
            if in_for_init:
                uncond = 0
                in_for_init = 0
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
    global epos, n_loc, loop_depth, outer_loop_start, indent, for_id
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
            outer_loop_start = ft_pos
        loop_depth += 1
        indent += 1
        parse_stmt_or_block()
        indent -= 1
        loop_depth -= 1
        outer_loop_start = saved_ols
        return
    if tok == 15:
        for_start_pos = ft_pos
        next_tok()
        expect(40)
        saved_loc = n_loc
        if 0 if opt_trap else 1:
            sp_ft = ft_pos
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
                body_end = find_stmt_end(ft_pos, tok)
                if body_end < 0:
                    ok_r = 0
                if 1 if ok_r and scan_var_modified(ft_pos, body_end, r_var, bd_id if bd_is_id else -1) else 0:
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
                    outer_loop_start = ft_pos
                loop_depth += 1
                indent += 1
                parse_stmt_or_block()
                indent -= 1
                loop_depth -= 1
                outer_loop_start = saved_ols
                n_loc = saved_loc
                return
            ft_restore(sp_ft)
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
        cond_save = _cast(_malloc(1024 * 4, 4307), _I32)
        clen = 0
        if has_cond:
            while ebuf[_i0 if (_i0 := cond_off + clen) >= 0 else _neg(ebuf, _i0)] != 0:
                cond_save[clen] = ebuf[_i0 if (_i0 := cond_off + clen) >= 0 else _neg(ebuf, _i0)]
                clen += 1
            cond_save[clen] = 0
        epos = 0
        step_ft = ft_pos
        step_line = src_line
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
            after_ft = ft_pos
            ft_restore(step_ft)
            rec_line(step_line)
            eu_reset()
            emit_indent()
            emit_expr_stmt_body()
            nl()
            epos = 0
            ft_restore(after_ft)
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
                outer_loop_start = ft_pos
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
                outer_loop_start = ft_pos
            loop_depth += 1
            indent += 1
            parse_stmt_or_block()
            loop_depth -= 1
            outer_loop_start = saved_ols2
            after_ft = ft_pos
            ft_restore(step_ft)
            rec_line(step_line)
            eu_reset()
            emit_indent()
            emit_expr_stmt_body()
            nl()
            epos = 0
            ft_restore(after_ft)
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
                outer_loop_start = ft_pos
            loop_depth += 1
            indent += 1
            parse_stmt_or_block()
            indent -= 1
            loop_depth -= 1
            outer_loop_start = saved_ols3
        _free(cond_save, 4423)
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
    global src_line, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, n_glb, n_esc, n_nn_loc, fn_has_stack, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_idx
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
            pnames = _cast(_malloc(32 * 4, 4524), _I32)
            pptr = _cast(_malloc(32 * 4, 4525), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 4526), _I32)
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
                _free(pnames, 4566)
                _free(pptr, 4567)
                _free(pbt_arr, 4568)
                continue
            this_fi = reg_fn(name, is_ptr, 1, is_stat, decl_line)
            cur_fn_idx = this_fi
            if opt_compact:
                fn_out_s[this_fi if this_fi >= 0 else _neg(fn_out_s, this_fi)] = out_len
            if pool_eq_lit(name, 109, 97, 105, 110, 0, 0, 0, 0):
                main_nparams = nparams
            n_loc = 0
            has_ft_rec = 0
            post_tok = 0
            post_num = 0
            post_id = 0
            post_uns = 0
            post_nstr = -1
            post_line = 0
            if tok == 123:
                record_fn_tokens()
                next_tok()
                post_tok = tok
                post_num = tok_num
                post_id = tok_id
                post_uns = tok_is_uns
                post_nstr = tok_num_str
                post_line = src_line
                scan_fn_body()
                scan_fn_nonneg(pnames, nparams)
                ft_mode = 1
                ft_pos = 1
                ft_load(0)
                has_ft_rec = 1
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
            _free(pnames, 4639)
            _free(pptr, 4640)
            _free(pbt_arr, 4641)
            parse_block()
            if has_ft_rec:
                ft_mode = 0
                tok = post_tok
                tok_num = post_num
                tok_id = post_id
                tok_is_uns = post_uns
                tok_num_str = post_nstr
                src_line = post_line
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
                arr_n = pc_bor()
                expect(93)
                is_ptr = bt
            check_unsigned_scalar(name, bt, is_ptr, arr_n)
            init_val = 0
            if tok == 61:
                next_tok()
                init_val = pc_bor()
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, str_buf, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, nn_loc_name, n_nn_loc, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_pos, ft_sbuf, ft_slen, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, cur_fn_idx, fn_out_s, fn_out_e, fn_live, cg_from, cg_to, n_cg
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
    src = _cast(_malloc(250000 * 4, 5405), _I32)
    pool = _cast(_malloc(250000 * 4, 5406), _I32)
    ebuf = _cast(_malloc(250000 * 4, 5407), _I32)
    str_buf = _cast(_malloc(16384 * 4, 5408), _I32)
    loc_name = _cast(_malloc(512 * 4, 5409), _I32)
    loc_ptr = _cast(_malloc(512 * 4, 5410), _I32)
    loc_bt = _cast(_malloc(512 * 4, 5411), _I32)
    loc_arr = _cast(_malloc(512 * 4, 5412), _I32)
    loc_esc = _cast(_malloc(512 * 4, 5413), _I32)
    glb_name = _cast(_malloc(512 * 4, 5414), _I32)
    glb_ptr = _cast(_malloc(512 * 4, 5415), _I32)
    glb_bt = _cast(_malloc(512 * 4, 5416), _I32)
    glb_arr = _cast(_malloc(512 * 4, 5417), _I32)
    glb_file = _cast(_malloc(512 * 4, 5418), _I32)
    glb_line = _cast(_malloc(512 * 4, 5419), _I32)
    glb_stat = _cast(_malloc(512 * 4, 5420), _I32)
    glb_written = _cast(_malloc(512 * 4, 5421), _I32)
    fn_name = _cast(_malloc(512 * 4, 5422), _I32)
    fn_ret = _cast(_malloc(512 * 4, 5423), _I32)
    fn_def = _cast(_malloc(512 * 4, 5424), _I32)
    fn_file = _cast(_malloc(512 * 4, 5425), _I32)
    fn_line = _cast(_malloc(512 * 4, 5426), _I32)
    fn_stat = _cast(_malloc(512 * 4, 5427), _I32)
    fn_called = _cast(_malloc(512 * 4, 5428), _I32)
    fn_cfile = _cast(_malloc(512 * 4, 5429), _I32)
    fn_cline = _cast(_malloc(512 * 4, 5430), _I32)
    esc_name = _cast(_malloc(128 * 4, 5431), _I32)
    n_esc = 0
    nn_loc_name = _cast(_malloc(128 * 4, 5433), _I32)
    n_nn_loc = 0
    mac_name = _cast(_malloc(512 * 4, 5435), _I32)
    mac_body = _cast(_malloc(512 * 4, 5436), _I32)
    mac_blen = _cast(_malloc(512 * 4, 5437), _I32)
    mac_def = _cast(_malloc(512 * 4, 5438), _I32)
    mac_busy = _cast(_malloc(512 * 4, 5439), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 5441), _I32)
    pp_taken = _cast(_malloc(64 * 4, 5442), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 5446), _I32)
    in_pos = _cast(_malloc(32 * 4, 5447), _I32)
    in_end = _cast(_malloc(32 * 4, 5448), _I32)
    in_mac = _cast(_malloc(32 * 4, 5449), _I32)
    in_sp = 0
    ft_mode = 0
    ft_tok = _cast(_malloc(65536 * 4, 5452), _I32)
    ft_num = _cast(_malloc(65536 * 4, 5453), _I32)
    ft_id = _cast(_malloc(65536 * 4, 5454), _I32)
    ft_uns = _cast(_malloc(65536 * 4, 5455), _I32)
    ft_nstr = _cast(_malloc(65536 * 4, 5456), _I32)
    ft_line = _cast(_malloc(65536 * 4, 5457), _I32)
    ft_sbuf = _cast(_malloc(131072 * 4, 5458), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    ext_name = _cast(_malloc(256 * 4, 5462), _I32)
    ext_mod = _cast(_malloc(256 * 4, 5463), _I32)
    ext_ptr = _cast(_malloc(256 * 4, 5464), _I32)
    ext_bt = _cast(_malloc(256 * 4, 5465), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 5467), _I32)
    n_imp = 0
    lmap_py = _cast(_malloc(32768 * 4, 5469), _I32)
    lmap_c = _cast(_malloc(32768 * 4, 5470), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 5472), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 5474), _I32)
    eu_mod = _cast(_malloc(128 * 4, 5475), _I32)
    eu_read = _cast(_malloc(128 * 4, 5476), _I32)
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"891"))
    def_mac_cstr(_str(b"EOF"), _str(b"-1"))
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
                    bs = pool_len
                    bl = 0
                    if argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] == 61:
                        off += 1
                        while argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 0:
                            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] & 255
                            bl += 1
                            off += 1
                    else:
                        pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 49
                        bl = 1
                    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
                    def_mac_text(ns, bs, bl)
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
        out_buf = _cast(_malloc(1024 * 1024, 5662), 'B')
        fn_out_s = _cast(_malloc(512 * 4, 5663), _I32)
        fn_out_e = _cast(_malloc(512 * 4, 5664), _I32)
        fn_live = _cast(_malloc(512 * 4, 5665), _I32)
        cg_from = _cast(_malloc(8192 * 4, 5666), _I32)
        cg_to = _cast(_malloc(8192 * 4, 5667), _I32)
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
        _free(out_buf, 5801)
        _free(fn_out_s, 5801)
        _free(fn_out_e, 5801)
        _free(fn_live, 5801)
        _free(cg_from, 5801)
        _free(cg_to, 5801)
    _free(src, 5802)
    _free(pool, 5802)
    _free(ebuf, 5802)
    _free(str_buf, 5802)
    _free(loc_name, 5803)
    _free(loc_ptr, 5803)
    _free(loc_bt, 5803)
    _free(loc_arr, 5803)
    _free(loc_esc, 5803)
    _free(glb_name, 5804)
    _free(glb_ptr, 5804)
    _free(glb_bt, 5804)
    _free(glb_arr, 5804)
    _free(glb_file, 5804)
    _free(glb_line, 5804)
    _free(glb_stat, 5804)
    _free(glb_written, 5804)
    _free(fn_name, 5805)
    _free(fn_ret, 5805)
    _free(fn_def, 5805)
    _free(fn_file, 5805)
    _free(fn_line, 5805)
    _free(fn_stat, 5805)
    _free(fn_called, 5806)
    _free(fn_cfile, 5806)
    _free(fn_cline, 5806)
    _free(esc_name, 5806)
    _free(nn_loc_name, 5806)
    _free(mac_name, 5807)
    _free(mac_body, 5807)
    _free(mac_blen, 5807)
    _free(mac_def, 5807)
    _free(mac_busy, 5807)
    _free(pp_active, 5808)
    _free(pp_taken, 5808)
    _free(in_is_pool, 5809)
    _free(in_pos, 5809)
    _free(in_end, 5809)
    _free(in_mac, 5809)
    _free(ft_tok, 5810)
    _free(ft_num, 5810)
    _free(ft_id, 5810)
    _free(ft_uns, 5810)
    _free(ft_nstr, 5810)
    _free(ft_line, 5810)
    _free(ft_sbuf, 5810)
    _free(ext_name, 5811)
    _free(ext_mod, 5811)
    _free(ext_ptr, 5811)
    _free(ext_bt, 5811)
    _free(imp_mod, 5811)
    _free(lmap_py, 5812)
    _free(lmap_c, 5812)
    _free(inc_dirs, 5812)
    _free(eu_calls, 5812)
    _free(eu_mod, 5812)
    _free(eu_read, 5812)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(132,199),(133,200),(134,201),(135,202),(137,203),(139,204),(140,206),(142,209),(143,210),(145,211),(147,212),(149,213),(151,214),(153,215),(155,216),(157,217),(159,218),(161,219),(163,220),(165,221),(167,222),(169,223),(171,224),(173,225),(175,226),(177,227),(179,230),(181,231),(182,232),(184,235),(186,236),(187,237),(189,240),(191,241),(192,242),(193,243),(194,244),(195,245),(197,249),(199,250),(200,251),(201,252),(202,253),(203,254),(205,258),(206,259),(207,260),(208,261),(209,262),(214,263),(219,264),(220,266),(221,268),(223,269),(225,272),(226,273),(227,274),(230,277),(231,278),(232,279),(234,280),(236,281),(239,284),(240,285),(241,286),(243,287),(245,288),(247,289),(249,290),(252,293),(254,294),(255,295),(256,296),(258,298),(260,302),(261,303),(262,304),(263,305),(264,306),(266,310),(267,311),(268,312),(269,313),(272,314),(273,316),(275,317),(277,320),(278,321),(279,322),(280,323),(281,324),(283,328),(284,329),(285,330),(286,331),(287,332),(289,336),(290,337),(292,338),(294,339),(296,340),(298,341),(300,342),(302,343),(304,344),(306,345),(308,346),(310,347),(312,348),(314,349),(316,350),(318,351),(320,352),(322,353),(324,354),(326,355),(328,356),(330,357),(332,358),(334,364),(335,365),(336,366),(337,367),(339,368),(340,370),(342,373),(344,374),(345,375),(348,377),(349,378),(351,382),(353,383),(354,384),(355,385),(356,386),(358,390),(359,391),(360,392),(361,393),(362,394),(364,398),(365,399),(366,400),(368,403),(370,404),(371,405),(372,406),(373,407),(375,409),(377,413),(379,414),(380,415),(381,416),(383,419),(384,420),(385,421),(386,422),(388,423),(389,425),(391,428),(393,429),(395,430),(396,431),(397,432),(398,433),(399,434),(400,436),(401,437),(403,441),(405,442),(407,443),(408,444),(409,445),(410,446),(411,447),(412,449),(413,450),(415,454),(416,455),(418,456),(420,457),(422,458),(426,459),(428,460),(430,461),(432,462),(434,463),(436,464),(438,465),(440,466),(442,467),(444,468),(446,469),(448,470),(450,471),(452,472),(454,473),(456,474),(458,475),(460,476),(462,477),(465,478),(467,481),(469,482),(471,483),(472,484),(473,485),(474,486),(475,487),(477,490),(479,491),(480,492),(481,493),(483,494),(484,496),(485,497),(486,498),(487,499),(488,500),(490,503),(491,504),(492,505),(493,506),(494,507),(495,508),(496,511),(497,512),(498,513),(499,515),(501,518),(502,519),(503,520),(504,521),(505,522),(506,523),(507,526),(509,527),(511,530),(512,531),(513,532),(514,533),(515,534),(516,535),(518,539),(519,540),(520,541),(521,542),(522,543),(524,545),(526,549),(527,550),(528,551),(529,552),(530,553),(532,554),(533,556),(535,559),(536,560),(537,561),(538,562),(539,563),(540,564),(543,565),(546,566),(549,567),(552,568),(555,569),(556,570),(557,571),(558,572),(560,573),(561,574),(563,576),(564,578),(565,580),(567,583),(568,584),(569,585),(570,586),(572,590),(573,591),(575,592),(577,593),(579,594),(581,597),(582,598),(584,599),(586,602),(587,603),(589,604),(591,605),(593,606),(595,609),(596,610),(598,611),(600,612),(602,615),(603,616),(605,619),(607,620),(608,621),(609,622),(611,623),(613,624),(615,625),(617,626),(618,627),(619,628),(620,629),(621,630),(622,632),(623,634),(625,638),(626,639),(627,640),(628,641),(630,642),(631,644),(633,647),(634,648),(635,649),(637,650),(639,653),(641,654),(642,655),(643,656),(644,657),(645,658),(646,659),(647,661),(648,662),(649,663),(650,664),(651,665),(652,667),(653,668),(654,669),(655,670),(656,671),(657,672),(659,675),(661,676),(662,677),(663,678),(666,679),(667,680),(668,681),(669,682),(672,683),(673,684),(675,687),(676,688),(677,689),(680,692),(682,693),(685,696),(687,697),(689,698),(690,699),(691,700),(693,704),(695,705),(696,706),(697,707),(698,708),(699,709),(700,711),(701,712),(702,713),(704,716),(706,717),(708,718),(709,719),(710,720),(711,721),(712,722),(714,726),(716,727),(717,728),(718,729),(719,730),(720,731),(721,733),(722,734),(723,735),(724,736),(725,738),(726,739),(727,740),(728,741),(729,743),(730,744),(731,745),(732,746),(734,747),(735,749),(736,750),(738,752),(739,753),(740,754),(741,756),(742,758),(744,762),(745,763),(747,764),(748,765),(750,766),(752,767),(754,772),(756,773),(757,774),(759,775),(760,776),(761,777),(762,779),(763,780),(764,781),(765,782),(766,783),(768,784),(769,785),(770,786),(771,787),(772,789),(773,790),(774,792),(775,793),(776,794),(777,795),(778,796),(779,798),(780,799),(781,800),(782,801),(783,802),(784,803),(785,805),(787,807),(788,808),(789,810),(790,811),(791,812),(792,814),(793,815),(795,816),(796,817),(797,819),(798,820),(799,821),(800,822),(801,823),(802,824),(803,825),(804,826),(805,827),(806,828),(807,830),(808,831),(809,832),(810,833),(811,835),(813,836),(814,837),(815,838),(816,839),(817,840),(818,841),(819,843),(820,844),(821,845),(822,847),(825,849),(826,850),(827,851),(828,852),(829,855),(830,856),(831,857),(832,858),(835,859),(836,860),(837,862),(838,863),(839,864),(840,866),(841,867),(842,868),(843,870),(844,871),(845,873),(846,874),(847,875),(848,876),(849,877),(850,878),(851,879),(852,880),(853,881),(854,882),(855,883),(856,885),(857,886),(858,887),(859,889),(860,890),(861,891),(862,892),(863,893),(864,894),(865,895),(866,896),(867,898),(868,900),(869,901),(870,903),(871,904),(872,905),(873,907),(874,908),(876,911),(878,912),(879,913),(881,914),(882,915),(883,916),(884,918),(885,919),(886,920),(887,921),(888,922),(890,923),(891,925),(894,926),(897,927),(902,928),(904,931),(906,932),(907,933),(908,934),(909,935),(910,936),(912,937),(913,938),(914,939),(915,940),(916,941),(917,942),(919,943),(920,944),(921,945),(924,946),(926,948),(927,949),(928,950),(929,951),(930,953),(931,954),(932,955),(933,956),(934,957),(936,959),(937,962),(939,964),(940,967),(941,968),(943,971),(945,972),(946,973),(947,974),(948,975),(949,976),(951,977),(952,978),(953,979),(954,980),(955,981),(956,982),(958,983),(959,984),(960,985),(962,987),(963,989),(965,991),(966,994),(967,995),(969,998),(971,999),(972,1000),(973,1001),(974,1002),(975,1003),(977,1004),(978,1005),(979,1006),(980,1007),(981,1008),(982,1009),(984,1010),(987,1011),(988,1012),(989,1013),(990,1014),(991,1015),(993,1016),(996,1017),(998,1019),(999,1022),(1000,1023),(1002,1026),(1004,1027),(1005,1028),(1006,1029),(1007,1030),(1008,1031),(1010,1032),(1011,1033),(1012,1034),(1013,1035),(1016,1036),(1019,1037),(1022,1038),(1026,1039),(1027,1040),(1028,1041),(1029,1042),(1030,1043),(1032,1044),(1034,1045),(1037,1046),(1039,1048),(1041,1049),(1043,1050),(1046,1051),(1047,1053),(1048,1055),(1049,1056),(1051,1059),(1053,1060),(1054,1061),(1055,1062),(1056,1063),(1057,1064),(1059,1065),(1060,1066),(1061,1067),(1062,1068),(1063,1069),(1064,1070),(1065,1071),(1066,1072),(1067,1073),(1068,1074),(1069,1075),(1070,1076),(1072,1078),(1073,1081),(1074,1082),(1076,1085),(1078,1086),(1079,1087),(1080,1088),(1081,1089),(1082,1090),(1084,1091),(1085,1092),(1086,1093),(1087,1094),(1088,1095),(1089,1096),(1090,1097),(1092,1099),(1093,1102),(1094,1103),(1096,1106),(1098,1107),(1099,1108),(1100,1109),(1101,1110),(1102,1111),(1104,1112),(1105,1113),(1106,1114),(1107,1115),(1108,1116),(1110,1118),(1111,1121),(1112,1122),(1114,1125),(1116,1126),(1117,1127),(1118,1128),(1119,1129),(1120,1130),(1122,1131),(1123,1132),(1124,1133),(1125,1134),(1126,1135),(1127,1136),(1128,1137),(1130,1139),(1131,1142),(1132,1143),(1134,1146),(1136,1147),(1137,1148),(1138,1149),(1139,1150),(1140,1151),(1142,1152),(1143,1153),(1144,1154),(1145,1155),(1146,1156),(1147,1157),(1149,1158),(1150,1159),(1151,1160),(1152,1161),(1154,1163),(1155,1166),(1156,1167),(1158,1170),(1160,1171),(1161,1172),(1162,1173),(1163,1174),(1164,1175),(1166,1176),(1167,1177),(1168,1178),(1169,1179),(1170,1180),(1171,1181),(1173,1182),(1174,1183),(1175,1184),(1176,1185),(1178,1187),(1179,1190),(1180,1191),(1182,1194),(1184,1195),(1185,1196),(1186,1197),(1188,1198),(1189,1199),(1190,1200),(1191,1201),(1192,1202),(1194,1203),(1195,1204),(1196,1205),(1197,1206),(1199,1207),(1200,1208),(1201,1209),(1202,1210),(1203,1212),(1204,1213),(1206,1214),(1207,1215),(1208,1216),(1209,1217),(1210,1218),(1211,1220),(1212,1221),(1214,1224),(1216,1225),(1217,1226),(1218,1227),(1219,1228),(1220,1229),(1221,1230),(1222,1231),(1223,1232),(1224,1233),(1225,1234),(1226,1235),(1227,1236),(1228,1237),(1229,1238),(1230,1241),(1231,1243),(1232,1244),(1233,1245),(1234,1246),(1235,1247),(1236,1249),(1237,1250),(1238,1251),(1239,1252),(1240,1253),(1242,1254),(1244,1255),(1245,1256),(1246,1257),(1248,1259),(1250,1260),(1251,1262),(1252,1263),(1253,1264),(1254,1265),(1255,1266),(1257,1267),(1258,1268),(1260,1269),(1262,1271),(1263,1272),(1265,1274),(1266,1276),(1267,1277),(1268,1279),(1270,1282),(1272,1283),(1273,1284),(1274,1285),(1275,1286),(1276,1287),(1277,1288),(1278,1289),(1279,1290),(1280,1291),(1283,1293),(1284,1294),(1287,1296),(1288,1297),(1289,1298),(1290,1299),(1292,1300),(1293,1302),(1297,1303),(1299,1304),(1300,1306),(1301,1307),(1302,1308),(1304,1309),(1305,1310),(1306,1311),(1307,1312),(1308,1313),(1309,1314),(1310,1315),(1311,1318),(1312,1320),(1313,1321),(1314,1323),(1315,1324),(1316,1325),(1317,1326),(1318,1328),(1322,1329),(1326,1330),(1327,1331),(1328,1332),(1329,1333),(1330,1334),(1331,1335),(1332,1336),(1333,1337),(1334,1338),(1335,1339),(1336,1343),(1340,1344),(1341,1345),(1342,1346),(1344,1349),(1346,1350),(1347,1351),(1348,1352),(1349,1353),(1350,1354),(1351,1355),(1352,1356),(1353,1357),(1354,1358),(1355,1359),(1356,1360),(1357,1361),(1358,1362),(1359,1363),(1360,1364),(1361,1365),(1362,1366),(1363,1367),(1364,1368),(1365,1369),(1366,1370),(1368,1371),(1369,1372),(1370,1373),(1371,1374),(1372,1375),(1373,1376),(1374,1377),(1375,1378),(1376,1379),(1377,1380),(1378,1381),(1381,1383),(1382,1386),(1383,1387),(1384,1388),(1385,1389),(1386,1390),(1387,1392),(1388,1393),(1390,1394),(1391,1395),(1392,1396),(1393,1397),(1394,1398),(1395,1399),(1396,1400),(1398,1402),(1399,1403),(1400,1404),(1401,1405),(1402,1406),(1403,1407),(1404,1408),(1406,1410),(1407,1411),(1408,1412),(1409,1413),(1410,1414),(1411,1415),(1412,1416),(1413,1417),(1416,1419),(1417,1420),(1420,1422),(1421,1423),(1422,1424),(1423,1425),(1425,1426),(1426,1428),(1430,1429),(1432,1430),(1433,1432),(1434,1433),(1435,1434),(1437,1435),(1438,1436),(1439,1437),(1440,1438),(1441,1439),(1442,1440),(1443,1441),(1444,1444),(1445,1446),(1446,1447),(1447,1449),(1449,1450),(1450,1451),(1451,1452),(1453,1456),(1454,1457),(1455,1458),(1456,1459),(1457,1460),(1458,1462),(1459,1463),(1460,1464),(1461,1465),(1462,1466),(1463,1467),(1464,1468),(1465,1469),(1466,1470),(1467,1471),(1468,1472),(1469,1474),(1470,1475),(1471,1476),(1473,1477),(1474,1480),(1475,1481),(1476,1482),(1477,1483),(1479,1484),(1480,1486),(1481,1487),(1482,1488),(1483,1489),(1484,1490),(1485,1491),(1486,1493),(1487,1494),(1488,1496),(1489,1497),(1490,1498),(1491,1499),(1492,1500),(1493,1501),(1494,1503),(1495,1504),(1496,1507),(1497,1508),(1498,1509),(1499,1510),(1500,1511),(1501,1512),(1503,1513),(1504,1515),(1505,1516),(1506,1517),(1507,1518),(1510,1519),(1511,1520),(1513,1521),(1514,1522),(1515,1524),(1516,1525),(1517,1527),(1518,1528),(1519,1529),(1520,1530),(1521,1531),(1523,1532),(1525,1533),(1526,1534),(1528,1535),(1529,1536),(1530,1537),(1531,1539),(1532,1540),(1533,1541),(1534,1542),(1535,1543),(1536,1544),(1537,1545),(1538,1546),(1539,1548),(1540,1549),(1541,1550),(1542,1551),(1543,1552),(1545,1553),(1546,1554),(1547,1556),(1548,1557),(1552,1558),(1555,1559),(1557,1560),(1559,1561),(1563,1562),(1565,1563),(1566,1564),(1567,1565),(1568,1566),(1572,1567),(1575,1568),(1577,1569),(1579,1570),(1580,1571),(1581,1575),(1583,1578),(1584,1579),(1586,1580),(1588,1581),(1590,1582),(1592,1585),(1593,1586),(1595,1587),(1597,1588),(1599,1589),(1601,1590),(1603,1593),(1605,1594),(1606,1595),(1607,1596),(1608,1597),(1609,1598),(1610,1599),(1611,1600),(1614,1601),(1615,1602),(1616,1603),(1617,1604),(1619,1606),(1620,1607),(1621,1608),(1622,1609),(1624,1613),(1626,1614),(1627,1615),(1629,1618),(1631,1619),(1632,1620),(1633,1621),(1634,1622),(1636,1624),(1637,1626),(1638,1628),(1639,1629),(1640,1630),(1641,1631),(1643,1632),(1644,1634),(1645,1635),(1646,1636),(1647,1637),(1648,1638),(1649,1639),(1650,1640),(1651,1641),(1652,1642),(1653,1644),(1654,1645),(1655,1647),(1656,1648),(1657,1649),(1658,1651),(1659,1652),(1660,1653),(1661,1655),(1662,1656),(1664,1657),(1665,1659),(1666,1660),(1667,1661),(1668,1662),(1670,1663),(1671,1665),(1673,1666),(1674,1668),(1675,1671),(1676,1674),(1677,1675),(1678,1676),(1679,1677),(1680,1678),(1681,1679),(1682,1680),(1683,1681),(1684,1682),(1685,1683),(1687,1684),(1688,1686),(1689,1687),(1690,1688),(1691,1689),(1692,1690),(1693,1691),(1694,1692),(1696,1693),(1698,1696),(1699,1697),(1700,1698),(1702,1699),(1703,1702),(1704,1703),(1705,1704),(1706,1705),(1707,1706),(1710,1707),(1711,1708),(1712,1710),(1713,1711),(1714,1712),(1715,1713),(1716,1715),(1717,1716),(1718,1717),(1719,1718),(1720,1719),(1721,1723),(1722,1724),(1723,1725),(1724,1726),(1725,1727),(1726,1728),(1728,1730),(1729,1731),(1730,1733),(1732,1734),(1734,1735),(1735,1736),(1736,1737),(1737,1738),(1738,1739),(1739,1743),(1740,1744),(1741,1745),(1742,1746),(1743,1747),(1744,1748),(1745,1749),(1746,1750),(1748,1752),(1749,1753),(1750,1755),(1751,1756),(1752,1758),(1754,1759),(1755,1760),(1756,1764),(1757,1765),(1758,1766),(1759,1767),(1760,1768),(1761,1769),(1762,1771),(1763,1772),(1764,1775),(1765,1776),(1766,1777),(1767,1778),(1768,1779),(1769,1780),(1770,1781),(1771,1782),(1772,1783),(1773,1785),(1774,1786),(1775,1787),(1776,1788),(1777,1789),(1778,1790),(1779,1791),(1780,1792),(1781,1793),(1782,1794),(1783,1795),(1784,1798),(1785,1799),(1788,1800),(1791,1801),(1794,1802),(1797,1803),(1800,1804),(1803,1805),(1806,1806),(1809,1807),(1812,1808),(1815,1809),(1818,1810),(1821,1811),(1824,1812),(1827,1813),(1830,1814),(1833,1815),(1836,1816),(1839,1817),(1840,1818),(1841,1822),(1842,1823),(1844,1824),(1848,1825),(1852,1826),(1856,1827),(1860,1828),(1864,1829),(1868,1830),(1869,1831),(1871,1832),(1875,1833),(1879,1834),(1883,1835),(1887,1836),(1891,1837),(1895,1838),(1899,1839),(1903,1840),(1907,1841),(1911,1842),(1915,1844),(1916,1845),(1917,1846),(1919,1850),(1920,1851),(1921,1852),(1922,1853),(1923,1854),(1924,1855),(1925,1856),(1926,1857),(1927,1858),(1928,1860),(1930,1865),(1931,1866),(1933,1867),(1935,1868),(1937,1869),(1939,1872),(1940,1873),(1942,1874),(1944,1875),(1946,1878),(1948,1879),(1949,1880),(1950,1881),(1951,1882),(1952,1883),(1954,1884),(1956,1885),(1958,1886),(1960,1887),(1962,1888),(1963,1890),(1964,1891),(1965,1892),(1966,1893),(1967,1895),(1969,1896),(1971,1897),(1973,1898),(1975,1901),(1977,1902),(1978,1903),(1979,1904),(1980,1905),(1981,1906),(1982,1907),(1984,1911),(1985,1912),(1989,1913),(1993,1914),(1997,1915),(2001,1916),(2004,1917),(2006,1920),(2007,1921),(2009,1922),(2011,1923),(2013,1924),(2015,1925),(2018,1926),(2020,1930),(2021,1931),(2022,1932),(2023,1933),(2025,1934),(2026,1936),(2028,1939),(2029,1940),(2030,1941),(2031,1942),(2033,1943),(2034,1945),(2036,1948),(2038,1949),(2039,1950),(2040,1951),(2041,1952),(2042,1953),(2043,1954),(2045,1957),(2046,1958),(2047,1959),(2048,1960),(2050,1961),(2051,1963),(2053,1966),(2054,1967),(2055,1968),(2057,1969),(2059,1972),(2060,1973),(2061,1974),(2063,1975),(2064,1976),(2066,1977),(2067,1978),(2069,1979),(2071,1982),(2072,1983),(2073,1984),(2075,1985),(2076,1986),(2078,1987),(2080,1990),(2082,1991),(2083,1992),(2084,1993),(2085,1994),(2086,1995),(2087,1996),(2088,1997),(2089,1998),(2090,2000),(2091,2001),(2092,2002),(2093,2003),(2094,2004),(2095,2005),(2096,2006),(2097,2007),(2098,2008),(2099,2009),(2101,2012),(2102,2013),(2103,2014),(2104,2015),(2105,2017),(2106,2018),(2108,2019),(2109,2020),(2110,2021),(2112,2023),(2113,2025),(2115,2028),(2117,2029),(2118,2030),(2119,2031),(2120,2032),(2123,2033),(2124,2034),(2125,2035),(2126,2036),(2127,2037),(2128,2038),(2129,2039),(2130,2040),(2131,2041),(2132,2042),(2133,2043),(2134,2044),(2135,2045),(2136,2047),(2137,2048),(2139,2049),(2140,2050),(2141,2051),(2142,2053),(2143,2054),(2144,2055),(2145,2056),(2146,2057),(2147,2059),(2148,2060),(2149,2061),(2150,2062),(2151,2063),(2152,2064),(2153,2065),(2154,2066),(2155,2069),(2156,2070),(2157,2071),(2158,2073),(2159,2074),(2160,2075),(2161,2077),(2162,2078),(2163,2079),(2164,2080),(2165,2081),(2167,2084),(2168,2085),(2169,2086),(2170,2087),(2171,2088),(2172,2089),(2175,2090),(2176,2092),(2177,2093),(2178,2094),(2179,2095),(2180,2096),(2182,2097),(2184,2099),(2186,2103),(2187,2104),(2188,2105),(2189,2107),(2190,2108),(2191,2110),(2193,2113),(2194,2114),(2195,2115),(2196,2116),(2198,2117),(2199,2119),(2201,2123),(2202,2124),(2203,2125),(2206,2126),(2208,2127),(2209,2128),(2210,2129),(2212,2130),(2214,2132),(2216,2133),(2218,2137),(2219,2138),(2221,2139),(2222,2140),(2223,2141),(2224,2144),(2226,2147),(2228,2148),(2229,2149),(2230,2150),(2231,2151),(2232,2152),(2233,2153),(2234,2154),(2235,2155),(2236,2156),(2237,2157),(2238,2158),(2239,2159),(2240,2160),(2241,2161),(2242,2162),(2243,2164),(2244,2165),(2246,2166),(2247,2167),(2248,2168),(2249,2170),(2250,2171),(2251,2172),(2252,2173),(2253,2174),(2254,2176),(2255,2177),(2256,2178),(2257,2179),(2258,2180),(2259,2181),(2263,2182),(2264,2183),(2265,2184),(2269,2185),(2270,2186),(2271,2187),(2272,2188),(2273,2190),(2274,2191),(2276,2192),(2277,2193),(2278,2194),(2279,2195),(2281,2198),(2283,2200),(2285,2201),(2286,2202),(2287,2203),(2288,2205),(2289,2206),(2290,2207),(2291,2208),(2294,2209),(2295,2210),(2296,2211),(2298,2212),(2300,2213),(2301,2214),(2303,2215),(2304,2216),(2306,2217),(2307,2218),(2308,2219),(2309,2220),(2310,2223),(2311,2225),(2312,2227),(2313,2228),(2314,2229),(2315,2231),(2316,2232),(2317,2234),(2318,2235),(2319,2236),(2320,2237),(2321,2239),(2322,2241),(2323,2242),(2325,2245),(2326,2246),(2327,2247),(2328,2248),(2330,2249),(2331,2251),(2333,2254),(2335,2255),(2336,2256),(2337,2257),(2338,2258),(2339,2259),(2340,2260),(2341,2261),(2342,2262),(2343,2263),(2344,2264),(2345,2265),(2346,2266),(2348,2268),(2349,2269),(2350,2270),(2351,2271),(2352,2273),(2353,2274),(2354,2276),(2355,2278),(2356,2279),(2357,2280),(2358,2281),(2359,2282),(2360,2283),(2361,2284),(2362,2285),(2363,2286),(2364,2287),(2365,2288),(2367,2291),(2368,2292),(2370,2293),(2372,2294),(2374,2295),(2376,2296),(2378,2297),(2380,2298),(2381,2299),(2382,2300),(2384,2301),(2385,2303),(2387,2306),(2388,2307),(2389,2308),(2391,2309),(2392,2310),(2394,2311),(2395,2312),(2397,2313),(2399,2316),(2400,2317),(2402,2318),(2404,2319),(2406,2320),(2408,2321),(2410,2322),(2412,2323),(2414,2324),(2416,2325),(2418,2326),(2420,2327),(2422,2328),(2424,2329),(2426,2330),(2428,2331),(2430,2332),(2432,2337),(2434,2338),(2435,2339),(2436,2340),(2439,2341),(2440,2342),(2441,2343),(2442,2344),(2443,2345),(2444,2346),(2445,2347),(2446,2348),(2447,2349),(2448,2350),(2449,2352),(2450,2353),(2451,2354),(2452,2355),(2453,2356),(2454,2357),(2455,2358),(2456,2359),(2457,2360),(2458,2361),(2459,2362),(2460,2363),(2461,2365),(2462,2366),(2463,2367),(2464,2368),(2465,2369),(2466,2370),(2467,2371),(2468,2372),(2469,2373),(2470,2374),(2471,2375),(2472,2376),(2473,2377),(2474,2378),(2475,2379),(2476,2380),(2477,2381),(2478,2382),(2479,2383),(2480,2384),(2482,2385),(2483,2386),(2485,2388),(2486,2389),(2487,2390),(2488,2391),(2489,2393),(2490,2394),(2491,2395),(2492,2396),(2493,2397),(2494,2398),(2495,2399),(2496,2400),(2497,2402),(2498,2403),(2499,2404),(2500,2405),(2501,2406),(2502,2407),(2503,2408),(2504,2410),(2505,2411),(2506,2412),(2507,2415),(2508,2416),(2509,2417),(2510,2418),(2511,2419),(2512,2420),(2513,2421),(2514,2422),(2515,2423),(2516,2424),(2517,2425),(2518,2426),(2519,2427),(2520,2428),(2521,2429),(2522,2430),(2523,2431),(2524,2432),(2525,2433),(2526,2434),(2527,2435),(2530,2436),(2531,2439),(2532,2440),(2533,2441),(2534,2442),(2537,2443),(2538,2446),(2539,2447),(2540,2448),(2541,2449),(2542,2450),(2543,2451),(2544,2452),(2545,2454),(2546,2455),(2547,2456),(2548,2457),(2549,2459),(2550,2460),(2551,2461),(2552,2462),(2553,2463),(2554,2465),(2556,2467),(2557,2468),(2558,2469),(2559,2470),(2560,2471),(2561,2472),(2562,2473),(2563,2474),(2564,2475),(2565,2476),(2566,2477),(2567,2478),(2568,2479),(2569,2480),(2570,2481),(2571,2482),(2572,2483),(2573,2484),(2574,2485),(2575,2487),(2576,2488),(2577,2489),(2578,2490),(2580,2492),(2581,2494),(2582,2495),(2583,2496),(2584,2497),(2587,2498),(2588,2499),(2589,2501),(2590,2502),(2593,2503),(2594,2505),(2595,2506),(2596,2507),(2597,2508),(2598,2509),(2599,2510),(2600,2511),(2601,2512),(2602,2513),(2603,2514),(2604,2515),(2605,2519),(2606,2520),(2607,2521),(2608,2522),(2609,2523),(2610,2524),(2611,2525),(2612,2526),(2613,2527),(2614,2528),(2615,2529),(2616,2530),(2619,2531),(2621,2532),(2622,2533),(2623,2534),(2625,2535),(2626,2536),(2627,2537),(2629,2538),(2630,2539),(2633,2540),(2634,2541),(2637,2542),(2639,2544),(2641,2545),(2642,2546),(2643,2547),(2644,2548),(2647,2549),(2648,2550),(2651,2551),(2652,2553),(2653,2554),(2654,2555),(2655,2556),(2656,2557),(2657,2558),(2658,2559),(2659,2560),(2660,2564),(2661,2565),(2662,2566),(2663,2567),(2664,2568),(2665,2569),(2666,2570),(2667,2571),(2668,2572),(2669,2573),(2670,2574),(2671,2575),(2672,2576),(2673,2578),(2674,2579),(2675,2580),(2676,2581),(2677,2582),(2678,2583),(2679,2584),(2681,2585),(2682,2586),(2684,2587),(2687,2588),(2689,2589),(2690,2590),(2691,2591),(2692,2592),(2693,2593),(2694,2594),(2695,2595),(2696,2596),(2697,2597),(2698,2599),(2699,2600),(2700,2601),(2701,2602),(2702,2603),(2703,2604),(2704,2605),(2705,2606),(2706,2607),(2707,2608),(2708,2609),(2709,2610),(2710,2611),(2711,2612),(2713,2613),(2714,2614),(2716,2616),(2717,2617),(2718,2618),(2719,2619),(2720,2620),(2721,2621),(2722,2622),(2723,2623),(2724,2624),(2725,2626),(2727,2628),(2728,2629),(2729,2630),(2731,2631),(2732,2632),(2734,2635),(2735,2636),(2736,2637),(2737,2638),(2738,2640),(2739,2641),(2740,2643),(2741,2644),(2742,2645),(2743,2646),(2744,2647),(2745,2648),(2746,2649),(2747,2653),(2748,2654),(2749,2655),(2750,2656),(2751,2657),(2752,2658),(2756,2660),(2757,2662),(2758,2663),(2759,2664),(2760,2665),(2761,2666),(2762,2667),(2763,2668),(2765,2669),(2768,2670),(2769,2671),(2770,2672),(2771,2673),(2772,2674),(2773,2677),(2774,2678),(2775,2679),(2776,2680),(2777,2681),(2778,2682),(2780,2685),(2782,2686),(2783,2687),(2784,2688),(2785,2689),(2786,2690),(2787,2691),(2788,2692),(2789,2693),(2790,2694),(2791,2695),(2796,2696),(2797,2697),(2800,2698),(2802,2700),(2803,2701),(2804,2702),(2805,2703),(2806,2704),(2807,2705),(2808,2706),(2810,2709),(2811,2710),(2812,2711),(2813,2712),(2814,2713),(2815,2714),(2816,2716),(2817,2717),(2818,2718),(2819,2719),(2820,2720),(2821,2721),(2822,2722),(2823,2723),(2824,2724),(2825,2725),(2826,2727),(2827,2728),(2828,2729),(2829,2730),(2830,2731),(2831,2732),(2832,2733),(2837,2734),(2838,2735),(2839,2736),(2840,2737),(2841,2738),(2842,2739),(2843,2740),(2844,2741),(2845,2742),(2846,2743),(2848,2744),(2849,2745),(2850,2746),(2852,2748),(2853,2749),(2854,2751),(2855,2752),(2856,2753),(2857,2754),(2858,2755),(2859,2756),(2860,2758),(2861,2759),(2863,2760),(2867,2761),(2868,2762),(2874,2763),(2878,2764),(2879,2765),(2882,2766),(2886,2767),(2887,2768),(2894,2769),(2898,2770),(2899,2771),(2903,2772),(2907,2773),(2908,2774),(2912,2775),(2917,2777),(2918,2778),(2922,2780),(2923,2781),(2924,2782),(2925,2783),(2926,2785),(2927,2787),(2928,2788),(2929,2789),(2930,2790),(2931,2791),(2932,2792),(2933,2793),(2934,2794),(2935,2795),(2936,2796),(2937,2797),(2938,2798),(2939,2799),(2941,2800),(2942,2801),(2943,2802),(2944,2803),(2945,2804),(2947,2805),(2948,2806),(2949,2807),(2950,2808),(2951,2810),(2952,2811),(2953,2812),(2954,2813),(2955,2814),(2956,2815),(2957,2816),(2958,2817),(2959,2819),(2960,2820),(2961,2821),(2962,2822),(2963,2823),(2964,2824),(2965,2826),(2966,2827),(2967,2828),(2968,2830),(2969,2831),(2970,2832),(2971,2833),(2972,2834),(2973,2835),(2974,2836),(2975,2837),(2980,2838),(2981,2839),(2982,2840),(2987,2841),(2989,2843),(2991,2844),(2992,2846),(2993,2847),(2994,2848),(2995,2849),(2996,2850),(2997,2851),(2998,2852),(2999,2854),(3000,2855),(3001,2856),(3002,2858),(3003,2859),(3004,2860),(3005,2861),(3006,2862),(3007,2863),(3008,2864),(3009,2865),(3010,2866),(3011,2867),(3012,2868),(3013,2869),(3014,2870),(3015,2871),(3016,2872),(3017,2873),(3018,2874),(3019,2876),(3020,2877),(3021,2878),(3022,2879),(3023,2880),(3024,2881),(3025,2882),(3026,2883),(3031,2884),(3033,2886),(3035,2887),(3036,2889),(3037,2890),(3038,2891),(3039,2892),(3040,2893),(3041,2894),(3042,2895),(3043,2897),(3044,2898),(3045,2899),(3046,2900),(3047,2901),(3048,2902),(3049,2903),(3050,2904),(3053,2905),(3054,2906),(3055,2907),(3056,2908),(3057,2909),(3058,2910),(3059,2911),(3060,2912),(3061,2914),(3062,2915),(3063,2916),(3064,2917),(3065,2918),(3066,2919),(3067,2920),(3068,2921),(3069,2922),(3070,2923),(3071,2924),(3072,2925),(3073,2926),(3074,2927),(3077,2928),(3078,2929),(3082,2930),(3083,2931),(3084,2932),(3085,2933),(3086,2934),(3087,2935),(3088,2936),(3090,2937),(3091,2938),(3094,2939),(3095,2940),(3098,2942),(3099,2943),(3100,2944),(3101,2945),(3102,2946),(3105,2947),(3106,2948),(3107,2950),(3108,2951),(3109,2952),(3110,2953),(3111,2954),(3112,2955),(3113,2956),(3114,2957),(3115,2959),(3117,2962),(3119,2963),(3120,2964),(3121,2965),(3122,2966),(3123,2967),(3124,2968),(3125,2969),(3126,2970),(3127,2971),(3128,2972),(3129,2973),(3130,2974),(3131,2975),(3132,2976),(3133,2977),(3134,2978),(3135,2979),(3138,2980),(3141,2981),(3142,2982),(3143,2983),(3144,2984),(3148,2985),(3149,2986),(3150,2987),(3153,2988),(3154,2989),(3160,2990),(3161,2991),(3163,2992),(3169,2993),(3170,2994),(3171,2995),(3173,2996),(3175,2998),(3176,2999),(3182,3000),(3183,3001),(3185,3002),(3191,3003),(3192,3004),(3193,3005),(3194,3007),(3195,3008),(3196,3009),(3197,3010),(3198,3011),(3199,3012),(3200,3013),(3201,3015),(3202,3016),(3203,3017),(3204,3018),(3205,3019),(3206,3020),(3208,3023),(3210,3024),(3211,3025),(3212,3026),(3213,3027),(3214,3028),(3215,3029),(3216,3030),(3217,3031),(3218,3032),(3219,3033),(3220,3034),(3221,3035),(3222,3036),(3223,3037),(3224,3038),(3225,3039),(3226,3040),(3227,3041),(3228,3042),(3230,3043),(3234,3044),(3235,3045),(3236,3046),(3237,3047),(3238,3048),(3239,3049),(3240,3050),(3241,3051),(3243,3053),(3244,3054),(3247,3055),(3250,3056),(3251,3057),(3254,3058),(3255,3059),(3259,3060),(3260,3061),(3261,3062),(3262,3063),(3263,3064),(3264,3065),(3265,3066),(3266,3067),(3267,3070),(3268,3071),(3269,3072),(3270,3073),(3271,3074),(3272,3075),(3274,3078),(3276,3079),(3277,3080),(3278,3081),(3279,3082),(3280,3083),(3281,3084),(3282,3085),(3283,3086),(3284,3087),(3285,3088),(3286,3089),(3287,3090),(3288,3091),(3289,3092),(3292,3093),(3293,3094),(3294,3095),(3295,3096),(3297,3097),(3298,3098),(3299,3099),(3301,3101),(3302,3102),(3305,3103),(3306,3104),(3309,3105),(3310,3106),(3311,3107),(3315,3108),(3316,3110),(3317,3111),(3318,3112),(3319,3113),(3320,3114),(3321,3115),(3322,3117),(3323,3118),(3324,3119),(3325,3120),(3326,3121),(3327,3122),(3329,3125),(3331,3126),(3332,3127),(3333,3128),(3334,3129),(3335,3130),(3336,3131),(3337,3132),(3338,3133),(3339,3134),(3340,3135),(3341,3136),(3342,3137),(3343,3138),(3344,3139),(3345,3140),(3346,3142),(3347,3143),(3348,3144),(3350,3145),(3352,3146),(3355,3147),(3356,3148),(3357,3149),(3358,3150),(3359,3151),(3360,3152),(3361,3153),(3362,3154),(3363,3156),(3364,3157),(3365,3158),(3366,3159),(3367,3160),(3370,3161),(3372,3164),(3374,3165),(3375,3166),(3376,3167),(3377,3168),(3378,3169),(3379,3170),(3380,3171),(3381,3172),(3382,3173),(3383,3174),(3384,3175),(3385,3176),(3386,3177),(3387,3178),(3388,3179),(3389,3181),(3390,3182),(3391,3183),(3394,3184),(3395,3185),(3396,3186),(3397,3187),(3398,3188),(3399,3189),(3400,3190),(3401,3191),(3402,3193),(3403,3194),(3404,3195),(3405,3196),(3406,3197),(3409,3198),(3411,3201),(3413,3202),(3414,3203),(3415,3204),(3416,3205),(3417,3206),(3418,3207),(3419,3208),(3420,3209),(3421,3210),(3422,3211),(3423,3212),(3424,3213),(3425,3214),(3426,3215),(3427,3216),(3433,3217),(3434,3218),(3435,3219),(3441,3220),(3442,3221),(3443,3222),(3444,3223),(3445,3224),(3446,3225),(3447,3226),(3448,3227),(3449,3228),(3450,3230),(3451,3231),(3452,3232),(3453,3233),(3454,3234),(3455,3235),(3457,3238),(3459,3239),(3460,3240),(3461,3241),(3462,3242),(3463,3243),(3464,3244),(3465,3245),(3466,3246),(3467,3247),(3468,3248),(3469,3249),(3470,3250),(3471,3251),(3472,3252),(3473,3253),(3479,3254),(3480,3255),(3481,3256),(3487,3257),(3488,3258),(3489,3259),(3490,3260),(3491,3261),(3492,3262),(3493,3263),(3494,3264),(3495,3265),(3496,3267),(3497,3268),(3498,3269),(3499,3270),(3500,3271),(3501,3272),(3503,3275),(3505,3276),(3506,3277),(3507,3278),(3508,3279),(3509,3280),(3510,3281),(3511,3282),(3512,3283),(3513,3284),(3514,3285),(3515,3286),(3516,3287),(3517,3288),(3518,3289),(3519,3290),(3525,3291),(3526,3292),(3527,3293),(3533,3294),(3534,3295),(3535,3296),(3536,3297),(3537,3298),(3538,3299),(3539,3300),(3540,3301),(3541,3302),(3542,3304),(3543,3305),(3544,3306),(3545,3307),(3546,3308),(3547,3309),(3549,3312),(3551,3313),(3552,3314),(3553,3315),(3554,3316),(3555,3317),(3556,3318),(3557,3319),(3558,3320),(3559,3321),(3560,3322),(3561,3323),(3562,3324),(3563,3325),(3564,3326),(3565,3327),(3566,3328),(3567,3329),(3568,3330),(3569,3331),(3570,3332),(3571,3333),(3572,3334),(3573,3335),(3574,3336),(3575,3337),(3576,3338),(3577,3340),(3578,3341),(3579,3342),(3580,3343),(3581,3344),(3582,3345),(3584,3348),(3586,3349),(3587,3350),(3588,3351),(3589,3352),(3590,3353),(3591,3354),(3592,3355),(3593,3356),(3594,3357),(3595,3358),(3596,3359),(3597,3360),(3598,3361),(3599,3362),(3600,3363),(3601,3364),(3602,3365),(3603,3366),(3604,3367),(3605,3368),(3606,3369),(3607,3370),(3608,3371),(3609,3372),(3610,3373),(3611,3374),(3612,3376),(3613,3377),(3614,3378),(3615,3379),(3616,3380),(3617,3381),(3619,3384),(3621,3385),(3622,3386),(3623,3387),(3624,3388),(3625,3389),(3626,3390),(3627,3391),(3628,3392),(3629,3393),(3630,3394),(3631,3395),(3632,3396),(3633,3397),(3634,3398),(3635,3399),(3636,3400),(3637,3401),(3638,3402),(3639,3403),(3640,3404),(3641,3405),(3642,3406),(3643,3407),(3644,3408),(3645,3409),(3646,3410),(3647,3411),(3648,3412),(3649,3413),(3650,3414),(3651,3415),(3652,3416),(3653,3417),(3654,3418),(3655,3419),(3656,3421),(3657,3422),(3658,3423),(3659,3424),(3660,3425),(3661,3426),(3663,3429),(3665,3430),(3666,3431),(3667,3432),(3668,3433),(3669,3434),(3670,3435),(3671,3436),(3672,3437),(3673,3438),(3674,3439),(3675,3440),(3676,3441),(3677,3442),(3678,3443),(3679,3444),(3680,3445),(3681,3446),(3682,3447),(3683,3448),(3684,3449),(3685,3450),(3686,3451),(3687,3452),(3688,3454),(3689,3455),(3690,3457),(3691,3458),(3692,3459),(3693,3460),(3694,3463),(3695,3464),(3696,3465),(3697,3466),(3698,3467),(3699,3468),(3700,3469),(3701,3470),(3702,3471),(3703,3473),(3705,3474),(3706,3475),(3707,3476),(3708,3477),(3709,3478),(3710,3479),(3711,3480),(3712,3481),(3713,3482),(3714,3483),(3715,3484),(3716,3485),(3717,3486),(3723,3487),(3724,3488),(3725,3489),(3728,3490),(3731,3491),(3733,3492),(3734,3493),(3737,3494),(3740,3495),(3742,3496),(3743,3497),(3746,3498),(3749,3499),(3751,3500),(3752,3501),(3755,3502),(3761,3503),(3763,3504),(3764,3505),(3770,3506),(3771,3507),(3772,3508),(3774,3509),(3780,3511),(3785,3514),(3786,3515),(3788,3516),(3794,3518),(3798,3521),(3800,3523),(3801,3524),(3802,3525),(3803,3526),(3804,3527),(3805,3528),(3806,3529),(3807,3530),(3809,3531),(3810,3532),(3811,3533),(3812,3534),(3815,3535),(3816,3536),(3821,3538),(3822,3540),(3823,3541),(3826,3542),(3829,3543),(3831,3544),(3832,3545),(3835,3546),(3838,3547),(3840,3548),(3841,3549),(3844,3550),(3847,3551),(3849,3552),(3850,3553),(3853,3554),(3859,3555),(3861,3556),(3862,3557),(3868,3558),(3869,3559),(3870,3560),(3872,3561),(3878,3563),(3882,3566),(3883,3567),(3885,3568),(3891,3570),(3894,3573),(3895,3575),(3896,3576),(3897,3577),(3898,3578),(3899,3579),(3900,3580),(3901,3581),(3902,3582),(3903,3586),(3904,3587),(3905,3588),(3906,3589),(3907,3590),(3909,3591),(3911,3592),(3912,3594),(3913,3595),(3914,3596),(3915,3597),(3916,3598),(3917,3599),(3918,3600),(3919,3601),(3920,3602),(3921,3603),(3923,3604),(3924,3605),(3926,3606),(3927,3607),(3928,3608),(3929,3609),(3930,3610),(3931,3611),(3932,3612),(3933,3613),(3934,3618),(3935,3620),(3937,3623),(3938,3624),(3940,3628),(3942,3629),(3943,3630),(3944,3631),(3945,3632),(3946,3633),(3947,3634),(3948,3635),(3949,3636),(3950,3637),(3951,3638),(3956,3639),(3957,3640),(3959,3641),(3960,3643),(3961,3644),(3962,3646),(3963,3647),(3964,3648),(3965,3649),(3966,3652),(3967,3653),(3968,3654),(3969,3655),(3970,3656),(3971,3657),(3972,3658),(3973,3659),(3975,3660),(3976,3661),(3977,3662),(3978,3663),(3980,3664),(3983,3665),(3985,3667),(3988,3668),(3989,3670),(3990,3675),(3991,3676),(3992,3677),(3993,3678),(3994,3679),(3995,3680),(3996,3681),(3997,3682),(3998,3683),(3999,3685),(4000,3686),(4001,3687),(4002,3688),(4004,3689),(4005,3690),(4006,3691),(4007,3692),(4008,3693),(4013,3694),(4014,3695),(4017,3696),(4018,3697),(4022,3699),(4024,3702),(4025,3703),(4034,3704),(4036,3706),(4037,3707),(4046,3708),(4048,3710),(4049,3711),(4058,3712),(4060,3714),(4061,3715),(4065,3716),(4071,3717),(4073,3719),(4074,3720),(4081,3722),(4082,3723),(4091,3724),(4094,3727),(4103,3728),(4105,3730),(4106,3734),(4107,3735),(4108,3736),(4109,3737),(4110,3738),(4112,3739),(4114,3740),(4115,3742),(4116,3743),(4117,3744),(4118,3745),(4119,3746),(4120,3747),(4121,3748),(4122,3749),(4123,3750),(4124,3751),(4125,3752),(4126,3753),(4127,3754),(4128,3755),(4129,3756),(4130,3757),(4131,3758),(4132,3759),(4133,3760),(4134,3761),(4136,3763),(4137,3764),(4138,3765),(4139,3766),(4140,3767),(4142,3770),(4143,3772),(4144,3773),(4145,3774),(4146,3779),(4147,3782),(4148,3783),(4150,3789),(4151,3790),(4152,3791),(4153,3792),(4154,3793),(4155,3794),(4156,3796),(4158,3797),(4159,3798),(4160,3799),(4162,3802),(4163,3803),(4166,3804),(4169,3805),(4172,3806),(4175,3807),(4177,3810),(4178,3811),(4179,3812),(4180,3813),(4182,3814),(4183,3815),(4185,3816),(4187,3818),(4189,3821),(4190,3822),(4191,3823),(4192,3824),(4194,3825),(4195,3826),(4196,3828),(4198,3831),(4199,3832),(4200,3833),(4201,3834),(4203,3835),(4204,3836),(4205,3838),(4207,3841),(4208,3842),(4209,3843),(4210,3844),(4212,3845),(4213,3846),(4215,3847),(4218,3848),(4219,3850),(4221,3854),(4223,3855),(4224,3856),(4225,3857),(4226,3858),(4227,3859),(4232,3860),(4234,3861),(4235,3862),(4236,3863),(4237,3864),(4238,3865),(4239,3866),(4240,3867),(4241,3868),(4242,3870),(4243,3871),(4244,3872),(4245,3873),(4246,3874),(4247,3875),(4248,3876),(4249,3877),(4252,3878),(4253,3879),(4254,3880),(4255,3881),(4256,3882),(4258,3884),(4259,3886),(4260,3887),(4261,3888),(4262,3889),(4263,3890),(4264,3891),(4265,3892),(4266,3893),(4267,3894),(4268,3895),(4273,3896),(4274,3897),(4275,3898),(4276,3899),(4277,3900),(4279,3902),(4280,3904),(4282,3906),(4283,3907),(4284,3908),(4285,3909),(4286,3910),(4287,3911),(4289,3913),(4290,3915),(4291,3917),(4292,3918),(4293,3919),(4294,3920),(4295,3921),(4296,3922),(4297,3923),(4298,3924),(4299,3925),(4300,3926),(4301,3927),(4302,3928),(4303,3929),(4304,3930),(4305,3931),(4306,3932),(4307,3933),(4308,3934),(4309,3935),(4310,3936),(4311,3937),(4312,3938),(4314,3940),(4315,3941),(4316,3942),(4318,3945),(4319,3946),(4320,3948),(4321,3949),(4324,3950),(4325,3952),(4327,3955),(4329,3956),(4330,3957),(4331,3958),(4332,3959),(4333,3960),(4336,3961),(4339,3962),(4340,3963),(4341,3965),(4342,3966),(4343,3967),(4344,3968),(4345,3970),(4346,3971),(4348,3974),(4349,3975),(4351,3976),(4353,3977),(4354,3978),(4355,3979),(4356,3980),(4357,3981),(4359,3982),(4361,3983),(4363,3984),(4364,3986),(4366,3989),(4367,3990),(4368,3991),(4369,3992),(4370,3993),(4371,3994),(4373,3995),(4375,3996),(4376,3998),(4377,4000),(4379,4001),(4380,4002),(4381,4003),(4382,4004),(4383,4005),(4385,4006),(4387,4007),(4389,4008),(4391,4009),(4392,4011),(4394,4014),(4395,4015),(4396,4016),(4397,4017),(4398,4018),(4399,4019),(4400,4020),(4401,4021),(4402,4022),(4403,4023),(4405,4024),(4406,4025),(4407,4026),(4408,4028),(4409,4029),(4410,4030),(4411,4032),(4412,4033),(4413,4034),(4414,4035),(4416,4036),(4417,4037),(4418,4038),(4420,4039),(4422,4042),(4423,4043),(4424,4044),(4425,4046),(4426,4047),(4427,4049),(4429,4052),(4430,4053),(4431,4054),(4432,4055),(4433,4056),(4434,4057),(4435,4058),(4436,4059),(4442,4060),(4448,4061),(4452,4062),(4453,4063),(4454,4064),(4455,4065),(4456,4066),(4457,4068),(4458,4069),(4459,4070),(4460,4072),(4461,4073),(4462,4074),(4463,4075),(4464,4076),(4465,4078),(4466,4079),(4467,4080),(4468,4081),(4469,4082),(4470,4083),(4471,4084),(4474,4085),(4477,4086),(4478,4088),(4480,4090),(4481,4092),(4484,4094),(4485,4096),(4487,4099),(4488,4100),(4489,4101),(4490,4102),(4491,4103),(4492,4104),(4493,4105),(4494,4106),(4496,4108),(4498,4112),(4500,4113),(4501,4114),(4502,4115),(4505,4116),(4508,4117),(4509,4119),(4510,4120),(4511,4121),(4512,4122),(4513,4123),(4514,4124),(4515,4125),(4516,4126),(4517,4127),(4518,4128),(4520,4129),(4521,4130),(4522,4131),(4523,4132),(4524,4133),(4525,4134),(4526,4135),(4527,4136),(4528,4137),(4529,4138),(4530,4139),(4531,4140),(4532,4141),(4533,4142),(4534,4143),(4535,4144),(4536,4145),(4537,4146),(4539,4147),(4540,4148),(4541,4149),(4542,4150),(4544,4152),(4545,4153),(4547,4154),(4548,4155),(4549,4156),(4550,4157),(4551,4160),(4552,4163),(4553,4164),(4554,4165),(4555,4166),(4556,4167),(4557,4168),(4558,4169),(4559,4170),(4560,4171),(4561,4172),(4563,4173),(4564,4174),(4565,4175),(4567,4176),(4568,4177),(4569,4178),(4570,4179),(4571,4180),(4572,4181),(4573,4182),(4574,4185),(4575,4186),(4576,4187),(4577,4188),(4578,4189),(4579,4192),(4580,4193),(4581,4194),(4582,4195),(4583,4196),(4586,4197),(4587,4198),(4588,4199),(4589,4200),(4590,4201),(4593,4203),(4595,4205),(4597,4206),(4598,4207),(4602,4208),(4605,4209),(4606,4210),(4609,4211),(4614,4212),(4615,4214),(4619,4215),(4623,4216),(4627,4217),(4630,4218),(4631,4219),(4634,4220),(4639,4221),(4640,4223),(4644,4224),(4645,4225),(4646,4226),(4647,4227),(4651,4228),(4652,4229),(4653,4230),(4655,4231),(4656,4232),(4657,4233),(4661,4234),(4662,4235),(4663,4236),(4667,4237),(4671,4238),(4676,4239),(4678,4240),(4679,4242),(4683,4243),(4684,4244),(4685,4245),(4687,4246),(4689,4247),(4690,4248),(4692,4249),(4694,4252),(4695,4253),(4697,4254),(4698,4255),(4699,4256),(4700,4257),(4701,4258),(4702,4259),(4703,4260),(4706,4261),(4708,4263),(4711,4264),(4712,4265),(4713,4266),(4716,4267),(4717,4269),(4719,4270),(4720,4271),(4722,4272),(4723,4273),(4724,4274),(4725,4275),(4726,4276),(4727,4277),(4728,4278),(4729,4279),(4730,4281),(4731,4283),(4732,4284),(4733,4285),(4734,4286),(4735,4287),(4736,4288),(4737,4289),(4738,4290),(4739,4291),(4741,4293),(4742,4296),(4743,4297),(4744,4298),(4745,4299),(4746,4300),(4747,4301),(4748,4302),(4749,4304),(4750,4307),(4751,4308),(4752,4309),(4753,4310),(4754,4311),(4755,4312),(4756,4314),(4757,4316),(4758,4319),(4759,4320),(4760,4321),(4761,4322),(4762,4323),(4763,4324),(4765,4325),(4767,4326),(4768,4328),(4769,4330),(4770,4331),(4771,4332),(4772,4333),(4773,4334),(4774,4335),(4778,4336),(4779,4337),(4781,4338),(4782,4339),(4783,4340),(4787,4341),(4788,4342),(4789,4343),(4793,4344),(4794,4345),(4795,4346),(4797,4347),(4798,4349),(4799,4350),(4800,4351),(4801,4352),(4802,4353),(4803,4354),(4804,4355),(4805,4356),(4806,4357),(4807,4358),(4808,4359),(4809,4360),(4810,4361),(4811,4362),(4812,4363),(4813,4364),(4816,4365),(4818,4367),(4819,4368),(4821,4369),(4822,4370),(4823,4371),(4824,4372),(4825,4373),(4826,4374),(4827,4375),(4828,4376),(4829,4377),(4830,4378),(4831,4379),(4832,4380),(4835,4381),(4838,4383),(4840,4385),(4841,4386),(4843,4387),(4844,4388),(4845,4389),(4846,4390),(4847,4391),(4848,4393),(4849,4394),(4850,4395),(4851,4396),(4852,4397),(4853,4398),(4854,4399),(4855,4400),(4856,4401),(4857,4402),(4859,4404),(4860,4405),(4861,4406),(4862,4407),(4863,4408),(4864,4409),(4867,4410),(4870,4412),(4872,4414),(4873,4415),(4875,4416),(4876,4417),(4877,4418),(4878,4419),(4879,4420),(4880,4421),(4881,4423),(4882,4424),(4883,4425),(4884,4428),(4885,4429),(4886,4430),(4887,4431),(4888,4432),(4889,4433),(4890,4434),(4893,4436),(4894,4437),(4895,4438),(4896,4439),(4897,4440),(4898,4442),(4899,4443),(4900,4446),(4901,4447),(4902,4448),(4903,4449),(4904,4450),(4905,4451),(4907,4452),(4908,4455),(4909,4456),(4910,4457),(4911,4458),(4912,4459),(4913,4460),(4915,4461),(4916,4464),(4917,4465),(4918,4466),(4919,4467),(4920,4468),(4921,4469),(4923,4473),(4924,4474),(4925,4475),(4926,4476),(4927,4477),(4928,4478),(4929,4479),(4930,4480),(4932,4481),(4933,4483),(4934,4484),(4935,4485),(4936,4486),(4937,4487),(4939,4489),(4940,4491),(4941,4493),(4942,4495),(4945,4498),(4947,4499),(4948,4500),(4949,4501),(4950,4502),(4951,4503),(4953,4504),(4955,4505),(4956,4507),(4957,4508),(4958,4509),(4959,4510),(4960,4511),(4961,4512),(4962,4513),(4963,4515),(4964,4516),(4965,4517),(4970,4518),(4972,4519),(4973,4520),(4974,4522),(4975,4523),(4976,4524),(4977,4525),(4978,4526),(4979,4527),(4980,4528),(4981,4529),(4982,4530),(4983,4531),(4985,4532),(4986,4533),(4991,4534),(4992,4535),(4993,4536),(4994,4537),(4995,4538),(4996,4539),(4997,4540),(4998,4542),(5001,4543),(5002,4546),(5003,4549),(5004,4550),(5005,4551),(5006,4552),(5007,4553),(5008,4554),(5009,4555),(5010,4556),(5011,4557),(5012,4558),(5013,4559),(5014,4560),(5015,4561),(5018,4562),(5020,4564),(5021,4566),(5022,4567),(5023,4568),(5024,4569),(5025,4572),(5026,4573),(5027,4574),(5029,4575),(5031,4576),(5032,4577),(5033,4578),(5036,4579),(5039,4580),(5040,4581),(5041,4582),(5042,4583),(5045,4584),(5048,4585),(5049,4586),(5050,4587),(5051,4588),(5052,4589),(5053,4590),(5055,4592),(5058,4594),(5059,4595),(5060,4596),(5061,4597),(5062,4598),(5063,4599),(5064,4600),(5065,4601),(5067,4602),(5068,4603),(5069,4604),(5070,4605),(5071,4607),(5073,4608),(5074,4609),(5075,4610),(5076,4611),(5077,4612),(5078,4613),(5080,4614),(5081,4615),(5083,4616),(5084,4618),(5085,4619),(5086,4620),(5087,4621),(5088,4622),(5089,4623),(5090,4624),(5091,4625),(5092,4626),(5093,4627),(5094,4628),(5095,4629),(5096,4630),(5097,4631),(5100,4633),(5102,4636),(5103,4639),(5104,4640),(5105,4641),(5106,4642),(5107,4643),(5108,4644),(5109,4645),(5112,4646),(5115,4648),(5116,4649),(5117,4650),(5118,4651),(5120,4652),(5121,4653),(5122,4654),(5124,4655),(5125,4657),(5126,4658),(5127,4659),(5129,4660),(5131,4663),(5132,4664),(5133,4665),(5134,4666),(5135,4667),(5136,4668),(5137,4670),(5138,4671),(5139,4672),(5140,4673),(5141,4674),(5142,4676),(5143,4677),(5144,4678),(5145,4679),(5146,4680),(5147,4681),(5148,4682),(5149,4683),(5150,4684),(5151,4685),(5154,4686),(5155,4687),(5156,4688),(5157,4689),(5158,4690),(5159,4691),(5160,4692),(5161,4693),(5162,4694),(5163,4695),(5164,4696),(5165,4697),(5167,4699),(5168,4700),(5169,4701),(5170,4702),(5171,4703),(5172,4704),(5173,4705),(5174,4706),(5175,4707),(5176,4708),(5177,4709),(5180,4710),(5181,4711),(5184,4713),(5188,4721),(5189,4722),(5190,4723),(5191,4724),(5192,4725),(5193,4726),(5194,4727),(5195,4728),(5196,4729),(5197,4730),(5198,4731),(5199,4732),(5200,4733),(5201,4734),(5202,4735),(5203,4737),(5204,4738),(5205,4740),(5206,4741),(5207,4743),(5208,4744),(5209,4745),(5211,4747),(5212,4750),(5213,4751),(5214,4752),(5215,4753),(5216,4754),(5217,4755),(5218,4756),(5219,4757),(5220,4758),(5221,4759),(5222,4760),(5223,4761),(5224,4762),(5225,4763),(5226,4764),(5227,4765),(5228,4767),(5229,4768),(5230,4769),(5231,4770),(5232,4772),(5233,4773),(5234,4774),(5235,4775),(5237,4777),(5238,4778),(5239,4779),(5240,4780),(5241,4783),(5242,4784),(5243,4785),(5244,4786),(5245,4788),(5246,4789),(5247,4790),(5248,4791),(5249,4792),(5250,4793),(5251,4794),(5252,4795),(5253,4796),(5254,4797),(5255,4798),(5256,4799),(5257,4800),(5258,4802),(5259,4804),(5260,4805),(5261,4806),(5262,4807),(5263,4808),(5264,4809),(5265,4810),(5266,4811),(5267,4812),(5268,4814),(5269,4815),(5270,4817),(5271,4818),(5272,4820),(5273,4821),(5274,4822),(5275,4823),(5276,4825),(5277,4826),(5278,4827),(5279,4828),(5280,4829),(5281,4830),(5282,4831),(5283,4832),(5284,4833),(5285,4835),(5286,4836),(5287,4837),(5288,4838),(5289,4840),(5290,4841),(5291,4842),(5292,4843),(5293,4844),(5294,4846),(5295,4847),(5296,4848),(5297,4849),(5298,4850),(5299,4852),(5300,4853),(5301,4854),(5302,4855),(5303,4857),(5304,4858),(5305,4860),(5306,4861),(5307,4862),(5308,4863),(5309,4865),(5310,4866),(5311,4867),(5312,4869),(5313,4870),(5314,4872),(5315,4873),(5316,4874),(5317,4875),(5318,4877),(5319,4878),(5320,4879),(5321,4880),(5322,4881),(5323,4882),(5324,4883),(5325,4885),(5326,4886),(5327,4888),(5328,4889),(5329,4890),(5330,4891),(5331,4892),(5332,4893),(5333,4894),(5334,4895),(5335,4896),(5336,4897),(5337,4898),(5338,4899),(5339,4900),(5340,4901),(5341,4902),(5342,4903),(5343,4904),(5344,4905),(5345,4906),(5346,4907),(5347,4909),(5348,4910),(5349,4911),(5350,4912),(5351,4913),(5352,4914),(5353,4915),(5354,4916),(5355,4917),(5357,4919),(5358,4920),(5359,4922),(5360,4923),(5361,4925),(5362,4926),(5363,4929),(5364,4930),(5365,4931),(5366,4932),(5367,4933),(5368,4934),(5369,4935),(5370,4936),(5371,4937),(5372,4938),(5373,4940),(5374,4941),(5375,4942),(5376,4943),(5377,4944),(5378,4945),(5379,4946),(5380,4947),(5381,4949),(5382,4950),(5383,4951),(5384,4952),(5385,4953),(5386,4954),(5387,4955),(5388,4956),(5389,4958),(5390,4959),(5391,4960),(5392,4961),(5393,4962),(5394,4963),(5395,4965),(5396,4966),(5397,4967),(5398,4968),(5399,4969),(5400,4970),(5401,4971),(5402,4972),(5403,4973),(5404,4974),(5405,4975),(5406,4976),(5407,4977),(5408,4978),(5409,4980),(5410,4981),(5411,4982),(5412,4983),(5413,4984),(5414,4985),(5415,4986),(5416,4987),(5417,4988),(5418,4989),(5419,4990),(5420,4992),(5421,4993),(5422,4994),(5423,4995),(5424,4996),(5425,4997),(5426,4998),(5427,4999),(5428,5000),(5429,5001),(5430,5003),(5431,5004),(5432,5005),(5433,5007),(5434,5008),(5435,5010),(5436,5011),(5437,5012),(5438,5014),(5439,5015),(5440,5016),(5441,5017),(5442,5018),(5443,5019),(5444,5020),(5445,5021),(5446,5022),(5447,5023),(5448,5024),(5449,5025),(5450,5026),(5451,5027),(5452,5028),(5453,5029),(5454,5031),(5455,5032),(5456,5033),(5457,5034),(5458,5035),(5459,5036),(5460,5038),(5461,5039),(5462,5040),(5463,5041),(5464,5042),(5465,5043),(5466,5044),(5467,5045),(5468,5046),(5469,5048),(5470,5049),(5471,5050),(5472,5051),(5473,5052),(5474,5053),(5475,5054),(5476,5055),(5477,5056),(5478,5057),(5479,5058),(5480,5059),(5481,5060),(5482,5061),(5483,5062),(5484,5063),(5485,5064),(5486,5065),(5487,5066),(5488,5067),(5489,5068),(5490,5069),(5491,5070),(5492,5071),(5493,5072),(5494,5073),(5495,5074),(5496,5075),(5497,5076),(5498,5077),(5499,5078),(5500,5079),(5501,5080),(5502,5081),(5503,5082),(5504,5083),(5505,5084),(5506,5085),(5507,5086),(5508,5087),(5509,5088),(5510,5089),(5511,5091),(5512,5092),(5513,5093),(5514,5094),(5515,5095),(5516,5096),(5517,5098),(5518,5099),(5519,5100),(5520,5101),(5521,5102),(5522,5103),(5523,5104),(5524,5105),(5525,5106),(5526,5107),(5527,5109),(5528,5110),(5529,5111),(5530,5112),(5531,5113),(5532,5115),(5533,5117),(5534,5118),(5535,5119),(5536,5120),(5537,5121),(5538,5122),(5539,5124),(5540,5125),(5541,5126),(5542,5127),(5543,5128),(5544,5129),(5545,5130),(5546,5131),(5547,5132),(5548,5133),(5549,5134),(5550,5135),(5551,5136),(5552,5137),(5553,5138),(5554,5139),(5555,5140),(5556,5141),(5557,5142),(5558,5143),(5559,5144),(5560,5145),(5561,5146),(5562,5147),(5563,5148),(5564,5149),(5565,5150),(5566,5151),(5567,5152),(5568,5153),(5569,5154),(5570,5155),(5571,5156),(5572,5157),(5573,5158),(5574,5159),(5575,5160),(5576,5161),(5577,5162),(5578,5163),(5579,5164),(5580,5165),(5581,5166),(5582,5167),(5583,5168),(5584,5169),(5585,5170),(5586,5171),(5587,5172),(5588,5173),(5589,5174),(5590,5175),(5591,5176),(5592,5177),(5594,5179),(5595,5180),(5597,5185),(5598,5186),(5599,5187),(5600,5188),(5601,5189),(5603,5191),(5604,5193),(5606,5196),(5607,5197),(5608,5198),(5610,5199),(5611,5200),(5612,5201),(5613,5202),(5616,5203),(5617,5204),(5618,5205),(5620,5206),(5622,5207),(5623,5208),(5624,5209),(5625,5210),(5628,5211),(5629,5213),(5631,5216),(5632,5218),(5634,5221),(5635,5222),(5636,5223),(5637,5224),(5638,5225),(5641,5226),(5642,5227),(5644,5231),(5645,5232),(5646,5233),(5649,5234),(5650,5235),(5651,5236),(5652,5237),(5655,5239),(5657,5241),(5658,5243),(5659,5244),(5660,5245),(5661,5246),(5662,5247),(5663,5248),(5664,5249),(5665,5250),(5666,5251),(5667,5252),(5668,5254),(5670,5259),(5671,5260),(5672,5261),(5673,5262),(5674,5263),(5675,5264),(5676,5265),(5677,5266),(5678,5267),(5679,5268),(5680,5269),(5681,5270),(5682,5271),(5683,5272),(5684,5273),(5685,5274),(5686,5275),(5687,5276),(5688,5277),(5689,5278),(5690,5279),(5691,5280),(5692,5281),(5693,5282),(5694,5283),(5695,5284),(5696,5285),(5697,5286),(5698,5287),(5699,5288),(5700,5289),(5701,5291),(5702,5292),(5703,5293),(5704,5294),(5705,5295),(5706,5296),(5707,5297),(5708,5299),(5710,5300),(5712,5301),(5715,5302),(5718,5303),(5722,5304),(5724,5305),(5726,5306),(5728,5308),(5729,5309),(5732,5310),(5733,5311),(5734,5312),(5735,5313),(5736,5314),(5737,5316),(5739,5317),(5741,5318),(5743,5319),(5745,5320),(5747,5321),(5749,5322),(5751,5323),(5753,5324),(5754,5325),(5755,5326),(5756,5328),(5757,5329),(5758,5331),(5759,5332),(5760,5334),(5762,5335),(5764,5336),(5766,5337),(5768,5338),(5770,5339),(5772,5340),(5774,5341),(5776,5342),(5778,5343),(5780,5344),(5782,5345),(5783,5346),(5784,5348),(5786,5349),(5788,5350),(5790,5351),(5791,5352),(5792,5354),(5793,5355),(5794,5356),(5796,5357),(5797,5359),(5799,5360),(5801,5361),(5803,5362),(5805,5363),(5807,5364),(5809,5365),(5810,5366),(5811,5368),(5813,5369),(5815,5370),(5817,5371),(5819,5374),(5821,5375),(5822,5376),(5823,5377),(5824,5378),(5825,5379),(5826,5380),(5827,5381),(5828,5382),(5829,5383),(5830,5384),(5831,5385),(5832,5386),(5833,5387),(5834,5389),(5835,5390),(5836,5391),(5837,5392),(5838,5393),(5839,5394),(5840,5395),(5841,5396),(5842,5397),(5843,5398),(5845,5399),(5846,5401),(5847,5402),(5848,5405),(5849,5406),(5850,5407),(5851,5408),(5852,5409),(5853,5410),(5854,5411),(5855,5412),(5856,5413),(5857,5414),(5858,5415),(5859,5416),(5860,5417),(5861,5418),(5862,5419),(5863,5420),(5864,5421),(5865,5422),(5866,5423),(5867,5424),(5868,5425),(5869,5426),(5870,5427),(5871,5428),(5872,5429),(5873,5430),(5874,5431),(5875,5432),(5876,5433),(5877,5434),(5878,5435),(5879,5436),(5880,5437),(5881,5438),(5882,5439),(5883,5440),(5884,5441),(5885,5442),(5886,5443),(5887,5444),(5888,5445),(5889,5446),(5890,5447),(5891,5448),(5892,5449),(5893,5450),(5894,5451),(5895,5452),(5896,5453),(5897,5454),(5898,5455),(5899,5456),(5900,5457),(5901,5458),(5902,5459),(5903,5460),(5904,5461),(5905,5462),(5906,5463),(5907,5464),(5908,5465),(5909,5466),(5910,5467),(5911,5468),(5912,5469),(5913,5470),(5914,5471),(5915,5472),(5916,5473),(5917,5474),(5918,5475),(5919,5476),(5920,5477),(5921,5480),(5922,5481),(5923,5482),(5924,5484),(5925,5485),(5926,5486),(5927,5487),(5928,5488),(5929,5489),(5930,5490),(5931,5491),(5932,5492),(5935,5493),(5936,5494),(5937,5495),(5938,5496),(5941,5497),(5942,5498),(5943,5499),(5944,5500),(5945,5501),(5946,5502),(5947,5503),(5948,5504),(5949,5505),(5950,5506),(5951,5507),(5952,5508),(5953,5509),(5954,5510),(5955,5511),(5956,5512),(5957,5513),(5958,5514),(5959,5515),(5960,5516),(5961,5518),(5962,5519),(5963,5520),(5964,5522),(5965,5523),(5966,5524),(5967,5526),(5969,5528),(5970,5529),(5971,5531),(5972,5532),(5973,5533),(5974,5534),(5975,5535),(5976,5536),(5977,5537),(5978,5538),(5979,5539),(5980,5541),(5981,5542),(5982,5543),(5983,5545),(5984,5546),(5985,5547),(5986,5548),(5988,5549),(5989,5550),(5990,5552),(5991,5553),(5992,5554),(5994,5555),(5995,5556),(5997,5558),(5998,5559),(5999,5560),(6000,5561),(6001,5562),(6002,5563),(6004,5564),(6006,5565),(6007,5566),(6008,5567),(6009,5569),(6010,5570),(6011,5571),(6012,5572),(6013,5574),(6014,5575),(6015,5576),(6016,5577),(6017,5578),(6018,5579),(6019,5580),(6020,5581),(6022,5584),(6023,5585),(6024,5587),(6025,5588),(6027,5591),(6028,5592),(6030,5595),(6031,5597),(6032,5600),(6033,5601),(6034,5602),(6035,5603),(6036,5604),(6037,5606),(6038,5610),(6039,5611),(6040,5612),(6041,5613),(6043,5614),(6044,5615),(6045,5616),(6046,5617),(6048,5618),(6049,5619),(6050,5620),(6051,5621),(6053,5622),(6057,5624),(6060,5625),(6063,5626),(6065,5631),(6066,5632),(6067,5633),(6068,5634),(6069,5635),(6070,5636),(6071,5638),(6072,5639),(6073,5640),(6075,5641),(6076,5643),(6078,5645),(6079,5646),(6080,5647),(6082,5648),(6083,5651),(6084,5652),(6085,5653),(6086,5654),(6087,5657),(6088,5658),(6089,5659),(6090,5660),(6091,5661),(6092,5662),(6093,5663),(6094,5664),(6095,5665),(6096,5666),(6097,5667),(6098,5668),(6099,5669),(6105,5671),(6106,5672),(6108,5674),(6109,5675),(6110,5676),(6111,5677),(6112,5678),(6113,5680),(6114,5681),(6115,5682),(6116,5683),(6117,5685),(6118,5686),(6119,5688),(6120,5689),(6121,5692),(6122,5693),(6123,5694),(6124,5695),(6125,5696),(6126,5697),(6127,5698),(6128,5699),(6129,5701),(6130,5704),(6131,5705),(6132,5706),(6133,5707),(6134,5708),(6135,5709),(6137,5711),(6138,5712),(6139,5714),(6140,5715),(6141,5716),(6142,5717),(6143,5718),(6144,5719),(6145,5720),(6146,5721),(6147,5722),(6148,5723),(6150,5724),(6153,5725),(6154,5727),(6155,5729),(6156,5730),(6157,5731),(6158,5732),(6160,5733),(6163,5734),(6164,5736),(6165,5738),(6166,5739),(6168,5741),(6169,5742),(6170,5743),(6172,5744),(6174,5746),(6175,5747),(6178,5748),(6179,5750),(6180,5751),(6183,5752),(6184,5753),(6187,5754),(6188,5755),(6190,5759),(6191,5760),(6192,5761),(6193,5762),(6194,5763),(6196,5764),(6197,5765),(6198,5767),(6199,5770),(6200,5771),(6201,5772),(6202,5773),(6203,5774),(6204,5775),(6205,5776),(6207,5777),(6210,5778),(6211,5780),(6212,5782),(6213,5783),(6214,5784),(6215,5785),(6217,5786),(6220,5787),(6221,5789),(6222,5791),(6223,5794),(6224,5795),(6225,5796),(6227,5797),(6228,5801),(6235,5802),(6239,5803),(6244,5804),(6252,5805),(6258,5806),(6263,5807),(6268,5808),(6270,5809),(6274,5810),(6281,5811),(6286,5812),(6292,5813),(6294,5814)]
if __name__ == '__main__':
    _run_main(main, 2)
