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

def _rd(p, i):
    if i < 0 and not isinstance(p, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer read')
    return p[i]

def _wr(p, i, v):
    if i < 0 and not isinstance(p, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer write')
    p[i] = v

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

__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_rd','_wr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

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
expr_nonneg = 0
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
        if _rd(pool, a + i) != _rd(pool, b + i):
            return 0
        if _rd(pool, a + i) == 0:
            return 1
        i += 1
    return 0

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    if _rd(pool, a) != c0:
        return 0
    if c0 == 0:
        return 1
    if _rd(pool, a + 1) != c1:
        return 0
    if c1 == 0:
        return 1
    if _rd(pool, a + 2) != c2:
        return 0
    if c2 == 0:
        return 1
    if _rd(pool, a + 3) != c3:
        return 0
    if c3 == 0:
        return 1
    if _rd(pool, a + 4) != c4:
        return 0
    if c4 == 0:
        return 1
    if _rd(pool, a + 5) != c5:
        return 0
    if c5 == 0:
        return 1
    if _rd(pool, a + 6) != c6:
        return 0
    if c6 == 0:
        return 1
    if _rd(pool, a + 7) != c7:
        return 0
    if c7 == 0:
        return 1
    if _rd(pool, a + 8) != 0:
        return 0
    return 1

def ech(c):
    global epos
    _wr(ebuf, epos, c)
    epos += 1

def eend():
    global epos
    _wr(ebuf, epos, 0)
    epos += 1

def ecopy(off):
    global epos
    i = 0
    while _rd(ebuf, off + i) != 0:
        _wr(ebuf, epos, _rd(ebuf, off + i))
        epos += 1
        i += 1

def epool(off):
    global epos
    i = 0
    while _rd(pool, off + i) != 0:
        _wr(ebuf, epos, _rd(pool, off + i))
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
        _wr(out_buf, out_len, c & 255)
        out_len += 1
    else:
        _putchar(c)

def o_str(s):
    i = 0
    while _rd(s, i) != 0:
        o_ch(_rd(s, i) & 255)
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
    while _rd(ebuf, off + i) != 0:
        o_ch(_rd(ebuf, off + i))
        i += 1

def print_pool(off):
    i = 0
    while _rd(pool, off + i) != 0:
        o_ch(_rd(pool, off + i))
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
        if pool_eq(_rd(ext_name, i), name_off):
            return i
        i += 1
    return -1

def nl():
    global out_line
    if opt_compact:
        if 1 if out_len > 0 and _rd(out_buf, out_len - 1) != 10 else 0:
            o_ch(10)
    else:
        _putchar(10)
        out_line += 1

def rec_line(c_ln):
    global n_lmap
    if 1 if n_lmap < 32760 and (1 if n_lmap == 0 or _rd(lmap_c, n_lmap - 1) != c_ln else 0) else 0:
        _wr(lmap_py, n_lmap, out_line + 1)
        _wr(lmap_c, n_lmap, c_ln)
        n_lmap += 1

def err_str(off):
    i = off
    while _rd(pool, i) != 0:
        _fprintf(stderr, "%c", _rd(pool, i))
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
        if pool_eq(_rd(arr, i), name_off):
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
        _wr(eu_read, ((n_eu_read := n_eu_read + 1) - 1), name_off)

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
        _wr(eu_mod, ((n_eu_mod := n_eu_mod + 1) - 1), name_off)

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
    _wr(ext_name, n_ext, name_off)
    _wr(ext_mod, n_ext, mod_off)
    _wr(ext_ptr, n_ext, is_ptr)
    _wr(ext_bt, n_ext, bt)
    n_ext += 1

def ensure_mod_import(mod_off):
    global n_imp
    i = 0
    while i < n_imp:
        if pool_eq(_rd(imp_mod, i), mod_off):
            return
        i += 1
    _wr(imp_mod, n_imp, mod_off)
    n_imp += 1
    o_str(_str(b"import "))
    print_pool(mod_off)
    nl()

def e_py_ident(off):
    if 1 if find_loc(off) < 0 and find_glb(off) < 0 else 0:
        ei = find_ext(off)
        if ei >= 0:
            epool(_rd(ext_mod, ei))
            ech(46)
    if is_py_kw(off):
        ech(118)
        ech(95)
    epool(off)

def print_py_ident(off):
    if 1 if find_loc(off) < 0 and find_glb(off) < 0 else 0:
        ei = find_ext(off)
        if ei >= 0:
            print_pool(_rd(ext_mod, ei))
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
        c = _rd(str_buf, i) & 255
        if 1 if c == 0 or c >= 128 else 0:
            return 0
        i += 1
    return 1

def e_py_str_body():
    ech(34)
    i = 0
    while i < str_len:
        c = _rd(str_buf, i) & 255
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
    c = _rd(src, src_pos)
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
        while 1 if src_pos < src_len and is_hex(_rd(src, src_pos)) else 0:
            v = v * 16 + hex_val(_rd(src, src_pos))
            src_pos += 1
        return v & 255
    return c

def find_mac(name_off):
    i = 0
    while i < n_mac:
        if pool_eq(_rd(mac_name, i), name_off):
            return i
        i += 1
    return -1

def is_mac_def(name_off):
    i = find_mac(name_off)
    if 1 if i >= 0 and _rd(mac_def, i) else 0:
        return 1
    return 0

def def_mac(name_off, val):
    global n_mac
    i = find_mac(name_off)
    if i >= 0:
        _wr(mac_val, i, val)
        _wr(mac_def, i, 1)
        return
    _wr(mac_name, n_mac, name_off)
    _wr(mac_val, n_mac, val)
    _wr(mac_def, n_mac, 1)
    n_mac += 1

def undef_mac(name_off):
    i = find_mac(name_off)
    if i >= 0:
        _wr(mac_def, i, 0)

def pp_skip_hspace():
    global src_pos
    while 1 if src_pos < src_len and (1 if _rd(src, src_pos) == 32 or _rd(src, src_pos) == 9 else 0) else 0:
        src_pos += 1

def pp_skip_line():
    global src_pos, src_line
    while 1 if src_pos < src_len and _rd(src, src_pos) != 10 else 0:
        src_pos += 1
    if src_pos < src_len:
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src_pos, pool_len
    start = pool_len
    while 1 if src_pos < src_len and (1 if is_alpha(_rd(src, src_pos)) or is_digit(_rd(src, src_pos)) else 0) else 0:
        _wr(pool, pool_len, _rd(src, src_pos))
        pool_len += 1
        src_pos += 1
    _wr(pool, pool_len, 0)
    pool_len += 1
    return start

def pp_read_atom():
    global src_pos
    pp_skip_hspace()
    if 1 if (1 if src_pos >= src_len or _rd(src, src_pos) == 10 else 0) or _rd(src, src_pos) == 13 else 0:
        return 0
    neg = 0
    if _rd(src, src_pos) == 45:
        neg = 1
        src_pos += 1
        pp_skip_hspace()
    if 1 if src_pos < src_len and is_digit(_rd(src, src_pos)) else 0:
        v = 0
        if 1 if (1 if _rd(src, src_pos) == 48 and src_pos + 1 < src_len else 0) and (1 if _rd(src, src_pos + 1) == 120 or _rd(src, src_pos + 1) == 88 else 0) else 0:
            src_pos += 2
            while 1 if src_pos < src_len and is_hex(_rd(src, src_pos)) else 0:
                v = v * 16 + hex_val(_rd(src, src_pos))
                src_pos += 1
        else:
            while 1 if src_pos < src_len and is_digit(_rd(src, src_pos)) else 0:
                v = v * 10 + (_rd(src, src_pos) - 48)
                src_pos += 1
        return -v if neg else v
    if 1 if src_pos < src_len and is_alpha(_rd(src, src_pos)) else 0:
        id = pp_read_ident()
        idx = find_mac(id)
        v = 0
        if 1 if idx >= 0 and _rd(mac_def, idx) else 0:
            v = _rd(mac_val, idx)
        return -v if neg else v
    return 0

def pp_eval_if():
    global src_pos
    lhs = pp_read_atom()
    pp_skip_hspace()
    if 1 if (1 if src_pos >= src_len or _rd(src, src_pos) == 10 else 0) or _rd(src, src_pos) == 13 else 0:
        return lhs != 0
    c1 = _rd(src, src_pos)
    c2 = 0
    if src_pos + 1 < src_len:
        c2 = _rd(src, src_pos + 1)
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
    cur_act = 1 if pp_sp == 0 or _rd(pp_active, pp_sp - 1) else 0
    if pool_eq_lit(dir, 105, 102, 100, 101, 102, 0, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        _wr(pp_active, pp_sp, 1 if (1 if cur_act and is_mac_def(id) else 0) else 0)
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 110, 100, 101, 102, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        _wr(pp_active, pp_sp, 1 if (1 if cur_act and (0 if is_mac_def(id) else 1) else 0) else 0)
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 0, 0, 0, 0, 0, 0):
        cond = pp_eval_if()
        _wr(pp_active, pp_sp, 1 if (1 if cur_act and cond else 0) else 0)
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = _rd(pp_active, pp_sp - 2) if pp_sp > 1 else 1
            _wr(pp_active, pp_sp - 1, 1 if (1 if parent and (0 if _rd(pp_active, pp_sp - 1) else 1) else 0) else 0)
    elif pool_eq_lit(dir, 101, 110, 100, 105, 102, 0, 0, 0):
        if pp_sp > 0:
            pp_sp -= 1
    elif pool_eq_lit(dir, 100, 101, 102, 105, 110, 101, 0, 0):
        if cur_act:
            pp_skip_hspace()
            id = pp_read_ident()
            pp_skip_hspace()
            val = 1
            if 1 if (1 if (1 if src_pos < src_len and _rd(src, src_pos) != 10 else 0) and _rd(src, src_pos) != 13 else 0) and _rd(src, src_pos) != 47 else 0:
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
            if 1 if src_pos < src_len and _rd(src, src_pos) == 34 else 0:
                src_pos += 1
                fname = _cast(_malloc(256, 749), 'B')
                fl = 0
                while 1 if (1 if src_pos < src_len and _rd(src, src_pos) != 34 else 0) and fl < 250 else 0:
                    _wr(fname, fl, _rd(src, src_pos))
                    fl += 1
                    src_pos += 1
                _wr(fname, fl, 0)
                inc_line = src_line
                if 1 if src_pos < src_len and _rd(src, src_pos) == 34 else 0:
                    src_pos += 1
                pp_skip_line()
                base = 0
                k = 0
                while k < fl:
                    if 1 if _rd(fname, k) == 47 or _rd(fname, k) == 92 else 0:
                        base = k + 1
                    k += 1
                mod_off = pool_len
                k = base
                while 1 if k < fl and _rd(fname, k) != 46 else 0:
                    _wr(pool, pool_len, _rd(fname, k))
                    pool_len += 1
                    k += 1
                _wr(pool, pool_len, 0)
                pool_len += 1
                hfile_off = pool_len
                k = 0
                while k < fl:
                    _wr(pool, pool_len, _rd(fname, k))
                    pool_len += 1
                    k += 1
                _wr(pool, pool_len, 0)
                pool_len += 1
                fp = _cast(0, _I32)
                pbuf = _cast(_malloc(512, 790), 'B')
                last_sl = -1
                k = 0
                while _rd(pool, cur_file + k) != 0:
                    if 1 if _rd(pool, cur_file + k) == 47 or _rd(pool, cur_file + k) == 92 else 0:
                        last_sl = k
                    k += 1
                if 1 if last_sl >= 0 and fname[0] != 47 else 0:
                    pl = 0
                    k = 0
                    while 1 if k <= last_sl and pl < 250 else 0:
                        _wr(pbuf, ((pl := pl + 1) - 1), _rd(pool, cur_file + k))
                        k += 1
                    k = 0
                    while 1 if k < fl and pl < 500 else 0:
                        _wr(pbuf, ((pl := pl + 1) - 1), _rd(fname, ((k := k + 1) - 1)))
                    _wr(pbuf, pl, 0)
                    fp = _cast(___fopen_r(pbuf), _I32)
                if fp == 0:
                    fp = _cast(___fopen_r(fname), _I32)
                ii = 0
                while 1 if fp == 0 and ii < n_inc else 0:
                    pl = 0
                    d = _rd(inc_dirs, ii)
                    while 1 if _rd(pool, d) != 0 and pl < 250 else 0:
                        _wr(pbuf, ((pl := pl + 1) - 1), _rd(pool, ((d := d + 1) - 1)))
                    if 1 if pl > 0 and _rd(pbuf, pl - 1) != 47 else 0:
                        _wr(pbuf, ((pl := pl + 1) - 1), 47)
                    k = 0
                    while 1 if k < fl and pl < 500 else 0:
                        _wr(pbuf, ((pl := pl + 1) - 1), _rd(fname, ((k := k + 1) - 1)))
                    _wr(pbuf, pl, 0)
                    fp = _cast(___fopen_r(pbuf), _I32)
                    ii += 1
                _free(pbuf, 821)
                _free(fname, 822)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hbuf = _cast(_malloc(131072 * 4, 830), _I32)
                hlen = 0
                while hlen < 131060:
                    ch = ___fgetc(fp)
                    if ch < 0:
                        break
                    _wr(hbuf, hlen, ch)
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
                _free(hbuf, 852)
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
    if 1 if _rd(pool, a) != 95 or _rd(pool, a + 1) != 95 else 0:
        return 0
    if 1 if (1 if _rd(pool, a + 2) != 98 or _rd(pool, a + 3) != 105 else 0) or _rd(pool, a + 4) != 116 else 0:
        return 0
    if 1 if (1 if _rd(pool, a + 5) != 119 or _rd(pool, a + 6) != 105 else 0) or _rd(pool, a + 7) != 100 else 0:
        return 0
    if 1 if (1 if _rd(pool, a + 8) != 116 or _rd(pool, a + 9) != 104 else 0) or _rd(pool, a + 10) != 0 else 0:
        return 0
    return 1

def next_tok():
    global src_pos, src_line, pool_len, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, err_count
    while 1:
        while 1 if src_pos < src_len and (1 if (1 if (1 if _rd(src, src_pos) == 32 or _rd(src, src_pos) == 9 else 0) or _rd(src, src_pos) == 13 else 0) or _rd(src, src_pos) == 10 else 0) else 0:
            if _rd(src, src_pos) == 10:
                src_line += 1
            src_pos += 1
        if src_pos >= src_len:
            tok = 0
            return
        if _rd(src, src_pos) == 35:
            handle_pp()
            continue
        if 1 if pp_sp > 0 and (0 if _rd(pp_active, pp_sp - 1) else 1) else 0:
            pp_skip_line()
            continue
        if 1 if (1 if _rd(src, src_pos) == 47 and src_pos + 1 < src_len else 0) and _rd(src, src_pos + 1) == 47 else 0:
            while 1 if src_pos < src_len and _rd(src, src_pos) != 10 else 0:
                src_pos += 1
            continue
        if 1 if (1 if _rd(src, src_pos) == 47 and src_pos + 1 < src_len else 0) and _rd(src, src_pos + 1) == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if _rd(src, src_pos) == 42 and _rd(src, src_pos + 1) == 47 else 0) else 1) else 0:
                if _rd(src, src_pos) == 10:
                    src_line += 1
                src_pos += 1
            if src_pos + 1 < src_len:
                src_pos += 2
            continue
        break
    c = _rd(src, src_pos)
    if is_digit(c):
        v = 0
        nstart = pool_len
        if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if _rd(src, src_pos + 1) == 120 or _rd(src, src_pos + 1) == 88 else 0) else 0:
            _wr(pool, ((pool_len := pool_len + 1) - 1), 48)
            _wr(pool, ((pool_len := pool_len + 1) - 1), 120)
            src_pos += 2
            while 1 if src_pos < src_len and is_hex(_rd(src, src_pos)) else 0:
                _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(src, src_pos))
                if v < 134217728:
                    v = v * 16 + hex_val(_rd(src, src_pos))
                src_pos += 1
        else:
            while 1 if src_pos < src_len and is_digit(_rd(src, src_pos)) else 0:
                _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(src, src_pos))
                if v < 214748364:
                    v = v * 10 + (_rd(src, src_pos) - 48)
                src_pos += 1
        _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
        is_u = 0
        l_cnt = 0
        while 1 if src_pos < src_len and (1 if (1 if (1 if _rd(src, src_pos) == 117 or _rd(src, src_pos) == 85 else 0) or _rd(src, src_pos) == 108 else 0) or _rd(src, src_pos) == 76 else 0) else 0:
            if 1 if _rd(src, src_pos) == 117 or _rd(src, src_pos) == 85 else 0:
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
        if _rd(src, src_pos) == 92:
            src_pos += 1
            v = parse_esc()
        else:
            v = _rd(src, src_pos)
            src_pos += 1
        if _rd(src, src_pos) == 39:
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
        while 1 if src_pos < src_len and _rd(src, src_pos) != 34 else 0:
            ch = 0
            if _rd(src, src_pos) == 92:
                src_pos += 1
                ch = parse_esc()
            else:
                ch = _rd(src, src_pos)
                src_pos += 1
            _wr(str_buf, str_len, ch)
            str_len += 1
        if _rd(src, src_pos) == 34:
            src_pos += 1
        tok = 2
        return
    if is_alpha(c):
        start = pool_len
        while 1 if src_pos < src_len and (1 if is_alpha(_rd(src, src_pos)) or is_digit(_rd(src, src_pos)) else 0) else 0:
            _wr(pool, pool_len, _rd(src, src_pos))
            pool_len += 1
            src_pos += 1
        _wr(pool, pool_len, 0)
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
        if 1 if midx >= 0 and _rd(mac_def, midx) else 0:
            tok = 1
            tok_num = _rd(mac_val, midx)
            tok_is_uns = 0
            tok_num_str = -1
            return
        tok = 3
        return
    c2 = 0
    if src_pos + 1 < src_len:
        c2 = _rd(src, src_pos + 1)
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
        c3 = _rd(src, src_pos + 2)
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
        if pool_eq(_rd(loc_name, i), name_off):
            return i
        i -= 1
    return -1

def find_glb(name_off):
    i = n_glb - 1
    while i >= 0:
        if pool_eq(_rd(glb_name, i), name_off):
            return i
        i -= 1
    return -1

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    global n_loc
    _wr(loc_name, n_loc, name_off)
    _wr(loc_ptr, n_loc, is_ptr)
    _wr(loc_bt, n_loc, bt)
    _wr(loc_arr, n_loc, arr_n)
    _wr(loc_esc, n_loc, is_esc)
    n_loc += 1

def is_esc_name(name_off):
    i = 0
    while i < n_esc:
        if pool_eq(_rd(esc_name, i), name_off):
            return 1
        i += 1
    return 0

def is_loc_esc(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return _rd(loc_esc, idx)
    return 0

def get_sym_bt(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return _rd(loc_bt, idx)
    idx = find_glb(name_off)
    if idx >= 0:
        return _rd(glb_bt, idx)
    idx = find_ext(name_off)
    if idx >= 0:
        return _rd(ext_bt, idx)
    return 1

def get_sym_arr(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return _rd(loc_arr, idx)
    idx = find_glb(name_off)
    if idx >= 0:
        return _rd(glb_arr, idx)
    return 0

def scan_fn_body():
    global pool_len, n_esc, fn_has_stack, fn_end_pos
    n_esc = 0
    fn_has_stack = 0
    gi = 0
    while gi < n_glb:
        _wr(glb_written, gi, 0)
        gi += 1
    floc = _cast(_malloc(256 * 4, 1206), _I32)
    n_floc = 0
    p = src_pos
    depth = 1
    prev_ch = 123
    after_type = 0
    prev_incdec = 0
    while 1 if p < src_len and depth > 0 else 0:
        c = _rd(src, p)
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _rd(src, p + 1) == 47 else 0:
            p += 2
            while 1 if p < src_len and _rd(src, p) != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _rd(src, p + 1) == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if _rd(src, p) == 42 and _rd(src, p + 1) == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and _rd(src, p) != q else 0:
                if 1 if _rd(src, p) == 92 and p + 1 < src_len else 0:
                    p += 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            prev_ch = q
            prev_incdec = 0
            continue
        if 1 if (1 if (1 if c == 43 and p + 1 < src_len else 0) and _rd(src, p + 1) == 43 else 0) or (1 if (1 if c == 45 and p + 1 < src_len else 0) and _rd(src, p + 1) == 45 else 0) else 0:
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
            if 1 if p + 1 < src_len and _rd(src, p + 1) == 38 else 0:
                p += 2
                prev_ch = 38
                continue
            is_unary_amp = 1
            if 1 if (1 if (1 if is_alpha(prev_ch) or is_digit(prev_ch) else 0) or prev_ch == 41 else 0) or prev_ch == 93 else 0:
                is_unary_amp = 0
            p += 1
            if is_unary_amp:
                while 1 if p < src_len and (1 if _rd(src, p) == 32 or _rd(src, p) == 9 else 0) else 0:
                    p += 1
                if 1 if p < src_len and is_alpha(_rd(src, p)) else 0:
                    id_s = pool_len
                    while 1 if p < src_len and (1 if is_alpha(_rd(src, p)) or is_digit(_rd(src, p)) else 0) else 0:
                        _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(src, ((p := p + 1) - 1)))
                    _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
                    q = p
                    while 1 if q < src_len and (1 if _rd(src, q) == 32 or _rd(src, q) == 9 else 0) else 0:
                        q += 1
                    if 1 if q >= src_len or _rd(src, q) != 91 else 0:
                        if 1 if (0 if is_esc_name(id_s) else 1) and n_esc < 120 else 0:
                            _wr(esc_name, ((n_esc := n_esc + 1) - 1), id_s)
                            fn_has_stack = 1
                    prev_ch = 97
                    continue
            prev_ch = 38
            continue
        if is_alpha(c):
            saved_pl = pool_len
            while 1 if p < src_len and (1 if is_alpha(_rd(src, p)) or is_digit(_rd(src, p)) else 0) else 0:
                _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(src, ((p := p + 1) - 1)))
            _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
            is_tk = 1 if (1 if (1 if (1 if (1 if (1 if (1 if pool_eq_lit(saved_pl, 105, 110, 116, 0, 0, 0, 0, 0) or pool_eq_lit(saved_pl, 99, 104, 97, 114, 0, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 115, 104, 111, 114, 116, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 108, 111, 110, 103, 0, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 117, 110, 115, 105, 103, 110, 101, 100) else 0) or pool_eq_lit(saved_pl, 115, 105, 103, 110, 101, 100, 0, 0) else 0) or pool_eq_lit(saved_pl, 99, 111, 110, 115, 116, 0, 0, 0) else 0) or pool_eq_lit(saved_pl, 115, 116, 97, 116, 105, 99, 0, 0) else 0
            if is_tk:
                after_type = 1
                pool_len = saved_pl
            elif after_type:
                q = p
                while 1 if q < src_len and (1 if _rd(src, q) == 32 or _rd(src, q) == 9 else 0) else 0:
                    q += 1
                if 1 if (1 if q < src_len and _rd(src, q) != 41 else 0) and n_floc < 256 else 0:
                    _wr(floc, ((n_floc := n_floc + 1) - 1), saved_pl)
                else:
                    pool_len = saved_pl
            else:
                gidx = find_glb(saved_pl)
                if 1 if gidx >= 0 and _rd(glb_arr, gidx) == 0 else 0:
                    is_fl = 0
                    fi = 0
                    while fi < n_floc:
                        if pool_eq(_rd(floc, fi), saved_pl):
                            is_fl = 1
                            break
                        fi += 1
                    if 0 if is_fl else 1:
                        wr = prev_incdec
                        q = p
                        while 1 if q < src_len and (1 if (1 if (1 if _rd(src, q) == 32 or _rd(src, q) == 9 else 0) or _rd(src, q) == 10 else 0) or _rd(src, q) == 13 else 0) else 0:
                            q += 1
                        if 1 if (0 if wr else 1) and q < src_len else 0:
                            nc = _rd(src, q)
                            nc2 = _rd(src, q + 1) if q + 1 < src_len else 0
                            nc3 = _rd(src, q + 2) if q + 2 < src_len else 0
                            if 1 if nc == 61 and nc2 != 61 else 0:
                                wr = 1
                            elif 1 if (1 if nc == 43 and nc2 == 43 else 0) or (1 if nc == 45 and nc2 == 45 else 0) else 0:
                                wr = 1
                            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if nc == 43 or nc == 45 else 0) or nc == 42 else 0) or nc == 47 else 0) or nc == 37 else 0) or nc == 38 else 0) or nc == 124 else 0) or nc == 94 else 0) and nc2 == 61 else 0:
                                wr = 1
                            elif 1 if (1 if (1 if nc == 60 and nc2 == 60 else 0) or (1 if nc == 62 and nc2 == 62 else 0) else 0) and nc3 == 61 else 0:
                                wr = 1
                        if wr:
                            _wr(glb_written, gidx, 1)
                pool_len = saved_pl
            prev_ch = 97
            prev_incdec = 0
            continue
        prev_ch = c
        prev_incdec = 0
        p += 1
    fn_end_pos = p
    _free(floc, 1347)

def find_fn(name_off):
    i = 0
    while i < n_fn:
        if pool_eq(_rd(fn_name, i), name_off):
            return i
        i += 1
    return -1

def reg_fn(name_off, ret_kind, def_kind, is_stat, dline):
    global n_fn, err_count
    i = find_fn(name_off)
    if i >= 0:
        _wr(fn_ret, i, ret_kind)
        if def_kind == 1:
            if _rd(fn_def, i) == 1:
                err_str(cur_file)
                _fprintf(stderr, ":%d: error: redefinition of '", dline)
                err_str(name_off)
                _fprintf(stderr, "'\n")
                err_str(_rd(fn_file, i))
                _fprintf(stderr, ":%d: note: previous definition is here\n", _rd(fn_line, i))
                err_count += 1
            else:
                _wr(fn_def, i, 1)
                _wr(fn_file, i, cur_file)
                _wr(fn_line, i, dline)
                _wr(fn_stat, i, is_stat)
        elif 1 if def_kind == 2 and _rd(fn_def, i) == 0 else 0:
            _wr(fn_def, i, 2)
        return i
    _wr(fn_name, n_fn, name_off)
    _wr(fn_ret, n_fn, ret_kind)
    _wr(fn_def, n_fn, def_kind)
    _wr(fn_file, n_fn, cur_file)
    _wr(fn_line, n_fn, dline)
    _wr(fn_stat, n_fn, is_stat)
    _wr(fn_called, n_fn, 0)
    _wr(fn_cfile, n_fn, cur_file)
    _wr(fn_cline, n_fn, dline)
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rd(pool, name_off) == 95 and _rd(pool, name_off + 1) == 95 else 0) and _rd(pool, name_off + 2) == 102 else 0) and _rd(pool, name_off + 3) == 111 else 0) and _rd(pool, name_off + 4) == 112 else 0) and _rd(pool, name_off + 5) == 101 else 0) and _rd(pool, name_off + 6) == 110 else 0) and _rd(pool, name_off + 7) == 95 else 0) and _rd(pool, name_off + 8) == 114 else 0) and _rd(pool, name_off + 9) == 0 else 0:
        return 7
    i = 0
    while i < n_fn:
        if pool_eq(_rd(fn_name, i), name_off):
            return _rd(fn_ret, i)
        i += 1
    return 0

def is_sym_ptr(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return _rd(loc_ptr, idx)
    idx = find_glb(name_off)
    if idx >= 0:
        return _rd(glb_ptr, idx)
    idx = find_ext(name_off)
    if idx >= 0:
        return _rd(ext_ptr, idx)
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rd(pool, name_off) == 95 and _rd(pool, name_off + 1) == 95 else 0) and _rd(pool, name_off + 2) == 102 else 0) and _rd(pool, name_off + 3) == 111 else 0) and _rd(pool, name_off + 4) == 112 else 0) and _rd(pool, name_off + 5) == 101 else 0) and _rd(pool, name_off + 6) == 110 else 0) and _rd(pool, name_off + 7) == 95 else 0) and _rd(pool, name_off + 8) == 114 else 0) and _rd(pool, name_off + 9) == 0 else 0:
        return 1
    return 0

def parse_primary():
    global n_eu_calls, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, n_cg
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
            ip = 0
        expr_is_ptr = ip
        expr_is_u32 = iu
        expr_sz = isz
        expr_prec = iprec
        expr_nonneg = inn
        return cur
    if tok == 3:
        name = tok_id
        next_tok()
        if tok == 40:
            call_line = src_line
            prev_calls = n_eu_calls
            next_tok()
            args = _cast(_malloc(32 * 4, 1519), _I32)
            arg_precs = _cast(_malloc(32 * 4, 1520), _I32)
            nargs = 0
            is_pf = pool_eq_lit(name, 112, 114, 105, 110, 116, 102, 0, 0)
            is_fpf = pool_eq_lit(name, 102, 112, 114, 105, 110, 116, 102, 0)
            if tok != 41:
                while 1:
                    if 1 if (1 if (1 if (1 if is_pf and nargs == 0 else 0) or (1 if is_fpf and nargs == 1 else 0) else 0) and tok == 2 else 0) and str_is_plain_ascii() else 0:
                        q = src_pos
                        while 1 if q < src_len and (1 if (1 if (1 if _rd(src, q) == 32 or _rd(src, q) == 9 else 0) or _rd(src, q) == 10 else 0) or _rd(src, q) == 13 else 0) else 0:
                            q += 1
                        if 1 if q < src_len and (1 if _rd(src, q) == 44 or _rd(src, q) == 41 else 0) else 0:
                            ps = epos
                            e_py_str_body()
                            eend()
                            _wr(args, nargs, ps)
                            _wr(arg_precs, nargs, 100)
                            nargs += 1
                            next_tok()
                            if tok == 44:
                                next_tok()
                                continue
                            break
                    _wr(args, nargs, parse_assign())
                    _wr(arg_precs, nargs, expr_prec)
                    nargs += 1
                    if tok == 44:
                        next_tok()
                        continue
                    break
            expect(41)
            if 1 if (0 if in_sizeof else 1) and (0 if is_bitwidth(name) else 1) else 0:
                fidx = find_fn(name)
                if 1 if fidx >= 0 and (0 if _rd(fn_called, fidx) else 1) else 0:
                    _wr(fn_called, fidx, 1)
                    _wr(fn_cfile, fidx, cur_file)
                    _wr(fn_cline, fidx, call_line)
                if 1 if (1 if (1 if opt_compact and fidx >= 0 else 0) and cur_fn_idx >= 0 else 0) and n_cg < 8192 else 0:
                    _wr(cg_from, n_cg, cur_fn_idx)
                    _wr(cg_to, n_cg, fidx)
                    n_cg += 1
                if 1 if opt_pedantic and eu_has(eu_calls, prev_calls, name) else 0:
                    warn_loc()
                    _fprintf(stderr, "unsequenced side effects: '")
                    err_str(name)
                    _fprintf(stderr, "' called twice; evaluation order is unspecified in C\n")
                if n_eu_calls < 120:
                    _wr(eu_calls, ((n_eu_calls := n_eu_calls + 1) - 1), name)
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
                _free(args, 1579)
                _free(arg_precs, 1580)
                expr_is_ptr = 0
                expr_is_u32 = 0
                expr_sz = 4
                expr_prec = 100
                expr_nonneg = 1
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
                ecopy(_rd(args, i))
                i += 1
            if 1 if is_mem_fn(name) and (0 if opt_no_asan else 1) else 0:
                if nargs > 0:
                    ech(44)
                    ech(32)
                e_int(src_line)
            ech(41)
            eend()
            _free(args, 1608)
            _free(arg_precs, 1609)
            expr_is_ptr = get_fn_ret(name)
            expr_is_u32 = 0
            expr_sz = 8 if expr_is_ptr else 4
            expr_prec = 100
            expr_nonneg = 0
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
                    return s
                nxt = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if idx_nn else 1) else 0:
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
        expr_nonneg = 0
        return s
    err_loc()
    _fprintf(stderr, "unexpected ")
    err_tok_name(tok)
    _fprintf(stderr, " in expression\n")
    _exit(1)
    return 0

def parse_unary():
    global src_pos, src_line, pool_len, epos, tok, tok_is_uns, tok_num_str, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg, in_sizeof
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
        return s
    return parse_primary()

def parse_mul():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_add():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_shift():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_rel():
    global err_count, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    return a

def parse_eq():
    global err_count, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    return a

def parse_bitand():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_bitxor():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_bitor():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_and():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_or():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    return a

def parse_ternary():
    global expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
        return s
    expr_is_ptr = lp
    expr_is_u32 = lu
    expr_sz = lsz
    expr_prec = cprec
    expr_nonneg = cnn
    return c

def parse_assign():
    global src_pos, src_line, pool_len, epos, tok, tok_id, n_eu_mod, expr_is_ptr, expr_is_u32, expr_sz, expr_prec, expr_nonneg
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
                _wr(eu_mod, ((n_eu_mod := n_eu_mod + 1) - 1), name)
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
            return s
        if tok == 91:
            after_br = src_pos
            depth = 1
            p = src_pos
            while 1 if p < src_len and depth > 0 else 0:
                if _rd(src, p) == 91:
                    depth += 1
                elif _rd(src, p) == 93:
                    depth -= 1
                p += 1
            while 1 if p < src_len and (1 if _rd(src, p) == 32 or _rd(src, p) == 9 else 0) else 0:
                p += 1
            if 1 if (1 if p < src_len and _rd(src, p) == 61 else 0) and (1 if p + 1 >= src_len or _rd(src, p + 1) != 61 else 0) else 0:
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
                if _rd(src, p) == 91:
                    depth += 1
                elif _rd(src, p) == 93:
                    depth -= 1
                p += 1
            while 1 if p < src_len and (1 if _rd(src, p) == 32 or _rd(src, p) == 9 else 0) else 0:
                p += 1
            if 1 if (1 if p < src_len and _rd(src, p) == 61 else 0) and (1 if p + 1 >= src_len or _rd(src, p + 1) != 61 else 0) else 0:
                src_pos = after_br
                next_tok()
                idx = parse_expr()
                idx_nn = expr_nonneg
                expect(93)
                expect(61)
                rhs = parse_assign()
                if 1 if (0 if opt_no_asan else 1) and (0 if idx_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(idx)
                    o_str(_str(b", "))
                    print_ebuf(rhs)
                    o_ch(41)
                else:
                    print_py_ident(name)
                    o_ch(91)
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
        c = _rd(src, p)
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _rd(src, p + 1) == 47 else 0:
            p += 2
            while 1 if p < src_len and _rd(src, p) != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _rd(src, p + 1) == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if _rd(src, p) == 42 and _rd(src, p + 1) == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and _rd(src, p) != q else 0:
                if 1 if _rd(src, p) == 92 and p + 1 < src_len else 0:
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
            while 1 if p < src_len and (1 if is_alpha(_rd(src, p)) or is_digit(_rd(src, p)) else 0) else 0:
                _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(src, ((p := p + 1) - 1)))
            _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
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
            c = _rd(src, p)
            if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _rd(src, p + 1) == 47 else 0:
                p += 2
                while 1 if p < src_len and _rd(src, p) != 10 else 0:
                    p += 1
                continue
            if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _rd(src, p + 1) == 42 else 0:
                p += 2
                while 1 if p + 1 < src_len and (0 if (1 if _rd(src, p) == 42 and _rd(src, p + 1) == 47 else 0) else 1) else 0:
                    p += 1
                if p + 1 < src_len:
                    p += 2
                continue
            if 1 if c == 34 or c == 39 else 0:
                q = c
                p += 1
                while 1 if p < src_len and _rd(src, p) != q else 0:
                    if 1 if _rd(src, p) == 92 and p + 1 < src_len else 0:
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
        c = _rd(src, p)
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _rd(src, p + 1) == 47 else 0:
            p += 2
            while 1 if p < src_len and _rd(src, p) != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _rd(src, p + 1) == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if _rd(src, p) == 42 and _rd(src, p + 1) == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and _rd(src, p) != q else 0:
                if 1 if _rd(src, p) == 92 and p + 1 < src_len else 0:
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
        c = _rd(src, p)
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and _rd(src, p + 1) == 47 else 0:
            p += 2
            while 1 if p < p_end and _rd(src, p) != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and _rd(src, p + 1) == 42 else 0:
            p += 2
            while 1 if p + 1 < p_end and (0 if (1 if _rd(src, p) == 42 and _rd(src, p + 1) == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < p_end:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < p_end and _rd(src, p) != q else 0:
                if 1 if _rd(src, p) == 92 and p + 1 < p_end else 0:
                    p += 2
                else:
                    p += 1
            if p < p_end:
                p += 1
            prev_ch = q
            prev_incdec = 0
            continue
        if 1 if (1 if (1 if c == 43 and p + 1 < p_end else 0) and _rd(src, p + 1) == 43 else 0) or (1 if (1 if c == 45 and p + 1 < p_end else 0) and _rd(src, p + 1) == 45 else 0) else 0:
            p += 2
            prev_ch = c
            prev_incdec = 1
            continue
        if c == 38:
            prev_incdec = 0
            if 1 if p + 1 < p_end and _rd(src, p + 1) == 38 else 0:
                p += 2
                prev_ch = 38
                continue
            is_u = 0 if (1 if (1 if (1 if is_alpha(prev_ch) or is_digit(prev_ch) else 0) or prev_ch == 41 else 0) or prev_ch == 93 else 0) else 1
            p += 1
            if is_u:
                while 1 if p < p_end and (1 if _rd(src, p) == 32 or _rd(src, p) == 9 else 0) else 0:
                    p += 1
                if 1 if p < p_end and is_alpha(_rd(src, p)) else 0:
                    spl = pool_len
                    while 1 if p < p_end and (1 if is_alpha(_rd(src, p)) or is_digit(_rd(src, p)) else 0) else 0:
                        _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(src, ((p := p + 1) - 1)))
                    _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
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
            while 1 if p < p_end and (1 if is_alpha(_rd(src, p)) or is_digit(_rd(src, p)) else 0) else 0:
                _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(src, ((p := p + 1) - 1)))
            _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
            hit = 1 if pool_eq(spl, v1) or (1 if v2 >= 0 and pool_eq(spl, v2) else 0) else 0
            pool_len = spl
            if hit:
                if prev_incdec:
                    return 1
                q = p
                while 1 if q < p_end and (1 if (1 if (1 if _rd(src, q) == 32 or _rd(src, q) == 9 else 0) or _rd(src, q) == 10 else 0) or _rd(src, q) == 13 else 0) else 0:
                    q += 1
                if q < p_end:
                    nc = _rd(src, q)
                    nc2 = _rd(src, q + 1) if q + 1 < p_end else 0
                    nc3 = _rd(src, q + 2) if q + 2 < p_end else 0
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
        c = _rd(src, p)
        if 1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0:
            p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and _rd(src, p + 1) == 47 else 0:
            p += 2
            while 1 if p < p_end and _rd(src, p) != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < p_end else 0) and _rd(src, p + 1) == 42 else 0:
            p += 2
            while 1 if p + 1 < p_end and (0 if (1 if _rd(src, p) == 42 and _rd(src, p + 1) == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < p_end:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < p_end and _rd(src, p) != q else 0:
                if 1 if _rd(src, p) == 92 and p + 1 < p_end else 0:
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
            while 1 if p < p_end and (1 if is_alpha(_rd(src, p)) or is_digit(_rd(src, p)) else 0) else 0:
                _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(src, ((p := p + 1) - 1)))
            _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
            if 1 if (1 if depth == 0 and uncond else 0) and pool_eq_lit(spl, 102, 111, 114, 0, 0, 0, 0, 0) else 0:
                pool_len = spl
                q = p
                while 1 if q < p_end and (1 if (1 if (1 if _rd(src, q) == 32 or _rd(src, q) == 9 else 0) or _rd(src, q) == 10 else 0) or _rd(src, q) == 13 else 0) else 0:
                    q += 1
                if 1 if q < p_end and _rd(src, q) == 40 else 0:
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
                    while 1 if q < p_end and (1 if (1 if (1 if _rd(src, q) == 32 or _rd(src, q) == 9 else 0) or _rd(src, q) == 10 else 0) or _rd(src, q) == 13 else 0) else 0:
                        q += 1
                    if 1 if (1 if q < p_end and _rd(src, q) == 61 else 0) and (1 if q + 1 >= p_end or _rd(src, q + 1) != 61 else 0) else 0:
                        r = q + 1
                        rhs_ok = 1
                        while 1 if r < p_end and _rd(src, r) != 59 else 0:
                            if is_alpha(_rd(src, r)):
                                rpl = pool_len
                                while 1 if r < p_end and (1 if is_alpha(_rd(src, r)) or is_digit(_rd(src, r)) else 0) else 0:
                                    _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(src, ((r := r + 1) - 1)))
                                _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
                                if pool_eq(rpl, vname):
                                    rhs_ok = 0
                                pool_len = rpl
                                if 0 if rhs_ok else 1:
                                    break
                                continue
                            if 1 if _rd(src, r) == 123 or _rd(src, r) == 125 else 0:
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
        cond_save = _cast(_malloc(1024 * 4, 3468), _I32)
        clen = 0
        if has_cond:
            while _rd(ebuf, cond_off + clen) != 0:
                _wr(cond_save, clen, _rd(ebuf, cond_off + clen))
                clen += 1
            _wr(cond_save, clen, 0)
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
                    o_ch(_rd(cond_save, k))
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
                    o_ch(_rd(cond_save, k))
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
                    o_ch(_rd(cond_save, k))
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
        _free(cond_save, 3605)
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
            if pool_eq(_rd(glb_name, i), _rd(pnames, j)):
                shadowed = 1
            j += 1
        if 1 if (0 if shadowed else 1) and _rd(glb_written, i) else 0:
            if 0 if any else 1:
                emit_indent()
                o_str(_str(b"global "))
                any = 1
            else:
                o_str(_str(b", "))
            print_py_ident(_rd(glb_name, i))
        i += 1
    if any:
        nl()

def parse_program():
    global n_loc, n_glb, n_esc, fn_has_stack, main_nparams, err_count, indent, cur_fn_idx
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
            pnames = _cast(_malloc(32 * 4, 3706), _I32)
            pptr = _cast(_malloc(32 * 4, 3707), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 3708), _I32)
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
                        _wr(pnames, nparams, tok_id)
                        _wr(pptr, nparams, pp)
                        _wr(pbt_arr, nparams, pbt)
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
                _free(pnames, 3748)
                _free(pptr, 3749)
                _free(pbt_arr, 3750)
                continue
            this_fi = reg_fn(name, is_ptr, 1, is_stat, decl_line)
            cur_fn_idx = this_fi
            if opt_compact:
                _wr(fn_out_s, this_fi, out_len)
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
            o_str(_str(b"def "))
            print_py_ident(name)
            o_ch(40)
            i = 0
            while i < nparams:
                if i > 0:
                    o_str(_str(b", "))
                print_py_ident(_rd(pnames, i))
                pesc = 1 if (1 if _rd(pptr, i) == 0 and is_esc_name(_rd(pnames, i)) else 0) else 0
                add_loc(_rd(pnames, i), _rd(pptr, i), _rd(pbt_arr, i), 0, pesc)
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
                    if 1 if _rd(pptr, i) == 0 and is_esc_name(_rd(pnames, i)) else 0:
                        emit_indent()
                        print_py_ident(_rd(pnames, i))
                        o_str(_str(b" = _slot("))
                        print_fmt_tok(_rd(pbt_arr, i))
                        o_str(_str(b", "))
                        print_py_ident(_rd(pnames, i))
                        if use_stk:
                            o_str(_str(b"); _stk.append("))
                            print_py_ident(_rd(pnames, i))
                            o_ch(41)
                            nl()
                        else:
                            o_ch(41)
                            nl()
                    i += 1
            _free(pnames, 3806)
            _free(pptr, 3807)
            _free(pbt_arr, 3808)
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
                _wr(fn_out_e, this_fi, out_len)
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
                    err_str(_rd(glb_file, gidx))
                    _fprintf(stderr, ":%d: note: previous definition is here\n", _rd(glb_line, gidx))
                    err_count += 1
                else:
                    _wr(glb_name, n_glb, name)
                    _wr(glb_ptr, n_glb, is_ptr)
                    _wr(glb_bt, n_glb, bt)
                    _wr(glb_arr, n_glb, arr_n)
                    _wr(glb_file, n_glb, cur_file)
                    _wr(glb_line, n_glb, decl_line)
                    _wr(glb_stat, n_glb, is_stat)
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
        _printf("def _rd(p, i):\n")
        _printf("    if i < 0 and not isinstance(p, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer read')\n")
        _printf("    return p[i]\n\n")
        _printf("def _wr(p, i, v):\n")
        _printf("    if i < 0 and not isinstance(p, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer write')\n")
        _printf("    p[i] = v\n\n")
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
        _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_rd','_wr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_Ptr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

def is_pos_dead(pos):
    i = 0
    while i < n_fn:
        if 1 if _rd(fn_out_s, i) >= 0 and (0 if _rd(fn_live, i) else 1) else 0:
            if 1 if pos >= _rd(fn_out_s, i) and pos < _rd(fn_out_e, i) else 0:
                return _rd(fn_out_e, i)
        i += 1
    return -1

def obuf_has_live(sym):
    slen = 0
    while _rd(sym, slen) != 0:
        slen += 1
    p = 0
    while p < out_len:
        skip = is_pos_dead(p)
        if skip >= 0:
            p = skip
            continue
        if p + slen <= out_len:
            ok = 1
            if 1 if p > 0 and (1 if is_alpha(_rd(out_buf, p - 1)) or is_digit(_rd(out_buf, p - 1)) else 0) else 0:
                ok = 0
            if 1 if (1 if ok and p + slen < out_len else 0) and (1 if is_alpha(_rd(out_buf, p + slen)) or is_digit(_rd(out_buf, p + slen)) else 0) else 0:
                ok = 0
            if ok:
                k = 0
                while k < slen:
                    if _rd(out_buf, p + k) & 255 != _rd(sym, k) & 255:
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
        _putchar(_rd(out_buf, p) & 255)
        p += 1

def compute_fn_live():
    i = 0
    while i < n_fn:
        _wr(fn_live, i, 0)
        i += 1
    i = 0
    while i < n_fn:
        if out_mode == 1:
            if 1 if _rd(fn_def, i) == 1 and (0 if _rd(fn_stat, i) else 1) else 0:
                _wr(fn_live, i, 1)
        else:
            if 1 if _rd(fn_def, i) == 1 and pool_eq_lit(_rd(fn_name, i), 109, 97, 105, 110, 0, 0, 0, 0) else 0:
                _wr(fn_live, i, 1)
        i += 1
    changed = 1
    while changed:
        changed = 0
        e = 0
        while e < n_cg:
            a = _rd(cg_from, e)
            b = _rd(cg_to, e)
            if 1 if _rd(fn_live, a) and (0 if _rd(fn_live, b) else 1) else 0:
                _wr(fn_live, b, 1)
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
    global src, src_pos, src_len, src_line, pool, pool_len, ebuf, str_buf, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, fn_name, fn_ret, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, loop_depth, outer_loop_start, mac_name, mac_val, mac_def, n_mac, pp_active, pp_sp, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, cur_fn_idx, fn_out_s, fn_out_e, fn_live, cg_from, cg_to, n_cg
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
            if 1 if (1 if _rd(argv, ei)[0] == 45 and _rd(argv, ei)[1] == 45 else 0) and _rd(argv, ei)[2] == 110 else 0:
                opt_no_asan = 1
            ei += 1
        emit_runtime()
        return 0
    src = _cast(_malloc(250000 * 4, 4571), _I32)
    pool = _cast(_malloc(250000 * 4, 4572), _I32)
    ebuf = _cast(_malloc(250000 * 4, 4573), _I32)
    str_buf = _cast(_malloc(16384 * 4, 4574), _I32)
    loc_name = _cast(_malloc(512 * 4, 4575), _I32)
    loc_ptr = _cast(_malloc(512 * 4, 4576), _I32)
    loc_bt = _cast(_malloc(512 * 4, 4577), _I32)
    loc_arr = _cast(_malloc(512 * 4, 4578), _I32)
    loc_esc = _cast(_malloc(512 * 4, 4579), _I32)
    glb_name = _cast(_malloc(512 * 4, 4580), _I32)
    glb_ptr = _cast(_malloc(512 * 4, 4581), _I32)
    glb_bt = _cast(_malloc(512 * 4, 4582), _I32)
    glb_arr = _cast(_malloc(512 * 4, 4583), _I32)
    glb_file = _cast(_malloc(512 * 4, 4584), _I32)
    glb_line = _cast(_malloc(512 * 4, 4585), _I32)
    glb_stat = _cast(_malloc(512 * 4, 4586), _I32)
    glb_written = _cast(_malloc(512 * 4, 4587), _I32)
    fn_name = _cast(_malloc(512 * 4, 4588), _I32)
    fn_ret = _cast(_malloc(512 * 4, 4589), _I32)
    fn_def = _cast(_malloc(512 * 4, 4590), _I32)
    fn_file = _cast(_malloc(512 * 4, 4591), _I32)
    fn_line = _cast(_malloc(512 * 4, 4592), _I32)
    fn_stat = _cast(_malloc(512 * 4, 4593), _I32)
    fn_called = _cast(_malloc(512 * 4, 4594), _I32)
    fn_cfile = _cast(_malloc(512 * 4, 4595), _I32)
    fn_cline = _cast(_malloc(512 * 4, 4596), _I32)
    esc_name = _cast(_malloc(128 * 4, 4597), _I32)
    n_esc = 0
    mac_name = _cast(_malloc(256 * 4, 4599), _I32)
    mac_val = _cast(_malloc(256 * 4, 4600), _I32)
    mac_def = _cast(_malloc(256 * 4, 4601), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 4603), _I32)
    pp_sp = 0
    ext_name = _cast(_malloc(256 * 4, 4605), _I32)
    ext_mod = _cast(_malloc(256 * 4, 4606), _I32)
    ext_ptr = _cast(_malloc(256 * 4, 4607), _I32)
    ext_bt = _cast(_malloc(256 * 4, 4608), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 4610), _I32)
    n_imp = 0
    lmap_py = _cast(_malloc(32768 * 4, 4612), _I32)
    lmap_c = _cast(_malloc(32768 * 4, 4613), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 4615), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 4617), _I32)
    eu_mod = _cast(_malloc(128 * 4, 4618), _I32)
    eu_read = _cast(_malloc(128 * 4, 4619), _I32)
    eu_reset()
    m1 = pool_len
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 79)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 84)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 67)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 67)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 80)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 89)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
    def_mac(m1, 8)
    m2 = pool_len
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 79)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 84)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 67)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 67)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 80)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 89)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 86)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 69)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 82)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 83)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 73)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 79)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 78)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 95)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
    def_mac(m2, 870)
    m3 = pool_len
    _wr(pool, ((pool_len := pool_len + 1) - 1), 69)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 79)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 70)
    _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
    def_mac(m3, -1)
    arg_src_idx = -1
    arg_file_idx = -1
    arg_mod_idx = -1
    ai = 1
    while ai < argc:
        if 1 if _rd(argv, ai)[0] == 45 and _rd(argv, ai)[1] == 45 else 0:
            if _rd(argv, ai)[2] == 109:
                out_mode = 1
                if ai + 1 < argc:
                    ai += 1
                    arg_mod_idx = ai
            elif _rd(argv, ai)[2] == 117:
                out_mode = 2
            elif 1 if _rd(argv, ai)[2] == 115 and _rd(argv, ai)[3] == 114 else 0:
                if ai + 1 < argc:
                    ai += 1
                    arg_src_idx = ai
            elif 1 if _rd(argv, ai)[2] == 115 and _rd(argv, ai)[3] == 116 else 0:
                opt_strip = 1
            elif _rd(argv, ai)[2] == 116:
                opt_trap = 1
            elif _rd(argv, ai)[2] == 87:
                opt_werror = 1
            elif _rd(argv, ai)[2] == 112:
                opt_pedantic = 1
            elif _rd(argv, ai)[2] == 108:
                opt_linebuf = 1
            elif 1 if _rd(argv, ai)[2] == 99 and _rd(argv, ai)[3] == 111 else 0:
                opt_compact = 1
            elif 1 if (1 if (1 if _rd(argv, ai)[2] == 110 and _rd(argv, ai)[3] == 111 else 0) and _rd(argv, ai)[4] == 45 else 0) and _rd(argv, ai)[5] == 97 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if _rd(argv, ai)[2] == 105 and _rd(argv, ai)[3] == 110 else 0) and _rd(argv, ai)[4] == 100 else 0) and _rd(argv, ai)[5] == 101 else 0) and _rd(argv, ai)[6] == 110 else 0) and _rd(argv, ai)[7] == 116 else 0) and _rd(argv, ai)[8] == 61 else 0:
                iv = 0
                k = 9
                if 1 if _rd(_rd(argv, ai), k) < 48 or _rd(_rd(argv, ai), k) > 57 else 0:
                    _fprintf(stderr, "error: invalid --indent value '%s'\n", _rd(argv, ai))
                    return 1
                while 1 if _rd(_rd(argv, ai), k) >= 48 and _rd(_rd(argv, ai), k) <= 57 else 0:
                    iv = iv * 10 + (_rd(_rd(argv, ai), k) - 48)
                    k += 1
                if 1 if _rd(_rd(argv, ai), k) != 0 or iv < 1 else 0:
                    _fprintf(stderr, "error: --indent must be >= 1\n")
                    return 1
                opt_indent = iv
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", _rd(argv, ai))
                return 1
        elif 1 if _rd(argv, ai)[0] == 45 and _rd(argv, ai)[1] != 0 else 0:
            opt = _rd(argv, ai)[1]
            if 1 if (1 if opt == 68 or opt == 85 else 0) or opt == 73 else 0:
                arg_i = ai
                off = 2
                if _rd(argv, ai)[2] == 0:
                    if ai + 1 >= argc:
                        _fprintf(stderr, "error: missing argument after '-%c'\n", opt)
                        return 1
                    ai += 1
                    arg_i = ai
                    off = 0
                if opt == 73:
                    if n_inc < 60:
                        ds = pool_len
                        while _rd(_rd(argv, arg_i), off) != 0:
                            _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(_rd(argv, arg_i), ((off := off + 1) - 1)))
                        _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
                        _wr(inc_dirs, ((n_inc := n_inc + 1) - 1), ds)
                elif opt == 85:
                    ns = pool_len
                    while _rd(_rd(argv, arg_i), off) != 0:
                        _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(_rd(argv, arg_i), ((off := off + 1) - 1)))
                    _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
                    undef_mac(ns)
                else:
                    ns = pool_len
                    while 1 if _rd(_rd(argv, arg_i), off) != 0 and _rd(_rd(argv, arg_i), off) != 61 else 0:
                        _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(_rd(argv, arg_i), ((off := off + 1) - 1)))
                    _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
                    val = 1
                    if _rd(_rd(argv, arg_i), off) == 61:
                        off += 1
                        neg = 0
                        if _rd(_rd(argv, arg_i), off) == 45:
                            neg = 1
                            off += 1
                        val = 0
                        while 1 if _rd(_rd(argv, arg_i), off) >= 48 and _rd(_rd(argv, arg_i), off) <= 57 else 0:
                            val = val * 10 + (_rd(_rd(argv, arg_i), off) - 48)
                            off += 1
                        if neg:
                            val = -val
                    def_mac(ns, val)
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", _rd(argv, ai))
                return 1
        else:
            arg_file_idx = ai
        ai += 1
    if arg_mod_idx >= 0:
        self_mod = pool_len
        k = 0
        while _rd(_rd(argv, arg_mod_idx), k) != 0:
            _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(_rd(argv, arg_mod_idx), ((k := k + 1) - 1)))
        _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        k = 0
        while _rd(_rd(argv, arg_src_idx), k) != 0:
            _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(_rd(argv, arg_src_idx), ((k := k + 1) - 1)))
        _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
    elif arg_file_idx >= 0:
        k = 0
        while _rd(_rd(argv, arg_file_idx), k) != 0:
            _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(_rd(argv, arg_file_idx), ((k := k + 1) - 1)))
        _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
    elif self_mod >= 0:
        k = self_mod
        while _rd(pool, k) != 0:
            _wr(pool, ((pool_len := pool_len + 1) - 1), _rd(pool, ((k := k + 1) - 1)))
        _wr(pool, ((pool_len := pool_len + 1) - 1), 46)
        _wr(pool, ((pool_len := pool_len + 1) - 1), 99)
        _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
    else:
        _wr(pool, ((pool_len := pool_len + 1) - 1), 60)
        _wr(pool, ((pool_len := pool_len + 1) - 1), 115)
        _wr(pool, ((pool_len := pool_len + 1) - 1), 116)
        _wr(pool, ((pool_len := pool_len + 1) - 1), 100)
        _wr(pool, ((pool_len := pool_len + 1) - 1), 105)
        _wr(pool, ((pool_len := pool_len + 1) - 1), 110)
        _wr(pool, ((pool_len := pool_len + 1) - 1), 62)
        _wr(pool, ((pool_len := pool_len + 1) - 1), 0)
    src_len = 0
    if arg_file_idx >= 0:
        fp = _cast(___fopen_r(_cast(_rd(argv, arg_file_idx), 'B')), _I32)
        if fp == 0:
            _fprintf(stderr, "error: cannot open input file\n")
            return 1
        while 1:
            ch = ___fgetc(fp)
            if ch < 0:
                break
            _wr(src, ((src_len := src_len + 1) - 1), ch)
        ___fclose(fp)
    else:
        while 1:
            ch = _getchar()
            if ch < 0:
                break
            _wr(src, ((src_len := src_len + 1) - 1), ch)
    src_pos = 0
    src_line = 1
    if 1 if (1 if (1 if src_len >= 3 and src[0] == 239 else 0) and src[1] == 187 else 0) and src[2] == 191 else 0:
        src_pos = 3
    if opt_compact:
        opt_strip = 1
        opt_no_asan = 1
        opt_trap = 0
        opt_indent = 1
        out_buf = _cast(_malloc(1024 * 1024, 4804), 'B')
        fn_out_s = _cast(_malloc(512 * 4, 4805), _I32)
        fn_out_e = _cast(_malloc(512 * 4, 4806), _I32)
        fn_live = _cast(_malloc(512 * 4, 4807), _I32)
        cg_from = _cast(_malloc(8192 * 4, 4808), _I32)
        cg_to = _cast(_malloc(8192 * 4, 4809), _I32)
        ci = 0
        while ci < 512:
            _wr(fn_out_s, ci, -1)
            _wr(fn_out_e, ci, -1)
            _wr(fn_live, ci, 0)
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
        if 1 if _rd(fn_def, fi) == 0 and _rd(fn_called, fi) else 0:
            err_str(_rd(fn_cfile, fi))
            _fprintf(stderr, ":%d: error: undefined reference to '", _rd(fn_cline, fi))
            err_str(_rd(fn_name, fi))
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
                    if 1 if _rd(fn_def, fi) == 1 and (0 if _rd(fn_stat, fi) else 1) else 0:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_rd(fn_name, fi))
                        _putchar(39)
                        first_ex = 0
                    fi += 1
                gi = 0
                while gi < n_glb:
                    if 0 if _rd(glb_stat, gi) else 1:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_rd(glb_name, gi))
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
                    _printf("(%d,%d)", _rd(lmap_py, li), _rd(lmap_c, li))
                    li += 1
                _printf("]\n")
            if out_mode == 1:
                _printf("_EXPORTS = frozenset([")
                first_ex = 1
                fi = 0
                while fi < n_fn:
                    if 1 if _rd(fn_def, fi) == 1 and (0 if _rd(fn_stat, fi) else 1) else 0:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_rd(fn_name, fi))
                        _putchar(39)
                        first_ex = 0
                    fi += 1
                gi = 0
                while gi < n_glb:
                    if 0 if _rd(glb_stat, gi) else 1:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_rd(glb_name, gi))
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
        _free(out_buf, 4943)
        _free(fn_out_s, 4943)
        _free(fn_out_e, 4943)
        _free(fn_live, 4943)
        _free(cg_from, 4943)
        _free(cg_to, 4943)
    _free(src, 4944)
    _free(pool, 4944)
    _free(ebuf, 4944)
    _free(str_buf, 4944)
    _free(loc_name, 4945)
    _free(loc_ptr, 4945)
    _free(loc_bt, 4945)
    _free(loc_arr, 4945)
    _free(loc_esc, 4945)
    _free(glb_name, 4946)
    _free(glb_ptr, 4946)
    _free(glb_bt, 4946)
    _free(glb_arr, 4946)
    _free(glb_file, 4946)
    _free(glb_line, 4946)
    _free(glb_stat, 4946)
    _free(glb_written, 4946)
    _free(fn_name, 4947)
    _free(fn_ret, 4947)
    _free(fn_def, 4947)
    _free(fn_file, 4947)
    _free(fn_line, 4947)
    _free(fn_stat, 4947)
    _free(fn_called, 4948)
    _free(fn_cfile, 4948)
    _free(fn_cline, 4948)
    _free(esc_name, 4948)
    _free(mac_name, 4949)
    _free(mac_val, 4949)
    _free(mac_def, 4949)
    _free(pp_active, 4949)
    _free(ext_name, 4950)
    _free(ext_mod, 4950)
    _free(ext_ptr, 4950)
    _free(ext_bt, 4950)
    _free(imp_mod, 4950)
    _free(lmap_py, 4951)
    _free(lmap_c, 4951)
    _free(inc_dirs, 4951)
    _free(eu_calls, 4951)
    _free(eu_mod, 4951)
    _free(eu_read, 4951)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(103,167),(104,168),(105,169),(106,170),(108,171),(110,172),(111,174),(113,177),(114,178),(116,179),(118,180),(120,181),(122,182),(124,183),(126,184),(128,185),(130,186),(132,187),(134,188),(136,189),(138,190),(140,191),(142,192),(144,193),(146,194),(148,195),(150,198),(152,199),(153,200),(155,203),(157,204),(158,205),(160,208),(162,209),(163,210),(164,211),(165,212),(166,213),(168,217),(170,218),(171,219),(172,220),(173,221),(174,222),(176,226),(177,227),(178,228),(179,229),(180,231),(182,232),(184,235),(185,236),(186,237),(189,240),(190,241),(191,242),(193,243),(195,244),(198,247),(199,248),(200,249),(202,250),(204,251),(206,252),(208,253),(211,256),(213,257),(214,258),(215,259),(217,261),(219,265),(220,266),(221,267),(222,268),(223,269),(225,273),(226,274),(227,275),(228,276),(231,277),(232,279),(234,280),(236,283),(237,284),(238,285),(239,286),(240,287),(242,291),(243,292),(244,293),(245,294),(246,295),(248,299),(249,300),(251,301),(253,302),(255,303),(257,304),(259,305),(261,306),(263,307),(265,308),(267,309),(269,310),(271,311),(273,312),(275,313),(277,314),(279,315),(281,316),(283,317),(285,318),(287,319),(289,320),(291,321),(293,327),(294,328),(295,329),(296,330),(298,331),(299,333),(301,336),(303,337),(304,338),(307,340),(308,341),(310,345),(312,346),(313,347),(314,348),(315,349),(317,353),(318,354),(319,355),(320,356),(321,357),(323,361),(324,362),(325,363),(327,366),(329,367),(330,368),(331,369),(332,370),(334,372),(336,376),(338,377),(339,378),(340,379),(342,382),(343,383),(344,384),(345,385),(347,386),(348,388),(350,391),(352,392),(354,393),(355,394),(356,395),(357,396),(358,397),(359,399),(360,400),(362,404),(364,405),(366,406),(367,407),(368,408),(369,409),(370,410),(371,412),(372,413),(374,417),(375,418),(377,419),(379,420),(381,421),(385,422),(387,423),(389,424),(391,425),(393,426),(395,427),(397,428),(399,429),(401,430),(403,431),(405,432),(407,433),(409,434),(411,435),(413,436),(415,437),(417,438),(419,439),(421,440),(424,441),(426,444),(428,445),(430,446),(431,447),(432,448),(433,449),(434,450),(436,453),(438,454),(439,455),(440,456),(442,457),(443,459),(444,460),(445,461),(446,462),(447,463),(449,466),(450,467),(451,468),(452,469),(453,470),(454,471),(455,474),(456,475),(457,476),(458,478),(460,481),(461,482),(462,483),(463,484),(464,485),(465,486),(466,489),(468,490),(470,493),(471,494),(472,495),(473,496),(474,497),(475,498),(477,502),(478,503),(479,504),(480,505),(481,506),(483,508),(485,512),(486,513),(487,514),(488,515),(489,516),(491,517),(492,519),(494,522),(495,523),(496,524),(497,525),(498,526),(499,527),(502,528),(505,529),(508,530),(511,531),(514,532),(515,533),(516,534),(517,535),(519,536),(520,537),(522,539),(523,541),(524,543),(526,546),(527,547),(528,548),(529,549),(531,553),(532,554),(534,555),(536,556),(538,557),(540,560),(541,561),(543,562),(545,565),(546,566),(548,567),(550,568),(552,569),(554,572),(555,573),(557,574),(559,575),(561,578),(563,579),(564,580),(565,581),(567,582),(569,583),(571,584),(573,585),(574,586),(575,587),(576,588),(577,589),(578,591),(579,593),(581,597),(582,598),(583,599),(584,600),(586,601),(587,603),(589,606),(590,607),(591,608),(593,609),(595,612),(597,613),(598,614),(599,615),(600,616),(601,617),(602,619),(603,620),(604,621),(605,622),(607,625),(608,626),(609,627),(612,630),(614,631),(617,634),(619,635),(621,636),(622,637),(623,638),(625,642),(627,643),(628,644),(629,645),(630,646),(631,647),(632,649),(633,650),(634,651),(636,654),(638,655),(639,656),(641,657),(642,658),(646,659),(647,660),(648,661),(649,662),(650,663),(651,664),(652,665),(654,668),(655,669),(656,670),(657,673),(658,675),(659,676),(660,677),(661,678),(662,679),(664,680),(665,682),(667,685),(669,686),(670,687),(671,688),(673,689),(674,690),(675,691),(677,692),(680,693),(683,694),(686,695),(689,696),(692,697),(695,698),(697,701),(699,702),(700,703),(701,704),(702,705),(703,706),(704,707),(705,708),(706,709),(707,710),(708,711),(709,712),(710,713),(711,714),(712,715),(713,716),(714,717),(715,718),(716,719),(717,720),(718,721),(719,722),(720,723),(721,725),(722,726),(724,727),(725,728),(726,729),(727,730),(728,731),(729,732),(730,733),(731,734),(732,736),(733,738),(734,739),(735,740),(736,741),(737,742),(738,744),(739,745),(740,746),(741,747),(742,748),(743,749),(744,750),(745,751),(746,752),(747,753),(748,754),(749,756),(750,757),(751,758),(753,759),(754,762),(755,763),(756,764),(757,765),(759,766),(760,768),(761,769),(762,770),(763,771),(764,772),(765,773),(766,775),(767,776),(768,778),(769,779),(770,780),(771,781),(772,782),(773,783),(774,785),(775,786),(776,789),(777,790),(778,791),(779,792),(780,793),(781,794),(783,795),(784,797),(785,798),(786,799),(787,800),(790,801),(791,802),(793,803),(794,804),(795,806),(796,807),(797,809),(798,810),(799,811),(800,812),(801,813),(803,814),(805,815),(806,816),(808,817),(809,818),(810,819),(811,821),(812,822),(813,823),(814,824),(815,825),(816,826),(817,827),(818,828),(819,830),(820,831),(821,832),(822,833),(823,834),(825,835),(826,836),(827,838),(828,839),(832,840),(835,841),(837,842),(839,843),(843,844),(845,845),(846,846),(847,847),(848,848),(852,849),(855,850),(857,851),(859,852),(860,853),(861,857),(863,860),(864,861),(866,862),(868,863),(870,864),(872,867),(873,868),(875,869),(877,870),(879,871),(881,872),(883,875),(885,876),(886,877),(887,878),(889,879),(890,881),(891,882),(892,883),(893,885),(894,886),(895,887),(896,889),(897,890),(898,891),(899,893),(900,894),(902,895),(903,897),(904,898),(905,899),(906,900),(908,901),(909,903),(911,904),(912,906),(913,909),(914,912),(915,913),(916,914),(917,915),(918,916),(919,917),(920,918),(921,919),(922,920),(923,921),(925,922),(927,925),(928,926),(929,927),(931,928),(932,931),(933,932),(934,933),(935,934),(936,935),(939,936),(940,937),(941,939),(942,940),(943,941),(944,942),(945,944),(946,945),(947,946),(948,947),(949,948),(950,952),(951,953),(952,954),(953,955),(954,956),(955,957),(957,959),(958,960),(959,962),(961,963),(963,964),(964,965),(965,966),(966,967),(967,968),(968,972),(969,973),(970,974),(971,975),(972,976),(973,977),(974,978),(975,979),(977,981),(978,982),(979,984),(980,985),(981,987),(983,988),(984,989),(985,993),(986,994),(987,995),(988,996),(989,997),(990,998),(991,1000),(992,1001),(993,1002),(994,1004),(997,1005),(1000,1006),(1003,1007),(1006,1008),(1009,1009),(1012,1010),(1015,1011),(1018,1012),(1021,1013),(1024,1014),(1027,1015),(1030,1016),(1033,1017),(1036,1018),(1039,1019),(1042,1020),(1045,1021),(1048,1022),(1049,1023),(1050,1024),(1051,1025),(1052,1026),(1053,1027),(1054,1028),(1055,1030),(1056,1031),(1057,1035),(1058,1036),(1060,1037),(1064,1038),(1068,1039),(1072,1040),(1076,1041),(1080,1042),(1084,1043),(1085,1044),(1087,1045),(1091,1046),(1095,1047),(1099,1048),(1103,1049),(1107,1050),(1111,1051),(1115,1052),(1119,1053),(1123,1054),(1127,1055),(1131,1057),(1132,1058),(1134,1061),(1135,1062),(1136,1063),(1137,1064),(1138,1065),(1139,1066),(1140,1067),(1141,1068),(1142,1069),(1143,1071),(1145,1076),(1146,1077),(1148,1078),(1150,1079),(1152,1080),(1154,1083),(1155,1084),(1157,1085),(1159,1086),(1161,1089),(1163,1090),(1164,1091),(1165,1092),(1166,1093),(1167,1094),(1169,1095),(1171,1096),(1173,1097),(1175,1098),(1177,1099),(1178,1101),(1179,1102),(1180,1103),(1181,1104),(1182,1106),(1184,1107),(1186,1108),(1188,1109),(1190,1112),(1192,1113),(1193,1114),(1194,1115),(1195,1116),(1196,1117),(1197,1118),(1199,1122),(1200,1123),(1204,1124),(1208,1125),(1212,1126),(1216,1127),(1219,1128),(1221,1131),(1222,1132),(1224,1133),(1226,1134),(1228,1135),(1230,1136),(1233,1137),(1235,1141),(1236,1142),(1237,1143),(1238,1144),(1240,1145),(1241,1147),(1243,1150),(1244,1151),(1245,1152),(1246,1153),(1248,1154),(1249,1156),(1251,1159),(1253,1160),(1254,1161),(1255,1162),(1256,1163),(1257,1164),(1258,1165),(1260,1168),(1261,1169),(1262,1170),(1263,1171),(1265,1172),(1266,1174),(1268,1177),(1269,1178),(1270,1179),(1272,1180),(1274,1183),(1275,1184),(1276,1185),(1278,1186),(1279,1187),(1281,1188),(1282,1189),(1284,1190),(1286,1193),(1287,1194),(1288,1195),(1290,1196),(1291,1197),(1293,1198),(1295,1201),(1297,1202),(1298,1203),(1299,1204),(1300,1205),(1303,1206),(1304,1207),(1305,1208),(1306,1209),(1307,1210),(1308,1211),(1309,1212),(1310,1213),(1311,1214),(1312,1215),(1315,1216),(1316,1217),(1317,1218),(1319,1219),(1320,1221),(1321,1222),(1322,1223),(1324,1224),(1326,1225),(1327,1227),(1328,1228),(1329,1229),(1330,1230),(1331,1231),(1334,1232),(1335,1234),(1337,1235),(1338,1236),(1339,1237),(1340,1239),(1341,1241),(1342,1242),(1343,1243),(1344,1244),(1345,1246),(1352,1247),(1359,1248),(1360,1249),(1365,1251),(1366,1252),(1368,1253),(1372,1255),(1373,1256),(1374,1257),(1375,1258),(1378,1260),(1379,1261),(1381,1262),(1382,1263),(1383,1264),(1385,1265),(1386,1266),(1387,1267),(1388,1268),(1389,1270),(1390,1271),(1391,1272),(1393,1273),(1394,1274),(1395,1275),(1396,1276),(1397,1279),(1398,1280),(1399,1283),(1400,1284),(1401,1286),(1402,1287),(1403,1288),(1404,1289),(1405,1291),(1406,1292),(1407,1300),(1408,1301),(1409,1302),(1410,1303),(1411,1304),(1412,1305),(1414,1306),(1415,1307),(1417,1309),(1419,1312),(1420,1313),(1421,1314),(1422,1315),(1423,1316),(1424,1317),(1427,1318),(1428,1320),(1429,1321),(1430,1322),(1431,1323),(1433,1324),(1434,1325),(1435,1326),(1436,1327),(1437,1328),(1439,1329),(1441,1330),(1443,1331),(1445,1333),(1447,1336),(1448,1338),(1449,1339),(1450,1340),(1451,1342),(1452,1343),(1453,1344),(1454,1346),(1455,1347),(1457,1350),(1458,1351),(1459,1352),(1460,1353),(1462,1354),(1463,1356),(1465,1359),(1467,1360),(1468,1361),(1469,1362),(1470,1363),(1471,1364),(1472,1365),(1473,1366),(1474,1367),(1475,1368),(1476,1369),(1477,1370),(1478,1371),(1480,1373),(1481,1374),(1482,1375),(1483,1376),(1484,1378),(1485,1379),(1486,1381),(1487,1383),(1488,1384),(1489,1385),(1490,1386),(1491,1387),(1492,1388),(1493,1389),(1494,1390),(1495,1391),(1496,1392),(1497,1393),(1499,1396),(1500,1397),(1502,1398),(1504,1399),(1506,1400),(1508,1401),(1510,1402),(1512,1403),(1513,1404),(1514,1405),(1516,1406),(1517,1408),(1519,1411),(1520,1412),(1521,1413),(1523,1414),(1524,1415),(1526,1416),(1527,1417),(1529,1418),(1531,1421),(1532,1422),(1534,1423),(1536,1424),(1538,1425),(1540,1426),(1542,1427),(1544,1428),(1546,1429),(1548,1430),(1550,1431),(1552,1432),(1554,1433),(1556,1434),(1558,1435),(1560,1436),(1562,1437),(1564,1442),(1566,1443),(1567,1444),(1568,1445),(1571,1446),(1572,1447),(1573,1448),(1574,1449),(1575,1450),(1576,1451),(1577,1452),(1578,1453),(1579,1454),(1580,1456),(1581,1457),(1582,1458),(1583,1459),(1584,1460),(1585,1461),(1586,1462),(1587,1463),(1588,1464),(1589,1465),(1590,1466),(1591,1468),(1592,1469),(1593,1470),(1594,1471),(1595,1472),(1596,1473),(1597,1474),(1598,1475),(1599,1476),(1600,1477),(1601,1478),(1602,1479),(1603,1480),(1604,1481),(1605,1482),(1606,1483),(1607,1484),(1608,1485),(1609,1486),(1611,1487),(1612,1488),(1614,1490),(1615,1491),(1616,1492),(1617,1493),(1618,1495),(1619,1496),(1620,1497),(1621,1498),(1622,1499),(1623,1500),(1624,1501),(1625,1503),(1626,1504),(1627,1505),(1628,1506),(1629,1507),(1630,1508),(1631,1510),(1632,1511),(1633,1512),(1634,1515),(1635,1516),(1636,1517),(1637,1518),(1638,1519),(1639,1520),(1640,1521),(1641,1522),(1642,1523),(1643,1524),(1644,1525),(1645,1526),(1646,1527),(1647,1528),(1649,1529),(1650,1530),(1651,1531),(1652,1532),(1653,1533),(1654,1534),(1655,1535),(1656,1536),(1657,1537),(1660,1538),(1661,1541),(1662,1542),(1663,1543),(1664,1544),(1667,1545),(1668,1548),(1669,1549),(1670,1550),(1671,1551),(1672,1552),(1673,1553),(1674,1554),(1675,1556),(1676,1557),(1677,1558),(1678,1559),(1679,1561),(1680,1562),(1681,1563),(1682,1564),(1683,1565),(1684,1567),(1686,1569),(1687,1570),(1688,1571),(1689,1572),(1690,1573),(1691,1574),(1692,1575),(1693,1576),(1694,1577),(1695,1578),(1696,1579),(1697,1580),(1698,1581),(1699,1582),(1700,1583),(1701,1584),(1702,1585),(1703,1586),(1704,1588),(1705,1589),(1706,1590),(1707,1591),(1709,1593),(1710,1595),(1711,1596),(1712,1597),(1713,1598),(1716,1599),(1717,1600),(1718,1602),(1719,1603),(1722,1604),(1723,1606),(1724,1607),(1725,1608),(1726,1609),(1727,1610),(1728,1611),(1729,1612),(1730,1613),(1731,1614),(1732,1615),(1733,1619),(1734,1620),(1735,1621),(1736,1622),(1737,1623),(1738,1624),(1739,1625),(1740,1626),(1741,1627),(1742,1628),(1743,1629),(1744,1630),(1747,1631),(1749,1632),(1750,1633),(1751,1634),(1753,1635),(1754,1636),(1755,1637),(1757,1638),(1758,1639),(1761,1640),(1762,1641),(1765,1642),(1767,1644),(1769,1645),(1770,1646),(1771,1647),(1772,1648),(1775,1649),(1776,1650),(1779,1651),(1780,1653),(1781,1654),(1782,1655),(1783,1656),(1784,1657),(1785,1658),(1786,1659),(1787,1663),(1788,1664),(1789,1665),(1790,1666),(1791,1667),(1792,1668),(1793,1669),(1794,1670),(1795,1671),(1796,1672),(1797,1673),(1798,1674),(1799,1676),(1800,1677),(1801,1678),(1802,1679),(1803,1680),(1804,1681),(1805,1682),(1807,1683),(1808,1684),(1810,1685),(1813,1686),(1815,1687),(1816,1688),(1817,1689),(1818,1690),(1819,1691),(1820,1692),(1821,1693),(1822,1694),(1823,1696),(1824,1697),(1825,1698),(1826,1699),(1827,1700),(1829,1701),(1830,1702),(1832,1704),(1833,1705),(1834,1706),(1835,1707),(1836,1709),(1837,1710),(1838,1712),(1839,1713),(1840,1714),(1841,1715),(1842,1716),(1843,1717),(1844,1721),(1845,1722),(1846,1723),(1847,1724),(1848,1725),(1852,1727),(1853,1729),(1854,1730),(1855,1731),(1856,1732),(1857,1733),(1858,1734),(1859,1735),(1861,1736),(1864,1737),(1865,1738),(1866,1739),(1867,1740),(1868,1743),(1869,1744),(1870,1745),(1871,1746),(1872,1747),(1873,1748),(1875,1751),(1877,1752),(1878,1753),(1879,1754),(1880,1755),(1881,1756),(1882,1757),(1883,1758),(1884,1759),(1885,1760),(1886,1761),(1887,1762),(1888,1763),(1889,1764),(1890,1765),(1895,1766),(1896,1767),(1899,1768),(1901,1770),(1902,1771),(1903,1772),(1904,1773),(1905,1774),(1906,1775),(1907,1776),(1908,1777),(1909,1778),(1910,1779),(1911,1780),(1912,1781),(1914,1784),(1915,1785),(1916,1786),(1917,1787),(1918,1788),(1919,1789),(1920,1791),(1921,1792),(1922,1793),(1923,1794),(1924,1795),(1925,1796),(1926,1797),(1927,1798),(1928,1799),(1929,1801),(1930,1802),(1931,1803),(1932,1804),(1933,1805),(1934,1806),(1935,1807),(1936,1808),(1937,1809),(1942,1810),(1943,1811),(1944,1812),(1945,1813),(1946,1814),(1947,1815),(1948,1816),(1949,1817),(1950,1818),(1951,1819),(1953,1820),(1954,1821),(1955,1822),(1957,1824),(1958,1825),(1959,1827),(1960,1828),(1961,1829),(1962,1830),(1963,1831),(1964,1832),(1965,1834),(1966,1835),(1968,1836),(1972,1837),(1973,1838),(1979,1839),(1983,1840),(1984,1841),(1987,1842),(1991,1843),(1992,1844),(1999,1845),(2003,1846),(2004,1847),(2008,1848),(2012,1849),(2013,1850),(2017,1851),(2022,1853),(2023,1854),(2027,1856),(2028,1857),(2029,1858),(2030,1860),(2031,1861),(2032,1862),(2033,1863),(2034,1865),(2035,1866),(2036,1867),(2037,1868),(2038,1869),(2039,1870),(2040,1871),(2041,1872),(2042,1873),(2043,1874),(2044,1875),(2045,1876),(2046,1877),(2048,1878),(2049,1879),(2050,1880),(2051,1881),(2052,1882),(2054,1883),(2055,1884),(2056,1885),(2057,1886),(2058,1888),(2059,1889),(2060,1890),(2061,1891),(2062,1892),(2063,1893),(2064,1894),(2065,1895),(2066,1897),(2067,1898),(2068,1899),(2069,1900),(2070,1901),(2071,1902),(2072,1904),(2073,1905),(2074,1906),(2075,1908),(2076,1909),(2077,1910),(2078,1911),(2079,1912),(2080,1913),(2081,1914),(2082,1915),(2087,1916),(2088,1917),(2089,1918),(2094,1919),(2096,1921),(2098,1922),(2099,1924),(2100,1925),(2101,1926),(2102,1927),(2103,1928),(2104,1929),(2105,1931),(2106,1932),(2107,1933),(2108,1935),(2109,1936),(2110,1937),(2111,1938),(2112,1939),(2113,1940),(2114,1941),(2115,1942),(2116,1943),(2117,1944),(2118,1945),(2119,1946),(2120,1947),(2121,1948),(2122,1949),(2123,1950),(2124,1952),(2125,1953),(2126,1954),(2127,1955),(2128,1956),(2129,1957),(2130,1958),(2131,1959),(2136,1960),(2138,1962),(2140,1963),(2141,1965),(2142,1966),(2143,1967),(2144,1968),(2145,1969),(2146,1970),(2147,1972),(2148,1973),(2149,1974),(2150,1975),(2151,1976),(2152,1977),(2153,1978),(2154,1979),(2157,1980),(2158,1981),(2159,1982),(2160,1983),(2161,1984),(2162,1985),(2163,1986),(2164,1988),(2165,1989),(2166,1990),(2167,1991),(2168,1992),(2169,1993),(2170,1994),(2171,1995),(2172,1996),(2173,1997),(2174,1998),(2175,1999),(2176,2000),(2177,2001),(2180,2002),(2181,2003),(2185,2004),(2186,2005),(2187,2006),(2188,2007),(2189,2008),(2190,2009),(2191,2010),(2193,2011),(2194,2012),(2197,2013),(2198,2014),(2201,2016),(2202,2017),(2203,2018),(2204,2019),(2205,2020),(2208,2021),(2209,2022),(2210,2024),(2211,2025),(2212,2026),(2213,2027),(2214,2028),(2215,2029),(2216,2030),(2217,2032),(2219,2035),(2221,2036),(2222,2037),(2223,2038),(2224,2039),(2225,2040),(2226,2041),(2227,2042),(2228,2043),(2229,2044),(2230,2045),(2231,2046),(2232,2047),(2233,2048),(2234,2049),(2235,2050),(2236,2051),(2237,2052),(2240,2053),(2243,2054),(2244,2055),(2245,2056),(2246,2057),(2250,2058),(2251,2059),(2252,2060),(2255,2061),(2256,2062),(2262,2063),(2263,2064),(2265,2065),(2271,2066),(2272,2067),(2273,2068),(2275,2069),(2277,2071),(2278,2072),(2284,2073),(2285,2074),(2287,2075),(2293,2076),(2294,2077),(2295,2078),(2296,2080),(2297,2081),(2298,2082),(2299,2083),(2300,2084),(2301,2085),(2302,2087),(2303,2088),(2304,2089),(2305,2090),(2306,2091),(2307,2092),(2309,2095),(2311,2096),(2312,2097),(2313,2098),(2314,2099),(2315,2100),(2316,2101),(2317,2102),(2318,2103),(2319,2104),(2320,2105),(2321,2106),(2322,2107),(2323,2108),(2324,2109),(2325,2110),(2326,2111),(2327,2112),(2328,2113),(2329,2114),(2331,2115),(2335,2116),(2336,2117),(2337,2118),(2338,2119),(2339,2120),(2340,2121),(2341,2122),(2342,2123),(2344,2125),(2345,2126),(2348,2127),(2351,2128),(2352,2129),(2355,2130),(2356,2131),(2360,2132),(2361,2133),(2362,2134),(2363,2135),(2364,2136),(2365,2137),(2366,2138),(2367,2141),(2368,2142),(2369,2143),(2370,2144),(2371,2145),(2372,2146),(2374,2149),(2376,2150),(2377,2151),(2378,2152),(2379,2153),(2380,2154),(2381,2155),(2382,2156),(2383,2157),(2384,2158),(2385,2159),(2386,2160),(2387,2161),(2388,2162),(2389,2163),(2392,2164),(2393,2165),(2394,2166),(2395,2167),(2397,2168),(2398,2169),(2399,2170),(2401,2172),(2402,2173),(2405,2174),(2406,2175),(2409,2176),(2410,2177),(2411,2178),(2415,2179),(2416,2181),(2417,2182),(2418,2183),(2419,2184),(2420,2185),(2421,2187),(2422,2188),(2423,2189),(2424,2190),(2425,2191),(2426,2192),(2428,2195),(2430,2196),(2431,2197),(2432,2198),(2433,2199),(2434,2200),(2435,2201),(2436,2202),(2437,2203),(2438,2204),(2439,2205),(2440,2206),(2441,2207),(2442,2208),(2443,2209),(2444,2210),(2445,2212),(2446,2213),(2447,2214),(2449,2215),(2451,2216),(2454,2217),(2455,2218),(2456,2219),(2457,2220),(2458,2221),(2459,2222),(2460,2223),(2461,2224),(2462,2226),(2463,2227),(2464,2228),(2465,2229),(2466,2230),(2468,2231),(2470,2234),(2472,2235),(2473,2236),(2474,2237),(2475,2238),(2476,2239),(2477,2240),(2478,2241),(2479,2242),(2480,2243),(2481,2244),(2482,2245),(2483,2246),(2484,2247),(2485,2248),(2486,2249),(2487,2251),(2488,2252),(2489,2253),(2492,2254),(2493,2255),(2494,2256),(2495,2257),(2496,2258),(2497,2259),(2498,2260),(2499,2261),(2500,2263),(2501,2264),(2502,2265),(2503,2266),(2504,2267),(2506,2268),(2508,2271),(2510,2272),(2511,2273),(2512,2274),(2513,2275),(2514,2276),(2515,2277),(2516,2278),(2517,2279),(2518,2280),(2519,2281),(2520,2282),(2521,2283),(2522,2284),(2523,2285),(2524,2286),(2530,2287),(2531,2288),(2532,2289),(2538,2290),(2539,2291),(2540,2292),(2541,2293),(2542,2294),(2543,2295),(2544,2296),(2545,2297),(2546,2299),(2547,2300),(2548,2301),(2549,2302),(2550,2303),(2551,2304),(2553,2307),(2555,2308),(2556,2309),(2557,2310),(2558,2311),(2559,2312),(2560,2313),(2561,2314),(2562,2315),(2563,2316),(2564,2317),(2565,2318),(2566,2319),(2567,2320),(2568,2321),(2569,2322),(2575,2323),(2576,2324),(2577,2325),(2583,2326),(2584,2327),(2585,2328),(2586,2329),(2587,2330),(2588,2331),(2589,2332),(2590,2333),(2591,2335),(2592,2336),(2593,2337),(2594,2338),(2595,2339),(2596,2340),(2598,2343),(2600,2344),(2601,2345),(2602,2346),(2603,2347),(2604,2348),(2605,2349),(2606,2350),(2607,2351),(2608,2352),(2609,2353),(2610,2354),(2611,2355),(2612,2356),(2613,2357),(2614,2358),(2620,2359),(2621,2360),(2622,2361),(2628,2362),(2629,2363),(2630,2364),(2631,2365),(2632,2366),(2633,2367),(2634,2368),(2635,2369),(2636,2371),(2637,2372),(2638,2373),(2639,2374),(2640,2375),(2641,2376),(2643,2379),(2645,2380),(2646,2381),(2647,2382),(2648,2383),(2649,2384),(2650,2385),(2651,2386),(2652,2387),(2653,2388),(2654,2389),(2655,2390),(2656,2391),(2657,2392),(2658,2393),(2659,2394),(2660,2395),(2661,2396),(2662,2397),(2663,2398),(2664,2399),(2665,2400),(2666,2401),(2667,2402),(2668,2403),(2669,2404),(2670,2406),(2671,2407),(2672,2408),(2673,2409),(2674,2410),(2675,2411),(2677,2414),(2679,2415),(2680,2416),(2681,2417),(2682,2418),(2683,2419),(2684,2420),(2685,2421),(2686,2422),(2687,2423),(2688,2424),(2689,2425),(2690,2426),(2691,2427),(2692,2428),(2693,2429),(2694,2430),(2695,2431),(2696,2432),(2697,2433),(2698,2434),(2699,2435),(2700,2436),(2701,2437),(2702,2438),(2703,2439),(2704,2441),(2705,2442),(2706,2443),(2707,2444),(2708,2445),(2709,2446),(2711,2449),(2713,2450),(2714,2451),(2715,2452),(2716,2453),(2717,2454),(2718,2455),(2719,2456),(2720,2457),(2721,2458),(2722,2459),(2723,2460),(2724,2461),(2725,2462),(2726,2463),(2727,2464),(2728,2465),(2729,2466),(2730,2467),(2731,2468),(2732,2469),(2733,2470),(2734,2471),(2735,2472),(2736,2473),(2737,2474),(2738,2475),(2739,2476),(2740,2477),(2741,2478),(2742,2479),(2743,2480),(2744,2481),(2745,2482),(2746,2483),(2747,2485),(2748,2486),(2749,2487),(2750,2488),(2751,2489),(2752,2490),(2754,2493),(2756,2494),(2757,2495),(2758,2496),(2759,2497),(2760,2498),(2761,2499),(2762,2500),(2763,2501),(2764,2502),(2765,2503),(2766,2504),(2767,2505),(2768,2506),(2769,2507),(2770,2508),(2771,2509),(2772,2510),(2773,2511),(2774,2512),(2775,2513),(2776,2514),(2777,2515),(2778,2516),(2779,2517),(2780,2519),(2781,2520),(2782,2521),(2783,2522),(2784,2523),(2785,2525),(2786,2526),(2787,2527),(2788,2528),(2789,2529),(2790,2530),(2791,2533),(2792,2534),(2793,2535),(2794,2536),(2795,2537),(2796,2538),(2797,2539),(2798,2540),(2799,2541),(2800,2543),(2802,2544),(2803,2545),(2804,2546),(2805,2547),(2806,2548),(2807,2549),(2808,2550),(2809,2551),(2810,2552),(2811,2553),(2812,2554),(2813,2555),(2814,2556),(2820,2557),(2821,2558),(2822,2559),(2825,2560),(2828,2561),(2830,2562),(2831,2563),(2834,2564),(2837,2565),(2839,2566),(2840,2567),(2843,2568),(2846,2569),(2848,2570),(2849,2571),(2852,2572),(2858,2573),(2860,2574),(2861,2575),(2867,2576),(2868,2577),(2869,2578),(2871,2579),(2877,2581),(2882,2584),(2883,2585),(2885,2586),(2891,2588),(2895,2591),(2897,2593),(2898,2594),(2899,2595),(2900,2596),(2901,2597),(2902,2598),(2903,2599),(2904,2600),(2906,2601),(2907,2602),(2908,2603),(2909,2604),(2912,2605),(2913,2606),(2918,2608),(2919,2610),(2920,2611),(2923,2612),(2926,2613),(2928,2614),(2929,2615),(2932,2616),(2935,2617),(2937,2618),(2938,2619),(2941,2620),(2944,2621),(2946,2622),(2947,2623),(2950,2624),(2956,2625),(2958,2626),(2959,2627),(2965,2628),(2966,2629),(2967,2630),(2969,2631),(2975,2633),(2979,2636),(2980,2637),(2982,2638),(2988,2640),(2991,2643),(2992,2645),(2993,2646),(2994,2647),(2995,2648),(2996,2649),(2997,2650),(2998,2651),(2999,2655),(3000,2656),(3001,2657),(3002,2658),(3003,2659),(3004,2660),(3006,2661),(3008,2662),(3009,2664),(3011,2665),(3012,2666),(3013,2667),(3014,2668),(3015,2669),(3016,2670),(3017,2671),(3018,2672),(3019,2673),(3020,2674),(3021,2675),(3023,2676),(3024,2677),(3026,2678),(3027,2679),(3028,2680),(3029,2681),(3030,2682),(3031,2683),(3032,2684),(3033,2689),(3034,2690),(3035,2691),(3036,2692),(3037,2693),(3038,2695),(3040,2698),(3041,2699),(3043,2703),(3045,2704),(3046,2705),(3047,2706),(3048,2707),(3049,2708),(3050,2709),(3051,2710),(3052,2711),(3053,2712),(3054,2713),(3055,2714),(3056,2715),(3061,2716),(3062,2717),(3064,2718),(3065,2720),(3066,2721),(3067,2722),(3068,2723),(3069,2724),(3070,2726),(3071,2727),(3072,2728),(3073,2729),(3074,2730),(3075,2731),(3076,2734),(3077,2735),(3078,2736),(3079,2737),(3080,2738),(3081,2739),(3082,2740),(3083,2741),(3085,2742),(3086,2743),(3087,2744),(3088,2745),(3090,2746),(3093,2747),(3095,2749),(3098,2750),(3099,2752),(3100,2757),(3101,2758),(3102,2759),(3103,2760),(3104,2761),(3105,2762),(3106,2763),(3107,2764),(3108,2765),(3109,2767),(3110,2768),(3111,2769),(3112,2770),(3114,2771),(3115,2772),(3116,2773),(3117,2774),(3118,2775),(3123,2776),(3124,2777),(3127,2778),(3128,2779),(3132,2781),(3134,2784),(3135,2785),(3144,2786),(3146,2788),(3147,2789),(3156,2790),(3158,2792),(3159,2793),(3168,2794),(3170,2796),(3171,2797),(3175,2798),(3181,2799),(3183,2801),(3184,2802),(3191,2804),(3192,2805),(3201,2806),(3204,2809),(3213,2810),(3215,2812),(3216,2816),(3217,2817),(3218,2818),(3219,2819),(3220,2820),(3221,2821),(3223,2822),(3225,2823),(3226,2825),(3228,2826),(3229,2827),(3230,2828),(3231,2829),(3232,2830),(3233,2831),(3234,2832),(3235,2833),(3236,2834),(3237,2835),(3238,2836),(3239,2837),(3240,2838),(3241,2839),(3242,2840),(3243,2841),(3245,2843),(3246,2844),(3247,2845),(3248,2846),(3249,2847),(3250,2849),(3251,2854),(3252,2855),(3253,2856),(3254,2857),(3255,2858),(3256,2861),(3257,2862),(3259,2866),(3261,2867),(3262,2868),(3263,2869),(3264,2870),(3265,2871),(3270,2872),(3272,2873),(3273,2874),(3274,2875),(3275,2876),(3276,2877),(3277,2878),(3279,2879),(3280,2880),(3281,2881),(3282,2882),(3283,2884),(3284,2885),(3285,2886),(3286,2887),(3287,2888),(3288,2889),(3289,2890),(3290,2891),(3293,2892),(3294,2893),(3295,2894),(3296,2895),(3297,2896),(3299,2898),(3300,2900),(3301,2901),(3302,2902),(3303,2903),(3304,2904),(3305,2905),(3306,2906),(3307,2907),(3308,2908),(3309,2909),(3314,2910),(3315,2911),(3316,2912),(3317,2913),(3318,2914),(3320,2916),(3321,2918),(3323,2920),(3324,2921),(3325,2922),(3326,2923),(3327,2924),(3328,2925),(3330,2927),(3331,2929),(3332,2931),(3333,2932),(3334,2933),(3335,2934),(3336,2935),(3337,2936),(3338,2937),(3339,2938),(3340,2939),(3341,2940),(3342,2941),(3343,2942),(3344,2943),(3345,2944),(3346,2945),(3347,2946),(3348,2947),(3349,2948),(3350,2949),(3351,2950),(3352,2951),(3353,2952),(3355,2954),(3356,2955),(3357,2956),(3359,2959),(3360,2960),(3361,2962),(3362,2963),(3365,2964),(3366,2966),(3368,2969),(3370,2970),(3371,2971),(3372,2972),(3373,2973),(3374,2974),(3377,2975),(3380,2976),(3381,2977),(3382,2979),(3383,2980),(3384,2981),(3385,2982),(3386,2984),(3387,2985),(3389,2988),(3391,2989),(3393,2990),(3395,2991),(3396,2992),(3397,2993),(3398,2994),(3399,2995),(3402,2996),(3403,2997),(3404,2998),(3406,2999),(3407,3001),(3408,3002),(3409,3003),(3411,3004),(3413,3005),(3414,3007),(3415,3008),(3416,3009),(3417,3010),(3418,3011),(3421,3012),(3422,3014),(3424,3015),(3425,3017),(3429,3018),(3433,3019),(3434,3020),(3435,3021),(3436,3022),(3437,3024),(3438,3025),(3439,3026),(3440,3027),(3442,3028),(3443,3030),(3444,3032),(3446,3035),(3447,3036),(3448,3037),(3449,3038),(3450,3039),(3451,3040),(3452,3041),(3453,3042),(3457,3044),(3458,3045),(3461,3046),(3463,3047),(3464,3049),(3465,3050),(3467,3051),(3468,3052),(3472,3054),(3474,3055),(3475,3057),(3477,3058),(3479,3059),(3480,3061),(3481,3063),(3483,3064),(3484,3065),(3485,3066),(3486,3067),(3487,3068),(3488,3069),(3492,3071),(3493,3072),(3496,3073),(3498,3074),(3499,3076),(3500,3077),(3502,3078),(3503,3079),(3507,3081),(3509,3082),(3510,3084),(3512,3085),(3514,3086),(3516,3087),(3518,3088),(3519,3090),(3521,3093),(3523,3094),(3524,3095),(3525,3096),(3526,3097),(3527,3098),(3528,3099),(3531,3100),(3532,3101),(3536,3103),(3537,3104),(3540,3105),(3542,3106),(3543,3108),(3544,3109),(3546,3110),(3547,3111),(3551,3113),(3553,3114),(3556,3116),(3557,3118),(3561,3120),(3562,3121),(3563,3122),(3567,3123),(3568,3124),(3569,3125),(3570,3126),(3572,3127),(3573,3128),(3574,3129),(3576,3130),(3577,3131),(3578,3132),(3579,3133),(3581,3134),(3583,3137),(3585,3139),(3586,3140),(3587,3141),(3589,3142),(3590,3143),(3591,3144),(3592,3145),(3593,3146),(3595,3147),(3596,3148),(3598,3149),(3599,3150),(3600,3151),(3601,3152),(3602,3153),(3604,3154),(3606,3155),(3608,3156),(3610,3159),(3613,3161),(3616,3163),(3618,3166),(3620,3167),(3621,3168),(3622,3169),(3623,3170),(3624,3171),(3625,3172),(3626,3173),(3629,3174),(3630,3175),(3634,3177),(3635,3178),(3638,3179),(3640,3180),(3641,3182),(3642,3183),(3644,3184),(3645,3185),(3649,3187),(3651,3188),(3652,3190),(3658,3191),(3664,3192),(3668,3193),(3669,3194),(3670,3195),(3672,3196),(3673,3197),(3674,3198),(3675,3199),(3676,3200),(3678,3201),(3679,3202),(3680,3203),(3681,3204),(3682,3206),(3683,3207),(3684,3209),(3685,3215),(3686,3216),(3687,3217),(3688,3218),(3689,3220),(3690,3221),(3691,3222),(3692,3223),(3693,3224),(3694,3225),(3696,3226),(3697,3228),(3698,3229),(3699,3230),(3700,3231),(3701,3232),(3702,3233),(3704,3234),(3705,3235),(3707,3236),(3708,3237),(3710,3238),(3711,3240),(3714,3241),(3715,3243),(3717,3246),(3718,3248),(3721,3249),(3722,3251),(3723,3253),(3725,3256),(3726,3257),(3727,3258),(3728,3259),(3729,3260),(3730,3261),(3731,3262),(3732,3263),(3734,3265),(3736,3269),(3738,3270),(3739,3271),(3740,3272),(3743,3273),(3746,3274),(3747,3276),(3748,3277),(3749,3278),(3750,3279),(3751,3280),(3752,3281),(3753,3282),(3754,3283),(3755,3284),(3756,3285),(3758,3286),(3759,3287),(3760,3288),(3761,3289),(3762,3290),(3763,3291),(3764,3292),(3765,3293),(3766,3294),(3767,3295),(3768,3296),(3769,3297),(3770,3298),(3771,3299),(3772,3300),(3773,3301),(3774,3302),(3775,3303),(3777,3304),(3778,3305),(3779,3306),(3780,3307),(3782,3309),(3783,3310),(3785,3311),(3786,3312),(3787,3313),(3788,3314),(3789,3317),(3790,3320),(3791,3321),(3792,3322),(3793,3323),(3794,3324),(3795,3325),(3796,3326),(3797,3327),(3798,3328),(3799,3329),(3801,3330),(3802,3331),(3803,3332),(3805,3333),(3806,3334),(3807,3335),(3808,3336),(3809,3337),(3810,3338),(3811,3339),(3812,3342),(3813,3343),(3814,3344),(3815,3345),(3816,3346),(3817,3349),(3818,3350),(3821,3351),(3824,3352),(3826,3353),(3827,3354),(3828,3355),(3831,3356),(3832,3357),(3833,3358),(3834,3359),(3835,3360),(3838,3362),(3840,3364),(3842,3365),(3843,3366),(3847,3367),(3850,3368),(3851,3369),(3854,3370),(3859,3371),(3860,3373),(3864,3374),(3868,3375),(3872,3376),(3875,3377),(3876,3378),(3879,3379),(3884,3380),(3885,3382),(3889,3383),(3890,3384),(3891,3385),(3892,3386),(3896,3387),(3897,3388),(3898,3389),(3900,3390),(3901,3391),(3902,3392),(3906,3393),(3907,3394),(3908,3395),(3912,3396),(3916,3397),(3921,3398),(3923,3399),(3924,3401),(3928,3402),(3929,3403),(3930,3404),(3932,3405),(3934,3406),(3935,3407),(3937,3408),(3939,3411),(3940,3412),(3942,3413),(3943,3414),(3944,3415),(3945,3416),(3946,3417),(3947,3418),(3948,3419),(3951,3420),(3953,3422),(3956,3423),(3957,3424),(3958,3425),(3961,3426),(3962,3428),(3964,3429),(3965,3430),(3967,3431),(3968,3432),(3969,3433),(3970,3434),(3971,3435),(3972,3436),(3973,3437),(3974,3438),(3975,3440),(3978,3441),(3981,3442),(3983,3444),(3984,3445),(3985,3446),(3986,3447),(3987,3448),(3988,3449),(3989,3450),(3990,3451),(3991,3452),(3993,3454),(3994,3457),(3995,3458),(3996,3459),(3997,3460),(3998,3461),(3999,3462),(4000,3463),(4001,3465),(4002,3468),(4003,3469),(4004,3470),(4005,3471),(4006,3472),(4007,3473),(4008,3475),(4009,3477),(4010,3480),(4011,3481),(4012,3482),(4013,3483),(4014,3484),(4015,3485),(4016,3486),(4017,3487),(4018,3488),(4019,3489),(4020,3490),(4022,3491),(4024,3492),(4025,3494),(4026,3496),(4027,3497),(4028,3498),(4029,3499),(4030,3500),(4031,3501),(4035,3502),(4036,3503),(4038,3504),(4039,3505),(4040,3506),(4044,3507),(4045,3508),(4046,3509),(4050,3510),(4051,3511),(4052,3512),(4054,3513),(4055,3515),(4056,3516),(4057,3517),(4058,3518),(4059,3519),(4060,3520),(4061,3521),(4062,3522),(4067,3523),(4069,3524),(4070,3525),(4071,3526),(4072,3527),(4073,3528),(4074,3529),(4075,3530),(4080,3531),(4082,3532),(4083,3533),(4084,3534),(4085,3535),(4086,3536),(4087,3537),(4088,3538),(4091,3539),(4093,3541),(4094,3542),(4096,3543),(4097,3544),(4098,3545),(4099,3546),(4100,3547),(4101,3548),(4102,3549),(4103,3550),(4104,3551),(4105,3552),(4106,3553),(4107,3554),(4110,3555),(4113,3557),(4115,3559),(4116,3560),(4118,3561),(4119,3562),(4120,3563),(4121,3564),(4122,3565),(4123,3567),(4124,3568),(4125,3569),(4126,3570),(4127,3571),(4128,3572),(4129,3573),(4130,3574),(4135,3575),(4137,3576),(4138,3577),(4139,3578),(4140,3579),(4141,3580),(4142,3581),(4143,3582),(4148,3583),(4150,3584),(4152,3586),(4153,3587),(4154,3588),(4155,3589),(4156,3590),(4157,3591),(4160,3592),(4163,3594),(4165,3596),(4166,3597),(4168,3598),(4169,3599),(4170,3600),(4171,3601),(4172,3602),(4173,3603),(4174,3605),(4175,3606),(4176,3607),(4177,3610),(4178,3611),(4179,3612),(4180,3613),(4181,3614),(4182,3615),(4183,3616),(4186,3618),(4187,3619),(4188,3620),(4189,3621),(4190,3622),(4191,3624),(4192,3625),(4193,3628),(4194,3629),(4195,3630),(4196,3631),(4197,3632),(4198,3633),(4200,3634),(4201,3637),(4202,3638),(4203,3639),(4204,3640),(4205,3641),(4206,3642),(4208,3643),(4209,3646),(4210,3647),(4211,3648),(4212,3649),(4213,3650),(4214,3651),(4216,3655),(4217,3656),(4218,3657),(4219,3658),(4220,3659),(4221,3660),(4222,3661),(4223,3662),(4225,3663),(4226,3665),(4227,3666),(4228,3667),(4229,3668),(4230,3669),(4232,3671),(4233,3673),(4234,3675),(4235,3677),(4238,3680),(4240,3681),(4241,3682),(4242,3683),(4243,3684),(4244,3685),(4246,3686),(4248,3687),(4249,3689),(4250,3690),(4251,3691),(4252,3692),(4253,3693),(4254,3694),(4255,3695),(4256,3697),(4257,3698),(4258,3699),(4263,3700),(4265,3701),(4266,3702),(4267,3704),(4268,3705),(4269,3706),(4270,3707),(4271,3708),(4272,3709),(4273,3710),(4274,3711),(4275,3712),(4276,3713),(4278,3714),(4279,3715),(4284,3716),(4285,3717),(4286,3718),(4287,3719),(4288,3720),(4289,3721),(4290,3722),(4291,3724),(4294,3725),(4295,3728),(4296,3731),(4297,3732),(4298,3733),(4299,3734),(4300,3735),(4301,3736),(4302,3737),(4303,3738),(4304,3739),(4305,3740),(4306,3741),(4307,3742),(4308,3743),(4311,3744),(4313,3746),(4314,3748),(4315,3749),(4316,3750),(4317,3751),(4318,3754),(4319,3755),(4320,3756),(4322,3757),(4324,3758),(4325,3759),(4328,3760),(4330,3761),(4331,3762),(4332,3763),(4333,3764),(4334,3765),(4335,3766),(4336,3767),(4337,3768),(4339,3769),(4340,3770),(4341,3771),(4342,3772),(4343,3774),(4345,3775),(4346,3776),(4347,3777),(4348,3778),(4349,3779),(4350,3780),(4352,3781),(4353,3782),(4355,3783),(4356,3785),(4357,3786),(4358,3787),(4359,3788),(4360,3789),(4361,3790),(4362,3791),(4363,3792),(4364,3793),(4365,3794),(4366,3795),(4367,3796),(4368,3797),(4369,3798),(4372,3800),(4374,3803),(4375,3806),(4376,3807),(4377,3808),(4378,3809),(4379,3810),(4380,3811),(4381,3812),(4382,3813),(4384,3814),(4385,3815),(4386,3816),(4388,3817),(4389,3819),(4390,3820),(4391,3821),(4393,3822),(4395,3825),(4396,3826),(4397,3827),(4398,3828),(4400,3829),(4401,3830),(4402,3831),(4403,3832),(4404,3834),(4405,3835),(4406,3836),(4407,3837),(4408,3838),(4412,3839),(4413,3840),(4414,3842),(4415,3843),(4416,3844),(4417,3845),(4418,3846),(4419,3847),(4420,3848),(4421,3849),(4422,3850),(4423,3851),(4426,3852),(4427,3853),(4428,3854),(4429,3855),(4430,3856),(4431,3857),(4432,3858),(4433,3859),(4434,3860),(4435,3861),(4436,3862),(4437,3863),(4439,3865),(4440,3866),(4441,3867),(4442,3868),(4443,3869),(4444,3870),(4445,3871),(4446,3872),(4447,3873),(4448,3874),(4449,3875),(4452,3876),(4453,3877),(4456,3879),(4460,3887),(4461,3888),(4462,3889),(4463,3890),(4464,3891),(4465,3892),(4466,3893),(4467,3894),(4468,3895),(4469,3896),(4470,3897),(4471,3898),(4472,3899),(4473,3900),(4474,3901),(4475,3903),(4476,3904),(4477,3906),(4478,3907),(4479,3909),(4480,3910),(4481,3911),(4483,3913),(4484,3916),(4485,3917),(4486,3918),(4487,3919),(4488,3920),(4489,3921),(4490,3922),(4491,3923),(4492,3924),(4493,3925),(4494,3926),(4495,3927),(4496,3928),(4497,3929),(4498,3930),(4499,3931),(4500,3933),(4501,3934),(4502,3935),(4503,3936),(4504,3938),(4505,3939),(4506,3940),(4507,3941),(4509,3943),(4510,3944),(4511,3945),(4512,3946),(4513,3949),(4514,3950),(4515,3951),(4516,3952),(4517,3954),(4518,3955),(4519,3956),(4520,3957),(4521,3958),(4522,3959),(4523,3960),(4524,3961),(4525,3962),(4526,3963),(4527,3964),(4528,3965),(4529,3966),(4530,3968),(4531,3970),(4532,3971),(4533,3972),(4534,3973),(4535,3974),(4536,3975),(4537,3976),(4538,3977),(4539,3978),(4540,3980),(4541,3981),(4542,3983),(4543,3984),(4544,3986),(4545,3987),(4546,3988),(4547,3989),(4548,3991),(4549,3992),(4550,3993),(4551,3994),(4552,3995),(4553,3996),(4554,3997),(4555,3998),(4556,3999),(4557,4001),(4558,4002),(4559,4003),(4560,4004),(4561,4006),(4562,4007),(4563,4008),(4564,4009),(4565,4010),(4566,4012),(4567,4013),(4568,4014),(4569,4015),(4570,4016),(4571,4018),(4572,4019),(4573,4020),(4574,4021),(4575,4023),(4576,4024),(4577,4026),(4578,4027),(4579,4028),(4580,4029),(4581,4031),(4582,4032),(4583,4033),(4584,4035),(4585,4036),(4586,4038),(4587,4039),(4588,4040),(4589,4041),(4590,4043),(4591,4044),(4592,4045),(4593,4046),(4594,4047),(4595,4048),(4596,4049),(4597,4051),(4598,4052),(4599,4054),(4600,4055),(4601,4056),(4602,4057),(4603,4058),(4604,4059),(4605,4060),(4606,4061),(4607,4062),(4608,4063),(4609,4064),(4610,4065),(4611,4066),(4612,4067),(4613,4068),(4614,4069),(4615,4070),(4616,4071),(4617,4072),(4618,4073),(4619,4075),(4620,4076),(4621,4077),(4622,4078),(4623,4079),(4624,4080),(4625,4081),(4626,4082),(4627,4083),(4629,4085),(4630,4086),(4631,4088),(4632,4089),(4633,4091),(4634,4092),(4635,4095),(4636,4096),(4637,4097),(4638,4098),(4639,4099),(4640,4100),(4641,4101),(4642,4102),(4643,4103),(4644,4104),(4645,4106),(4646,4107),(4647,4108),(4648,4109),(4649,4110),(4650,4111),(4651,4112),(4652,4113),(4653,4115),(4654,4116),(4655,4117),(4656,4118),(4657,4119),(4658,4120),(4659,4121),(4660,4122),(4661,4124),(4662,4125),(4663,4126),(4664,4127),(4665,4128),(4666,4129),(4667,4131),(4668,4132),(4669,4133),(4670,4134),(4671,4135),(4672,4136),(4673,4137),(4674,4138),(4675,4139),(4676,4140),(4677,4141),(4678,4142),(4679,4143),(4680,4144),(4681,4146),(4682,4147),(4683,4148),(4684,4149),(4685,4150),(4686,4151),(4687,4152),(4688,4153),(4689,4154),(4690,4155),(4691,4156),(4692,4158),(4693,4159),(4694,4160),(4695,4161),(4696,4162),(4697,4163),(4698,4164),(4699,4165),(4700,4166),(4701,4167),(4702,4169),(4703,4170),(4704,4171),(4705,4173),(4706,4174),(4707,4176),(4708,4177),(4709,4178),(4710,4180),(4711,4181),(4712,4182),(4713,4183),(4714,4184),(4715,4185),(4716,4186),(4717,4187),(4718,4188),(4719,4189),(4720,4190),(4721,4191),(4722,4192),(4723,4193),(4724,4194),(4725,4195),(4726,4197),(4727,4198),(4728,4199),(4729,4200),(4730,4201),(4731,4202),(4732,4204),(4733,4205),(4734,4206),(4735,4207),(4736,4208),(4737,4209),(4738,4210),(4739,4211),(4740,4212),(4741,4214),(4742,4215),(4743,4216),(4744,4217),(4745,4218),(4746,4219),(4747,4220),(4748,4221),(4749,4222),(4750,4223),(4751,4224),(4752,4225),(4753,4226),(4754,4227),(4755,4228),(4756,4229),(4757,4230),(4758,4231),(4759,4232),(4760,4233),(4761,4234),(4762,4235),(4763,4236),(4764,4237),(4765,4238),(4766,4239),(4767,4240),(4768,4241),(4769,4242),(4770,4243),(4771,4244),(4772,4245),(4773,4246),(4774,4247),(4775,4248),(4776,4249),(4777,4250),(4778,4251),(4779,4252),(4780,4253),(4781,4254),(4782,4255),(4783,4257),(4784,4258),(4785,4259),(4786,4260),(4787,4261),(4788,4262),(4789,4264),(4790,4265),(4791,4266),(4792,4267),(4793,4268),(4794,4269),(4795,4270),(4796,4271),(4797,4272),(4798,4273),(4799,4275),(4800,4276),(4801,4277),(4802,4278),(4803,4279),(4804,4281),(4805,4283),(4806,4284),(4807,4285),(4808,4286),(4809,4287),(4810,4288),(4811,4290),(4812,4291),(4813,4292),(4814,4293),(4815,4294),(4816,4295),(4817,4296),(4818,4297),(4819,4298),(4820,4299),(4821,4300),(4822,4301),(4823,4302),(4824,4303),(4825,4304),(4826,4305),(4827,4306),(4828,4307),(4829,4308),(4830,4309),(4831,4310),(4832,4311),(4833,4312),(4834,4313),(4835,4314),(4836,4315),(4837,4316),(4838,4317),(4839,4318),(4840,4319),(4841,4320),(4842,4321),(4843,4322),(4844,4323),(4845,4324),(4846,4325),(4847,4326),(4848,4327),(4849,4328),(4850,4329),(4851,4330),(4852,4331),(4853,4332),(4854,4333),(4855,4334),(4856,4335),(4857,4336),(4858,4337),(4859,4338),(4860,4339),(4861,4340),(4862,4341),(4863,4342),(4864,4343),(4866,4345),(4867,4346),(4869,4351),(4870,4352),(4871,4353),(4872,4354),(4873,4355),(4875,4357),(4876,4359),(4878,4362),(4879,4363),(4880,4364),(4882,4365),(4883,4366),(4884,4367),(4885,4368),(4888,4369),(4889,4370),(4890,4371),(4892,4372),(4894,4373),(4895,4374),(4896,4375),(4897,4376),(4900,4377),(4901,4379),(4903,4382),(4904,4384),(4906,4387),(4907,4388),(4908,4389),(4909,4390),(4910,4391),(4913,4392),(4914,4393),(4916,4397),(4917,4398),(4918,4399),(4921,4400),(4922,4401),(4923,4402),(4924,4403),(4927,4405),(4929,4407),(4930,4409),(4931,4410),(4932,4411),(4933,4412),(4934,4413),(4935,4414),(4936,4415),(4937,4416),(4938,4417),(4939,4418),(4940,4420),(4942,4425),(4943,4426),(4944,4427),(4945,4428),(4946,4429),(4947,4430),(4948,4431),(4949,4432),(4950,4433),(4951,4434),(4952,4435),(4953,4436),(4954,4437),(4955,4438),(4956,4439),(4957,4440),(4958,4441),(4959,4442),(4960,4443),(4961,4444),(4962,4445),(4963,4446),(4964,4447),(4965,4448),(4966,4449),(4967,4450),(4968,4451),(4969,4452),(4970,4453),(4971,4454),(4972,4455),(4973,4457),(4974,4458),(4975,4459),(4976,4460),(4977,4461),(4978,4462),(4979,4463),(4980,4465),(4982,4466),(4984,4467),(4987,4468),(4990,4469),(4994,4470),(4996,4471),(4998,4472),(5000,4474),(5001,4475),(5004,4476),(5005,4477),(5006,4478),(5007,4479),(5008,4480),(5009,4482),(5011,4483),(5013,4484),(5015,4485),(5017,4486),(5019,4487),(5021,4488),(5023,4489),(5025,4490),(5026,4491),(5027,4492),(5028,4494),(5029,4495),(5030,4497),(5031,4498),(5032,4500),(5034,4501),(5036,4502),(5038,4503),(5040,4504),(5042,4505),(5044,4506),(5046,4507),(5048,4508),(5050,4509),(5052,4510),(5054,4511),(5055,4512),(5056,4514),(5058,4515),(5060,4516),(5062,4517),(5063,4518),(5064,4520),(5065,4521),(5066,4522),(5068,4523),(5069,4525),(5071,4526),(5073,4527),(5075,4528),(5077,4529),(5079,4530),(5081,4531),(5082,4532),(5083,4534),(5085,4535),(5087,4536),(5089,4537),(5091,4540),(5093,4541),(5094,4542),(5095,4543),(5096,4544),(5097,4545),(5098,4546),(5099,4547),(5100,4548),(5101,4549),(5102,4550),(5103,4551),(5104,4552),(5105,4553),(5106,4555),(5107,4556),(5108,4557),(5109,4558),(5110,4559),(5111,4560),(5112,4561),(5113,4562),(5114,4563),(5115,4564),(5117,4565),(5118,4567),(5119,4568),(5120,4571),(5121,4572),(5122,4573),(5123,4574),(5124,4575),(5125,4576),(5126,4577),(5127,4578),(5128,4579),(5129,4580),(5130,4581),(5131,4582),(5132,4583),(5133,4584),(5134,4585),(5135,4586),(5136,4587),(5137,4588),(5138,4589),(5139,4590),(5140,4591),(5141,4592),(5142,4593),(5143,4594),(5144,4595),(5145,4596),(5146,4597),(5147,4598),(5148,4599),(5149,4600),(5150,4601),(5151,4602),(5152,4603),(5153,4604),(5154,4605),(5155,4606),(5156,4607),(5157,4608),(5158,4609),(5159,4610),(5160,4611),(5161,4612),(5162,4613),(5163,4614),(5164,4615),(5165,4616),(5166,4617),(5167,4618),(5168,4619),(5169,4620),(5170,4623),(5171,4624),(5175,4625),(5179,4626),(5183,4627),(5184,4629),(5185,4630),(5189,4631),(5193,4632),(5197,4633),(5201,4634),(5205,4635),(5206,4637),(5207,4638),(5211,4639),(5212,4641),(5213,4642),(5214,4643),(5215,4644),(5216,4645),(5217,4646),(5218,4647),(5219,4648),(5220,4649),(5223,4650),(5224,4651),(5225,4652),(5226,4653),(5229,4654),(5230,4655),(5231,4656),(5232,4657),(5233,4658),(5234,4659),(5235,4660),(5236,4661),(5237,4662),(5238,4663),(5239,4664),(5240,4665),(5241,4666),(5242,4667),(5243,4668),(5244,4669),(5245,4670),(5246,4671),(5247,4672),(5248,4673),(5249,4675),(5250,4676),(5251,4677),(5252,4679),(5253,4680),(5254,4681),(5255,4683),(5257,4685),(5258,4686),(5259,4688),(5260,4689),(5261,4690),(5262,4691),(5263,4692),(5264,4693),(5265,4694),(5266,4695),(5267,4696),(5268,4698),(5269,4699),(5270,4700),(5271,4702),(5272,4703),(5273,4704),(5274,4705),(5276,4706),(5277,4707),(5278,4709),(5279,4710),(5280,4711),(5282,4712),(5283,4713),(5285,4715),(5286,4716),(5288,4717),(5289,4718),(5290,4719),(5291,4720),(5292,4721),(5293,4722),(5296,4723),(5297,4724),(5298,4725),(5299,4726),(5300,4728),(5302,4730),(5304,4733),(5305,4734),(5307,4737),(5308,4739),(5309,4742),(5310,4743),(5311,4744),(5312,4745),(5313,4746),(5314,4748),(5315,4752),(5316,4753),(5317,4754),(5318,4755),(5320,4756),(5321,4757),(5322,4758),(5323,4759),(5325,4760),(5326,4761),(5327,4762),(5328,4763),(5330,4764),(5334,4766),(5337,4767),(5340,4768),(5342,4773),(5343,4774),(5344,4775),(5345,4776),(5346,4777),(5347,4778),(5348,4780),(5349,4781),(5350,4782),(5352,4783),(5353,4785),(5355,4787),(5356,4788),(5357,4789),(5359,4790),(5360,4793),(5361,4794),(5362,4795),(5363,4796),(5364,4799),(5365,4800),(5366,4801),(5367,4802),(5368,4803),(5369,4804),(5370,4805),(5371,4806),(5372,4807),(5373,4808),(5374,4809),(5375,4810),(5376,4811),(5382,4813),(5383,4814),(5385,4816),(5386,4817),(5387,4818),(5388,4819),(5389,4820),(5390,4822),(5391,4823),(5392,4824),(5393,4825),(5394,4827),(5395,4828),(5396,4830),(5397,4831),(5398,4834),(5399,4835),(5400,4836),(5401,4837),(5402,4838),(5403,4839),(5404,4840),(5405,4841),(5406,4843),(5407,4846),(5408,4847),(5409,4848),(5410,4849),(5411,4850),(5412,4851),(5414,4853),(5415,4854),(5416,4856),(5417,4857),(5418,4858),(5419,4859),(5420,4860),(5421,4861),(5422,4862),(5423,4863),(5424,4864),(5425,4865),(5427,4866),(5430,4867),(5431,4869),(5432,4871),(5433,4872),(5434,4873),(5435,4874),(5437,4875),(5440,4876),(5441,4878),(5442,4880),(5443,4881),(5445,4883),(5446,4884),(5447,4885),(5449,4886),(5451,4888),(5452,4889),(5455,4890),(5456,4892),(5457,4893),(5460,4894),(5461,4895),(5464,4896),(5465,4897),(5467,4901),(5468,4902),(5469,4903),(5470,4904),(5471,4905),(5473,4906),(5474,4907),(5475,4909),(5476,4912),(5477,4913),(5478,4914),(5479,4915),(5480,4916),(5481,4917),(5482,4918),(5484,4919),(5487,4920),(5488,4922),(5489,4924),(5490,4925),(5491,4926),(5492,4927),(5494,4928),(5497,4929),(5498,4931),(5499,4933),(5500,4936),(5501,4937),(5502,4938),(5504,4939),(5505,4943),(5512,4944),(5516,4945),(5521,4946),(5529,4947),(5535,4948),(5539,4949),(5543,4950),(5548,4951),(5554,4952),(5556,4953)]
if __name__ == '__main__':
    _run_main(main, 2)
