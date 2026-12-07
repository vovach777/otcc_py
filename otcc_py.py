#!/usr/bin/env python3
import bisect, os, sys
sys.setrecursionlimit(20000)
_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'
_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'
_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, _I32: 4, _U32: 4, 'q': 8, 'Q': 8}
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

def _chks(x, n):
    m = 1 << (n - 1)
    if x < -m or x >= m:
        raise OverflowError('signed integer overflow')
    return x

def _shls(a, b, n):
    if b < 0 or b >= n:
        raise OverflowError('shift exponent out of range')
    if a < 0:
        raise OverflowError('left shift of negative value')
    r = a << b
    if r >= (1 << (n - 1)):
        raise OverflowError('signed integer overflow')
    return r

def _shrs(a, b, n):
    if b < 0 or b >= n:
        raise OverflowError('shift exponent out of range')
    return a >> b

def _shlu(a, b, n):
    if b < 0 or b >= n:
        raise OverflowError('shift exponent out of range')
    return (a << b) & ((1 << n) - 1)

def _shru(a, b, n):
    if b < 0 or b >= n:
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

__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_neg','_rd','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

_CFILE = '<stdin>'
_LBASE = sys._getframe().f_lineno
src = 0
src_pos = 0
src_len = 0
src_cap = 0
src_line = 0
pool = 0
pool_len = 0
pool_cap = 0
ebuf = 0
epos = 0
ebuf_cap = 0
str_buf = 0
str_len = 0
str_cap = 0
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
loc_cap = 0
glb_name = 0
glb_ptr = 0
glb_bt = 0
glb_arr = 0
glb_file = 0
glb_line = 0
glb_stat = 0
glb_written = 0
n_glb = 0
glb_cap = 0
fn_name = 0
fn_ret = 0
fn_ret_bt = 0
fn_def = 0
fn_file = 0
fn_line = 0
fn_stat = 0
fn_called = 0
fn_cfile = 0
fn_cline = 0
n_fn = 0
fn_cap = 0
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
esc_cap = 0
nn_loc_name = 0
n_nn_loc = 0
nn_loc_cap = 0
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
mac_cap = 0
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
ft_cap = 0
ft_pos = 0
ft_sbuf = 0
ft_slen = 0
ft_scap = 0
if_exp_buf = 0
if_exp_len = 0
if_exp_cap = 0
out_mode = 0
main_nparams = 0
in_hdr_mod = 0
self_mod = 0
ext_name = 0
ext_mod = 0
ext_ptr = 0
ext_bt = 0
n_ext = 0
ext_cap = 0
imp_mod = 0
n_imp = 0
cur_file = 0
err_count = 0
out_line = 0
lmap_py = 0
lmap_c = 0
n_lmap = 0
lmap_cap = 0
indent = 0
for_id = 0
expr_is_ptr = 0
expr_bt = 0
expr_is_const = 0
expr_cval = 0
expr_u8_ok = 0
expr_sz = 0
expr_prec = 0
expr_nonneg = 0
expr_is_var = 0
cur_fn_ret_bt = 0
cur_fn_ret_ptr = 0
in_sizeof = 0
opt_trap = 0
opt_linebuf = 0
opt_strip = 0
opt_no_asan = 0
opt_indent = 0
opt_compact = 0
out_buf = 0
out_len = 0
out_cap = 0
cur_fn_idx = 0
fn_out_s = 0
fn_out_e = 0
fn_live = 0
cg_from = 0
cg_to = 0
n_cg = 0
cg_cap = 0
def grow_i32(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap * 4, 231), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 233)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 242), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 244)
    return nb

def src_push(ch):
    global src, src_len, src_cap
    if src_len >= src_cap:
        src_cap = src_cap * 2
        src = grow_i32(src, src_len, src_cap)
    src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = ch

def pool_push(ch):
    global pool, pool_len, pool_cap
    if pool_len >= pool_cap:
        pool_cap = pool_cap * 2
        pool = grow_i32(pool, pool_len, pool_cap)
    pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = ch

def str_push(ch):
    global str_buf, str_len, str_cap
    if str_len >= str_cap:
        str_cap = str_cap * 2
        str_buf = grow_i32(str_buf, str_len, str_cap)
    str_buf[_i0 if (_i0 := ((str_len := str_len + 1) - 1)) >= 0 else _neg(str_buf, _i0)] = ch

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
    global ebuf, epos, ebuf_cap
    if epos >= ebuf_cap:
        ebuf_cap = ebuf_cap * 2
        ebuf = grow_i32(ebuf, epos, ebuf_cap)
    ebuf[epos if epos >= 0 else _neg(ebuf, epos)] = c
    epos += 1

def eend():
    ech(0)

def ecopy(off):
    global ebuf, epos, ebuf_cap
    i = 0
    while ebuf[_i0 if (_i0 := off + i) >= 0 else _neg(ebuf, _i0)] != 0:
        if epos >= ebuf_cap:
            ebuf_cap = ebuf_cap * 2
            ebuf = grow_i32(ebuf, epos, ebuf_cap)
        ebuf[_i0 if (_i0 := ((epos := epos + 1) - 1)) >= 0 else _neg(ebuf, _i0)] = ebuf[_i0 if (_i0 := off + i) >= 0 else _neg(ebuf, _i0)]
        i += 1

def epool(off):
    global ebuf, epos, ebuf_cap
    i = 0
    while pool[_i0 if (_i0 := off + i) >= 0 else _neg(pool, _i0)] != 0:
        if epos >= ebuf_cap:
            ebuf_cap = ebuf_cap * 2
            ebuf = grow_i32(ebuf, epos, ebuf_cap)
        ebuf[_i0 if (_i0 := ((epos := epos + 1) - 1)) >= 0 else _neg(ebuf, _i0)] = pool[_i0 if (_i0 := off + i) >= 0 else _neg(pool, _i0)]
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
    global out_buf, out_len, out_cap
    if opt_compact:
        if out_len >= out_cap:
            out_cap = out_cap * 2
            out_buf = grow_u8(out_buf, out_len, out_cap)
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
    global lmap_py, lmap_c, n_lmap, lmap_cap
    if 1 if n_lmap == 0 or lmap_c[_i0 if (_i0 := n_lmap - 1) >= 0 else _neg(lmap_c, _i0)] != c_ln else 0:
        if n_lmap >= lmap_cap:
            lmap_cap = lmap_cap * 2
            lmap_py = grow_i32(lmap_py, n_lmap, lmap_cap)
            lmap_c = grow_i32(lmap_c, n_lmap, lmap_cap)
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
    elif t == 139:
        _fprintf(stderr, "'_BitInt'")
    elif 1 if t >= 32 and t < 127 else 0:
        _fprintf(stderr, "'%c'", t)
    else:
        _fprintf(stderr, "token(%d)", t)

def add_ext(name_off, mod_off, is_ptr, bt):
    global ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap
    if find_ext(name_off) >= 0:
        return
    if n_ext >= ext_cap:
        ext_cap = ext_cap * 2
        ext_name = grow_i32(ext_name, n_ext, ext_cap)
        ext_mod = grow_i32(ext_mod, n_ext, ext_cap)
        ext_ptr = grow_i32(ext_ptr, n_ext, ext_cap)
        ext_bt = grow_i32(ext_bt, n_ext, ext_cap)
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
    if n_imp >= 64:
        err_loc()
        _fprintf(stderr, "too many imported modules (limit 64)\n")
        _exit(1)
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
    global mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap
    i = find_mac(name_off)
    if i >= 0:
        mac_body[i if i >= 0 else _neg(mac_body, i)] = body_off
        mac_blen[i if i >= 0 else _neg(mac_blen, i)] = body_len
        mac_def[i if i >= 0 else _neg(mac_def, i)] = 1
        return
    if n_mac >= mac_cap:
        mac_cap = mac_cap * 2
        mac_name = grow_i32(mac_name, n_mac, mac_cap)
        mac_body = grow_i32(mac_body, n_mac, mac_cap)
        mac_blen = grow_i32(mac_blen, n_mac, mac_cap)
        mac_def = grow_i32(mac_def, n_mac, mac_cap)
        mac_busy = grow_i32(mac_busy, n_mac, mac_cap)
    mac_name[n_mac if n_mac >= 0 else _neg(mac_name, n_mac)] = name_off
    mac_body[n_mac if n_mac >= 0 else _neg(mac_body, n_mac)] = body_off
    mac_blen[n_mac if n_mac >= 0 else _neg(mac_blen, n_mac)] = body_len
    mac_def[n_mac if n_mac >= 0 else _neg(mac_def, n_mac)] = 1
    mac_busy[n_mac if n_mac >= 0 else _neg(mac_busy, n_mac)] = 0
    n_mac += 1

def def_mac_cstr(name, body):
    ns = pool_len
    i = 0
    while name[i] != 0:
        pool_push(name[i] & 255)
        i += 1
    pool_push(0)
    bs = pool_len
    bl = 0
    while body[bl] != 0:
        pool_push(body[bl] & 255)
        bl += 1
    pool_push(0)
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
    global src_pos
    start = pool_len
    while 1 if src_pos < src_len and (1 if is_alpha(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) or is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0) else 0:
        pool_push(src[src_pos if src_pos >= 0 else _neg(src, src_pos)])
        src_pos += 1
    pool_push(0)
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

def if_exp_push(ch):
    global if_exp_buf, if_exp_len, if_exp_cap
    if if_exp_len >= if_exp_cap:
        if_exp_cap = if_exp_cap * 2
        if_exp_buf = grow_i32(if_exp_buf, if_exp_len, if_exp_cap)
    if_exp_buf[_i0 if (_i0 := ((if_exp_len := if_exp_len + 1) - 1)) >= 0 else _neg(if_exp_buf, _i0)] = ch

def pp_expand_buf(is_pool, buf, start, end):
    global pool_len
    i = start
    while i < end:
        c = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
        if 1 if c == 39 or c == 34 else 0:
            q = c
            if_exp_push(c)
            i += 1
            while i < end:
                ch = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                i += 1
                if_exp_push(ch)
                if 1 if ch == 92 and i < end else 0:
                    ch2 = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                    i += 1
                    if_exp_push(ch2)
                elif ch == q:
                    break
            continue
        if is_alpha(c):
            spl = pool_len
            v_is = i
            while i < end:
                ch = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                if 1 if (0 if is_alpha(ch) else 1) and (0 if is_digit(ch) else 1) else 0:
                    break
                pool_push(ch)
                i += 1
            pool_push(0)
            if pool_eq_lit(spl, 100, 101, 102, 105, 110, 101, 100, 0):
                pool_len = spl
                k = v_is
                while k < i:
                    if_exp_push(pool[k if k >= 0 else _neg(pool, k)] if is_pool else buf[k if k >= 0 else _neg(buf, k)])
                    k += 1
                while i < end:
                    ch = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                    if 1 if ch != 32 and ch != 9 else 0:
                        break
                    if_exp_push(ch)
                    i += 1
                if 1 if i < end and (pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]) == 40 else 0:
                    if_exp_push(40)
                    i += 1
                    while i < end:
                        ch = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                        if 1 if ch != 32 and ch != 9 else 0:
                            break
                        if_exp_push(ch)
                        i += 1
                while i < end:
                    ch = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                    if 1 if (0 if is_alpha(ch) else 1) and (0 if is_digit(ch) else 1) else 0:
                        break
                    if_exp_push(ch)
                    i += 1
                continue
            midx = find_mac(spl)
            pool_len = spl
            if 1 if (1 if midx >= 0 and mac_def[midx if midx >= 0 else _neg(mac_def, midx)] else 0) and (0 if mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] else 1) else 0:
                mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] = 1
                if if_exp_len > 0:
                    if_exp_push(32)
                pp_expand_buf(1, buf, mac_body[midx if midx >= 0 else _neg(mac_body, midx)], mac_body[midx if midx >= 0 else _neg(mac_body, midx)] + mac_blen[midx if midx >= 0 else _neg(mac_blen, midx)])
                if_exp_push(32)
                mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] = 0
            else:
                k = v_is
                while k < i:
                    if_exp_push(pool[k if k >= 0 else _neg(pool, k)] if is_pool else buf[k if k >= 0 else _neg(buf, k)])
                    k += 1
            continue
        if_exp_push(c)
        i += 1

def pp_eval_if():
    global src, src_pos, src_len, src_line, pp_allow_undef, pp_err, pp_report_err, pp_eval_live, pp_uns, cur_in_pool, if_exp_buf, if_exp_len, if_exp_cap
    rcap = 4096
    if_raw = _cast(_malloc(rcap * 4, 1412), _I32)
    rlen = 0
    pp_err = 0
    pp_report_err = 1
    pp_skip_hws()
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
                if rlen >= rcap:
                    rcap = rcap * 2
                    if_raw = grow_i32(if_raw, rlen, rcap)
                if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = 32
            else:
                src_pos = src_len
                pp_fail(_str(b"unterminated comment in #if"))
            continue
        if 1 if c == 39 or c == 34 else 0:
            q = c
            if rlen >= rcap:
                rcap = rcap * 2
                if_raw = grow_i32(if_raw, rlen, rcap)
            if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = c
            src_pos += 1
            while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 13 else 0:
                ch = src[_i0 if (_i0 := ((src_pos := src_pos + 1) - 1)) >= 0 else _neg(src, _i0)]
                if rlen >= rcap:
                    rcap = rcap * 2
                    if_raw = grow_i32(if_raw, rlen, rcap)
                if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = ch
                if 1 if (1 if ch == 92 and src_pos < src_len else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0:
                    if rlen >= rcap:
                        rcap = rcap * 2
                        if_raw = grow_i32(if_raw, rlen, rcap)
                    if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = src[_i0 if (_i0 := ((src_pos := src_pos + 1) - 1)) >= 0 else _neg(src, _i0)]
                elif ch == q:
                    break
            continue
        if rlen >= rcap:
            rcap = rcap * 2
            if_raw = grow_i32(if_raw, rlen, rcap)
        if_raw[_i0 if (_i0 := ((rlen := rlen + 1) - 1)) >= 0 else _neg(if_raw, _i0)] = c
        src_pos += 1
    if_exp_cap = 16384
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1463), _I32)
    if_exp_len = 0
    if 0 if pp_err else 1:
        pp_expand_buf(0, if_raw, 0, rlen)
    s_src = src
    s_pos = src_pos
    s_len = src_len
    s_cip = cur_in_pool
    src = if_exp_buf
    src_pos = 0
    src_len = if_exp_len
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
    _free(if_raw, 1484)
    _free(if_exp_buf, 1485)
    if_exp_buf = _cast(0, _I32)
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
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = a
        pp_taken[pp_sp if pp_sp >= 0 else _neg(pp_taken, pp_sp)] = a
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 110, 100, 101, 102, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        a = 1 if (1 if cur_act and (0 if is_mac_def(id) else 1) else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = a
        pp_taken[pp_sp if pp_sp >= 0 else _neg(pp_taken, pp_sp)] = a
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 0, 0, 0, 0, 0, 0):
        cond = 0
        if cur_act:
            cond = pp_eval_if()
        a = 1 if (1 if cur_act and cond else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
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
                                pool_push(32)
                            else:
                                src_pos = src_len
                                pp_fail(_str(b"unterminated comment in #define"))
                            continue
                        if 1 if c == 39 or c == 34 else 0:
                            q = c
                            pool_push(c)
                            src_pos += 1
                            while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 13 else 0:
                                ch = src[_i0 if (_i0 := ((src_pos := src_pos + 1) - 1)) >= 0 else _neg(src, _i0)]
                                pool_push(ch)
                                if 1 if (1 if ch == 92 and src_pos < src_len else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0:
                                    pool_push(src[_i0 if (_i0 := ((src_pos := src_pos + 1) - 1)) >= 0 else _neg(src, _i0)])
                                elif ch == q:
                                    break
                            continue
                        pool_push(c)
                        src_pos += 1
                    while 1 if pool_len > bs and (1 if pool[_i0 if (_i0 := pool_len - 1) >= 0 else _neg(pool, _i0)] == 32 or pool[_i0 if (_i0 := pool_len - 1) >= 0 else _neg(pool, _i0)] == 9 else 0) else 0:
                        pool_len -= 1
                    bl = pool_len - bs
                    pool_push(0)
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
                fname = _cast(_malloc(256, 1623), 'B')
                fl = 0
                while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 34 else 0) and fl < 250 else 0:
                    fname[fl] = src[src_pos if src_pos >= 0 else _neg(src, src_pos)] & 255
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
                    pool_push(fname[k if k >= 0 else _neg(fname, k)])
                    k += 1
                pool_push(0)
                hfile_off = pool_len
                k = 0
                while k < fl:
                    pool_push(fname[k if k >= 0 else _neg(fname, k)])
                    k += 1
                pool_push(0)
                fp = _cast(0, _I32)
                pbuf = _cast(_malloc(512, 1660), 'B')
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
                        pbuf[_i0 if (_i0 := ((pl := pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = pool[_i0 if (_i0 := cur_file + k) >= 0 else _neg(pool, _i0)] & 255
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
                        pbuf[_i0 if (_i0 := ((pl := pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = pool[_i0 if (_i0 := ((d := d + 1) - 1)) >= 0 else _neg(pool, _i0)] & 255
                    if 1 if pl > 0 and pbuf[_i0 if (_i0 := pl - 1) >= 0 else _neg(pbuf, _i0)] != 47 else 0:
                        pbuf[_i0 if (_i0 := ((pl := pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = 47
                    k = 0
                    while 1 if k < fl and pl < 500 else 0:
                        pbuf[_i0 if (_i0 := ((pl := pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = fname[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(fname, _i0)]
                    pbuf[pl] = 0
                    fp = _cast(___fopen_r(pbuf), _I32)
                    ii += 1
                _free(pbuf, 1691)
                _free(fname, 1692)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 1701), _I32)
                hlen = 0
                while 1:
                    ch = ___fgetc(fp)
                    if ch < 0:
                        break
                    if hlen >= hcap:
                        hcap = hcap * 2
                        hbuf = grow_i32(hbuf, hlen, hcap)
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
                _free(hbuf, 1727)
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
    global src_line, str_buf, str_len, str_cap, tok, tok_num, tok_id, tok_is_uns, tok_num_str
    tok = ft_tok[idx if idx >= 0 else _neg(ft_tok, idx)]
    src_line = ft_line[idx if idx >= 0 else _neg(ft_line, idx)]
    if tok == 2:
        off = ft_id[idx if idx >= 0 else _neg(ft_id, idx)]
        str_len = ft_num[idx if idx >= 0 else _neg(ft_num, idx)]
        while str_cap < str_len:
            str_cap = str_cap * 2
            str_buf = grow_i32(str_buf, 0, str_cap)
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
    global src_pos, src_len, src_line, pool, pool_len, pool_cap, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, cur_in_pool, cur_mac, in_sp, ft_pos, err_count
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
                pool_push(48)
                pool_push(120)
                src_pos += 2
                while 1 if src_pos < src_len and is_hex(in_ch(src_pos)) else 0:
                    pool_push(in_ch(src_pos))
                    if v < 134217728:
                        v = v * 16 + hex_val(in_ch(src_pos))
                    src_pos += 1
            elif 1 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and in_ch(src_pos + 1) >= 48 else 0) and in_ch(src_pos + 1) <= 55 else 0:
                pool_push(48)
                pool_push(111)
                src_pos += 1
                while 1 if (1 if src_pos < src_len and in_ch(src_pos) >= 48 else 0) and in_ch(src_pos) <= 55 else 0:
                    pool_push(in_ch(src_pos))
                    if v < 268435456:
                        v = v * 8 + (in_ch(src_pos) - 48)
                    src_pos += 1
            else:
                while 1 if src_pos < src_len and is_digit(in_ch(src_pos)) else 0:
                    pool_push(in_ch(src_pos))
                    if v < 214748364:
                        v = v * 10 + (in_ch(src_pos) - 48)
                    src_pos += 1
            pool_push(0)
            is_u = 0
            l_cnt = 0
            is_wb = 0
            while src_pos < src_len:
                sc = in_ch(src_pos)
                if 1 if sc == 117 or sc == 85 else 0:
                    is_u = 1
                    src_pos += 1
                elif 1 if sc == 108 or sc == 76 else 0:
                    l_cnt += 1
                    src_pos += 1
                elif 1 if (1 if (1 if sc == 119 or sc == 87 else 0) and src_pos + 1 < src_len else 0) and (1 if in_ch(src_pos + 1) == 98 or in_ch(src_pos + 1) == 66 else 0) else 0:
                    is_wb = 1
                    src_pos += 2
                else:
                    break
            if l_cnt >= 2:
                err_loc()
                _fprintf(stderr, "long long literal suffix is not supported\n")
                err_count += 1
            tok = 1
            tok_num = v
            if is_wb:
                bw = 0
                tv = v
                while tv > 0:
                    bw += 1
                    tv = tv >> 1
                if is_u:
                    if bw < 1:
                        bw = 1
                else:
                    bw += 1
                    if bw < 2:
                        bw = 2
                if bw > 64:
                    bw = 64
                tok_is_uns = (2000 if is_u else 1000) + bw
            else:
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
                str_push(ch)
            if 1 if src_pos < src_len and in_ch(src_pos) == 34 else 0:
                src_pos += 1
            tok = 2
            return
        if is_alpha(c):
            start = pool_len
            while 1 if src_pos < src_len and (1 if is_alpha(in_ch(src_pos)) or is_digit(in_ch(src_pos)) else 0) else 0:
                if pool_len >= pool_cap:
                    pool_cap = pool_cap * 2
                    pool = grow_i32(pool, pool_len, pool_cap)
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = in_ch(src_pos)
                src_pos += 1
            if pool_len >= pool_cap:
                pool_cap = pool_cap * 2
                pool = grow_i32(pool, pool_len, pool_cap)
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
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
            if pool_eq_lit(start, 95, 66, 105, 116, 73, 110, 116, 0):
                tok = 139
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
    if 1 if (1 if (1 if t == 136 or t == 137 else 0) or t == 138 else 0) or t == 139 else 0:
        return 1
    return 0

def bt_is_bitint(bt):
    return 1 if bt >= 1000 else 0

def bt_is_uns(bt):
    if bt >= 2000:
        return 1
    if 1 if (1 if bt == 3 or bt == 5 else 0) or bt == 6 else 0:
        return 1
    return 0

def bt_bits(bt):
    if bt >= 2000:
        return bt - 2000
    if bt >= 1000:
        return bt - 1000
    if 1 if bt == 2 or bt == 3 else 0:
        return 8
    if 1 if bt == 4 or bt == 5 else 0:
        return 16
    if bt == 7:
        return 0
    return 32

def bt_size(bt):
    n = bt_bits(bt)
    if n == 0:
        return 4
    if n <= 8:
        return 1
    if n <= 16:
        return 2
    if n <= 32:
        return 4
    return 8

def bt_make_bi(is_uns, n):
    return (2000 if is_uns else 1000) + n

def bt_promote(bt):
    if 1 if (1 if (0 if bt_is_bitint(bt) else 1) and bt != 7 else 0) and bt_bits(bt) < 32 else 0:
        return 1
    return bt

def bt_uac(a, b):
    a = bt_promote(a)
    b = bt_promote(b)
    if a == b:
        return a
    na = bt_bits(a)
    nb = bt_bits(b)
    ua = bt_is_uns(a)
    ub = bt_is_uns(b)
    ba = bt_is_bitint(a)
    if ua == ub:
        if na > nb:
            return a
        if nb > na:
            return b
        return a if (0 if ba else 1) else b
    u_t = a if ua else b
    s_t = b if ua else a
    nu = bt_bits(u_t)
    ns = bt_bits(s_t)
    bu = bt_is_bitint(u_t)
    bs = bt_is_bitint(s_t)
    if 1 if nu > ns or (1 if nu == ns and (1 if (0 if bu else 1) or bs else 0) else 0) else 0:
        return u_t
    if ns > nu:
        return s_t
    return 6

def needs_conv(src_bt, dst_bt):
    if src_bt == dst_bt:
        return 0
    sn = bt_bits(src_bt)
    su = bt_is_uns(src_bt)
    dn = bt_bits(dst_bt)
    du = bt_is_uns(dst_bt)
    if du:
        if 1 if su and sn <= dn else 0:
            return 0
        return 1
    if 1 if (0 if su else 1) and sn <= dn else 0:
        return 0
    if 1 if su and sn < dn else 0:
        return 0
    return 1

def const_fits_bt(val, dst_bt):
    dn = bt_bits(dst_bt)
    if bt_is_uns(dst_bt):
        if val < 0:
            return 0
        if dn >= 31:
            return 1
        return 1 if val < 1 << dn else 0
    if dn >= 32:
        return 1
    lim = 1 << dn - 1
    return 1 if (1 if val >= -lim and val < lim else 0) else 0

def e_hex_u32(v, pad8):
    started = pad8
    sh = 28
    while sh >= 0:
        d = _u32(v) >> sh & 15
        if 1 if (1 if d != 0 or started else 0) or sh == 0 else 0:
            ech(48 + d if d < 10 else 97 + d - 10)
            started = 1
        sh -= 4

def o_hex_u32(v, pad8):
    started = pad8
    sh = 28
    while sh >= 0:
        d = _u32(v) >> sh & 15
        if 1 if (1 if d != 0 or started else 0) or sh == 0 else 0:
            o_ch(48 + d if d < 10 else 97 + d - 10)
            started = 1
        sh -= 4

def e_mask(n):
    if n == 8:
        ech(50)
        ech(53)
        ech(53)
        return
    if n == 16:
        e_s6(54, 53, 53, 51, 53, 0)
        return
    ech(48)
    ech(120)
    if n <= 32:
        m = _i32(0xffffffff) if n == 32 else _i32(_u32(_u32(1 << n) - 1))
        e_hex_u32(m, 0)
    else:
        hi = _i32(0xffffffff) if n == 64 else _i32(_u32(_u32(1 << n - 32) - 1))
        e_hex_u32(hi, 0)
        e_hex_u32(_i32(0xffffffff), 1)

def o_mask(n):
    if n == 8:
        o_str(_str(b"255"))
        return
    if n == 16:
        o_str(_str(b"65535"))
        return
    o_str(_str(b"0x"))
    if n <= 32:
        m = _i32(0xffffffff) if n == 32 else _i32(_u32(_u32(1 << n) - 1))
        o_hex_u32(m, 0)
    else:
        hi = _i32(0xffffffff) if n == 64 else _i32(_u32(_u32(1 << n - 32) - 1))
        o_hex_u32(hi, 0)
        o_hex_u32(_i32(0xffffffff), 1)

def e_signbit(n):
    if n == 8:
        ech(49)
        ech(50)
        ech(56)
        return
    if n == 16:
        e_s6(51, 50, 55, 54, 56, 0)
        return
    ech(48)
    ech(120)
    if n <= 32:
        sb = _i32(_u32(1 << n - 1))
        e_hex_u32(sb, 0)
    else:
        hi = _i32(_u32(1 << n - 33))
        e_hex_u32(hi, 0)
        e_hex_u32(0, 1)

def o_signbit(n):
    if n == 8:
        o_str(_str(b"128"))
        return
    if n == 16:
        o_str(_str(b"32768"))
        return
    o_str(_str(b"0x"))
    if n <= 32:
        sb = _i32(_u32(1 << n - 1))
        o_hex_u32(sb, 0)
    else:
        hi = _i32(_u32(1 << n - 33))
        o_hex_u32(hi, 0)
        o_hex_u32(0, 1)

def e_wrap_bt(a, aprec, dst_bt):
    global expr_prec
    n = bt_bits(dst_bt)
    if bt_is_uns(dst_bt):
        if dst_bt == 6:
            e_s4(95, 117, 51, 50)
            ech(40)
            ecopy(a)
            ech(41)
            expr_prec = 100
        else:
            ecopy_p(a, aprec, 8)
            e_s4(32, 38, 32, 0)
            e_mask(n)
            expr_prec = 8
    else:
        if dst_bt == 1:
            e_s4(95, 105, 51, 50)
            ech(40)
            ecopy(a)
            ech(41)
            expr_prec = 100
        else:
            ech(40)
            ecopy_p(a, aprec, 8)
            e_s4(32, 38, 32, 0)
            e_mask(n)
            e_s4(32, 94, 32, 0)
            e_signbit(n)
            e_s4(41, 32, 45, 32)
            e_signbit(n)
            expr_prec = 10

def o_wrap_bt(a, aprec, dst_bt):
    n = bt_bits(dst_bt)
    if bt_is_uns(dst_bt):
        if dst_bt == 6:
            o_str(_str(b"_u32("))
            print_ebuf(a)
            o_ch(41)
        else:
            if aprec < 8:
                o_ch(40)
                print_ebuf(a)
                o_ch(41)
            else:
                print_ebuf(a)
            o_str(_str(b" & "))
            o_mask(n)
    else:
        if dst_bt == 1:
            o_str(_str(b"_i32("))
            print_ebuf(a)
            o_ch(41)
        elif dst_bt == 2:
            o_str(_str(b"_i8("))
            print_ebuf(a)
            o_ch(41)
        else:
            o_ch(40)
            if aprec < 8:
                o_ch(40)
                print_ebuf(a)
                o_ch(41)
            else:
                print_ebuf(a)
            o_str(_str(b" & "))
            o_mask(n)
            o_str(_str(b" ^ "))
            o_signbit(n)
            o_str(_str(b") - "))
            o_signbit(n)

def parse_base_type():
    global err_count
    is_uns = 0
    kind = 0
    l_cnt = 0
    bi_w = 0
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
        elif tok == 139:
            kind = 4
            next_tok()
            expect(40)
            bi_w = pc_bor()
            expect(41)
            continue
        next_tok()
    if l_cnt >= 2:
        err_loc()
        _fprintf(stderr, "long long is not supported (long is 4 bytes)\n")
        err_count += 1
    if kind == 4:
        if 1 if (0 if is_uns else 1) and bi_w < 2 else 0:
            err_loc()
            _fprintf(stderr, "signed _BitInt must have a bit size of at least 2\n")
            err_count += 1
            bi_w = 2
        elif 1 if is_uns and bi_w < 1 else 0:
            err_loc()
            _fprintf(stderr, "unsigned _BitInt must have a bit size of at least 1\n")
            err_count += 1
            bi_w = 1
        elif bi_w > 64:
            err_loc()
            _fprintf(stderr, "_BitInt width %d exceeds BITINT_MAXWIDTH (64)\n", bi_w)
            err_count += 1
            bi_w = 64
        return bt_make_bi(is_uns, bi_w)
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
        _fprintf(stderr, "' is not supported; use unsigned pointer/array, _BitInt, or explicit cast\n")
        err_count += 1

def e_fmt_tok(bt):
    n = bt_bits(bt)
    u = bt_is_uns(bt)
    if n <= 8:
        ech(39)
        ech(66 if u else 98)
        ech(39)
    elif n <= 16:
        ech(39)
        ech(72 if u else 104)
        ech(39)
    elif n <= 32:
        if u:
            e_s4(95, 85, 51, 50)
        else:
            e_s4(95, 73, 51, 50)
    else:
        ech(39)
        ech(81 if u else 113)
        ech(39)

def print_fmt_tok(bt):
    n = bt_bits(bt)
    u = bt_is_uns(bt)
    if n <= 8:
        o_str(_str(b"'B'") if u else _str(b"'b'"))
    elif n <= 16:
        o_str(_str(b"'H'") if u else _str(b"'h'"))
    elif n <= 32:
        o_str(_str(b"_U32") if u else _str(b"_I32"))
    else:
        o_str(_str(b"'Q'") if u else _str(b"'q'"))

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
    global loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, n_loc, loc_cap
    if n_loc >= loc_cap:
        loc_cap = loc_cap * 2
        loc_name = grow_i32(loc_name, n_loc, loc_cap)
        loc_ptr = grow_i32(loc_ptr, n_loc, loc_cap)
        loc_bt = grow_i32(loc_bt, n_loc, loc_cap)
        loc_arr = grow_i32(loc_arr, n_loc, loc_cap)
        loc_esc = grow_i32(loc_esc, n_loc, loc_cap)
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
    global fn_end_pos, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_sbuf, ft_slen, ft_scap
    n_ft = 0
    ft_slen = 0
    depth = 0
    while tok != 0:
        if n_ft >= ft_cap:
            ft_cap = ft_cap * 2
            ft_tok = grow_i32(ft_tok, n_ft, ft_cap)
            ft_num = grow_i32(ft_num, n_ft, ft_cap)
            ft_id = grow_i32(ft_id, n_ft, ft_cap)
            ft_uns = grow_i32(ft_uns, n_ft, ft_cap)
            ft_nstr = grow_i32(ft_nstr, n_ft, ft_cap)
            ft_line = grow_i32(ft_line, n_ft, ft_cap)
        ft_tok[n_ft if n_ft >= 0 else _neg(ft_tok, n_ft)] = tok
        ft_line[n_ft if n_ft >= 0 else _neg(ft_line, n_ft)] = src_line
        if tok == 2:
            while ft_slen + str_len > ft_scap:
                ft_scap = ft_scap * 2
                ft_sbuf = grow_i32(ft_sbuf, ft_slen, ft_scap)
            ft_id[n_ft if n_ft >= 0 else _neg(ft_id, n_ft)] = ft_slen
            ft_num[n_ft if n_ft >= 0 else _neg(ft_num, n_ft)] = str_len
            ft_uns[n_ft if n_ft >= 0 else _neg(ft_uns, n_ft)] = 0
            ft_nstr[n_ft if n_ft >= 0 else _neg(ft_nstr, n_ft)] = -1
            k = 0
            while k < str_len:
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
    global esc_name, n_esc, esc_cap, fn_has_stack
    n_esc = 0
    fn_has_stack = 0
    gi = 0
    while gi < n_glb:
        glb_written[gi] = 0
        gi += 1
    floc_cap = 256
    floc = _cast(_malloc(floc_cap * 4, 2479), _I32)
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
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if t == 10 or t == 130 else 0) or t == 131 else 0) or t == 132 else 0) or t == 133 else 0) or t == 136 else 0) or t == 137 else 0) or t == 138 else 0) or t == 139 else 0:
            after_type = 1
            prev_t = t
            k += 1
            if 1 if (1 if t == 139 and k < k_end else 0) and ft_tok[k] == 40 else 0:
                pd = 1
                k += 1
                while 1 if k < k_end and pd > 0 else 0:
                    if ft_tok[k] == 40:
                        pd += 1
                    elif ft_tok[k] == 41:
                        pd -= 1
                    k += 1
            continue
        if t == 38:
            is_u = 0 if (1 if (1 if (1 if prev_t == 3 or prev_t == 1 else 0) or prev_t == 41 else 0) or prev_t == 93 else 0) else 1
            if 1 if (1 if is_u and k + 1 < k_end else 0) and ft_tok[k + 1] == 3 else 0:
                id_s = ft_id[k + 1]
                if 1 if k + 2 >= k_end or ft_tok[k + 2] != 91 else 0:
                    if 0 if is_esc_name(id_s) else 1:
                        if n_esc >= esc_cap:
                            esc_cap = esc_cap * 2
                            esc_name = grow_i32(esc_name, n_esc, esc_cap)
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
                if 1 if k + 1 >= k_end or ft_tok[k + 1] != 41 else 0:
                    if n_floc >= floc_cap:
                        floc_cap = floc_cap * 2
                        floc = grow_i32(floc, n_floc, floc_cap)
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
    _free(floc, 2572)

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
    global nn_loc_name, n_nn_loc, nn_loc_cap
    n_nn_loc = 0
    c_cap = 128
    cname = _cast(_malloc(c_cap * 4, 2612), _I32)
    cok = _cast(_malloc(c_cap * 4, 2613), _I32)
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
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if t == 11 or t == 130 else 0) or t == 131 else 0) or t == 132 else 0) or t == 133 else 0) or t == 136 else 0) or t == 137 else 0) or t == 138 else 0) or t == 139 else 0:
            in_int_decl = 0
            prev_t = t
            k += 1
            if 1 if (1 if t == 139 and k < k_end else 0) and ft_tok[k] == 40 else 0:
                pd = 1
                k += 1
                while 1 if k < k_end and pd > 0 else 0:
                    if ft_tok[k] == 40:
                        pd += 1
                    elif ft_tok[k] == 41:
                        pd -= 1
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
                    else:
                        if nc >= c_cap:
                            c_cap = c_cap * 2
                            cname = grow_i32(cname, nc, c_cap)
                            cok = grow_i32(cok, nc, c_cap)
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
        if 1 if cok[ci] and (0 if is_esc_name(cname[ci]) else 1) else 0:
            if n_nn_loc >= nn_loc_cap:
                nn_loc_cap = nn_loc_cap * 2
                nn_loc_name = grow_i32(nn_loc_name, n_nn_loc, nn_loc_cap)
            nn_loc_name[_i0 if (_i0 := ((n_nn_loc := n_nn_loc + 1) - 1)) >= 0 else _neg(nn_loc_name, _i0)] = cname[ci]
        ci += 1
    _free(cname, 2721)
    _free(cok, 2722)

def find_fn(name_off):
    i = 0
    while i < n_fn:
        if pool_eq(fn_name[i], name_off):
            return i
        i += 1
    return -1

def reg_fn(name_off, ret_kind, ret_bt, def_kind, is_stat, dline):
    global fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, n_fn, fn_cap, err_count, fn_out_s, fn_out_e, fn_live
    i = find_fn(name_off)
    if i >= 0:
        fn_ret[i if i >= 0 else _neg(fn_ret, i)] = ret_kind
        fn_ret_bt[i if i >= 0 else _neg(fn_ret_bt, i)] = ret_bt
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
    if n_fn >= fn_cap:
        old_cap = fn_cap
        fn_cap = fn_cap * 2
        fn_name = grow_i32(fn_name, n_fn, fn_cap)
        fn_ret = grow_i32(fn_ret, n_fn, fn_cap)
        fn_ret_bt = grow_i32(fn_ret_bt, n_fn, fn_cap)
        fn_def = grow_i32(fn_def, n_fn, fn_cap)
        fn_file = grow_i32(fn_file, n_fn, fn_cap)
        fn_line = grow_i32(fn_line, n_fn, fn_cap)
        fn_stat = grow_i32(fn_stat, n_fn, fn_cap)
        fn_called = grow_i32(fn_called, n_fn, fn_cap)
        fn_cfile = grow_i32(fn_cfile, n_fn, fn_cap)
        fn_cline = grow_i32(fn_cline, n_fn, fn_cap)
        if opt_compact:
            fn_out_s = grow_i32(fn_out_s, old_cap, fn_cap)
            fn_out_e = grow_i32(fn_out_e, old_cap, fn_cap)
            fn_live = grow_i32(fn_live, old_cap, fn_cap)
            ci = old_cap
            while ci < fn_cap:
                fn_out_s[ci if ci >= 0 else _neg(fn_out_s, ci)] = -1
                fn_out_e[ci if ci >= 0 else _neg(fn_out_e, ci)] = -1
                fn_live[ci if ci >= 0 else _neg(fn_live, ci)] = 0
                ci += 1
    fn_name[n_fn if n_fn >= 0 else _neg(fn_name, n_fn)] = name_off
    fn_ret[n_fn if n_fn >= 0 else _neg(fn_ret, n_fn)] = ret_kind
    fn_ret_bt[n_fn if n_fn >= 0 else _neg(fn_ret_bt, n_fn)] = ret_bt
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

def get_fn_ret_bt(name_off):
    i = 0
    while i < n_fn:
        if pool_eq(fn_name[i], name_off):
            return fn_ret_bt[i]
        i += 1
    return 1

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
    global n_eu_calls, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var, cg_from, cg_to, n_cg, cg_cap
    if tok == 1:
        s = epos
        if tok_num_str >= 0:
            epool(tok_num_str)
        else:
            e_int(tok_num)
        eend()
        expr_is_ptr = 0
        if tok_is_uns >= 1000:
            expr_bt = tok_is_uns
        else:
            expr_bt = 6 if tok_is_uns else 1
        expr_sz = bt_size(expr_bt)
        expr_prec = 12 if (1 if tok_num_str < 0 and tok_num < 0 else 0) else 100
        expr_nonneg = 1 if (1 if tok_num_str >= 0 or tok_num >= 0 else 0) else 0
        expr_is_const = 1 if (1 if tok_num_str < 0 or tok_num < 214748364 else 0) else 0
        expr_cval = tok_num
        expr_u8_ok = 1 if (1 if (1 if expr_is_const and expr_cval >= 0 else 0) and expr_cval <= 255 else 0) else 0
        expr_is_var = 0
        next_tok()
        return s
    if tok == 2:
        s = epos
        e_py_string()
        eend()
        expr_is_ptr = 2
        expr_bt = 2
        expr_is_const = 0
        expr_u8_ok = 0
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
        ibt = expr_bt
        ic = expr_is_const
        icv = expr_cval
        iu8 = expr_u8_ok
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
            isz = bt_size(ip) if ip > 0 else 4
            ibt = bt_promote(ip) if ip > 0 else 1
            ic = 0
            iu8 = 1 if (1 if (1 if ip > 0 and bt_is_uns(ip) else 0) and bt_bits(ip) <= 8 else 0) else 0
            inn = 1 if (1 if ip > 0 and bt_is_uns(ip) else 0) else 0
            ivar = 0
            ip = 0
        expr_is_ptr = ip
        expr_bt = ibt
        expr_is_const = ic
        expr_cval = icv
        expr_u8_ok = iu8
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
            args = _cast(_malloc(32 * 4, 2940), _I32)
            arg_precs = _cast(_malloc(32 * 4, 2941), _I32)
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
                    if nargs >= 32:
                        err_loc()
                        _fprintf(stderr, "too many function arguments (limit 32)\n")
                        _exit(1)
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
                if 1 if (1 if opt_compact and fidx >= 0 else 0) and cur_fn_idx >= 0 else 0:
                    if n_cg >= cg_cap:
                        cg_cap = cg_cap * 2
                        cg_from = grow_i32(cg_from, n_cg, cg_cap)
                        cg_to = grow_i32(cg_to, n_cg, cg_cap)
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
                _free(args, 3008)
                _free(arg_precs, 3009)
                expr_is_ptr = 0
                expr_bt = 1
                expr_is_const = 0
                expr_u8_ok = 0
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
            _free(args, 3038)
            _free(arg_precs, 3039)
            expr_is_ptr = get_fn_ret(name)
            expr_bt = 1 if expr_is_ptr else get_fn_ret_bt(name)
            expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = 1 if (1 if (0 if expr_is_ptr else 1) and bt_is_uns(expr_bt) else 0) else 0
            expr_is_const = 0
            expr_u8_ok = 1 if (1 if (1 if (0 if expr_is_ptr else 1) and bt_is_uns(expr_bt) else 0) and bt_bits(expr_bt) <= 8 else 0) else 0
            expr_is_var = 0
            return s
        if 1 if tok == 28 or tok == 29 else 0:
            is_inc = tok == 28
            eu_note_mod(name)
            next_tok()
            vpk = is_sym_ptr(name)
            vbt = get_sym_bt(name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            do_t = 1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) else 0
            s = epos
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
            elif vu:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                ech(40)
                e_py_ident(name)
                if is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                e_s4(41, 32, 38, 32)
                e_mask(vn)
                ech(41)
                if is_inc:
                    e_s4(32, 45, 32, 49)
                else:
                    e_s4(32, 43, 32, 49)
                e_s4(41, 32, 38, 32)
                e_mask(vn)
            elif do_t:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                if vn == 32:
                    e_s6(95, 99, 104, 107, 51, 50)
                    ech(40)
                else:
                    e_s6(95, 99, 104, 107, 115, 40)
                e_py_ident(name)
                if is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                if vn != 32:
                    ech(44)
                    ech(32)
                    e_int(vn)
                ech(41)
                ech(41)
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
            expr_is_ptr = vpk
            expr_bt = 1 if vpk else vbt
            expr_sz = 8 if vpk else bt_size(vbt)
            expr_prec = 8 if vu else 100
            expr_nonneg = vu
            expr_is_const = 0
            expr_u8_ok = 1 if (1 if vu and vn <= 8 else 0) else 0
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
                    expr_bt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
                    expr_sz = bt_size(expr_bt)
                    expr_prec = 100
                    expr_nonneg = bt_is_uns(expr_bt)
                    expr_is_const = 0
                    expr_u8_ok = 1 if (1 if bt_is_uns(expr_bt) and bt_bits(expr_bt) <= 8 else 0) else 0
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
            expr_bt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
            expr_sz = bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_u8_ok = 1 if (1 if bt_is_uns(expr_bt) and bt_bits(expr_bt) <= 8 else 0) else 0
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
        expr_bt = sbt if spk == 0 else 1
        if sarr > 0:
            expr_sz = sarr * bt_size(sbt)
        elif spk > 0:
            expr_sz = 8
        else:
            expr_sz = bt_size(sbt)
        expr_prec = 100
        expr_is_const = 0
        expr_u8_ok = 1 if (1 if (1 if spk == 0 and bt_is_uns(sbt) else 0) and bt_bits(sbt) <= 8 else 0) else 0
        expr_is_var = 1 if (1 if (0 if lesc else 1) and spk == 0 else 0) else 0
        expr_nonneg = 1 if (1 if spk == 0 and (1 if bt_is_uns(sbt) or (1 if (1 if (0 if lesc else 1) and find_loc(name) >= 0 else 0) and is_nn_loc(name) else 0) else 0) else 0) else 0
        return s
    err_loc()
    _fprintf(stderr, "unexpected ")
    err_tok_name(tok)
    _fprintf(stderr, " in expression\n")
    _exit(1)
    return 0

def parse_unary():
    global epos, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var, in_sizeof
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
        expr_bt = 1
        expr_is_const = 1
        expr_cval = sz
        expr_u8_ok = 1 if sz <= 255 else 0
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
            abt = expr_bt
            ac = expr_is_const
            acv = expr_cval
            au8 = expr_u8_ok
            s = epos
            if is_p:
                if 1 if bt != 0 and bt != 7 else 0:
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
                expr_bt = 1
                expr_is_const = 0
                expr_u8_ok = 0
                expr_sz = 8
                expr_nonneg = 0
                return s
            if bt != 7:
                skip_w = 0
                if 1 if bt != 1 and (0 if needs_conv(abt, bt) else 1) else 0:
                    skip_w = 1
                elif 1 if ac and const_fits_bt(acv, bt) else 0:
                    skip_w = 1
                elif 1 if au8 and (1 if (1 if bt_is_uns(bt) and bt_bits(bt) >= 8 else 0) or (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) > 8 else 0) else 0) else 0:
                    skip_w = 1
                if skip_w:
                    ecopy(a)
                    expr_prec = aprec
                else:
                    e_wrap_bt(a, aprec, bt)
                expr_bt = bt
                expr_sz = bt_size(bt)
                expr_nonneg = bt_is_uns(bt)
                expr_is_const = 1 if (1 if skip_w and ac else 0) else 0
                expr_cval = acv
                expr_u8_ok = 1 if (1 if au8 or (1 if bt_is_uns(bt) and bt_bits(bt) <= 8 else 0) else 0) else 0
            else:
                ecopy(a)
                expr_bt = 1
                expr_sz = 4
                expr_prec = aprec
                expr_nonneg = ann
                expr_is_const = 0
                expr_u8_ok = 0
            eend()
            expr_is_ptr = 0
            expr_is_var = 0
            return s
        if ft_mode:
            ft_restore(saved_ft)
        else:
            cur = parse_expr()
            expect(41)
            return cur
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
                expr_bt = 1
                expr_is_const = 0
                expr_u8_ok = 0
                expr_sz = 8
                expr_prec = 100
                return s
            s = epos
            e_py_ident(name)
            eend()
            expr_is_ptr = get_sym_bt(name)
            expr_bt = 1
            expr_is_const = 0
            expr_u8_ok = 0
            expr_sz = 8
            expr_prec = 100
            return s
        if tok == 42:
            next_tok()
            a = parse_unary()
            expr_sz = 8
            expr_bt = 1
            expr_is_const = 0
            expr_u8_ok = 0
            return a
        err_loc()
        _fprintf(stderr, "unsupported operand to unary '&'\n")
        _exit(1)
    if tok == 45:
        next_tok()
        a = parse_unary()
        abt = bt_promote(expr_bt)
        au = bt_is_uns(abt)
        an = bt_bits(abt)
        aprec = expr_prec
        ac = expr_is_const
        acv = expr_cval
        s = epos
        if au:
            if abt == 6:
                e_s4(95, 117, 51, 50)
                ech(40)
                ech(45)
                ecopy_p(a, aprec, 13)
                ech(41)
                expr_prec = 100
            else:
                ech(45)
                ecopy_p(a, aprec, 13)
                e_s4(32, 38, 32, 0)
                e_mask(an)
                expr_prec = 8
        elif opt_trap:
            if an == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
                ech(45)
                ecopy_p(a, aprec, 13)
                ech(41)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
                ech(45)
                ecopy_p(a, aprec, 13)
                ech(44)
                ech(32)
                e_int(an)
                ech(41)
            expr_prec = 100
        else:
            ech(45)
            ecopy_p(a, aprec, 13)
            expr_prec = 12
        eend()
        expr_is_ptr = 0
        expr_bt = abt
        expr_sz = bt_size(abt)
        expr_nonneg = au
        expr_is_const = 1 if (1 if (0 if au else 1) and ac else 0) else 0
        expr_cval = -acv
        expr_u8_ok = 1 if (1 if au and an <= 8 else 0) else 0
        expr_is_var = 0
        return s
    if tok == 43:
        next_tok()
        a = parse_unary()
        expr_bt = bt_promote(expr_bt)
        expr_sz = bt_size(expr_bt)
        return a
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
        expr_bt = 1
        expr_sz = 4
        expr_prec = 1
        expr_nonneg = 1
        expr_is_const = 0
        expr_u8_ok = 1
        expr_is_var = 0
        return s
    if tok == 126:
        next_tok()
        a = parse_unary()
        abt = bt_promote(expr_bt)
        au = bt_is_uns(abt)
        an = bt_bits(abt)
        aprec = expr_prec
        s = epos
        if au:
            if abt == 6:
                e_s4(95, 117, 51, 50)
                ech(40)
                ech(126)
                ecopy_p(a, aprec, 13)
                ech(41)
                expr_prec = 100
            else:
                ech(126)
                ecopy_p(a, aprec, 13)
                e_s4(32, 38, 32, 0)
                e_mask(an)
                expr_prec = 8
        else:
            ech(126)
            ecopy_p(a, aprec, 13)
            expr_prec = 12
        eend()
        expr_is_ptr = 0
        expr_bt = abt
        expr_sz = bt_size(abt)
        expr_nonneg = au
        expr_is_const = 0
        expr_u8_ok = 1 if (1 if au and an <= 8 else 0) else 0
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
        expr_bt = ap if (1 if ap != 0 and ap != 7 else 0) else 1
        expr_sz = bt_size(expr_bt)
        expr_prec = 100
        expr_nonneg = bt_is_uns(expr_bt)
        expr_is_const = 0
        expr_u8_ok = 1 if (1 if bt_is_uns(expr_bt) and bt_bits(expr_bt) <= 8 else 0) else 0
        expr_is_var = 0
        return s
    if 1 if tok == 28 or tok == 29 else 0:
        is_inc = tok == 28
        next_tok()
        name = tok_id
        eu_note_mod(name)
        next_tok()
        vpk = is_sym_ptr(name)
        vbt = get_sym_bt(name)
        vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
        vn = bt_bits(vbt)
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
        elif vu:
            ech(40)
            e_py_ident(name)
            e_s4(32, 58, 61, 32)
            ech(40)
            e_py_ident(name)
            if is_inc:
                e_s4(32, 43, 32, 49)
            else:
                e_s4(32, 45, 32, 49)
            e_s4(41, 32, 38, 32)
            e_mask(vn)
            ech(41)
        elif 1 if opt_trap and vpk == 0 else 0:
            ech(40)
            e_py_ident(name)
            e_s4(32, 58, 61, 32)
            if vn == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
            e_py_ident(name)
            if is_inc:
                e_s4(32, 43, 32, 49)
            else:
                e_s4(32, 45, 32, 49)
            if vn != 32:
                ech(44)
                ech(32)
                e_int(vn)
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
        expr_is_ptr = vpk
        expr_bt = 1 if vpk else vbt
        expr_sz = 8 if vpk else bt_size(vbt)
        expr_prec = 100
        expr_nonneg = vu
        expr_is_const = 0
        expr_u8_ok = 1 if (1 if vu and vn <= 8 else 0) else 0
        expr_is_var = 0
        return s
    return parse_primary()

def parse_mul():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_unary()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
    while 1 if (1 if tok == 42 or tok == 47 else 0) or tok == 37 else 0:
        op = tok
        next_tok()
        b = parse_unary()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        rn = bt_bits(res_bt)
        s = epos
        if op == 42:
            if is_u:
                if res_bt == 6:
                    e_s4(95, 117, 51, 50)
                    ech(40)
                    ecopy_p(a, lprec, 11)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(b, rprec, 12)
                    ech(41)
                    lprec = 100
                else:
                    ech(40)
                    ecopy_p(a, lprec, 11)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(b, rprec, 12)
                    e_s4(41, 32, 38, 32)
                    e_mask(rn)
                    lprec = 8
            elif opt_trap:
                if rn == 32:
                    e_s6(95, 99, 104, 107, 51, 50)
                    ech(40)
                else:
                    e_s6(95, 99, 104, 107, 115, 40)
                ecopy_p(a, lprec, 11)
                e_s4(32, 42, 32, 0)
                ecopy_p(b, rprec, 12)
                if rn != 32:
                    ech(44)
                    ech(32)
                    e_int(rn)
                ech(41)
                lprec = 100
            else:
                ecopy_p(a, lprec, 11)
                e_s4(32, 42, 32, 0)
                ecopy_p(b, rprec, 12)
                lprec = 11
        elif op == 47:
            if 1 if opt_trap and (0 if is_u else 1) else 0:
                if rn == 32:
                    e_s6(95, 99, 104, 107, 51, 50)
                    ech(40)
                else:
                    e_s6(95, 99, 104, 107, 115, 40)
            e_s6(95, 99, 100, 105, 118, 40)
            if 1 if is_u and (0 if bt_is_uns(lbt) else 1) else 0:
                e_wrap_bt(a, lprec, res_bt)
            else:
                ecopy(a)
            ech(44)
            ech(32)
            if 1 if is_u and (0 if bt_is_uns(rbt) else 1) else 0:
                e_wrap_bt(b, rprec, res_bt)
            else:
                ecopy(b)
            ech(41)
            if 1 if opt_trap and (0 if is_u else 1) else 0:
                if rn != 32:
                    ech(44)
                    ech(32)
                    e_int(rn)
                ech(41)
            lprec = 100
        else:
            e_s6(95, 99, 109, 111, 100, 40)
            if 1 if is_u and (0 if bt_is_uns(lbt) else 1) else 0:
                e_wrap_bt(a, lprec, res_bt)
            else:
                ecopy(a)
            ech(44)
            ech(32)
            if 1 if is_u and (0 if bt_is_uns(rbt) else 1) else 0:
                e_wrap_bt(b, rprec, res_bt)
            else:
                ecopy(b)
            ech(41)
            lprec = 100
        eend()
        a = s
        lp = 0
        lbt = res_bt
        lsz = bt_size(res_bt)
        lnn = 1 if (1 if is_u or (1 if lnn and rnn else 0) else 0) else 0
        lc = 0
        lcv = 0
        lu8 = 1 if (1 if is_u and rn <= 8 else 0) else 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    return a

def parse_add():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_mul()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
    while 1 if tok == 43 or tok == 45 else 0:
        op = tok
        next_tok()
        b = parse_mul()
        rp = expr_is_ptr
        rbt = expr_bt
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
            lbt = 1
            lsz = 8
            lprec = 100
            lnn = 0
            lc = 0
            lcv = 0
            lu8 = 0
        else:
            res_bt = bt_uac(lbt, rbt)
            is_u = bt_is_uns(res_bt)
            rn = bt_bits(res_bt)
            if is_u:
                if res_bt == 6:
                    e_s4(95, 117, 51, 50)
                    ech(40)
                    ecopy_p(a, lprec, 10)
                    ech(32)
                    ech(op)
                    ech(32)
                    ecopy_p(b, rprec, 11)
                    ech(41)
                    lprec = 100
                else:
                    ech(40)
                    ecopy_p(a, lprec, 10)
                    ech(32)
                    ech(op)
                    ech(32)
                    ecopy_p(b, rprec, 11)
                    e_s4(41, 32, 38, 32)
                    e_mask(rn)
                    lprec = 8
            elif opt_trap:
                if rn == 32:
                    e_s6(95, 99, 104, 107, 51, 50)
                    ech(40)
                else:
                    e_s6(95, 99, 104, 107, 115, 40)
                ecopy_p(a, lprec, 10)
                ech(32)
                ech(op)
                ech(32)
                ecopy_p(b, rprec, 11)
                if rn != 32:
                    ech(44)
                    ech(32)
                    e_int(rn)
                ech(41)
                lprec = 100
            else:
                ecopy_p(a, lprec, 10)
                ech(32)
                ech(op)
                ech(32)
                ecopy_p(b, rprec, 11)
                lprec = 10
            eend()
            a = s
            lp = 0
            lbt = res_bt
            lsz = bt_size(res_bt)
            lnn = 1 if (1 if is_u or (1 if (1 if op == 43 and lnn else 0) and rnn else 0) else 0) else 0
            lc = 0
            lcv = 0
            lu8 = 1 if (1 if is_u and rn <= 8 else 0) else 0
            expr_is_var = 0
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    return a

def parse_shift():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_add()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
    while 1 if tok == 26 or tok == 27 else 0:
        op = tok
        next_tok()
        b = parse_add()
        rprec = expr_prec
        res_bt = bt_promote(lbt)
        is_u = bt_is_uns(res_bt)
        rn = bt_bits(res_bt)
        s = epos
        if opt_trap:
            if 0 if is_u else 1:
                if rn == 32:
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
                else:
                    if op == 26:
                        e_s6(95, 115, 104, 108, 115, 40)
                    else:
                        e_s6(95, 115, 104, 114, 115, 40)
                    ecopy(a)
                    ech(44)
                    ech(32)
                    ecopy(b)
                    ech(44)
                    ech(32)
                    e_int(rn)
                    ech(41)
            else:
                if op == 26:
                    e_s6(95, 115, 104, 108, 117, 40)
                else:
                    e_s6(95, 115, 104, 114, 117, 40)
                ecopy(a)
                ech(44)
                ech(32)
                ecopy(b)
                ech(44)
                ech(32)
                e_int(rn)
                ech(41)
            lprec = 100
        else:
            wrap_u = 1 if (1 if op == 26 and is_u else 0) else 0
            if wrap_u:
                if res_bt == 6:
                    e_s4(95, 117, 51, 50)
                    ech(40)
                    ecopy_p(a, lprec, 9)
                    e_s4(32, 60, 60, 32)
                    ecopy_p(b, rprec, 10)
                    ech(41)
                    lprec = 100
                else:
                    ech(40)
                    ecopy_p(a, lprec, 9)
                    e_s4(32, 60, 60, 32)
                    ecopy_p(b, rprec, 10)
                    e_s4(41, 32, 38, 32)
                    e_mask(rn)
                    lprec = 8
            else:
                ecopy_p(a, lprec, 9)
                if op == 26:
                    e_s4(32, 60, 60, 32)
                else:
                    e_s4(32, 62, 62, 32)
                ecopy_p(b, rprec, 10)
                lprec = 9
        eend()
        a = s
        lp = 0
        lbt = res_bt
        lsz = bt_size(res_bt)
        lnn = 1 if (1 if is_u or lnn else 0) else 0
        lc = 0
        lcv = 0
        lu8 = 1 if (1 if is_u and rn <= 8 else 0) else 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    return a

def parse_rel():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_shift()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
    while 1 if (1 if (1 if tok == 60 or tok == 62 else 0) or tok == 22 else 0) or tok == 23 else 0:
        op = tok
        next_tok()
        b = parse_shift()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        lu = bt_is_uns(lbt)
        ru = bt_is_uns(rbt)
        if 1 if (1 if (0 if in_sizeof else 1) and is_u else 0) and lu != ru else 0:
            s_nn = lnn if (0 if lu else 1) else rnn
            if 0 if s_nn else 1:
                warn_loc()
                _fprintf(stderr, "comparison of integers of different signs\n")
        s = epos
        if 1 if is_u and (0 if lu else 1) else 0:
            saved_p = expr_prec
            e_wrap_bt(a, lprec, res_bt)
            expr_prec = saved_p
        else:
            ecopy_p(a, lprec, 6)
        if op == 60:
            e_s4(32, 60, 32, 0)
        elif op == 62:
            e_s4(32, 62, 32, 0)
        elif op == 22:
            e_s4(32, 60, 61, 32)
        else:
            e_s4(32, 62, 61, 32)
        if 1 if is_u and (0 if ru else 1) else 0:
            saved_p = expr_prec
            e_wrap_bt(b, rprec, res_bt)
            expr_prec = saved_p
        else:
            ecopy_p(b, rprec, 6)
        eend()
        a = s
        lp = 0
        lbt = 1
        lsz = 4
        lprec = 5
        lnn = 1
        lc = 0
        lcv = 0
        lu8 = 1
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    if lprec == 5:
        expr_nonneg = 1
        expr_is_var = 0
    return a

def parse_eq():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_rel()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
    while 1 if tok == 20 or tok == 21 else 0:
        op = tok
        next_tok()
        b = parse_rel()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        lu = bt_is_uns(lbt)
        ru = bt_is_uns(rbt)
        if 1 if (1 if (0 if in_sizeof else 1) and is_u else 0) and lu != ru else 0:
            s_nn = lnn if (0 if lu else 1) else rnn
            if 0 if s_nn else 1:
                warn_loc()
                _fprintf(stderr, "comparison of integers of different signs\n")
        s = epos
        if 1 if is_u and (0 if lu else 1) else 0:
            saved_p = expr_prec
            e_wrap_bt(a, lprec, res_bt)
            expr_prec = saved_p
        else:
            ecopy_p(a, lprec, 6)
        if op == 20:
            e_s4(32, 61, 61, 32)
        else:
            e_s4(32, 33, 61, 32)
        if 1 if is_u and (0 if ru else 1) else 0:
            saved_p = expr_prec
            e_wrap_bt(b, rprec, res_bt)
            expr_prec = saved_p
        else:
            ecopy_p(b, rprec, 6)
        eend()
        a = s
        lp = 0
        lbt = 1
        lsz = 4
        lprec = 5
        lnn = 1
        lc = 0
        lcv = 0
        lu8 = 1
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    if lprec == 5:
        expr_nonneg = 1
        expr_is_var = 0
    return a

def parse_bitand():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_eq()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
    while tok == 38:
        next_tok()
        b = parse_eq()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        rc = expr_is_const
        rcv = expr_cval
        ru8 = expr_u8_ok
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        s = epos
        if 1 if is_u and (0 if bt_is_uns(lbt) else 1) else 0:
            e_wrap_bt(a, lprec, res_bt)
        else:
            ecopy_p(a, lprec, 8)
        e_s4(32, 38, 32, 0)
        if 1 if is_u and (0 if bt_is_uns(rbt) else 1) else 0:
            e_wrap_bt(b, rprec, res_bt)
        else:
            ecopy_p(b, rprec, 9)
        eend()
        a = s
        lp = 0
        lbt = res_bt
        lsz = bt_size(res_bt)
        lprec = 8
        lnn = 1 if (1 if (1 if is_u or lnn else 0) or rnn else 0) else 0
        lu8 = 1 if (1 if (1 if (1 if (1 if lu8 or ru8 else 0) or (1 if (1 if rc and rcv >= 0 else 0) and rcv <= 255 else 0) else 0) or (1 if (1 if lc and lcv >= 0 else 0) and lcv <= 255 else 0) else 0) or (1 if is_u and bt_bits(res_bt) <= 8 else 0) else 0) else 0
        lc = 0
        lcv = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    return a

def parse_bitxor():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitand()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
    while tok == 94:
        next_tok()
        b = parse_bitand()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        ru8 = expr_u8_ok
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        s = epos
        if 1 if is_u and (0 if bt_is_uns(lbt) else 1) else 0:
            e_wrap_bt(a, lprec, res_bt)
        else:
            ecopy_p(a, lprec, 7)
        e_s4(32, 94, 32, 0)
        if 1 if is_u and (0 if bt_is_uns(rbt) else 1) else 0:
            e_wrap_bt(b, rprec, res_bt)
        else:
            ecopy_p(b, rprec, 8)
        eend()
        a = s
        lp = 0
        lbt = res_bt
        lsz = bt_size(res_bt)
        lprec = 7
        lnn = 1 if (1 if is_u or (1 if lnn and rnn else 0) else 0) else 0
        lu8 = 1 if (1 if (1 if lu8 and ru8 else 0) or (1 if is_u and bt_bits(res_bt) <= 8 else 0) else 0) else 0
        lc = 0
        lcv = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    return a

def parse_bitor():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitxor()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
    while tok == 124:
        next_tok()
        b = parse_bitxor()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        ru8 = expr_u8_ok
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        s = epos
        if 1 if is_u and (0 if bt_is_uns(lbt) else 1) else 0:
            e_wrap_bt(a, lprec, res_bt)
        else:
            ecopy_p(a, lprec, 6)
        e_s4(32, 124, 32, 0)
        if 1 if is_u and (0 if bt_is_uns(rbt) else 1) else 0:
            e_wrap_bt(b, rprec, res_bt)
        else:
            ecopy_p(b, rprec, 7)
        eend()
        a = s
        lp = 0
        lbt = res_bt
        lsz = bt_size(res_bt)
        lprec = 6
        lnn = 1 if (1 if is_u or (1 if lnn and rnn else 0) else 0) else 0
        lu8 = 1 if (1 if (1 if lu8 and ru8 else 0) or (1 if is_u and bt_bits(res_bt) <= 8 else 0) else 0) else 0
        lc = 0
        lcv = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    return a

def parse_and():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitor()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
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
        lbt = 1
        lsz = 4
        lprec = 1
        lnn = 1
        lc = 0
        lcv = 0
        lu8 = 1
        expr_is_var = 0
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    return a

def parse_or():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_and()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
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
        lbt = 1
        lsz = 4
        lprec = 1
        lnn = 1
        lc = 0
        lcv = 0
        lu8 = 1
        expr_is_var = 0
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    return a

def parse_ternary():
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    c = parse_or()
    lp = expr_is_ptr
    lbt = expr_bt
    lsz = expr_sz
    cprec = expr_prec
    cnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lu8 = expr_u8_ok
    if tok == 63:
        next_tok()
        eu_reset()
        tv = parse_expr()
        tp = expr_is_ptr
        tbt = expr_bt
        tprec = expr_prec
        tnn = expr_nonneg
        tu8 = expr_u8_ok
        expect(58)
        eu_reset()
        fv = parse_ternary()
        fbt = expr_bt
        fprec = expr_prec
        fnn = expr_nonneg
        fu8 = expr_u8_ok
        res_bt = 1 if tp else bt_uac(tbt, fbt)
        is_u = 1 if (1 if (0 if tp else 1) and bt_is_uns(res_bt) else 0) else 0
        s = epos
        if 1 if is_u and (0 if bt_is_uns(tbt) else 1) else 0:
            e_wrap_bt(tv, tprec, res_bt)
        else:
            ecopy_p(tv, tprec, 2)
        e_s4(32, 105, 102, 32)
        ecopy_p(c, cprec, 2)
        e_s6(32, 101, 108, 115, 101, 32)
        if 1 if is_u and (0 if bt_is_uns(fbt) else 1) else 0:
            e_wrap_bt(fv, fprec, res_bt)
        else:
            ecopy_p(fv, fprec, 1)
        eend()
        expr_is_ptr = tp
        expr_bt = res_bt
        expr_sz = 8 if tp else bt_size(res_bt)
        expr_prec = 1
        expr_nonneg = 1 if (1 if is_u or (1 if tnn and fnn else 0) else 0) else 0
        expr_is_const = 0
        expr_u8_ok = 1 if (1 if tu8 and fu8 else 0) else 0
        expr_is_var = 0
        return s
    expr_is_ptr = lp
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = cprec
    expr_nonneg = cnn
    expr_is_const = lc
    expr_cval = lcv
    expr_u8_ok = lu8
    return c

def parse_assign():
    global epos, n_eu_mod, expr_is_ptr, expr_bt, expr_is_const, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    if tok == 42:
        saved_ft = ft_pos
        saved_epos = epos
        next_tok()
        lhs = parse_unary()
        lptr_bt = expr_is_ptr
        if tok == 61:
            next_tok()
            rhs = parse_assign()
            rbt = expr_bt
            rprec = expr_prec
            rc = expr_is_const
            rcv = expr_cval
            ru8 = expr_u8_ok
            s = epos
            e_s6(95, 97, 115, 101, 116, 40)
            ecopy(lhs)
            e_s4(44, 32, 48, 44)
            ech(32)
            if 1 if (1 if (1 if (1 if lptr_bt != 0 and lptr_bt != 7 else 0) and needs_conv(rbt, lptr_bt) else 0) and (0 if (1 if rc and const_fits_bt(rcv, lptr_bt) else 0) else 1) else 0) and (0 if (1 if lptr_bt == 3 and ru8 else 0) else 1) else 0:
                e_wrap_bt(rhs, rprec, lptr_bt)
            else:
                ecopy(rhs)
            ech(41)
            eend()
            expr_is_ptr = 0
            expr_bt = lptr_bt if (1 if lptr_bt != 0 and lptr_bt != 7 else 0) else 1
            expr_sz = bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_u8_ok = 1 if (1 if bt_is_uns(expr_bt) and bt_bits(expr_bt) <= 8 else 0) else 0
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
            rbt = expr_bt
            rprec = expr_prec
            rc = expr_is_const
            rcv = expr_cval
            ru8 = expr_u8_ok
            lpk = is_sym_ptr(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            lesc = is_loc_esc(name)
            do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            s = epos
            if lesc:
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                e_s4(44, 32, 48, 44)
                ech(32)
                if op == 61:
                    if 1 if (1 if (1 if lpk == 0 and needs_conv(rbt, lbt) else 0) and (0 if (1 if rc and const_fits_bt(rcv, lbt) else 0) else 1) else 0) and (0 if (1 if lbt == 3 and ru8 else 0) else 1) else 0:
                        e_wrap_bt(rhs, rprec, lbt)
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
                    if 1 if (1 if lpk != 0 and lpk != 7 else 0) and expr_is_ptr != lpk else 0:
                        e_s6(95, 99, 97, 115, 116, 40)
                        ecopy(rhs)
                        ech(44)
                        ech(32)
                        e_fmt_tok(lpk)
                        ech(41)
                    elif 1 if (1 if (1 if lpk == 0 and needs_conv(rbt, lbt) else 0) and (0 if (1 if rc and const_fits_bt(rcv, lbt) else 0) else 1) else 0) and (0 if (1 if lbt == 3 and ru8 else 0) else 1) else 0:
                        e_wrap_bt(rhs, rprec, lbt)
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
            expr_bt = 1 if lpk else lbt
            expr_sz = 8 if lpk else bt_size(lbt)
            expr_prec = 100
            expr_nonneg = lu
            expr_is_const = 0
            expr_u8_ok = 1 if (1 if lu and ln <= 8 else 0) else 0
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
                rbt = expr_bt
                rprec = expr_prec
                rc = expr_is_const
                rcv = expr_cval
                ru8 = expr_u8_ok
                apk = is_sym_ptr(name)
                s = epos
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(idx)
                ech(44)
                ech(32)
                if 1 if (1 if (1 if (1 if apk != 0 and apk != 7 else 0) and needs_conv(rbt, apk) else 0) and (0 if (1 if rc and const_fits_bt(rcv, apk) else 0) else 1) else 0) and (0 if (1 if apk == 3 and ru8 else 0) else 1) else 0:
                    e_wrap_bt(rhs, rprec, apk)
                else:
                    ecopy(rhs)
                ech(41)
                eend()
                expr_is_ptr = 0
                expr_bt = apk if (1 if apk != 0 and apk != 7 else 0) else 1
                expr_sz = bt_size(expr_bt)
                expr_prec = 100
                expr_nonneg = bt_is_uns(expr_bt)
                expr_is_const = 0
                expr_u8_ok = 1 if (1 if bt_is_uns(expr_bt) and bt_bits(expr_bt) <= 8 else 0) else 0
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
        lptr_bt = expr_is_ptr
        lprec = expr_prec
        if tok == 61:
            next_tok()
            rhs = parse_assign()
            rbt = expr_bt
            rprec = expr_prec
            rc = expr_is_const
            rcv = expr_cval
            ru8 = expr_u8_ok
            if lprec < 100:
                o_ch(40)
                print_ebuf(lhs)
                o_ch(41)
            else:
                print_ebuf(lhs)
            o_str(_str(b"[0] = "))
            if 1 if (1 if (1 if (1 if lptr_bt != 0 and lptr_bt != 7 else 0) and needs_conv(rbt, lptr_bt) else 0) and (0 if (1 if rc and const_fits_bt(rcv, lptr_bt) else 0) else 1) else 0) and (0 if (1 if lptr_bt == 3 and ru8 else 0) else 1) else 0:
                o_wrap_bt(rhs, rprec, lptr_bt)
            else:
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
                vpk = is_sym_ptr(name)
                vbt = get_sym_bt(name)
                vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
                vn = bt_bits(vbt)
                do_t = 1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) else 0
                print_py_ident(name)
                if lesc:
                    o_str(_str(b"[0]"))
                if vu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    if is_inc:
                        o_str(_str(b" + 1) & "))
                    else:
                        o_str(_str(b" - 1) & "))
                    o_mask(vn)
                elif do_t:
                    if vn == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    if is_inc:
                        o_str(_str(b" + 1"))
                    else:
                        o_str(_str(b" - 1"))
                    if vn != 32:
                        o_str(_str(b", "))
                        o_int(vn)
                    o_ch(41)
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
            rbt = expr_bt
            rprec = expr_prec
            rc = expr_is_const
            rcv = expr_cval
            ru8 = expr_u8_ok
            lesc = is_loc_esc(name)
            print_py_ident(name)
            if lesc:
                o_str(_str(b"[0]"))
            lpk = is_sym_ptr(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            snr = 1 if (1 if (1 if (0 if lu else 1) and lpk == 0 else 0) and needs_conv(bt_uac(lbt, rbt), lbt) else 0) else 0
            if op == 61:
                if 1 if (1 if lpk != 0 and lpk != 7 else 0) and expr_is_ptr != lpk else 0:
                    o_str(_str(b" = _cast("))
                    print_ebuf(rhs)
                    o_str(_str(b", "))
                    print_fmt_tok(lpk)
                    o_ch(41)
                elif 1 if (1 if (1 if lpk == 0 and needs_conv(rbt, lbt) else 0) and (0 if (1 if rc and const_fits_bt(rcv, lbt) else 0) else 1) else 0) and (0 if (1 if lbt == 3 and ru8 else 0) else 1) else 0:
                    o_str(_str(b" = "))
                    o_wrap_bt(rhs, rprec, lbt)
                else:
                    o_str(_str(b" = "))
                    print_ebuf(rhs)
            elif op == 30:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    if rprec < 11:
                        o_ch(40)
                        print_ebuf(rhs)
                        o_ch(41)
                    else:
                        print_ebuf(rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    if rprec < 11:
                        o_ch(40)
                        print_ebuf(rhs)
                        o_ch(41)
                    else:
                        print_ebuf(rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    print_ebuf(rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" += "))
                    print_ebuf(rhs)
            elif op == 31:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    if rprec < 11:
                        o_ch(40)
                        print_ebuf(rhs)
                        o_ch(41)
                    else:
                        print_ebuf(rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    if rprec < 11:
                        o_ch(40)
                        print_ebuf(rhs)
                        o_ch(41)
                    else:
                        print_ebuf(rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    print_ebuf(rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" -= "))
                    print_ebuf(rhs)
            elif op == 32:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    if rprec < 12:
                        o_ch(40)
                        print_ebuf(rhs)
                        o_ch(41)
                    else:
                        print_ebuf(rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    if rprec < 12:
                        o_ch(40)
                        print_ebuf(rhs)
                        o_ch(41)
                    else:
                        print_ebuf(rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    print_ebuf(rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" *= "))
                    print_ebuf(rhs)
            elif op == 33:
                if do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32(_cdiv("))
                    else:
                        o_str(_str(b" = _chks(_cdiv("))
                else:
                    o_str(_str(b" = _cdiv("))
                print_py_ident(name)
                if lesc:
                    o_str(_str(b"[0]"))
                o_str(_str(b", "))
                print_ebuf(rhs)
                o_ch(41)
                if do_t:
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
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
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shlu("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" << "))
                    if rprec < 10:
                        o_ch(40)
                        print_ebuf(rhs)
                        o_ch(41)
                    else:
                        print_ebuf(rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif do_t:
                    if ln == 32:
                        o_str(_str(b" = _shl32("))
                    else:
                        o_str(_str(b" = _shls("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" <<= "))
                    print_ebuf(rhs)
            else:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shru("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif do_t:
                    if ln == 32:
                        o_str(_str(b" = _shr32("))
                    else:
                        o_str(_str(b" = _shrs("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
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
                rbt = expr_bt
                rprec = expr_prec
                rc = expr_is_const
                rcv = expr_cval
                ru8 = expr_u8_ok
                apk = is_sym_ptr(name)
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
                if 1 if (1 if (1 if (1 if apk != 0 and apk != 7 else 0) and needs_conv(rbt, apk) else 0) and (0 if (1 if rc and const_fits_bt(rcv, apk) else 0) else 1) else 0) and (0 if (1 if apk == 3 and ru8 else 0) else 1) else 0:
                    o_wrap_bt(rhs, rprec, apk)
                else:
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
                ibt = expr_bt
                iprec = expr_prec
                ic = expr_is_const
                icv = expr_cval
                iu8 = expr_u8_ok
                o_str(_str(b" = _slot("))
                print_fmt_tok(bt)
                o_str(_str(b", "))
                if 1 if (1 if needs_conv(ibt, bt) and (0 if (1 if ic and const_fits_bt(icv, bt) else 0) else 1) else 0) and (0 if (1 if bt == 3 and iu8 else 0) else 1) else 0:
                    o_wrap_bt(init, iprec, bt)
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
            ibt = expr_bt
            iprec = expr_prec
            ic = expr_is_const
            icv = expr_cval
            iu8 = expr_u8_ok
            if 1 if (1 if pk != 0 and pk != 7 else 0) and expr_is_ptr != pk else 0:
                o_str(_str(b" = _cast("))
                print_ebuf(init)
                o_str(_str(b", "))
                print_fmt_tok(pk)
                o_ch(41)
                nl()
            elif 1 if (1 if (1 if pk == 0 and needs_conv(ibt, bt) else 0) and (0 if (1 if ic and const_fits_bt(icv, bt) else 0) else 1) else 0) and (0 if (1 if bt == 3 and iu8 else 0) else 1) else 0:
                o_str(_str(b" = "))
                o_wrap_bt(init, iprec, bt)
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
        clen = 0
        if has_cond:
            while ebuf[_i0 if (_i0 := cond_off + clen) >= 0 else _neg(ebuf, _i0)] != 0:
                clen += 1
        cond_save = _cast(_malloc((clen + 1) * 4, 5146), _I32)
        if has_cond:
            ci = 0
            while ci < clen:
                cond_save[ci] = ebuf[_i0 if (_i0 := cond_off + ci) >= 0 else _neg(ebuf, _i0)]
                ci += 1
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
        _free(cond_save, 5259)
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
            vbt = expr_bt
            vprec = expr_prec
            vc = expr_is_const
            vcv = expr_cval
            vu8 = expr_u8_ok
            expect(59)
            o_str(_str(b"return "))
            if 1 if (1 if (1 if (1 if cur_fn_ret_ptr == 0 and cur_fn_ret_bt != 7 else 0) and needs_conv(vbt, cur_fn_ret_bt) else 0) and (0 if (1 if vc and const_fits_bt(vcv, cur_fn_ret_bt) else 0) else 1) else 0) and (0 if (1 if cur_fn_ret_bt == 3 and vu8 else 0) else 1) else 0:
                o_wrap_bt(v, vprec, cur_fn_ret_bt)
            else:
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, n_glb, glb_cap, n_esc, n_nn_loc, fn_has_stack, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_ret_bt, cur_fn_ret_ptr, cur_fn_idx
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
            pnames = _cast(_malloc(32 * 4, 5368), _I32)
            pptr = _cast(_malloc(32 * 4, 5369), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 5370), _I32)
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
                        if nparams >= 32:
                            err_loc()
                            _fprintf(stderr, "too many function parameters (limit 32)\n")
                            _exit(1)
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
                    reg_fn(name, is_ptr, bt, 2, 0, decl_line)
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
                    reg_fn(name, is_ptr, bt, 0, is_stat, decl_line)
                _free(pnames, 5415)
                _free(pptr, 5416)
                _free(pbt_arr, 5417)
                continue
            this_fi = reg_fn(name, is_ptr, bt, 1, is_stat, decl_line)
            cur_fn_ret_bt = bt
            cur_fn_ret_ptr = is_ptr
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
            i = 0
            while i < nparams:
                if 1 if (1 if pptr[i] == 0 and pbt_arr[i] != 1 else 0) and pbt_arr[i] != 7 else 0:
                    pb = pbt_arr[i]
                    pn = bt_bits(pb)
                    emit_indent()
                    print_py_ident(pnames[i])
                    o_str(_str(b" = "))
                    if bt_is_uns(pb):
                        print_py_ident(pnames[i])
                        o_str(_str(b" & "))
                        o_mask(pn)
                    elif pn == 8:
                        o_str(_str(b"_i8("))
                        print_py_ident(pnames[i])
                        o_ch(41)
                    else:
                        o_ch(40)
                        print_py_ident(pnames[i])
                        o_str(_str(b" & "))
                        o_mask(pn)
                        o_str(_str(b" ^ "))
                        o_signbit(pn)
                        o_str(_str(b") - "))
                        o_signbit(pn)
                    nl()
                i += 1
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
            _free(pnames, 5520)
            _free(pptr, 5521)
            _free(pbt_arr, 5522)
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
            has_init = 0
            init_e = 0
            init_prec = 100
            init_bt = 1
            init_c = 0
            init_cv = 0
            if tok == 61:
                next_tok()
                has_init = 1
                epos = 0
                init_e = parse_expr()
                init_prec = expr_prec
                init_bt = expr_bt
                init_c = expr_is_const
                init_cv = expr_cval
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
                    if n_glb >= glb_cap:
                        glb_cap = glb_cap * 2
                        glb_name = grow_i32(glb_name, n_glb, glb_cap)
                        glb_ptr = grow_i32(glb_ptr, n_glb, glb_cap)
                        glb_bt = grow_i32(glb_bt, n_glb, glb_cap)
                        glb_arr = grow_i32(glb_arr, n_glb, glb_cap)
                        glb_file = grow_i32(glb_file, n_glb, glb_cap)
                        glb_line = grow_i32(glb_line, n_glb, glb_cap)
                        glb_stat = grow_i32(glb_stat, n_glb, glb_cap)
                        glb_written = grow_i32(glb_written, n_glb, glb_cap)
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
                        if 0 if has_init else 1:
                            o_ch(48)
                        elif 1 if (1 if (1 if is_ptr == 0 and bt != 7 else 0) and needs_conv(init_bt, bt) else 0) and (0 if (1 if init_c and const_fits_bt(init_cv, bt) else 0) else 1) else 0:
                            o_wrap_bt(init_e, init_prec, bt)
                        else:
                            print_ebuf(init_e)
                        nl()

def emit_runtime():
    _printf("#!/usr/bin/env python3\n")
    _printf("import bisect, os, sys\n")
    _printf("sys.setrecursionlimit(20000)\n")
    _printf("_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'\n")
    _printf("_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'\n")
    _printf("_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, _I32: 4, _U32: 4, 'q': 8, 'Q': 8}\n")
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
    _printf("def _chks(x, n):\n")
    _printf("    m = 1 << (n - 1)\n")
    _printf("    if x < -m or x >= m:\n")
    _printf("        raise OverflowError('signed integer overflow')\n")
    _printf("    return x\n\n")
    _printf("def _shls(a, b, n):\n")
    _printf("    if b < 0 or b >= n:\n")
    _printf("        raise OverflowError('shift exponent out of range')\n")
    _printf("    if a < 0:\n")
    _printf("        raise OverflowError('left shift of negative value')\n")
    _printf("    r = a << b\n")
    _printf("    if r >= (1 << (n - 1)):\n")
    _printf("        raise OverflowError('signed integer overflow')\n")
    _printf("    return r\n\n")
    _printf("def _shrs(a, b, n):\n")
    _printf("    if b < 0 or b >= n:\n")
    _printf("        raise OverflowError('shift exponent out of range')\n")
    _printf("    return a >> b\n\n")
    _printf("def _shlu(a, b, n):\n")
    _printf("    if b < 0 or b >= n:\n")
    _printf("        raise OverflowError('shift exponent out of range')\n")
    _printf("    return (a << b) & ((1 << n) - 1)\n\n")
    _printf("def _shru(a, b, n):\n")
    _printf("    if b < 0 or b >= n:\n")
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
        _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_neg','_rd','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_Ptr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_aset','_ainc','_arr','_slot','_malloc','_calloc','_free','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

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
        _printf("_FMTSZ={'b':1,'B':1,'h':2,'H':2,_I32:4,_U32:4,'q':8,'Q':8}\n")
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, loc_cap, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, cg_from, cg_to, n_cg, cg_cap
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
    src_cap = 262144
    src = _cast(_malloc(src_cap * 4, 6340), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 6342), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 6344), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 6346), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 6348), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 6349), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 6350), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 6351), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 6352), _I32)
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 6354), _I32)
    glb_ptr = _cast(_malloc(glb_cap * 4, 6355), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 6356), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 6357), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 6358), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 6359), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 6360), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 6361), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 6363), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 6364), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 6365), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 6366), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 6367), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 6368), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 6369), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 6370), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 6371), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 6372), _I32)
    esc_cap = 128
    esc_name = _cast(_malloc(esc_cap * 4, 6374), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 6377), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 6380), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 6381), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 6382), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 6383), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 6384), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 6386), _I32)
    pp_taken = _cast(_malloc(64 * 4, 6387), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 6391), _I32)
    in_pos = _cast(_malloc(32 * 4, 6392), _I32)
    in_end = _cast(_malloc(32 * 4, 6393), _I32)
    in_mac = _cast(_malloc(32 * 4, 6394), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 6398), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 6399), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 6400), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 6401), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 6402), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 6403), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 6405), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 6413), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 6414), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 6415), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 6416), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 6418), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 6421), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 6422), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 6424), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 6426), _I32)
    eu_mod = _cast(_malloc(128 * 4, 6427), _I32)
    eu_read = _cast(_malloc(128 * 4, 6428), _I32)
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"893"))
    def_mac_cstr(_str(b"EOF"), _str(b"-1"))
    def_mac_cstr(_str(b"BITINT_MAXWIDTH"), _str(b"64"))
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
                    if n_inc >= 64:
                        _fprintf(stderr, "error: too many -I include directories (limit 64)\n")
                        return 1
                    ds = pool_len
                    while argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 0:
                        pool_push(_rd(argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)], ((off := off + 1) - 1)) & 255)
                    pool_push(0)
                    inc_dirs[_i0 if (_i0 := ((n_inc := n_inc + 1) - 1)) >= 0 else _neg(inc_dirs, _i0)] = ds
                elif opt == 85:
                    ns = pool_len
                    while argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 0:
                        pool_push(_rd(argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)], ((off := off + 1) - 1)))
                    pool_push(0)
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
                        pool_push(ch)
                        nlen += 1
                        off += 1
                    pool_push(0)
                    if 1 if nlen == 0 or bad_name else 0:
                        _fprintf(stderr, "error: invalid -D macro name '%s'\n", argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)])
                        return 1
                    bs = pool_len
                    bl = 0
                    if argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] == 61:
                        off += 1
                        while argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] != 0:
                            pool_push(argv[arg_i if arg_i >= 0 else _neg(argv, arg_i)][off] & 255)
                            bl += 1
                            off += 1
                    else:
                        pool_push(49)
                        bl = 1
                    pool_push(0)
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
            pool_push(_rd(argv[arg_mod_idx if arg_mod_idx >= 0 else _neg(argv, arg_mod_idx)], ((k := k + 1) - 1)))
        pool_push(0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        k = 0
        while _rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], k) != 0:
            pool_push(_rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], ((k := k + 1) - 1)))
        pool_push(0)
    elif arg_file_idx >= 0:
        k = 0
        while _rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], k) != 0:
            pool_push(_rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], ((k := k + 1) - 1)))
        pool_push(0)
    elif self_mod >= 0:
        k = self_mod
        while pool[k if k >= 0 else _neg(pool, k)] != 0:
            pool_push(pool[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(pool, _i0)])
        pool_push(46)
        pool_push(99)
        pool_push(0)
    else:
        pool_push(60)
        pool_push(115)
        pool_push(116)
        pool_push(100)
        pool_push(105)
        pool_push(110)
        pool_push(62)
        pool_push(0)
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
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = ch
        ___fclose(fp)
    else:
        while 1:
            ch = _getchar()
            if ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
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
        out_cap = 1048576
        out_buf = _cast(_malloc(out_cap, 6620), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 6621), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 6622), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 6623), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 6625), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 6626), _I32)
        ci = 0
        while ci < fn_cap:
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
        _free(out_buf, 6760)
        _free(fn_out_s, 6760)
        _free(fn_out_e, 6760)
        _free(fn_live, 6760)
        _free(cg_from, 6760)
        _free(cg_to, 6760)
    _free(src, 6761)
    _free(pool, 6761)
    _free(ebuf, 6761)
    _free(str_buf, 6761)
    _free(loc_name, 6762)
    _free(loc_ptr, 6762)
    _free(loc_bt, 6762)
    _free(loc_arr, 6762)
    _free(loc_esc, 6762)
    _free(glb_name, 6763)
    _free(glb_ptr, 6763)
    _free(glb_bt, 6763)
    _free(glb_arr, 6763)
    _free(glb_file, 6763)
    _free(glb_line, 6763)
    _free(glb_stat, 6763)
    _free(glb_written, 6763)
    _free(fn_name, 6764)
    _free(fn_ret, 6764)
    _free(fn_ret_bt, 6764)
    _free(fn_def, 6764)
    _free(fn_file, 6764)
    _free(fn_line, 6764)
    _free(fn_stat, 6764)
    _free(fn_called, 6765)
    _free(fn_cfile, 6765)
    _free(fn_cline, 6765)
    _free(esc_name, 6765)
    _free(nn_loc_name, 6765)
    _free(mac_name, 6766)
    _free(mac_body, 6766)
    _free(mac_blen, 6766)
    _free(mac_def, 6766)
    _free(mac_busy, 6766)
    _free(pp_active, 6767)
    _free(pp_taken, 6767)
    _free(in_is_pool, 6768)
    _free(in_pos, 6768)
    _free(in_end, 6768)
    _free(in_mac, 6768)
    _free(ft_tok, 6769)
    _free(ft_num, 6769)
    _free(ft_id, 6769)
    _free(ft_uns, 6769)
    _free(ft_nstr, 6769)
    _free(ft_line, 6769)
    _free(ft_sbuf, 6769)
    _free(ext_name, 6770)
    _free(ext_mod, 6770)
    _free(ext_ptr, 6770)
    _free(ext_bt, 6770)
    _free(imp_mod, 6770)
    _free(lmap_py, 6771)
    _free(lmap_c, 6771)
    _free(inc_dirs, 6771)
    _free(eu_calls, 6771)
    _free(eu_mod, 6771)
    _free(eu_read, 6771)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(157,226),(158,227),(159,228),(160,229),(161,231),(162,232),(164,233),(165,234),(167,237),(168,238),(169,239),(170,240),(171,242),(172,243),(174,244),(175,245),(177,248),(179,249),(180,250),(181,251),(182,253),(184,256),(186,257),(187,258),(188,259),(189,261),(191,264),(193,265),(194,266),(195,267),(196,269),(198,273),(199,274),(200,275),(201,276),(203,277),(205,278),(206,280),(208,283),(209,284),(211,285),(213,286),(215,287),(217,288),(219,289),(221,290),(223,291),(225,292),(227,293),(229,294),(231,295),(233,296),(235,297),(237,298),(239,299),(241,300),(243,301),(245,304),(247,305),(248,306),(249,307),(250,309),(251,310),(253,313),(254,314),(256,317),(258,318),(259,319),(260,320),(263,321),(264,322),(266,326),(268,327),(269,328),(270,329),(273,330),(274,331),(276,335),(277,336),(278,337),(279,338),(280,339),(285,340),(290,341),(291,343),(292,345),(294,346),(296,349),(297,350),(298,351),(301,354),(302,355),(303,356),(305,357),(307,358),(310,361),(311,362),(312,363),(314,364),(316,365),(318,366),(320,367),(323,370),(325,371),(326,372),(327,373),(328,374),(329,376),(330,377),(332,379),(334,383),(335,384),(336,385),(337,386),(338,387),(340,391),(341,392),(342,393),(343,394),(346,395),(347,397),(349,398),(351,401),(352,402),(353,403),(354,404),(355,405),(357,409),(358,410),(359,411),(360,412),(361,413),(363,417),(364,418),(366,419),(368,420),(370,421),(372,422),(374,423),(376,424),(378,425),(380,426),(382,427),(384,428),(386,429),(388,430),(390,431),(392,432),(394,433),(396,434),(398,435),(400,436),(402,437),(404,438),(406,439),(408,445),(409,446),(410,447),(411,448),(413,449),(414,451),(416,454),(418,455),(419,456),(422,458),(423,459),(425,463),(427,464),(428,465),(429,466),(430,467),(431,468),(432,470),(433,471),(434,472),(436,476),(437,477),(438,478),(439,479),(440,480),(442,484),(443,485),(444,486),(446,489),(448,490),(449,491),(450,492),(451,493),(453,495),(455,499),(457,500),(458,501),(459,502),(461,505),(462,506),(463,507),(464,508),(466,509),(467,511),(469,514),(471,515),(473,516),(474,517),(475,518),(476,519),(477,520),(478,522),(479,523),(481,527),(483,528),(485,529),(486,530),(487,531),(488,532),(489,533),(490,535),(491,536),(493,540),(494,541),(496,542),(498,543),(500,544),(504,545),(506,546),(508,547),(510,548),(512,549),(514,550),(516,551),(518,552),(520,553),(522,554),(524,555),(526,556),(528,557),(530,558),(532,559),(534,560),(536,561),(538,562),(540,563),(542,564),(545,565),(547,568),(549,569),(551,570),(552,571),(553,572),(554,573),(555,574),(556,575),(557,577),(558,578),(559,579),(560,580),(561,581),(563,584),(565,585),(566,586),(567,587),(569,588),(570,590),(571,591),(572,592),(573,593),(574,595),(575,596),(576,597),(577,598),(578,599),(580,602),(581,603),(582,604),(583,605),(584,606),(585,607),(586,610),(587,611),(588,612),(589,614),(591,617),(592,618),(593,619),(594,620),(595,621),(596,622),(597,625),(599,626),(601,629),(602,630),(603,631),(604,632),(605,633),(606,634),(608,638),(609,639),(610,640),(611,641),(612,642),(614,644),(616,648),(617,649),(618,650),(619,651),(620,652),(622,653),(623,655),(625,658),(626,659),(627,660),(628,661),(629,662),(630,663),(633,664),(636,665),(639,666),(642,667),(645,668),(646,669),(647,670),(648,671),(650,672),(651,673),(653,675),(654,677),(655,679),(657,682),(658,683),(659,684),(660,685),(662,689),(663,690),(665,691),(667,692),(669,693),(671,696),(672,697),(674,698),(676,701),(677,702),(679,703),(681,704),(683,705),(685,708),(686,709),(688,710),(690,711),(692,714),(693,715),(695,718),(697,719),(698,720),(699,721),(701,722),(703,723),(705,724),(707,725),(708,726),(709,727),(710,728),(711,729),(712,731),(713,733),(715,737),(716,738),(717,739),(718,740),(720,741),(721,743),(723,746),(724,747),(725,748),(727,749),(729,752),(731,753),(732,754),(733,755),(734,756),(735,757),(736,758),(737,760),(738,761),(739,762),(740,763),(741,764),(742,765),(743,766),(744,768),(745,769),(746,770),(747,771),(748,772),(749,773),(751,776),(752,777),(753,778),(754,779),(757,780),(758,781),(759,782),(760,783),(763,784),(764,785),(766,788),(767,789),(768,790),(771,793),(773,794),(776,797),(778,798),(780,799),(781,800),(782,801),(784,805),(786,806),(787,807),(788,808),(789,809),(790,811),(791,812),(793,815),(795,816),(797,817),(798,818),(799,819),(800,820),(801,821),(803,825),(805,826),(806,827),(807,828),(808,829),(809,830),(810,832),(811,833),(812,834),(813,835),(814,837),(815,838),(816,839),(817,840),(818,842),(819,843),(820,844),(821,845),(823,846),(824,848),(825,849),(827,851),(828,852),(829,853),(830,855),(831,857),(833,861),(834,862),(836,863),(837,864),(839,865),(841,866),(843,871),(845,872),(846,873),(848,874),(849,875),(850,876),(851,878),(852,879),(853,880),(854,881),(855,882),(857,883),(858,884),(859,885),(860,886),(861,888),(862,889),(863,891),(864,892),(865,893),(866,894),(867,895),(868,897),(869,898),(870,899),(871,900),(872,901),(873,902),(874,904),(876,906),(877,907),(878,909),(879,910),(880,911),(881,913),(882,914),(884,915),(885,916),(886,918),(887,919),(888,920),(889,921),(890,922),(891,923),(892,924),(893,925),(894,926),(895,927),(896,929),(897,930),(898,931),(899,932),(900,934),(902,935),(903,936),(904,937),(905,938),(906,939),(907,940),(908,942),(909,943),(910,944),(911,946),(914,948),(915,949),(916,950),(917,951),(918,954),(919,955),(920,956),(921,957),(924,958),(925,959),(926,961),(927,962),(928,963),(929,965),(930,966),(931,967),(932,969),(933,970),(934,972),(935,973),(936,974),(937,975),(938,976),(939,977),(940,978),(941,979),(942,980),(943,981),(944,982),(945,984),(946,985),(947,986),(948,988),(949,989),(950,990),(951,991),(952,992),(953,993),(954,994),(955,995),(956,997),(957,999),(958,1000),(959,1002),(960,1003),(961,1004),(962,1006),(963,1007),(965,1010),(967,1011),(968,1012),(970,1013),(971,1014),(972,1015),(973,1017),(974,1018),(975,1019),(976,1020),(977,1021),(979,1022),(980,1024),(983,1025),(986,1026),(991,1027),(993,1030),(995,1031),(996,1032),(997,1033),(998,1034),(999,1035),(1001,1036),(1002,1037),(1003,1038),(1004,1039),(1005,1040),(1006,1041),(1008,1042),(1009,1043),(1010,1044),(1013,1045),(1015,1047),(1016,1048),(1017,1049),(1018,1050),(1019,1052),(1020,1053),(1021,1054),(1022,1055),(1023,1056),(1025,1058),(1026,1061),(1028,1063),(1029,1066),(1030,1067),(1032,1070),(1034,1071),(1035,1072),(1036,1073),(1037,1074),(1038,1075),(1040,1076),(1041,1077),(1042,1078),(1043,1079),(1044,1080),(1045,1081),(1047,1082),(1048,1083),(1049,1084),(1051,1086),(1052,1088),(1054,1090),(1055,1093),(1056,1094),(1058,1097),(1060,1098),(1061,1099),(1062,1100),(1063,1101),(1064,1102),(1066,1103),(1067,1104),(1068,1105),(1069,1106),(1070,1107),(1071,1108),(1073,1109),(1076,1110),(1077,1111),(1078,1112),(1079,1113),(1080,1114),(1082,1115),(1085,1116),(1087,1118),(1088,1121),(1089,1122),(1091,1125),(1093,1126),(1094,1127),(1095,1128),(1096,1129),(1097,1130),(1099,1131),(1100,1132),(1101,1133),(1102,1134),(1105,1135),(1108,1136),(1111,1137),(1115,1138),(1116,1139),(1117,1140),(1118,1141),(1119,1142),(1121,1143),(1123,1144),(1126,1145),(1128,1147),(1130,1148),(1132,1149),(1135,1150),(1136,1152),(1137,1154),(1138,1155),(1140,1158),(1142,1159),(1143,1160),(1144,1161),(1145,1162),(1146,1163),(1148,1164),(1149,1165),(1150,1166),(1151,1167),(1152,1168),(1153,1169),(1154,1170),(1155,1171),(1156,1172),(1157,1173),(1158,1174),(1159,1175),(1161,1177),(1162,1180),(1163,1181),(1165,1184),(1167,1185),(1168,1186),(1169,1187),(1170,1188),(1171,1189),(1173,1190),(1174,1191),(1175,1192),(1176,1193),(1177,1194),(1178,1195),(1179,1196),(1181,1198),(1182,1201),(1183,1202),(1185,1205),(1187,1206),(1188,1207),(1189,1208),(1190,1209),(1191,1210),(1193,1211),(1194,1212),(1195,1213),(1196,1214),(1197,1215),(1199,1217),(1200,1220),(1201,1221),(1203,1224),(1205,1225),(1206,1226),(1207,1227),(1208,1228),(1209,1229),(1211,1230),(1212,1231),(1213,1232),(1214,1233),(1215,1234),(1216,1235),(1217,1236),(1219,1238),(1220,1241),(1221,1242),(1223,1245),(1225,1246),(1226,1247),(1227,1248),(1228,1249),(1229,1250),(1231,1251),(1232,1252),(1233,1253),(1234,1254),(1235,1255),(1236,1256),(1238,1257),(1239,1258),(1240,1259),(1241,1260),(1243,1262),(1244,1265),(1245,1266),(1247,1269),(1249,1270),(1250,1271),(1251,1272),(1252,1273),(1253,1274),(1255,1275),(1256,1276),(1257,1277),(1258,1278),(1259,1279),(1260,1280),(1262,1281),(1263,1282),(1264,1283),(1265,1284),(1267,1286),(1268,1289),(1269,1290),(1271,1293),(1273,1294),(1274,1295),(1275,1296),(1277,1297),(1278,1298),(1279,1299),(1280,1300),(1281,1301),(1283,1302),(1284,1303),(1285,1304),(1286,1305),(1288,1306),(1289,1307),(1290,1308),(1291,1309),(1292,1311),(1293,1312),(1295,1313),(1296,1314),(1297,1315),(1298,1316),(1299,1317),(1300,1319),(1301,1320),(1303,1323),(1305,1324),(1306,1325),(1307,1326),(1308,1328),(1310,1331),(1312,1332),(1313,1333),(1314,1334),(1315,1335),(1316,1336),(1317,1337),(1318,1338),(1319,1339),(1320,1340),(1321,1341),(1322,1342),(1323,1343),(1324,1344),(1325,1345),(1326,1346),(1327,1347),(1328,1348),(1329,1351),(1330,1353),(1331,1354),(1332,1355),(1333,1356),(1334,1357),(1335,1358),(1337,1359),(1338,1360),(1339,1362),(1340,1363),(1341,1364),(1342,1365),(1343,1366),(1346,1367),(1347,1368),(1348,1369),(1350,1370),(1351,1371),(1352,1373),(1353,1374),(1354,1375),(1355,1376),(1356,1377),(1357,1378),(1359,1379),(1360,1380),(1361,1383),(1362,1384),(1363,1385),(1365,1386),(1366,1387),(1367,1389),(1368,1391),(1369,1392),(1370,1393),(1371,1394),(1372,1395),(1374,1396),(1375,1397),(1376,1398),(1378,1400),(1379,1401),(1382,1403),(1383,1405),(1384,1406),(1386,1410),(1388,1411),(1389,1412),(1390,1413),(1391,1414),(1392,1415),(1393,1416),(1394,1417),(1395,1418),(1396,1419),(1397,1420),(1400,1422),(1401,1423),(1404,1425),(1405,1426),(1406,1427),(1407,1428),(1409,1429),(1410,1431),(1411,1432),(1412,1433),(1415,1434),(1417,1436),(1418,1437),(1419,1439),(1420,1441),(1421,1442),(1422,1443),(1425,1444),(1427,1445),(1428,1446),(1429,1447),(1432,1448),(1433,1449),(1434,1450),(1437,1451),(1438,1452),(1439,1453),(1440,1456),(1441,1458),(1444,1459),(1445,1460),(1446,1462),(1447,1463),(1448,1464),(1449,1465),(1450,1466),(1451,1468),(1455,1469),(1459,1470),(1460,1471),(1461,1472),(1462,1473),(1463,1474),(1464,1475),(1465,1476),(1466,1477),(1467,1478),(1468,1479),(1469,1483),(1473,1484),(1474,1485),(1475,1486),(1476,1487),(1478,1490),(1480,1491),(1481,1492),(1482,1493),(1483,1494),(1484,1495),(1485,1496),(1486,1497),(1487,1498),(1488,1499),(1489,1500),(1490,1501),(1491,1502),(1492,1504),(1493,1505),(1494,1506),(1495,1507),(1496,1508),(1497,1509),(1498,1510),(1499,1511),(1500,1512),(1501,1513),(1502,1514),(1503,1516),(1504,1517),(1505,1518),(1506,1519),(1507,1520),(1508,1521),(1510,1522),(1511,1523),(1512,1524),(1513,1525),(1514,1526),(1515,1528),(1516,1529),(1517,1530),(1518,1531),(1519,1532),(1520,1533),(1521,1534),(1522,1535),(1523,1536),(1524,1537),(1527,1539),(1528,1542),(1529,1543),(1530,1544),(1531,1545),(1532,1546),(1533,1548),(1534,1549),(1536,1550),(1537,1551),(1538,1552),(1539,1553),(1540,1554),(1541,1555),(1542,1556),(1544,1558),(1545,1559),(1546,1560),(1547,1561),(1548,1562),(1549,1563),(1550,1564),(1552,1566),(1553,1567),(1554,1568),(1555,1569),(1556,1570),(1557,1571),(1558,1572),(1559,1573),(1562,1575),(1563,1576),(1566,1578),(1567,1579),(1568,1580),(1569,1581),(1571,1582),(1572,1584),(1576,1585),(1578,1586),(1579,1588),(1580,1589),(1581,1590),(1583,1591),(1584,1592),(1585,1593),(1586,1594),(1587,1595),(1588,1596),(1589,1597),(1590,1600),(1591,1602),(1592,1603),(1593,1605),(1595,1606),(1596,1607),(1597,1608),(1599,1612),(1600,1613),(1601,1614),(1602,1615),(1603,1616),(1604,1618),(1605,1619),(1606,1620),(1607,1621),(1608,1622),(1609,1623),(1610,1624),(1611,1625),(1612,1626),(1613,1627),(1614,1628),(1615,1630),(1616,1631),(1617,1632),(1619,1633),(1620,1636),(1621,1637),(1622,1638),(1623,1639),(1625,1640),(1626,1642),(1627,1643),(1628,1644),(1629,1645),(1630,1646),(1631,1648),(1632,1650),(1633,1651),(1634,1652),(1635,1653),(1636,1654),(1637,1656),(1638,1659),(1639,1660),(1640,1661),(1641,1662),(1642,1663),(1643,1664),(1645,1665),(1646,1667),(1647,1668),(1648,1669),(1649,1670),(1652,1671),(1653,1672),(1655,1673),(1656,1674),(1657,1676),(1658,1677),(1659,1679),(1660,1680),(1661,1681),(1662,1682),(1663,1683),(1665,1684),(1667,1685),(1668,1686),(1670,1687),(1671,1688),(1672,1689),(1673,1691),(1674,1692),(1675,1693),(1676,1694),(1677,1695),(1678,1696),(1679,1697),(1680,1698),(1681,1700),(1682,1701),(1683,1702),(1684,1703),(1685,1704),(1686,1705),(1688,1706),(1689,1707),(1690,1708),(1691,1710),(1692,1711),(1693,1713),(1694,1714),(1698,1715),(1701,1716),(1703,1717),(1705,1718),(1709,1719),(1711,1720),(1712,1721),(1713,1722),(1714,1723),(1718,1724),(1721,1725),(1723,1726),(1725,1727),(1726,1728),(1727,1732),(1729,1735),(1730,1736),(1732,1737),(1734,1738),(1736,1739),(1738,1742),(1739,1743),(1741,1744),(1743,1745),(1745,1746),(1747,1747),(1749,1750),(1751,1751),(1752,1752),(1753,1753),(1754,1754),(1755,1755),(1756,1756),(1757,1757),(1758,1758),(1759,1760),(1760,1761),(1763,1762),(1764,1763),(1765,1764),(1766,1765),(1768,1767),(1769,1768),(1770,1769),(1771,1770),(1773,1774),(1775,1775),(1776,1776),(1778,1779),(1780,1780),(1781,1781),(1782,1782),(1783,1783),(1785,1785),(1786,1787),(1787,1789),(1788,1790),(1789,1791),(1790,1792),(1792,1793),(1793,1795),(1794,1796),(1795,1797),(1796,1798),(1797,1799),(1798,1800),(1799,1801),(1800,1802),(1801,1803),(1802,1805),(1803,1806),(1804,1808),(1805,1809),(1806,1810),(1807,1812),(1808,1813),(1809,1814),(1810,1816),(1811,1817),(1813,1818),(1814,1820),(1815,1821),(1816,1822),(1817,1823),(1819,1824),(1820,1826),(1822,1827),(1823,1829),(1824,1832),(1825,1835),(1826,1836),(1827,1837),(1828,1838),(1829,1839),(1830,1840),(1831,1841),(1832,1842),(1833,1843),(1834,1844),(1836,1845),(1837,1847),(1838,1848),(1839,1849),(1840,1850),(1841,1851),(1842,1852),(1843,1853),(1845,1854),(1847,1857),(1848,1858),(1849,1859),(1851,1860),(1852,1863),(1853,1864),(1854,1865),(1855,1866),(1856,1867),(1857,1868),(1858,1869),(1861,1870),(1864,1871),(1865,1872),(1868,1873),(1869,1875),(1870,1876),(1871,1877),(1872,1878),(1873,1880),(1874,1881),(1875,1882),(1876,1883),(1877,1884),(1878,1885),(1881,1886),(1885,1887),(1888,1888),(1890,1889),(1892,1891),(1893,1893),(1894,1894),(1895,1898),(1896,1899),(1897,1900),(1898,1901),(1899,1902),(1900,1903),(1902,1905),(1903,1906),(1904,1908),(1906,1909),(1908,1910),(1909,1911),(1910,1912),(1911,1913),(1912,1914),(1913,1918),(1914,1919),(1915,1920),(1916,1921),(1917,1922),(1918,1923),(1919,1924),(1920,1925),(1922,1927),(1923,1928),(1924,1930),(1925,1932),(1927,1933),(1928,1934),(1929,1938),(1930,1939),(1931,1940),(1932,1941),(1935,1942),(1936,1943),(1937,1945),(1940,1946),(1941,1949),(1942,1950),(1943,1951),(1944,1952),(1945,1953),(1946,1954),(1947,1955),(1948,1956),(1949,1957),(1950,1959),(1951,1960),(1952,1961),(1953,1962),(1954,1963),(1955,1964),(1956,1965),(1957,1966),(1958,1967),(1959,1968),(1960,1969),(1961,1972),(1962,1973),(1965,1974),(1968,1975),(1971,1976),(1974,1977),(1977,1978),(1980,1979),(1983,1980),(1986,1981),(1989,1982),(1992,1983),(1995,1984),(1998,1985),(2001,1986),(2004,1987),(2007,1988),(2010,1989),(2013,1990),(2016,1991),(2019,1992),(2020,1993),(2021,1997),(2022,1998),(2024,1999),(2028,2000),(2032,2001),(2036,2002),(2040,2003),(2044,2004),(2048,2005),(2049,2006),(2051,2007),(2055,2008),(2059,2009),(2063,2010),(2067,2011),(2071,2012),(2075,2013),(2079,2014),(2083,2015),(2087,2016),(2091,2017),(2095,2019),(2096,2020),(2097,2021),(2099,2025),(2100,2026),(2101,2027),(2102,2028),(2103,2029),(2104,2030),(2105,2031),(2106,2032),(2107,2033),(2108,2035),(2110,2041),(2111,2042),(2113,2043),(2115,2044),(2117,2045),(2119,2048),(2120,2049),(2122,2052),(2123,2053),(2125,2054),(2127,2055),(2129,2058),(2130,2059),(2132,2060),(2134,2061),(2136,2062),(2138,2063),(2140,2064),(2142,2067),(2143,2068),(2144,2069),(2146,2070),(2148,2071),(2150,2072),(2152,2073),(2154,2076),(2155,2077),(2157,2081),(2158,2082),(2160,2083),(2162,2087),(2163,2088),(2164,2089),(2165,2090),(2167,2091),(2168,2092),(2169,2093),(2170,2094),(2171,2095),(2172,2096),(2173,2097),(2175,2098),(2177,2099),(2178,2101),(2179,2102),(2180,2103),(2181,2104),(2182,2105),(2183,2106),(2184,2107),(2186,2108),(2188,2110),(2190,2113),(2191,2114),(2193,2115),(2194,2116),(2195,2117),(2196,2118),(2197,2119),(2198,2120),(2200,2121),(2201,2123),(2203,2124),(2205,2125),(2207,2128),(2208,2129),(2209,2130),(2210,2131),(2212,2132),(2214,2133),(2215,2135),(2217,2136),(2218,2137),(2220,2140),(2221,2141),(2222,2142),(2223,2143),(2224,2144),(2225,2145),(2226,2146),(2227,2147),(2228,2149),(2230,2153),(2231,2154),(2232,2155),(2233,2156),(2234,2157),(2235,2158),(2236,2159),(2237,2160),(2238,2162),(2240,2166),(2241,2167),(2246,2168),(2249,2169),(2251,2170),(2252,2171),(2253,2172),(2255,2174),(2256,2175),(2257,2176),(2259,2180),(2260,2181),(2263,2182),(2266,2183),(2267,2184),(2268,2185),(2269,2186),(2271,2188),(2272,2189),(2273,2190),(2275,2194),(2276,2195),(2281,2196),(2284,2197),(2286,2198),(2287,2199),(2288,2200),(2290,2202),(2291,2203),(2292,2204),(2294,2208),(2295,2209),(2298,2210),(2301,2211),(2302,2212),(2303,2213),(2304,2214),(2306,2216),(2307,2217),(2308,2218),(2310,2223),(2312,2224),(2313,2225),(2314,2226),(2315,2227),(2319,2228),(2321,2230),(2322,2231),(2323,2232),(2324,2233),(2326,2236),(2327,2237),(2331,2238),(2333,2240),(2334,2241),(2335,2242),(2336,2243),(2337,2244),(2338,2245),(2339,2246),(2340,2247),(2341,2248),(2343,2253),(2344,2254),(2345,2255),(2346,2256),(2347,2257),(2351,2259),(2356,2260),(2357,2261),(2360,2264),(2361,2265),(2364,2266),(2365,2267),(2369,2269),(2370,2270),(2375,2271),(2376,2272),(2378,2273),(2380,2274),(2383,2279),(2385,2280),(2386,2281),(2387,2282),(2388,2283),(2389,2284),(2390,2285),(2392,2286),(2394,2287),(2396,2288),(2398,2289),(2400,2290),(2401,2291),(2402,2292),(2403,2293),(2404,2294),(2405,2295),(2406,2296),(2407,2298),(2408,2300),(2409,2301),(2410,2302),(2411,2303),(2412,2305),(2413,2306),(2414,2307),(2415,2308),(2416,2309),(2417,2310),(2418,2311),(2419,2312),(2420,2313),(2421,2314),(2422,2315),(2423,2316),(2424,2317),(2425,2318),(2426,2319),(2427,2320),(2428,2322),(2429,2324),(2431,2325),(2433,2326),(2435,2327),(2437,2330),(2439,2331),(2440,2332),(2441,2333),(2442,2334),(2443,2335),(2444,2336),(2446,2340),(2447,2341),(2448,2342),(2449,2343),(2453,2344),(2457,2345),(2463,2346),(2467,2349),(2468,2350),(2469,2351),(2470,2352),(2472,2353),(2474,2354),(2477,2355),(2479,2359),(2480,2360),(2481,2361),(2482,2362),(2484,2363),(2485,2365),(2487,2368),(2488,2369),(2489,2370),(2490,2371),(2492,2372),(2493,2374),(2495,2377),(2497,2378),(2498,2379),(2499,2380),(2500,2381),(2501,2382),(2502,2383),(2503,2384),(2504,2386),(2505,2387),(2506,2388),(2507,2389),(2508,2390),(2509,2391),(2511,2394),(2512,2395),(2513,2396),(2514,2397),(2516,2398),(2517,2400),(2519,2403),(2520,2404),(2521,2405),(2523,2406),(2525,2409),(2526,2410),(2527,2411),(2529,2412),(2530,2413),(2532,2414),(2533,2415),(2535,2416),(2537,2419),(2538,2420),(2539,2421),(2541,2422),(2542,2423),(2544,2424),(2546,2427),(2548,2428),(2549,2429),(2550,2430),(2551,2431),(2552,2432),(2553,2433),(2554,2434),(2555,2435),(2556,2436),(2557,2437),(2558,2438),(2559,2439),(2560,2441),(2561,2442),(2562,2443),(2563,2444),(2564,2445),(2565,2446),(2566,2448),(2567,2449),(2568,2450),(2569,2451),(2570,2452),(2571,2453),(2572,2454),(2574,2457),(2575,2458),(2576,2459),(2577,2460),(2578,2462),(2579,2463),(2581,2464),(2582,2465),(2583,2466),(2585,2468),(2586,2470),(2588,2473),(2590,2474),(2591,2475),(2592,2476),(2593,2477),(2596,2478),(2597,2479),(2598,2480),(2599,2481),(2600,2482),(2601,2483),(2602,2484),(2603,2485),(2604,2486),(2605,2487),(2606,2488),(2607,2489),(2608,2490),(2609,2491),(2610,2493),(2611,2494),(2613,2495),(2614,2496),(2615,2497),(2616,2499),(2617,2500),(2618,2501),(2619,2502),(2620,2503),(2621,2504),(2623,2505),(2624,2506),(2626,2507),(2628,2508),(2629,2511),(2630,2513),(2631,2514),(2632,2515),(2633,2516),(2634,2517),(2635,2518),(2636,2519),(2637,2520),(2638,2521),(2639,2523),(2640,2524),(2641,2527),(2642,2528),(2643,2529),(2644,2531),(2645,2532),(2646,2533),(2647,2535),(2648,2536),(2649,2537),(2650,2538),(2651,2539),(2652,2540),(2653,2541),(2654,2543),(2656,2546),(2657,2547),(2658,2548),(2659,2549),(2660,2550),(2661,2551),(2664,2552),(2665,2554),(2666,2555),(2667,2556),(2668,2557),(2669,2558),(2671,2559),(2673,2561),(2675,2565),(2676,2566),(2677,2567),(2678,2569),(2679,2570),(2680,2572),(2682,2575),(2683,2576),(2684,2577),(2685,2578),(2687,2579),(2688,2581),(2690,2585),(2691,2586),(2692,2587),(2695,2588),(2697,2589),(2698,2590),(2699,2591),(2701,2592),(2703,2594),(2705,2595),(2707,2599),(2708,2600),(2710,2601),(2711,2602),(2712,2603),(2713,2606),(2715,2609),(2717,2610),(2718,2611),(2719,2612),(2720,2613),(2721,2614),(2722,2615),(2723,2616),(2724,2617),(2725,2618),(2726,2619),(2727,2620),(2728,2621),(2729,2622),(2730,2623),(2731,2624),(2732,2625),(2733,2627),(2734,2628),(2736,2629),(2737,2630),(2738,2631),(2739,2633),(2740,2634),(2741,2635),(2742,2636),(2743,2637),(2744,2638),(2746,2639),(2747,2640),(2749,2641),(2751,2642),(2752,2645),(2753,2647),(2754,2648),(2755,2649),(2756,2650),(2757,2651),(2758,2652),(2762,2653),(2763,2654),(2764,2655),(2768,2656),(2769,2657),(2770,2658),(2771,2659),(2772,2661),(2773,2662),(2776,2664),(2777,2665),(2778,2666),(2779,2667),(2780,2669),(2781,2670),(2782,2671),(2784,2674),(2786,2676),(2788,2677),(2789,2678),(2790,2679),(2791,2681),(2792,2682),(2793,2683),(2794,2684),(2797,2685),(2798,2686),(2799,2687),(2801,2688),(2803,2689),(2804,2690),(2806,2691),(2807,2692),(2809,2693),(2810,2694),(2811,2695),(2812,2696),(2813,2699),(2814,2701),(2815,2703),(2816,2704),(2817,2705),(2818,2707),(2819,2708),(2820,2710),(2821,2711),(2822,2712),(2823,2713),(2824,2714),(2825,2715),(2826,2717),(2827,2719),(2828,2721),(2829,2722),(2831,2725),(2832,2726),(2833,2727),(2834,2728),(2836,2729),(2837,2731),(2839,2734),(2841,2735),(2842,2736),(2843,2737),(2844,2738),(2845,2739),(2846,2740),(2847,2741),(2848,2742),(2849,2743),(2850,2744),(2851,2745),(2852,2746),(2853,2747),(2855,2749),(2856,2750),(2857,2751),(2858,2752),(2859,2754),(2860,2755),(2861,2757),(2862,2759),(2863,2760),(2864,2761),(2865,2762),(2866,2763),(2867,2764),(2868,2765),(2869,2766),(2870,2767),(2871,2768),(2872,2769),(2873,2770),(2874,2771),(2875,2772),(2876,2773),(2877,2774),(2878,2775),(2879,2776),(2880,2777),(2885,2780),(2886,2781),(2887,2782),(2888,2783),(2889,2784),(2890,2785),(2891,2786),(2892,2787),(2893,2788),(2894,2789),(2895,2790),(2896,2791),(2898,2794),(2899,2795),(2901,2796),(2903,2797),(2905,2798),(2907,2799),(2909,2800),(2911,2801),(2912,2802),(2913,2803),(2915,2804),(2916,2806),(2918,2809),(2919,2810),(2920,2811),(2921,2812),(2923,2813),(2924,2815),(2926,2818),(2927,2819),(2928,2820),(2930,2821),(2931,2822),(2933,2823),(2934,2824),(2936,2825),(2938,2828),(2939,2829),(2941,2830),(2943,2831),(2945,2832),(2947,2833),(2949,2834),(2951,2835),(2953,2836),(2955,2837),(2957,2838),(2959,2839),(2961,2840),(2963,2841),(2965,2842),(2967,2843),(2969,2844),(2971,2849),(2973,2850),(2974,2851),(2975,2852),(2978,2853),(2979,2854),(2980,2855),(2981,2856),(2984,2857),(2985,2858),(2986,2859),(2987,2860),(2988,2861),(2989,2862),(2990,2863),(2991,2864),(2992,2865),(2993,2866),(2994,2868),(2995,2869),(2996,2870),(2997,2871),(2998,2872),(2999,2873),(3000,2874),(3002,2875),(3003,2876),(3004,2877),(3005,2878),(3006,2879),(3007,2880),(3008,2882),(3009,2883),(3010,2884),(3011,2885),(3012,2886),(3013,2887),(3016,2888),(3017,2889),(3018,2890),(3019,2891),(3020,2892),(3021,2893),(3022,2894),(3023,2895),(3024,2896),(3025,2897),(3026,2898),(3027,2899),(3028,2900),(3029,2901),(3030,2902),(3032,2903),(3033,2904),(3035,2906),(3036,2907),(3037,2908),(3038,2909),(3039,2911),(3040,2912),(3041,2913),(3042,2914),(3043,2915),(3044,2916),(3045,2917),(3046,2918),(3047,2919),(3048,2920),(3049,2922),(3050,2923),(3051,2924),(3054,2925),(3055,2926),(3056,2927),(3057,2928),(3058,2929),(3059,2931),(3060,2932),(3061,2933),(3062,2936),(3063,2937),(3064,2938),(3065,2939),(3066,2940),(3067,2941),(3068,2942),(3069,2943),(3070,2944),(3071,2945),(3072,2946),(3073,2947),(3074,2948),(3075,2949),(3076,2950),(3077,2951),(3078,2952),(3079,2953),(3080,2954),(3081,2955),(3082,2956),(3085,2957),(3086,2960),(3087,2961),(3088,2962),(3089,2963),(3090,2965),(3091,2966),(3092,2967),(3093,2968),(3096,2969),(3097,2972),(3098,2973),(3099,2974),(3100,2975),(3101,2976),(3102,2977),(3103,2978),(3104,2980),(3105,2981),(3106,2982),(3107,2983),(3108,2984),(3109,2986),(3110,2987),(3111,2988),(3112,2990),(3113,2991),(3114,2992),(3115,2993),(3116,2994),(3117,2996),(3119,2998),(3120,2999),(3121,3000),(3122,3001),(3123,3002),(3124,3003),(3125,3004),(3126,3005),(3127,3006),(3128,3007),(3129,3008),(3130,3009),(3131,3010),(3132,3011),(3135,3012),(3136,3013),(3137,3014),(3138,3015),(3139,3016),(3140,3018),(3141,3019),(3142,3020),(3143,3021),(3145,3023),(3146,3025),(3147,3026),(3148,3027),(3149,3028),(3152,3029),(3153,3030),(3154,3032),(3155,3033),(3158,3034),(3159,3036),(3160,3037),(3161,3038),(3162,3039),(3163,3040),(3164,3041),(3165,3042),(3166,3043),(3167,3044),(3168,3045),(3169,3046),(3170,3047),(3171,3048),(3172,3052),(3173,3053),(3174,3054),(3175,3055),(3176,3056),(3177,3057),(3178,3058),(3179,3059),(3180,3060),(3181,3061),(3182,3062),(3183,3063),(3184,3064),(3185,3065),(3186,3066),(3187,3067),(3190,3068),(3192,3069),(3193,3070),(3194,3071),(3196,3072),(3197,3073),(3198,3074),(3200,3075),(3203,3076),(3204,3077),(3206,3078),(3207,3079),(3210,3080),(3211,3081),(3213,3082),(3214,3083),(3216,3084),(3217,3085),(3218,3086),(3222,3087),(3223,3088),(3224,3089),(3227,3090),(3228,3091),(3232,3092),(3234,3093),(3237,3094),(3239,3096),(3241,3097),(3242,3098),(3243,3099),(3244,3100),(3247,3101),(3248,3102),(3251,3103),(3252,3105),(3253,3106),(3254,3107),(3255,3108),(3256,3109),(3257,3110),(3258,3111),(3259,3112),(3260,3113),(3261,3114),(3262,3118),(3263,3119),(3264,3120),(3265,3121),(3266,3122),(3267,3123),(3268,3124),(3269,3125),(3270,3126),(3271,3127),(3272,3128),(3273,3129),(3274,3130),(3275,3132),(3276,3133),(3277,3134),(3278,3135),(3279,3136),(3280,3137),(3281,3138),(3283,3139),(3284,3140),(3286,3141),(3289,3142),(3291,3143),(3292,3144),(3293,3145),(3294,3146),(3295,3147),(3296,3148),(3297,3149),(3298,3150),(3299,3151),(3300,3152),(3301,3153),(3302,3155),(3303,3156),(3304,3157),(3305,3158),(3306,3159),(3307,3160),(3308,3161),(3309,3162),(3310,3163),(3311,3164),(3312,3165),(3313,3166),(3314,3167),(3315,3168),(3317,3169),(3318,3170),(3320,3172),(3321,3173),(3322,3174),(3323,3175),(3324,3176),(3325,3177),(3326,3178),(3327,3179),(3328,3180),(3329,3182),(3331,3184),(3332,3185),(3333,3186),(3335,3187),(3336,3188),(3338,3191),(3339,3192),(3340,3193),(3341,3194),(3342,3196),(3343,3197),(3344,3199),(3345,3200),(3346,3201),(3347,3202),(3348,3203),(3349,3204),(3350,3205),(3351,3206),(3352,3207),(3353,3211),(3354,3212),(3355,3213),(3356,3214),(3357,3215),(3358,3216),(3362,3218),(3363,3220),(3364,3221),(3365,3222),(3366,3223),(3367,3224),(3368,3225),(3369,3226),(3371,3227),(3374,3228),(3375,3229),(3376,3230),(3377,3231),(3378,3232),(3379,3233),(3380,3234),(3381,3237),(3382,3238),(3383,3239),(3384,3240),(3385,3241),(3386,3242),(3388,3245),(3390,3246),(3391,3247),(3392,3248),(3393,3249),(3394,3250),(3395,3251),(3396,3252),(3397,3253),(3398,3254),(3399,3255),(3404,3256),(3405,3257),(3408,3258),(3410,3260),(3411,3261),(3412,3262),(3413,3263),(3414,3264),(3415,3265),(3416,3266),(3418,3269),(3419,3270),(3420,3271),(3421,3272),(3422,3273),(3423,3274),(3424,3276),(3425,3277),(3426,3278),(3427,3279),(3428,3280),(3429,3281),(3432,3282),(3433,3283),(3434,3284),(3435,3285),(3436,3286),(3437,3288),(3438,3289),(3439,3290),(3440,3291),(3441,3292),(3442,3293),(3443,3294),(3448,3295),(3449,3296),(3450,3297),(3451,3298),(3452,3299),(3453,3300),(3456,3301),(3457,3302),(3458,3303),(3459,3304),(3460,3305),(3461,3306),(3463,3307),(3464,3308),(3465,3309),(3467,3311),(3468,3312),(3469,3314),(3470,3315),(3471,3316),(3472,3317),(3474,3318),(3475,3319),(3476,3320),(3477,3322),(3478,3323),(3479,3324),(3481,3325),(3483,3326),(3485,3327),(3486,3328),(3487,3329),(3489,3331),(3490,3333),(3491,3334),(3492,3335),(3493,3336),(3494,3337),(3495,3338),(3497,3340),(3498,3341),(3502,3342),(3504,3344),(3505,3345),(3506,3346),(3507,3347),(3508,3349),(3509,3350),(3511,3352),(3512,3353),(3513,3354),(3514,3357),(3515,3358),(3516,3359),(3517,3360),(3518,3361),(3519,3362),(3520,3363),(3521,3364),(3522,3365),(3523,3366),(3524,3367),(3525,3368),(3526,3369),(3528,3370),(3529,3371),(3530,3372),(3531,3373),(3532,3374),(3534,3375),(3537,3376),(3538,3377),(3539,3378),(3540,3380),(3541,3381),(3542,3382),(3543,3383),(3544,3384),(3547,3385),(3548,3386),(3549,3387),(3550,3389),(3551,3390),(3552,3391),(3553,3392),(3554,3393),(3557,3394),(3558,3396),(3559,3397),(3560,3398),(3561,3400),(3562,3401),(3563,3402),(3564,3403),(3565,3404),(3566,3405),(3567,3406),(3568,3407),(3569,3408),(3570,3409),(3571,3410),(3572,3411),(3573,3412),(3578,3413),(3580,3415),(3582,3416),(3584,3417),(3585,3419),(3586,3420),(3593,3421),(3600,3422),(3602,3424),(3604,3425),(3605,3427),(3606,3428),(3607,3429),(3608,3430),(3609,3431),(3610,3432),(3611,3433),(3612,3434),(3613,3435),(3614,3436),(3615,3438),(3616,3439),(3617,3440),(3618,3441),(3619,3442),(3620,3443),(3621,3445),(3622,3446),(3623,3447),(3624,3448),(3625,3449),(3626,3450),(3627,3451),(3628,3452),(3629,3453),(3630,3454),(3631,3455),(3632,3456),(3633,3457),(3634,3458),(3635,3459),(3636,3460),(3638,3461),(3639,3462),(3640,3464),(3641,3465),(3642,3466),(3643,3467),(3644,3468),(3645,3469),(3646,3470),(3647,3471),(3648,3472),(3649,3473),(3650,3474),(3655,3475),(3657,3477),(3659,3478),(3661,3479),(3663,3482),(3665,3483),(3666,3485),(3667,3486),(3668,3487),(3669,3488),(3670,3489),(3671,3490),(3672,3491),(3673,3492),(3674,3493),(3675,3495),(3676,3496),(3677,3497),(3678,3498),(3679,3499),(3680,3500),(3681,3501),(3682,3502),(3685,3503),(3686,3504),(3687,3505),(3688,3506),(3689,3507),(3690,3508),(3691,3509),(3692,3510),(3693,3511),(3694,3512),(3695,3514),(3696,3515),(3697,3516),(3698,3517),(3699,3518),(3700,3519),(3701,3520),(3702,3521),(3703,3522),(3704,3523),(3705,3524),(3706,3525),(3707,3526),(3708,3527),(3709,3528),(3710,3529),(3711,3530),(3712,3531),(3715,3532),(3716,3533),(3720,3534),(3721,3535),(3722,3536),(3723,3537),(3724,3538),(3725,3539),(3726,3540),(3728,3541),(3731,3542),(3732,3543),(3734,3544),(3735,3545),(3736,3546),(3737,3547),(3738,3548),(3739,3549),(3743,3550),(3744,3551),(3745,3552),(3748,3553),(3749,3554),(3753,3555),(3756,3557),(3757,3558),(3758,3559),(3759,3560),(3760,3561),(3763,3562),(3764,3563),(3765,3565),(3766,3566),(3767,3567),(3768,3568),(3769,3569),(3770,3570),(3771,3571),(3772,3572),(3773,3573),(3774,3574),(3775,3576),(3777,3579),(3779,3580),(3780,3581),(3781,3582),(3782,3583),(3783,3584),(3784,3585),(3785,3586),(3788,3587),(3789,3588),(3790,3589),(3791,3590),(3792,3591),(3793,3592),(3794,3593),(3795,3594),(3796,3595),(3797,3596),(3798,3597),(3799,3598),(3800,3599),(3801,3600),(3802,3601),(3804,3602),(3807,3603),(3810,3605),(3814,3606),(3816,3607),(3817,3609),(3818,3610),(3822,3611),(3823,3612),(3826,3613),(3830,3614),(3833,3616),(3836,3617),(3837,3619),(3838,3620),(3839,3621),(3843,3622),(3844,3624),(3845,3625),(3848,3626),(3849,3627),(3851,3628),(3854,3629),(3855,3630),(3856,3631),(3857,3632),(3861,3633),(3862,3635),(3864,3637),(3865,3638),(3868,3639),(3869,3640),(3871,3641),(3874,3642),(3875,3643),(3876,3644),(3877,3646),(3878,3647),(3879,3648),(3880,3649),(3881,3650),(3882,3651),(3883,3652),(3885,3653),(3886,3654),(3887,3656),(3888,3657),(3889,3658),(3890,3659),(3891,3660),(3892,3661),(3895,3662),(3897,3665),(3899,3666),(3900,3667),(3901,3668),(3902,3669),(3903,3670),(3904,3671),(3905,3672),(3908,3673),(3909,3674),(3910,3675),(3911,3676),(3912,3677),(3913,3678),(3914,3679),(3915,3680),(3916,3681),(3917,3682),(3918,3683),(3919,3684),(3920,3685),(3922,3686),(3926,3687),(3927,3688),(3928,3689),(3929,3690),(3930,3691),(3931,3692),(3932,3693),(3933,3694),(3934,3695),(3938,3697),(3939,3698),(3940,3699),(3941,3700),(3942,3701),(3943,3702),(3945,3703),(3950,3704),(3953,3706),(3959,3707),(3961,3708),(3962,3710),(3963,3711),(3967,3712),(3968,3713),(3973,3714),(3977,3715),(3980,3717),(3985,3718),(3986,3720),(3987,3721),(3988,3722),(3989,3723),(3990,3724),(3991,3725),(3992,3726),(3994,3727),(3995,3728),(3996,3731),(3997,3732),(3998,3733),(3999,3734),(4000,3735),(4001,3736),(4004,3737),(4006,3740),(4008,3741),(4009,3742),(4010,3743),(4011,3744),(4012,3745),(4013,3746),(4014,3747),(4017,3748),(4018,3749),(4019,3750),(4020,3751),(4021,3752),(4022,3753),(4023,3754),(4024,3755),(4025,3756),(4026,3757),(4027,3758),(4028,3759),(4029,3760),(4032,3761),(4033,3762),(4040,3764),(4043,3765),(4044,3766),(4053,3769),(4056,3770),(4057,3771),(4065,3773),(4067,3775),(4068,3776),(4069,3777),(4070,3778),(4072,3779),(4075,3780),(4078,3782),(4082,3783),(4084,3784),(4086,3787),(4087,3788),(4090,3789),(4091,3790),(4092,3791),(4093,3794),(4094,3795),(4095,3796),(4096,3797),(4097,3798),(4098,3799),(4099,3800),(4101,3801),(4102,3802),(4103,3804),(4104,3805),(4105,3806),(4106,3807),(4107,3808),(4108,3809),(4111,3810),(4113,3813),(4115,3814),(4116,3815),(4117,3816),(4118,3817),(4119,3818),(4120,3819),(4121,3820),(4124,3821),(4125,3822),(4126,3823),(4127,3824),(4128,3825),(4129,3826),(4130,3827),(4131,3828),(4132,3829),(4133,3830),(4134,3831),(4135,3832),(4136,3833),(4137,3834),(4138,3835),(4139,3836),(4140,3839),(4141,3840),(4142,3841),(4143,3842),(4144,3843),(4146,3845),(4147,3847),(4149,3848),(4151,3849),(4154,3850),(4155,3851),(4156,3852),(4157,3853),(4158,3854),(4160,3856),(4161,3858),(4162,3859),(4163,3860),(4164,3861),(4165,3862),(4166,3863),(4167,3864),(4171,3866),(4172,3867),(4173,3868),(4174,3869),(4175,3870),(4176,3871),(4179,3872),(4182,3873),(4184,3876),(4186,3877),(4187,3878),(4188,3879),(4189,3880),(4190,3881),(4191,3882),(4192,3883),(4195,3884),(4196,3885),(4197,3886),(4198,3887),(4199,3888),(4200,3889),(4201,3890),(4202,3891),(4203,3892),(4204,3893),(4205,3894),(4206,3895),(4207,3896),(4208,3897),(4209,3898),(4210,3899),(4211,3902),(4212,3903),(4213,3904),(4214,3905),(4215,3906),(4217,3908),(4218,3910),(4221,3911),(4222,3912),(4223,3913),(4224,3914),(4225,3915),(4227,3917),(4228,3919),(4229,3920),(4230,3921),(4231,3922),(4232,3923),(4233,3924),(4234,3925),(4238,3927),(4239,3928),(4240,3929),(4241,3930),(4242,3931),(4243,3932),(4246,3933),(4249,3934),(4251,3937),(4253,3938),(4254,3939),(4255,3940),(4256,3941),(4257,3942),(4258,3943),(4259,3944),(4262,3945),(4263,3946),(4264,3947),(4265,3948),(4266,3949),(4267,3950),(4268,3951),(4271,3952),(4272,3953),(4273,3954),(4274,3955),(4277,3956),(4278,3957),(4279,3958),(4282,3959),(4283,3960),(4284,3961),(4285,3962),(4286,3963),(4287,3964),(4288,3965),(4289,3966),(4290,3967),(4291,3968),(4293,3969),(4294,3971),(4295,3972),(4296,3973),(4297,3974),(4298,3975),(4299,3976),(4302,3977),(4304,3980),(4306,3981),(4307,3982),(4308,3983),(4309,3984),(4310,3985),(4311,3986),(4312,3987),(4315,3988),(4316,3989),(4317,3990),(4318,3991),(4319,3992),(4320,3993),(4321,3994),(4322,3995),(4323,3996),(4324,3997),(4325,3998),(4328,3999),(4329,4000),(4330,4001),(4333,4002),(4334,4003),(4335,4004),(4336,4005),(4337,4006),(4338,4007),(4339,4008),(4340,4009),(4341,4010),(4342,4011),(4344,4012),(4345,4014),(4346,4015),(4347,4016),(4348,4017),(4349,4018),(4350,4019),(4353,4020),(4355,4023),(4357,4024),(4358,4025),(4359,4026),(4360,4027),(4361,4028),(4362,4029),(4363,4030),(4366,4031),(4367,4032),(4368,4033),(4369,4034),(4370,4035),(4371,4036),(4372,4037),(4373,4038),(4374,4039),(4375,4040),(4376,4041),(4379,4042),(4380,4043),(4381,4044),(4384,4045),(4385,4046),(4386,4047),(4387,4048),(4388,4049),(4389,4050),(4390,4051),(4391,4052),(4392,4053),(4393,4054),(4395,4055),(4396,4057),(4397,4058),(4398,4059),(4399,4060),(4400,4061),(4401,4062),(4404,4063),(4406,4066),(4408,4067),(4409,4068),(4410,4069),(4411,4070),(4412,4071),(4413,4072),(4414,4073),(4417,4074),(4418,4075),(4419,4076),(4420,4077),(4421,4078),(4422,4079),(4423,4080),(4424,4081),(4425,4082),(4426,4083),(4427,4084),(4428,4085),(4429,4086),(4430,4087),(4431,4088),(4432,4089),(4433,4090),(4434,4091),(4435,4092),(4439,4093),(4440,4095),(4441,4096),(4442,4097),(4443,4098),(4444,4099),(4445,4100),(4448,4101),(4450,4104),(4452,4105),(4453,4106),(4454,4107),(4455,4108),(4456,4109),(4457,4110),(4458,4111),(4461,4112),(4462,4113),(4463,4114),(4464,4115),(4465,4116),(4466,4117),(4467,4118),(4468,4119),(4469,4120),(4470,4121),(4471,4122),(4472,4123),(4473,4124),(4474,4125),(4475,4126),(4476,4127),(4477,4128),(4478,4129),(4479,4130),(4483,4131),(4484,4133),(4485,4134),(4486,4135),(4487,4136),(4488,4137),(4489,4138),(4492,4139),(4494,4142),(4496,4143),(4497,4144),(4498,4145),(4499,4146),(4500,4147),(4501,4148),(4502,4149),(4505,4150),(4506,4151),(4507,4152),(4508,4153),(4509,4154),(4510,4155),(4511,4156),(4512,4157),(4513,4158),(4514,4159),(4515,4160),(4516,4161),(4517,4162),(4518,4163),(4519,4164),(4520,4165),(4521,4166),(4522,4167),(4523,4168),(4524,4169),(4527,4170),(4528,4171),(4529,4172),(4530,4173),(4531,4174),(4534,4175),(4535,4176),(4536,4177),(4537,4178),(4538,4179),(4539,4180),(4540,4181),(4541,4182),(4542,4183),(4543,4184),(4544,4185),(4545,4187),(4546,4188),(4547,4189),(4548,4190),(4549,4191),(4550,4192),(4553,4193),(4555,4196),(4557,4197),(4558,4198),(4559,4199),(4560,4200),(4561,4201),(4562,4202),(4563,4203),(4564,4204),(4565,4205),(4566,4206),(4568,4207),(4571,4208),(4572,4209),(4573,4210),(4574,4211),(4575,4212),(4576,4213),(4577,4216),(4579,4218),(4580,4220),(4581,4221),(4582,4222),(4583,4223),(4584,4224),(4585,4225),(4586,4226),(4587,4227),(4589,4228),(4590,4229),(4591,4231),(4592,4232),(4593,4234),(4594,4235),(4595,4236),(4596,4237),(4597,4240),(4598,4241),(4599,4242),(4600,4243),(4601,4244),(4602,4245),(4603,4246),(4604,4247),(4605,4248),(4606,4250),(4608,4251),(4609,4252),(4610,4253),(4613,4254),(4614,4255),(4615,4256),(4616,4257),(4617,4258),(4618,4259),(4619,4260),(4620,4261),(4621,4262),(4622,4263),(4623,4264),(4624,4265),(4625,4266),(4626,4267),(4627,4268),(4629,4269),(4630,4270),(4631,4271),(4634,4272),(4637,4273),(4639,4274),(4640,4275),(4643,4276),(4646,4277),(4648,4278),(4649,4279),(4652,4280),(4655,4281),(4657,4282),(4658,4283),(4661,4284),(4667,4285),(4669,4286),(4670,4287),(4676,4288),(4677,4289),(4678,4290),(4680,4291),(4686,4293),(4691,4296),(4692,4297),(4694,4298),(4700,4300),(4704,4303),(4706,4305),(4707,4306),(4708,4307),(4709,4308),(4710,4309),(4711,4310),(4712,4311),(4713,4312),(4715,4313),(4716,4314),(4717,4315),(4718,4316),(4720,4318),(4721,4320),(4722,4321),(4725,4322),(4728,4323),(4730,4324),(4731,4325),(4734,4326),(4737,4327),(4739,4328),(4740,4329),(4743,4330),(4746,4331),(4748,4332),(4749,4333),(4752,4334),(4758,4335),(4760,4336),(4761,4337),(4767,4338),(4768,4339),(4769,4340),(4771,4341),(4777,4343),(4781,4346),(4782,4347),(4784,4348),(4790,4350),(4793,4353),(4794,4355),(4795,4356),(4796,4357),(4797,4358),(4798,4359),(4799,4360),(4800,4361),(4802,4362),(4803,4363),(4804,4367),(4805,4368),(4806,4369),(4807,4370),(4808,4371),(4810,4372),(4812,4373),(4813,4375),(4814,4376),(4815,4377),(4816,4378),(4817,4379),(4818,4380),(4819,4381),(4821,4382),(4824,4383),(4825,4384),(4826,4385),(4827,4386),(4828,4387),(4830,4388),(4831,4389),(4833,4390),(4834,4393),(4836,4395),(4837,4397),(4838,4398),(4839,4399),(4840,4400),(4841,4401),(4842,4402),(4843,4403),(4844,4404),(4846,4405),(4847,4406),(4848,4411),(4849,4413),(4851,4416),(4852,4417),(4854,4421),(4856,4422),(4857,4423),(4858,4424),(4859,4425),(4860,4426),(4861,4427),(4862,4428),(4863,4429),(4864,4430),(4865,4431),(4866,4432),(4868,4433),(4871,4434),(4876,4435),(4877,4436),(4878,4437),(4879,4440),(4881,4442),(4882,4444),(4883,4446),(4884,4447),(4885,4449),(4886,4450),(4887,4451),(4888,4452),(4889,4455),(4890,4456),(4891,4457),(4892,4458),(4893,4459),(4894,4460),(4895,4461),(4896,4462),(4897,4463),(4898,4464),(4899,4465),(4900,4466),(4902,4467),(4903,4468),(4904,4469),(4905,4470),(4907,4471),(4910,4472),(4911,4473),(4912,4474),(4913,4475),(4916,4476),(4917,4477),(4918,4478),(4920,4479),(4923,4480),(4924,4481),(4927,4482),(4929,4484),(4932,4485),(4933,4487),(4934,4492),(4935,4493),(4936,4494),(4937,4495),(4938,4496),(4939,4497),(4940,4498),(4941,4499),(4942,4500),(4943,4502),(4945,4503),(4948,4504),(4949,4505),(4950,4506),(4952,4507),(4953,4508),(4954,4509),(4955,4510),(4956,4511),(4957,4512),(4958,4513),(4959,4514),(4960,4515),(4965,4516),(4966,4517),(4969,4519),(4971,4522),(4972,4523),(4986,4524),(5004,4525),(5019,4526),(5021,4528),(5022,4529),(5036,4530),(5054,4531),(5069,4532),(5071,4534),(5072,4535),(5086,4536),(5104,4537),(5119,4538),(5121,4540),(5122,4541),(5129,4542),(5135,4543),(5140,4545),(5141,4546),(5148,4548),(5149,4549),(5159,4550),(5173,4551),(5188,4552),(5191,4555),(5201,4556),(5216,4557),(5218,4559),(5219,4563),(5220,4564),(5221,4565),(5222,4566),(5223,4567),(5225,4568),(5227,4569),(5228,4571),(5229,4572),(5230,4573),(5231,4574),(5232,4575),(5233,4576),(5234,4577),(5235,4578),(5236,4579),(5238,4580),(5241,4581),(5242,4582),(5243,4583),(5244,4584),(5245,4585),(5246,4586),(5247,4587),(5248,4588),(5249,4589),(5250,4590),(5251,4591),(5252,4592),(5253,4593),(5255,4595),(5256,4596),(5257,4597),(5258,4598),(5259,4599),(5261,4602),(5262,4604),(5263,4605),(5264,4608),(5266,4610),(5267,4612),(5268,4617),(5269,4620),(5270,4621),(5272,4627),(5273,4628),(5274,4629),(5275,4630),(5276,4631),(5277,4632),(5278,4634),(5280,4635),(5281,4636),(5282,4637),(5284,4640),(5285,4641),(5288,4642),(5291,4643),(5294,4644),(5297,4645),(5299,4648),(5300,4649),(5301,4650),(5302,4651),(5304,4652),(5305,4653),(5307,4654),(5309,4656),(5311,4659),(5312,4660),(5313,4661),(5314,4662),(5316,4663),(5317,4664),(5318,4666),(5320,4669),(5321,4670),(5322,4671),(5323,4672),(5325,4673),(5326,4674),(5327,4676),(5329,4679),(5330,4680),(5331,4681),(5332,4682),(5334,4683),(5335,4684),(5337,4685),(5340,4686),(5341,4688),(5343,4692),(5345,4693),(5346,4694),(5347,4695),(5348,4696),(5349,4697),(5354,4698),(5356,4699),(5357,4700),(5358,4701),(5359,4702),(5360,4703),(5361,4704),(5362,4705),(5363,4706),(5364,4708),(5365,4709),(5366,4710),(5367,4711),(5368,4712),(5369,4713),(5370,4714),(5371,4715),(5374,4716),(5375,4717),(5376,4718),(5377,4719),(5378,4720),(5380,4722),(5381,4724),(5382,4725),(5383,4726),(5384,4727),(5385,4728),(5386,4729),(5388,4730),(5391,4731),(5392,4732),(5393,4733),(5394,4734),(5395,4735),(5397,4736),(5398,4737),(5399,4738),(5400,4739),(5401,4740),(5403,4742),(5404,4744),(5406,4746),(5407,4747),(5408,4748),(5409,4749),(5410,4750),(5411,4751),(5413,4753),(5414,4755),(5415,4757),(5416,4758),(5417,4759),(5418,4760),(5419,4761),(5421,4762),(5424,4763),(5425,4764),(5426,4765),(5427,4766),(5428,4767),(5429,4768),(5430,4769),(5431,4770),(5432,4771),(5433,4772),(5434,4773),(5436,4775),(5437,4776),(5438,4777),(5440,4780),(5441,4781),(5442,4783),(5443,4784),(5446,4785),(5447,4787),(5449,4790),(5451,4791),(5452,4792),(5453,4793),(5454,4794),(5455,4795),(5458,4796),(5461,4797),(5462,4798),(5463,4800),(5464,4801),(5465,4802),(5466,4803),(5467,4805),(5468,4806),(5470,4809),(5471,4810),(5473,4811),(5475,4812),(5476,4813),(5477,4814),(5478,4815),(5479,4816),(5481,4817),(5483,4818),(5485,4819),(5486,4821),(5488,4824),(5489,4825),(5490,4826),(5491,4827),(5492,4828),(5493,4829),(5495,4830),(5497,4831),(5498,4833),(5499,4835),(5501,4836),(5502,4837),(5503,4838),(5504,4839),(5505,4840),(5507,4841),(5509,4842),(5511,4843),(5513,4844),(5514,4846),(5516,4849),(5517,4850),(5518,4851),(5519,4852),(5520,4853),(5521,4854),(5522,4855),(5523,4856),(5524,4857),(5525,4858),(5527,4859),(5528,4860),(5529,4861),(5530,4863),(5531,4864),(5532,4865),(5533,4867),(5534,4868),(5535,4869),(5536,4870),(5538,4871),(5539,4872),(5540,4873),(5542,4874),(5544,4877),(5545,4878),(5546,4879),(5547,4881),(5548,4882),(5549,4884),(5551,4887),(5552,4888),(5553,4889),(5554,4890),(5555,4891),(5556,4892),(5557,4893),(5558,4894),(5564,4895),(5570,4896),(5574,4897),(5575,4898),(5576,4899),(5577,4900),(5578,4901),(5579,4903),(5580,4904),(5581,4905),(5582,4907),(5583,4908),(5584,4909),(5585,4910),(5586,4911),(5587,4913),(5588,4914),(5589,4915),(5590,4916),(5591,4917),(5592,4918),(5593,4919),(5596,4920),(5599,4921),(5600,4923),(5602,4925),(5603,4927),(5606,4929),(5607,4931),(5609,4934),(5610,4935),(5611,4936),(5612,4937),(5613,4938),(5614,4939),(5615,4940),(5616,4941),(5618,4943),(5620,4947),(5622,4948),(5623,4949),(5624,4950),(5627,4951),(5630,4952),(5631,4954),(5632,4955),(5633,4956),(5634,4957),(5635,4958),(5636,4959),(5637,4960),(5638,4961),(5639,4962),(5640,4963),(5642,4964),(5643,4965),(5644,4966),(5645,4967),(5646,4968),(5647,4969),(5648,4970),(5649,4971),(5650,4972),(5651,4973),(5652,4974),(5653,4975),(5654,4976),(5655,4977),(5656,4978),(5657,4979),(5658,4980),(5659,4981),(5661,4982),(5662,4983),(5663,4984),(5664,4985),(5666,4987),(5667,4988),(5669,4989),(5670,4990),(5671,4991),(5672,4992),(5673,4995),(5674,4998),(5675,4999),(5676,5000),(5677,5001),(5678,5002),(5679,5003),(5680,5004),(5681,5005),(5682,5006),(5683,5007),(5685,5008),(5686,5009),(5687,5010),(5689,5011),(5690,5012),(5691,5013),(5692,5014),(5693,5015),(5694,5016),(5695,5017),(5696,5020),(5697,5021),(5698,5022),(5699,5023),(5700,5024),(5701,5027),(5702,5028),(5703,5029),(5704,5030),(5705,5031),(5708,5032),(5709,5033),(5710,5034),(5711,5035),(5712,5036),(5715,5038),(5717,5040),(5719,5041),(5720,5042),(5724,5043),(5727,5044),(5728,5045),(5731,5046),(5736,5047),(5737,5049),(5741,5050),(5745,5051),(5749,5052),(5752,5053),(5753,5054),(5756,5055),(5761,5056),(5762,5058),(5766,5059),(5767,5060),(5768,5061),(5769,5062),(5773,5063),(5774,5064),(5775,5065),(5777,5066),(5778,5067),(5779,5068),(5783,5069),(5784,5070),(5785,5071),(5789,5072),(5793,5073),(5798,5074),(5800,5075),(5801,5077),(5805,5078),(5806,5079),(5807,5080),(5809,5081),(5811,5082),(5812,5083),(5814,5084),(5816,5087),(5817,5088),(5819,5089),(5820,5090),(5821,5091),(5822,5092),(5823,5093),(5824,5094),(5825,5095),(5828,5096),(5830,5098),(5833,5099),(5834,5100),(5835,5101),(5838,5102),(5839,5104),(5841,5105),(5842,5106),(5844,5107),(5845,5108),(5846,5109),(5847,5110),(5848,5111),(5849,5112),(5850,5113),(5851,5114),(5852,5116),(5853,5118),(5854,5119),(5855,5120),(5856,5121),(5857,5122),(5858,5123),(5859,5124),(5860,5125),(5861,5126),(5863,5128),(5864,5131),(5865,5132),(5866,5133),(5867,5134),(5868,5135),(5869,5136),(5870,5137),(5871,5139),(5872,5142),(5873,5143),(5874,5144),(5876,5146),(5877,5147),(5878,5148),(5879,5149),(5882,5150),(5883,5152),(5884,5155),(5885,5156),(5886,5157),(5887,5158),(5888,5159),(5889,5160),(5891,5161),(5893,5162),(5894,5164),(5895,5166),(5896,5167),(5897,5168),(5898,5169),(5899,5170),(5900,5171),(5904,5172),(5905,5173),(5907,5174),(5908,5175),(5909,5176),(5913,5177),(5914,5178),(5915,5179),(5919,5180),(5920,5181),(5921,5182),(5923,5183),(5924,5185),(5925,5186),(5926,5187),(5927,5188),(5928,5189),(5929,5190),(5930,5191),(5931,5192),(5932,5193),(5933,5194),(5934,5195),(5935,5196),(5936,5197),(5937,5198),(5938,5199),(5939,5200),(5942,5201),(5944,5203),(5945,5204),(5947,5205),(5948,5206),(5949,5207),(5950,5208),(5951,5209),(5952,5210),(5953,5211),(5954,5212),(5955,5213),(5956,5214),(5957,5215),(5958,5216),(5961,5217),(5964,5219),(5966,5221),(5967,5222),(5969,5223),(5970,5224),(5971,5225),(5972,5226),(5973,5227),(5974,5229),(5975,5230),(5976,5231),(5977,5232),(5978,5233),(5979,5234),(5980,5235),(5981,5236),(5982,5237),(5983,5238),(5985,5240),(5986,5241),(5987,5242),(5988,5243),(5989,5244),(5990,5245),(5993,5246),(5996,5248),(5998,5250),(5999,5251),(6001,5252),(6002,5253),(6003,5254),(6004,5255),(6005,5256),(6006,5257),(6007,5259),(6008,5260),(6009,5261),(6010,5264),(6011,5265),(6012,5266),(6013,5267),(6014,5268),(6015,5269),(6016,5270),(6019,5272),(6020,5273),(6022,5274),(6025,5275),(6026,5276),(6027,5277),(6028,5280),(6030,5282),(6031,5284),(6032,5286),(6033,5287),(6034,5290),(6035,5291),(6036,5292),(6037,5293),(6038,5294),(6039,5295),(6041,5296),(6042,5299),(6043,5300),(6044,5301),(6045,5302),(6046,5303),(6047,5304),(6049,5305),(6050,5308),(6051,5309),(6052,5310),(6053,5311),(6054,5312),(6055,5313),(6057,5317),(6058,5318),(6059,5319),(6060,5320),(6061,5321),(6062,5322),(6063,5323),(6064,5324),(6066,5325),(6067,5327),(6068,5328),(6069,5329),(6070,5330),(6071,5331),(6073,5333),(6074,5335),(6075,5337),(6076,5339),(6079,5342),(6081,5343),(6082,5344),(6083,5345),(6084,5346),(6085,5347),(6087,5348),(6089,5349),(6090,5351),(6091,5352),(6092,5353),(6093,5354),(6094,5355),(6095,5356),(6096,5357),(6097,5359),(6098,5360),(6099,5361),(6104,5362),(6106,5363),(6107,5364),(6108,5366),(6109,5367),(6110,5368),(6111,5369),(6112,5370),(6113,5371),(6114,5372),(6115,5373),(6116,5374),(6117,5375),(6119,5376),(6120,5377),(6125,5378),(6126,5379),(6127,5380),(6128,5381),(6129,5382),(6130,5383),(6131,5385),(6132,5386),(6133,5387),(6134,5388),(6135,5389),(6136,5391),(6139,5392),(6140,5395),(6141,5398),(6142,5399),(6143,5400),(6144,5401),(6145,5402),(6146,5403),(6147,5404),(6148,5405),(6149,5406),(6150,5407),(6151,5408),(6152,5409),(6153,5410),(6156,5411),(6158,5413),(6159,5415),(6160,5416),(6161,5417),(6162,5418),(6163,5421),(6164,5422),(6165,5423),(6166,5424),(6167,5425),(6169,5426),(6171,5427),(6172,5428),(6173,5429),(6176,5430),(6179,5431),(6180,5432),(6181,5433),(6182,5434),(6185,5435),(6188,5436),(6189,5437),(6190,5438),(6191,5439),(6192,5440),(6193,5441),(6195,5443),(6198,5445),(6199,5446),(6200,5447),(6201,5448),(6202,5449),(6203,5450),(6204,5451),(6205,5452),(6207,5453),(6208,5454),(6209,5455),(6210,5456),(6211,5458),(6213,5459),(6214,5460),(6215,5461),(6216,5462),(6217,5463),(6218,5464),(6220,5465),(6221,5466),(6223,5467),(6224,5469),(6225,5470),(6226,5471),(6227,5472),(6228,5473),(6229,5474),(6230,5475),(6231,5476),(6232,5477),(6233,5478),(6234,5479),(6235,5480),(6236,5481),(6237,5482),(6238,5483),(6239,5484),(6241,5486),(6242,5487),(6243,5488),(6244,5489),(6245,5490),(6246,5491),(6247,5492),(6248,5493),(6249,5495),(6250,5497),(6251,5499),(6252,5500),(6253,5501),(6254,5502),(6255,5503),(6256,5504),(6257,5505),(6258,5506),(6259,5507),(6260,5508),(6261,5509),(6262,5510),(6263,5511),(6264,5512),(6267,5514),(6269,5517),(6270,5520),(6271,5521),(6272,5522),(6273,5523),(6274,5524),(6275,5525),(6276,5526),(6279,5527),(6282,5529),(6283,5530),(6284,5531),(6285,5532),(6287,5533),(6288,5534),(6289,5535),(6291,5536),(6292,5538),(6293,5539),(6294,5540),(6296,5541),(6298,5544),(6299,5545),(6300,5546),(6301,5547),(6302,5548),(6303,5549),(6304,5551),(6305,5552),(6306,5553),(6309,5554),(6311,5555),(6312,5556),(6313,5557),(6314,5558),(6315,5559),(6316,5560),(6317,5561),(6318,5562),(6319,5563),(6320,5565),(6321,5566),(6322,5567),(6323,5568),(6324,5569),(6325,5570),(6326,5571),(6327,5572),(6328,5573),(6329,5574),(6332,5575),(6333,5576),(6334,5577),(6335,5578),(6336,5579),(6337,5580),(6338,5581),(6339,5582),(6340,5583),(6341,5584),(6342,5585),(6343,5586),(6345,5588),(6346,5589),(6347,5590),(6348,5591),(6349,5592),(6350,5593),(6351,5594),(6352,5595),(6353,5596),(6354,5597),(6355,5599),(6356,5600),(6357,5601),(6358,5602),(6359,5603),(6360,5604),(6361,5605),(6362,5606),(6363,5607),(6364,5608),(6365,5609),(6368,5610),(6369,5611),(6372,5613),(6373,5614),(6374,5615),(6375,5616),(6376,5617),(6378,5619),(6379,5621),(6381,5629),(6382,5630),(6383,5631),(6384,5632),(6385,5633),(6386,5634),(6387,5635),(6388,5636),(6389,5637),(6390,5638),(6391,5639),(6392,5640),(6393,5641),(6394,5642),(6395,5643),(6396,5645),(6397,5646),(6398,5648),(6399,5649),(6400,5651),(6401,5652),(6402,5653),(6404,5655),(6405,5658),(6406,5659),(6407,5660),(6408,5661),(6409,5662),(6410,5663),(6411,5664),(6412,5665),(6413,5666),(6414,5667),(6415,5668),(6416,5669),(6417,5670),(6418,5671),(6419,5672),(6420,5673),(6421,5675),(6422,5676),(6423,5677),(6424,5678),(6425,5680),(6426,5681),(6427,5682),(6428,5683),(6430,5685),(6431,5686),(6432,5687),(6433,5688),(6434,5691),(6435,5692),(6436,5693),(6437,5694),(6438,5696),(6439,5697),(6440,5698),(6441,5699),(6442,5700),(6443,5701),(6444,5702),(6445,5703),(6446,5704),(6447,5705),(6448,5706),(6449,5707),(6450,5708),(6451,5710),(6452,5712),(6453,5713),(6454,5714),(6455,5715),(6456,5716),(6457,5717),(6458,5718),(6459,5719),(6460,5720),(6461,5722),(6462,5723),(6463,5725),(6464,5726),(6465,5728),(6466,5729),(6467,5730),(6468,5731),(6469,5733),(6470,5734),(6471,5735),(6472,5736),(6473,5737),(6474,5738),(6475,5739),(6476,5740),(6477,5741),(6478,5743),(6479,5744),(6480,5745),(6481,5746),(6482,5747),(6483,5748),(6484,5749),(6485,5750),(6486,5751),(6487,5752),(6488,5753),(6489,5754),(6490,5755),(6491,5756),(6492,5757),(6493,5758),(6494,5759),(6495,5760),(6496,5761),(6497,5762),(6498,5763),(6499,5764),(6500,5765),(6501,5766),(6502,5767),(6503,5768),(6504,5769),(6505,5770),(6506,5771),(6507,5772),(6508,5774),(6509,5775),(6510,5776),(6511,5777),(6512,5778),(6513,5780),(6514,5781),(6515,5782),(6516,5783),(6517,5784),(6518,5786),(6519,5787),(6520,5788),(6521,5789),(6522,5791),(6523,5792),(6524,5794),(6525,5795),(6526,5796),(6527,5797),(6528,5799),(6529,5800),(6530,5801),(6531,5803),(6532,5804),(6533,5806),(6534,5807),(6535,5808),(6536,5809),(6537,5811),(6538,5812),(6539,5813),(6540,5814),(6541,5815),(6542,5816),(6543,5817),(6544,5819),(6545,5820),(6546,5822),(6547,5823),(6548,5824),(6549,5825),(6550,5826),(6551,5827),(6552,5828),(6553,5829),(6554,5830),(6555,5831),(6556,5832),(6557,5833),(6558,5834),(6559,5835),(6560,5836),(6561,5837),(6562,5838),(6563,5839),(6564,5840),(6565,5841),(6566,5843),(6567,5844),(6568,5845),(6569,5846),(6570,5847),(6571,5848),(6572,5849),(6573,5850),(6574,5851),(6576,5853),(6577,5854),(6578,5856),(6579,5857),(6580,5859),(6581,5860),(6582,5863),(6583,5864),(6584,5865),(6585,5866),(6586,5867),(6587,5868),(6588,5869),(6589,5870),(6590,5871),(6591,5872),(6592,5874),(6593,5875),(6594,5876),(6595,5877),(6596,5878),(6597,5879),(6598,5880),(6599,5881),(6600,5883),(6601,5884),(6602,5885),(6603,5886),(6604,5887),(6605,5888),(6606,5889),(6607,5890),(6608,5892),(6609,5893),(6610,5894),(6611,5895),(6612,5896),(6613,5897),(6614,5899),(6615,5900),(6616,5901),(6617,5902),(6618,5903),(6619,5904),(6620,5905),(6621,5906),(6622,5907),(6623,5908),(6624,5909),(6625,5910),(6626,5911),(6627,5912),(6628,5914),(6629,5915),(6630,5916),(6631,5917),(6632,5918),(6633,5919),(6634,5920),(6635,5921),(6636,5922),(6637,5923),(6638,5924),(6639,5926),(6640,5927),(6641,5928),(6642,5929),(6643,5930),(6644,5931),(6645,5932),(6646,5933),(6647,5934),(6648,5935),(6649,5937),(6650,5938),(6651,5939),(6652,5941),(6653,5942),(6654,5944),(6655,5945),(6656,5946),(6657,5948),(6658,5949),(6659,5950),(6660,5951),(6661,5952),(6662,5953),(6663,5954),(6664,5955),(6665,5956),(6666,5957),(6667,5958),(6668,5959),(6669,5960),(6670,5961),(6671,5962),(6672,5963),(6673,5965),(6674,5966),(6675,5967),(6676,5968),(6677,5969),(6678,5970),(6679,5972),(6680,5973),(6681,5974),(6682,5975),(6683,5976),(6684,5977),(6685,5978),(6686,5979),(6687,5980),(6688,5982),(6689,5983),(6690,5984),(6691,5985),(6692,5986),(6693,5987),(6694,5988),(6695,5989),(6696,5990),(6697,5991),(6698,5992),(6699,5993),(6700,5994),(6701,5995),(6702,5996),(6703,5997),(6704,5998),(6705,5999),(6706,6000),(6707,6001),(6708,6002),(6709,6003),(6710,6004),(6711,6005),(6712,6006),(6713,6007),(6714,6008),(6715,6009),(6716,6010),(6717,6011),(6718,6012),(6719,6013),(6720,6014),(6721,6015),(6722,6016),(6723,6017),(6724,6018),(6725,6019),(6726,6020),(6727,6021),(6728,6022),(6729,6023),(6730,6025),(6731,6026),(6732,6027),(6733,6028),(6734,6029),(6735,6030),(6736,6032),(6737,6033),(6738,6034),(6739,6035),(6740,6036),(6741,6037),(6742,6038),(6743,6039),(6744,6040),(6745,6041),(6746,6043),(6747,6044),(6748,6045),(6749,6046),(6750,6047),(6751,6049),(6752,6051),(6753,6052),(6754,6053),(6755,6054),(6756,6055),(6757,6056),(6758,6058),(6759,6059),(6760,6060),(6761,6061),(6762,6062),(6763,6063),(6764,6064),(6765,6065),(6766,6066),(6767,6067),(6768,6068),(6769,6069),(6770,6070),(6771,6071),(6772,6072),(6773,6073),(6774,6074),(6775,6075),(6776,6076),(6777,6077),(6778,6078),(6779,6079),(6780,6080),(6781,6081),(6782,6082),(6783,6083),(6784,6084),(6785,6085),(6786,6086),(6787,6087),(6788,6088),(6789,6089),(6790,6090),(6791,6091),(6792,6092),(6793,6093),(6794,6094),(6795,6095),(6796,6096),(6797,6097),(6798,6098),(6799,6099),(6800,6100),(6801,6101),(6802,6102),(6803,6103),(6804,6104),(6805,6105),(6806,6106),(6807,6107),(6808,6108),(6809,6109),(6810,6110),(6811,6111),(6813,6113),(6814,6114),(6816,6119),(6817,6120),(6818,6121),(6819,6122),(6820,6123),(6822,6125),(6823,6127),(6825,6130),(6826,6131),(6827,6132),(6829,6133),(6830,6134),(6831,6135),(6832,6136),(6835,6137),(6836,6138),(6837,6139),(6839,6140),(6841,6141),(6842,6142),(6843,6143),(6844,6144),(6847,6145),(6848,6147),(6850,6150),(6851,6152),(6853,6155),(6854,6156),(6855,6157),(6856,6158),(6857,6159),(6860,6160),(6861,6161),(6863,6165),(6864,6166),(6865,6167),(6868,6168),(6869,6169),(6870,6170),(6871,6171),(6874,6173),(6876,6175),(6877,6177),(6878,6178),(6879,6179),(6880,6180),(6881,6181),(6882,6182),(6883,6183),(6884,6184),(6885,6185),(6886,6186),(6887,6188),(6889,6193),(6890,6194),(6891,6195),(6892,6196),(6893,6197),(6894,6198),(6895,6199),(6896,6200),(6897,6201),(6898,6202),(6899,6203),(6900,6204),(6901,6205),(6902,6206),(6903,6207),(6904,6208),(6905,6209),(6906,6210),(6907,6211),(6908,6212),(6909,6213),(6910,6214),(6911,6215),(6912,6216),(6913,6217),(6914,6218),(6915,6219),(6916,6220),(6917,6221),(6918,6222),(6919,6223),(6920,6225),(6921,6226),(6922,6227),(6923,6228),(6924,6229),(6925,6230),(6926,6231),(6927,6233),(6929,6234),(6931,6235),(6934,6236),(6937,6237),(6941,6238),(6943,6239),(6945,6240),(6947,6242),(6948,6243),(6951,6244),(6952,6245),(6953,6246),(6954,6247),(6955,6248),(6956,6250),(6958,6251),(6960,6252),(6962,6253),(6964,6254),(6966,6255),(6968,6256),(6970,6257),(6972,6258),(6973,6259),(6974,6260),(6975,6262),(6976,6263),(6977,6265),(6978,6266),(6979,6268),(6981,6269),(6983,6270),(6985,6271),(6987,6272),(6989,6273),(6991,6274),(6993,6275),(6995,6276),(6997,6277),(6999,6278),(7001,6279),(7002,6280),(7003,6282),(7005,6283),(7007,6284),(7009,6285),(7010,6286),(7011,6288),(7012,6289),(7013,6290),(7015,6291),(7016,6293),(7018,6294),(7020,6295),(7022,6296),(7024,6297),(7026,6298),(7028,6299),(7029,6300),(7030,6302),(7032,6303),(7034,6304),(7036,6305),(7038,6308),(7040,6309),(7041,6310),(7042,6311),(7043,6312),(7044,6313),(7045,6314),(7046,6315),(7047,6316),(7048,6317),(7049,6318),(7050,6319),(7051,6320),(7052,6321),(7053,6323),(7054,6324),(7055,6325),(7056,6326),(7057,6327),(7058,6328),(7059,6329),(7060,6330),(7061,6331),(7062,6332),(7064,6333),(7065,6335),(7066,6336),(7067,6339),(7068,6340),(7069,6341),(7070,6342),(7071,6343),(7072,6344),(7073,6345),(7074,6346),(7075,6347),(7076,6348),(7077,6349),(7078,6350),(7079,6351),(7080,6352),(7081,6353),(7082,6354),(7083,6355),(7084,6356),(7085,6357),(7086,6358),(7087,6359),(7088,6360),(7089,6361),(7090,6362),(7091,6363),(7092,6364),(7093,6365),(7094,6366),(7095,6367),(7096,6368),(7097,6369),(7098,6370),(7099,6371),(7100,6372),(7101,6373),(7102,6374),(7103,6375),(7104,6376),(7105,6377),(7106,6378),(7107,6379),(7108,6380),(7109,6381),(7110,6382),(7111,6383),(7112,6384),(7113,6385),(7114,6386),(7115,6387),(7116,6388),(7117,6389),(7118,6390),(7119,6391),(7120,6392),(7121,6393),(7122,6394),(7123,6395),(7124,6396),(7125,6397),(7126,6398),(7127,6399),(7128,6400),(7129,6401),(7130,6402),(7131,6403),(7132,6404),(7133,6405),(7134,6406),(7135,6407),(7136,6408),(7137,6409),(7138,6410),(7139,6411),(7140,6412),(7141,6413),(7142,6414),(7143,6415),(7144,6416),(7145,6417),(7146,6418),(7147,6419),(7148,6420),(7149,6421),(7150,6422),(7151,6423),(7152,6424),(7153,6425),(7154,6426),(7155,6427),(7156,6428),(7157,6429),(7158,6432),(7159,6433),(7160,6434),(7161,6435),(7162,6437),(7163,6438),(7164,6439),(7165,6440),(7166,6441),(7167,6442),(7168,6443),(7169,6444),(7170,6445),(7173,6446),(7174,6447),(7175,6448),(7176,6449),(7179,6450),(7180,6451),(7181,6452),(7182,6453),(7183,6454),(7184,6455),(7185,6456),(7186,6457),(7187,6458),(7188,6459),(7189,6460),(7190,6461),(7191,6462),(7192,6463),(7193,6464),(7194,6465),(7195,6466),(7196,6467),(7197,6468),(7198,6469),(7199,6471),(7200,6472),(7201,6473),(7202,6475),(7203,6476),(7204,6477),(7205,6479),(7207,6481),(7208,6482),(7209,6484),(7210,6485),(7211,6486),(7212,6487),(7213,6488),(7214,6489),(7215,6490),(7216,6491),(7217,6492),(7218,6494),(7219,6495),(7220,6496),(7221,6498),(7222,6499),(7223,6500),(7224,6501),(7225,6503),(7226,6504),(7228,6505),(7229,6506),(7230,6507),(7231,6508),(7232,6509),(7234,6510),(7235,6511),(7237,6513),(7238,6514),(7239,6515),(7240,6516),(7241,6517),(7242,6518),(7244,6519),(7246,6520),(7247,6521),(7248,6522),(7249,6524),(7250,6525),(7251,6526),(7252,6527),(7253,6529),(7254,6530),(7255,6531),(7256,6532),(7257,6533),(7258,6534),(7259,6535),(7260,6536),(7262,6539),(7263,6540),(7264,6542),(7265,6543),(7267,6546),(7268,6547),(7270,6550),(7271,6552),(7272,6555),(7273,6556),(7274,6557),(7275,6558),(7276,6559),(7277,6561),(7278,6565),(7279,6566),(7280,6567),(7281,6568),(7283,6569),(7284,6570),(7285,6571),(7286,6572),(7288,6573),(7289,6574),(7290,6575),(7291,6576),(7293,6577),(7297,6579),(7300,6580),(7303,6581),(7305,6586),(7306,6587),(7307,6588),(7308,6589),(7309,6590),(7310,6591),(7311,6593),(7312,6594),(7313,6595),(7315,6596),(7318,6597),(7319,6599),(7321,6601),(7322,6602),(7323,6603),(7325,6604),(7328,6605),(7329,6608),(7330,6609),(7331,6610),(7332,6611),(7333,6614),(7334,6615),(7335,6616),(7336,6617),(7337,6618),(7338,6619),(7339,6620),(7340,6621),(7341,6622),(7342,6623),(7343,6624),(7344,6625),(7345,6626),(7346,6627),(7347,6628),(7353,6630),(7354,6631),(7356,6633),(7357,6634),(7358,6635),(7359,6636),(7360,6637),(7361,6639),(7362,6640),(7363,6641),(7364,6642),(7365,6644),(7366,6645),(7367,6647),(7368,6648),(7369,6651),(7370,6652),(7371,6653),(7372,6654),(7373,6655),(7374,6656),(7375,6657),(7376,6658),(7377,6660),(7378,6663),(7379,6664),(7380,6665),(7381,6666),(7382,6667),(7383,6668),(7385,6670),(7386,6671),(7387,6673),(7388,6674),(7389,6675),(7390,6676),(7391,6677),(7392,6678),(7393,6679),(7394,6680),(7395,6681),(7396,6682),(7398,6683),(7401,6684),(7402,6686),(7403,6688),(7404,6689),(7405,6690),(7406,6691),(7408,6692),(7411,6693),(7412,6695),(7413,6697),(7414,6698),(7416,6700),(7417,6701),(7418,6702),(7420,6703),(7422,6705),(7423,6706),(7426,6707),(7427,6709),(7428,6710),(7431,6711),(7432,6712),(7435,6713),(7436,6714),(7438,6718),(7439,6719),(7440,6720),(7441,6721),(7442,6722),(7444,6723),(7445,6724),(7446,6726),(7447,6729),(7448,6730),(7449,6731),(7450,6732),(7451,6733),(7452,6734),(7453,6735),(7455,6736),(7458,6737),(7459,6739),(7460,6741),(7461,6742),(7462,6743),(7463,6744),(7465,6745),(7468,6746),(7469,6748),(7470,6750),(7471,6753),(7472,6754),(7473,6755),(7475,6756),(7476,6760),(7483,6761),(7487,6762),(7492,6763),(7500,6764),(7507,6765),(7512,6766),(7517,6767),(7519,6768),(7523,6769),(7530,6770),(7535,6771),(7541,6772),(7543,6773)]
if __name__ == '__main__':
    _run_main(main, 2)
