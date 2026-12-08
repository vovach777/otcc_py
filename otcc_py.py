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

def _wr(a, i, v):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer write')
    a[i] = v

def _wu(v, m):
    return v & m

def _ws(v, m, sb):
    return ((v & m) ^ sb) - sb

def _ainc(a, i, d):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer access')
    old = a[i]
    a[i] = old + d
    return old

def _ainc_u(a, i, d, m):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer access')
    old = a[i]
    a[i] = (old + d) & m
    return old

def _ainc_s(a, i, d, m, sb):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer access')
    old = a[i]
    a[i] = ((old + d) & m ^ sb) - sb
    return old

def _ainc_t(a, i, d, n):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer access')
    old = a[i]
    a[i] = _chks(old + d, n)
    return old

def _apre(a, i, d):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer access')
    nv = a[i] + d
    a[i] = nv
    return nv

def _apre_u(a, i, d, m):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer access')
    nv = (a[i] + d) & m
    a[i] = nv
    return nv

def _apre_s(a, i, d, m, sb):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer access')
    nv = ((a[i] + d) & m ^ sb) - sb
    a[i] = nv
    return nv

def _apre_t(a, i, d, n):
    if i < 0 and not isinstance(a, _Ptr):
        raise IndexError('[ASan] negative out-of-bounds pointer access')
    nv = _chks(a[i] + d, n)
    a[i] = nv
    return nv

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

__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_neg','_rd','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wr','_wu','_ws','_aset','_ainc','_ainc_u','_ainc_s','_ainc_t','_apre','_apre_u','_apre_s','_apre_t','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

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
fn_is_inl = 0
fn_inl_pos = 0
fn_inl_end = 0
fn_inl_np = 0
fn_inl_pbase = 0
fn_inl_busy = 0
n_fn = 0
fn_cap = 0
opt_no_inline = 0
inl_tok = 0
inl_num = 0
inl_id = 0
inl_uns = 0
inl_nstr = 0
inl_line = 0
inl_len = 0
inl_cap = 0
inl_pname = 0
inl_pptr = 0
inl_pbt = 0
inl_plen = 0
inl_pcap = 0
inl_sp = 0
inl_pos_st = 0
inl_end_st = 0
inl_sbase_st = 0
inl_np_st = 0
inl_uid = 0
sub_name = 0
sub_ebuf = 0
sub_prec = 0
sub_bt = 0
sub_ptr = 0
sub_nn = 0
sub_c = 0
sub_cv = 0
sub_u8 = 0
sub_len = 0
sub_cap = 0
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
    nb = _cast(_malloc(new_cap * 4, 270), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 272)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 281), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 283)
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
    if_raw = _cast(_malloc(rcap * 4, 1451), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1502), _I32)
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
    _free(if_raw, 1523)
    _free(if_exp_buf, 1524)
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
                fname = _cast(_malloc(256, 1662), 'B')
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
                pbuf = _cast(_malloc(512, 1699), 'B')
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
                _free(pbuf, 1730)
                _free(fname, 1731)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 1740), _I32)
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
                _free(hbuf, 1766)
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

def inl_load(idx):
    global src_line, tok, tok_num, tok_id, tok_is_uns, tok_num_str
    tok = inl_tok[idx if idx >= 0 else _neg(inl_tok, idx)]
    tok_num = inl_num[idx if idx >= 0 else _neg(inl_num, idx)]
    tok_id = inl_id[idx if idx >= 0 else _neg(inl_id, idx)]
    tok_is_uns = inl_uns[idx if idx >= 0 else _neg(inl_uns, idx)]
    tok_num_str = inl_nstr[idx if idx >= 0 else _neg(inl_nstr, idx)]
    src_line = inl_line[idx if idx >= 0 else _neg(inl_line, idx)]

def ft_restore(pos):
    global ft_pos
    ft_pos = pos
    ft_load(pos - 1)

def cur_tok_pos():
    if inl_sp > 0:
        return inl_pos_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_pos_st, _i0)]
    return ft_pos

def cur_tok_end():
    if inl_sp > 0:
        return inl_end_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_end_st, _i0)]
    return n_ft

def tok_at(p):
    if inl_sp > 0:
        return inl_tok[p if p >= 0 else _neg(inl_tok, p)]
    return ft_tok[p if p >= 0 else _neg(ft_tok, p)]

def tok_restore(pos):
    if inl_sp > 0:
        inl_pos_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_pos_st, _i0)] = pos
        inl_load(pos - 1)
    else:
        ft_restore(pos)

def is_assign_op(t):
    return 1 if (1 if (1 if t == 61 or (1 if t >= 30 and t <= 36 else 0) else 0) or (1 if t >= 141 and t <= 143 else 0) else 0) else 0

def next_tok():
    global src_pos, src_len, src_line, pool, pool_len, pool_cap, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, cur_in_pool, cur_mac, in_sp, ft_pos, err_count
    if inl_sp > 0:
        ip = inl_pos_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_pos_st, _i0)]
        if ip < inl_end_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_end_st, _i0)]:
            inl_load(ip)
            inl_pos_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_pos_st, _i0)] = ip + 1
        else:
            tok = 59
        return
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
            if pool_eq_lit(start, 105, 110, 108, 105, 110, 101, 0, 0):
                tok = 140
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
        if 1 if c == 38 and c2 == 61 else 0:
            src_pos += 2
            tok = 141
            return
        if 1 if c == 124 and c2 == 61 else 0:
            src_pos += 2
            tok = 142
            return
        if 1 if c == 94 and c2 == 61 else 0:
            src_pos += 2
            tok = 143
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
        elif opt_no_inline:
            e_s4(95, 119, 117, 40)
            ecopy(a)
            ech(44)
            ech(32)
            e_mask(n)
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
        elif 1 if dst_bt == 2 and opt_no_inline else 0:
            e_s4(95, 105, 56, 40)
            ecopy(a)
            ech(41)
            expr_prec = 100
        elif opt_no_inline:
            e_s4(95, 119, 115, 40)
            ecopy(a)
            ech(44)
            ech(32)
            e_mask(n)
            ech(44)
            ech(32)
            e_signbit(n)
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
        elif opt_no_inline:
            o_str(_str(b"_wu("))
            print_ebuf(a)
            o_str(_str(b", "))
            o_mask(n)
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
        elif opt_no_inline:
            o_str(_str(b"_ws("))
            print_ebuf(a)
            o_str(_str(b", "))
            o_mask(n)
            o_str(_str(b", "))
            o_signbit(n)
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

def e_mem_inc(arr_off, idx_off, ebt, is_inc, is_pre):
    global expr_is_ptr, expr_bt, expr_is_const, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    if 1 if ebt == 0 or ebt == 7 else 0:
        ebt = 1
    eu = bt_is_uns(ebt)
    en = bt_bits(ebt)
    s = epos
    if 1 if opt_trap and (0 if eu else 1) else 0:
        if is_pre:
            e_s6(95, 97, 112, 114, 101, 95)
        else:
            e_s6(95, 97, 105, 110, 99, 95)
        ech(116)
        ech(40)
        ecopy(arr_off)
        ech(44)
        ech(32)
        if idx_off < 0:
            ech(48)
        else:
            ecopy(idx_off)
        ech(44)
        ech(32)
        if is_inc:
            ech(49)
        else:
            ech(45)
            ech(49)
        ech(44)
        ech(32)
        e_int(en)
        ech(41)
    elif eu:
        if is_pre:
            e_s6(95, 97, 112, 114, 101, 95)
        else:
            e_s6(95, 97, 105, 110, 99, 95)
        ech(117)
        ech(40)
        ecopy(arr_off)
        ech(44)
        ech(32)
        if idx_off < 0:
            ech(48)
        else:
            ecopy(idx_off)
        ech(44)
        ech(32)
        if is_inc:
            ech(49)
        else:
            ech(45)
            ech(49)
        ech(44)
        ech(32)
        e_mask(en)
        ech(41)
    elif ebt != 1:
        if is_pre:
            e_s6(95, 97, 112, 114, 101, 95)
        else:
            e_s6(95, 97, 105, 110, 99, 95)
        ech(115)
        ech(40)
        ecopy(arr_off)
        ech(44)
        ech(32)
        if idx_off < 0:
            ech(48)
        else:
            ecopy(idx_off)
        ech(44)
        ech(32)
        if is_inc:
            ech(49)
        else:
            ech(45)
            ech(49)
        ech(44)
        ech(32)
        e_mask(en)
        ech(44)
        ech(32)
        e_signbit(en)
        ech(41)
    else:
        if is_pre:
            e_s6(95, 97, 112, 114, 101, 40)
        else:
            e_s6(95, 97, 105, 110, 99, 40)
        ecopy(arr_off)
        ech(44)
        ech(32)
        if idx_off < 0:
            ech(48)
        else:
            ecopy(idx_off)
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
    expr_bt = ebt
    expr_sz = bt_size(ebt)
    expr_prec = 100
    expr_nonneg = eu
    expr_is_const = 0
    expr_u8_ok = 1 if (1 if eu and en <= 8 else 0) else 0
    expr_is_var = 0
    return s

def e_mem_aug(arr_off, arr_var, idx_off, idx_var, idx_nn, ebt, op, rhs, rbt, rprec):
    global inl_uid, expr_is_ptr, expr_bt, expr_is_const, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var
    if 1 if ebt == 0 or ebt == 7 else 0:
        ebt = 1
    eu = bt_is_uns(ebt)
    en = bt_bits(ebt)
    ubt = bt_uac(ebt, rbt)
    do_t = 1 if (1 if opt_trap and (0 if eu else 1) else 0) else 0
    bind_p = 1 if (1 if idx_off < 0 and (0 if arr_var else 1) else 0) else 0
    bind_i = 1 if (1 if idx_off >= 0 and (0 if idx_var else 1) else 0) else 0
    uid = ((inl_uid := inl_uid + 1) - 1)
    p_ref = arr_off
    if bind_p:
        p_ref = epos
        ech(95)
        ech(112)
        e_int(uid)
        eend()
    i_ref = idx_off
    if bind_i:
        i_ref = epos
        ech(95)
        ech(105)
        e_int(uid)
        eend()
    old_e = epos
    if idx_off < 0:
        ecopy(p_ref)
        ech(91)
        ech(48)
        ech(93)
    elif 1 if (0 if opt_no_asan else 1) and (0 if idx_nn else 1) else 0:
        if opt_no_inline:
            e_s4(95, 114, 100, 40)
            ecopy(p_ref)
            ech(44)
            ech(32)
            ecopy(i_ref)
            ech(41)
        else:
            ecopy(p_ref)
            ech(91)
            ecopy(i_ref)
            e_s6(32, 105, 102, 32, 0, 0)
            ecopy(i_ref)
            e_s6(32, 62, 61, 32, 48, 32)
            e_s6(101, 108, 115, 101, 32, 95)
            e_s4(110, 101, 103, 40)
            ecopy(p_ref)
            ech(44)
            ech(32)
            ecopy(i_ref)
            ech(41)
            ech(93)
    else:
        ecopy(p_ref)
        ech(91)
        ecopy(i_ref)
        ech(93)
    eend()
    raw_e = epos
    raw_prec = 100
    if op == 30:
        if 1 if do_t and (0 if needs_conv(ubt, ebt) else 1) else 0:
            if en == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
            ecopy(old_e)
            e_s4(32, 43, 32, 0)
            ecopy_p(rhs, rprec, 11)
            if en != 32:
                ech(44)
                ech(32)
                e_int(en)
            ech(41)
            raw_prec = 100
        else:
            ecopy(old_e)
            e_s4(32, 43, 32, 0)
            ecopy_p(rhs, rprec, 11)
            raw_prec = 11
    elif op == 31:
        if 1 if do_t and (0 if needs_conv(ubt, ebt) else 1) else 0:
            if en == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
            ecopy(old_e)
            e_s4(32, 45, 32, 0)
            ecopy_p(rhs, rprec, 11)
            if en != 32:
                ech(44)
                ech(32)
                e_int(en)
            ech(41)
            raw_prec = 100
        else:
            ecopy(old_e)
            e_s4(32, 45, 32, 0)
            ecopy_p(rhs, rprec, 11)
            raw_prec = 11
    elif op == 32:
        if 1 if do_t and (0 if needs_conv(ubt, ebt) else 1) else 0:
            if en == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
            ecopy(old_e)
            e_s4(32, 42, 32, 0)
            ecopy_p(rhs, rprec, 12)
            if en != 32:
                ech(44)
                ech(32)
                e_int(en)
            ech(41)
            raw_prec = 100
        else:
            ecopy(old_e)
            e_s4(32, 42, 32, 0)
            ecopy_p(rhs, rprec, 12)
            raw_prec = 12
    elif op == 33:
        if do_t:
            if en == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
        e_s6(95, 99, 100, 105, 118, 40)
        ecopy(old_e)
        ech(44)
        ech(32)
        ecopy(rhs)
        ech(41)
        if do_t:
            if en != 32:
                ech(44)
                ech(32)
                e_int(en)
            ech(41)
        raw_prec = 100
    elif op == 34:
        e_s6(95, 99, 109, 111, 100, 40)
        ecopy(old_e)
        ech(44)
        ech(32)
        ecopy(rhs)
        ech(41)
        raw_prec = 100
    elif op == 35:
        if 1 if eu and opt_trap else 0:
            e_s6(95, 115, 104, 108, 117, 40)
            ecopy(old_e)
            ech(44)
            ech(32)
            ecopy(rhs)
            ech(44)
            ech(32)
            e_int(en)
            ech(41)
            raw_prec = 100
        elif do_t:
            if en == 32:
                e_s6(95, 115, 104, 108, 51, 50)
                ech(40)
            else:
                e_s6(95, 115, 104, 108, 115, 40)
            ecopy(old_e)
            ech(44)
            ech(32)
            ecopy(rhs)
            if en != 32:
                ech(44)
                ech(32)
                e_int(en)
            ech(41)
            raw_prec = 100
        else:
            ecopy(old_e)
            e_s4(32, 60, 60, 32)
            ecopy_p(rhs, rprec, 10)
            raw_prec = 10
    elif op == 36:
        if 1 if eu and opt_trap else 0:
            e_s6(95, 115, 104, 114, 117, 40)
            ecopy(old_e)
            ech(44)
            ech(32)
            ecopy(rhs)
            ech(44)
            ech(32)
            e_int(en)
            ech(41)
            raw_prec = 100
        elif do_t:
            if en == 32:
                e_s6(95, 115, 104, 114, 51, 50)
                ech(40)
            else:
                e_s6(95, 115, 104, 114, 115, 40)
            ecopy(old_e)
            ech(44)
            ech(32)
            ecopy(rhs)
            if en != 32:
                ech(44)
                ech(32)
                e_int(en)
            ech(41)
            raw_prec = 100
        else:
            ecopy(old_e)
            e_s4(32, 62, 62, 32)
            ecopy_p(rhs, rprec, 10)
            raw_prec = 10
    elif op == 141:
        ecopy(old_e)
        e_s4(32, 38, 32, 0)
        ecopy_p(rhs, rprec, 8)
        raw_prec = 8
    elif op == 142:
        ecopy(old_e)
        e_s4(32, 124, 32, 0)
        ecopy_p(rhs, rprec, 6)
        raw_prec = 6
    else:
        ecopy(old_e)
        e_s4(32, 94, 32, 0)
        ecopy_p(rhs, rprec, 7)
        raw_prec = 7
    eend()
    need_w = 0
    if eu:
        if 1 if (1 if (1 if (1 if (1 if (1 if op == 30 or op == 31 else 0) or op == 32 else 0) or op == 35 else 0) or op == 142 else 0) or op == 143 else 0) or needs_conv(ubt, ebt) else 0:
            need_w = 1
    elif 1 if ebt != 1 or needs_conv(ubt, ebt) else 0:
        if 1 if (0 if do_t else 1) or needs_conv(ubt, ebt) else 0:
            need_w = 1
    val_e = raw_e
    if need_w:
        val_e = epos
        e_wrap_bt(raw_e, raw_prec, ebt)
        eend()
    s = epos
    if 1 if bind_p or bind_i else 0:
        ech(40)
        ech(40)
        if bind_p:
            ecopy(p_ref)
            e_s4(32, 58, 61, 32)
            ecopy(arr_off)
        else:
            ecopy(i_ref)
            e_s4(32, 58, 61, 32)
            ecopy(idx_off)
        e_s4(41, 44, 32, 0)
    e_s6(95, 97, 115, 101, 116, 40)
    ecopy(p_ref)
    ech(44)
    ech(32)
    if idx_off < 0:
        ech(48)
    else:
        ecopy(i_ref)
    ech(44)
    ech(32)
    ecopy(val_e)
    ech(41)
    if 1 if bind_p or bind_i else 0:
        e_s6(41, 91, 45, 49, 93, 0)
    eend()
    expr_is_ptr = 0
    expr_bt = ebt
    expr_sz = bt_size(ebt)
    expr_prec = 100
    expr_nonneg = eu
    expr_is_const = 0
    expr_u8_ok = 1 if (1 if eu and en <= 8 else 0) else 0
    expr_is_var = 0
    return s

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
    if inl_sp > 0:
        return 0
    idx = find_loc(name_off)
    if idx >= 0:
        return loc_esc[idx if idx >= 0 else _neg(loc_esc, idx)]
    return 0

def get_sym_bt(name_off):
    idx = 0
    if inl_sp == 0:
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
    floc = _cast(_malloc(floc_cap * 4, 2807), _I32)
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
                            if 1 if (1 if nt == 61 or (1 if nt >= 28 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                                wr = 1
                        if wr:
                            glb_written[gidx if gidx >= 0 else _neg(glb_written, gidx)] = 1
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    _free(floc, 2899)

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
    cname = _cast(_malloc(c_cap * 4, 2939), _I32)
    cok = _cast(_malloc(c_cap * 4, 2940), _I32)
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
                        elif 1 if nt >= 141 and nt <= 143 else 0:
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
    _free(cname, 3048)
    _free(cok, 3049)

def find_fn(name_off):
    i = 0
    while i < n_fn:
        if pool_eq(fn_name[i], name_off):
            return i
        i += 1
    return -1

def reg_fn(name_off, ret_kind, ret_bt, def_kind, is_stat, dline):
    global fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, n_fn, fn_cap, err_count, fn_out_s, fn_out_e, fn_live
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
        fn_is_inl = grow_i32(fn_is_inl, n_fn, fn_cap)
        fn_inl_pos = grow_i32(fn_inl_pos, n_fn, fn_cap)
        fn_inl_end = grow_i32(fn_inl_end, n_fn, fn_cap)
        fn_inl_np = grow_i32(fn_inl_np, n_fn, fn_cap)
        fn_inl_pbase = grow_i32(fn_inl_pbase, n_fn, fn_cap)
        fn_inl_busy = grow_i32(fn_inl_busy, n_fn, fn_cap)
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
    fn_is_inl[n_fn if n_fn >= 0 else _neg(fn_is_inl, n_fn)] = 0
    fn_inl_pos[n_fn if n_fn >= 0 else _neg(fn_inl_pos, n_fn)] = 0
    fn_inl_end[n_fn if n_fn >= 0 else _neg(fn_inl_end, n_fn)] = 0
    fn_inl_np[n_fn if n_fn >= 0 else _neg(fn_inl_np, n_fn)] = 0
    fn_inl_pbase[n_fn if n_fn >= 0 else _neg(fn_inl_pbase, n_fn)] = 0
    fn_inl_busy[n_fn if n_fn >= 0 else _neg(fn_inl_busy, n_fn)] = 0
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
    idx = 0
    if inl_sp == 0:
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, inl_sp, inl_uid, sub_name, sub_ebuf, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_u8, sub_len, sub_cap, n_eu_calls, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_u8_ok, expr_sz, expr_prec, expr_nonneg, expr_is_var, cg_from, cg_to, n_cg, cg_cap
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
        if tok == 42:
            sp_t = cur_tok_pos()
            sp_e = epos
            next_tok()
            p_e = parse_unary()
            p_bt = expr_is_ptr
            if tok == 41:
                next_tok()
                if 1 if tok == 28 or tok == 29 else 0:
                    is_inc = tok == 28
                    next_tok()
                    return e_mem_inc(p_e, -1, p_bt, is_inc, 0)
            tok_restore(sp_t)
            epos = sp_e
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
            args = _cast(_malloc(32 * 4, 3301), _I32)
            arg_precs = _cast(_malloc(32 * 4, 3302), _I32)
            arg_bts = _cast(_malloc(32 * 4, 3303), _I32)
            arg_ptrs = _cast(_malloc(32 * 4, 3304), _I32)
            arg_cs = _cast(_malloc(32 * 4, 3305), _I32)
            arg_cvs = _cast(_malloc(32 * 4, 3306), _I32)
            arg_u8s = _cast(_malloc(32 * 4, 3307), _I32)
            arg_nns = _cast(_malloc(32 * 4, 3308), _I32)
            arg_vars = _cast(_malloc(32 * 4, 3309), _I32)
            nargs = 0
            is_pf = pool_eq_lit(name, 112, 114, 105, 110, 116, 102, 0, 0)
            is_fpf = pool_eq_lit(name, 102, 112, 114, 105, 110, 116, 102, 0)
            if tok != 41:
                while 1:
                    if 1 if (1 if (1 if (1 if is_pf and nargs == 0 else 0) or (1 if is_fpf and nargs == 1 else 0) else 0) and tok == 2 else 0) and str_is_plain_ascii() else 0:
                        if 1 if (1 if inl_sp == 0 and ft_pos < n_ft else 0) and (1 if ft_tok[ft_pos if ft_pos >= 0 else _neg(ft_tok, ft_pos)] == 44 or ft_tok[ft_pos if ft_pos >= 0 else _neg(ft_tok, ft_pos)] == 41 else 0) else 0:
                            ps = epos
                            e_py_str_body()
                            eend()
                            args[nargs] = ps
                            arg_precs[nargs] = 100
                            arg_bts[nargs] = 2
                            arg_ptrs[nargs] = 2
                            arg_cs[nargs] = 0
                            arg_cvs[nargs] = 0
                            arg_u8s[nargs] = 0
                            arg_nns[nargs] = 0
                            arg_vars[nargs] = 0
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
                    arg_bts[nargs] = expr_bt
                    arg_ptrs[nargs] = expr_is_ptr
                    arg_cs[nargs] = expr_is_const
                    arg_cvs[nargs] = expr_cval
                    arg_u8s[nargs] = expr_u8_ok
                    arg_nns[nargs] = expr_nonneg
                    arg_vars[nargs] = expr_is_var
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
                _free(args, 3386)
                _free(arg_precs, 3386)
                _free(arg_bts, 3386)
                _free(arg_ptrs, 3386)
                _free(arg_cs, 3387)
                _free(arg_cvs, 3387)
                _free(arg_u8s, 3387)
                _free(arg_nns, 3387)
                _free(arg_vars, 3387)
                expr_is_ptr = 0
                expr_bt = 1
                expr_is_const = 0
                expr_u8_ok = 0
                expr_sz = 4
                expr_prec = 100
                expr_nonneg = 1
                expr_is_var = 0
                return s
            inl_fi = find_fn(name)
            if 1 if (1 if (1 if (1 if (1 if (1 if (0 if opt_no_inline else 1) and (0 if in_sizeof else 1) else 0) and inl_fi >= 0 else 0) and fn_is_inl[inl_fi if inl_fi >= 0 else _neg(fn_is_inl, inl_fi)] else 0) and (0 if fn_inl_busy[inl_fi if inl_fi >= 0 else _neg(fn_inl_busy, inl_fi)] else 1) else 0) and nargs == fn_inl_np[inl_fi if inl_fi >= 0 else _neg(fn_inl_np, inl_fi)] else 0) and inl_sp < 16 else 0:
                pbase = fn_inl_pbase[inl_fi if inl_fi >= 0 else _neg(fn_inl_pbase, inl_fi)]
                ipos = fn_inl_pos[inl_fi if inl_fi >= 0 else _neg(fn_inl_pos, inl_fi)]
                iend = fn_inl_end[inl_fi if inl_fi >= 0 else _neg(fn_inl_end, inl_fi)]
                sbase = sub_len
                bind_names = _cast(_malloc(32 * 4, 3403), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 3404), _I32)
                nbind = 0
                k = 0
                while k < nargs:
                    pn = inl_pname[_i0 if (_i0 := pbase + k) >= 0 else _neg(inl_pname, _i0)]
                    pp = inl_pptr[_i0 if (_i0 := pbase + k) >= 0 else _neg(inl_pptr, _i0)]
                    pb = inl_pbt[_i0 if (_i0 := pbase + k) >= 0 else _neg(inl_pbt, _i0)]
                    uses = 0
                    ti = ipos
                    while ti < iend:
                        if 1 if inl_tok[ti if ti >= 0 else _neg(inl_tok, ti)] == 3 and pool_eq(inl_id[ti if ti >= 0 else _neg(inl_id, ti)], pn) else 0:
                            uses += 1
                        ti += 1
                    need_pconv = 1 if (1 if (1 if (1 if (1 if pp == 0 and pb != 1 else 0) and pb != 7 else 0) and needs_conv(arg_bts[k if k >= 0 else _neg(arg_bts, k)], pb) else 0) and (0 if (1 if arg_cs[k if k >= 0 else _neg(arg_cs, k)] and const_fits_bt(arg_cvs[k if k >= 0 else _neg(arg_cvs, k)], pb) else 0) else 1) else 0) else 0
                    ae = args[k if k >= 0 else _neg(args, k)]
                    aprec = arg_precs[k if k >= 0 else _neg(arg_precs, k)]
                    if need_pconv:
                        we = epos
                        e_wrap_bt(ae, aprec, pb)
                        eend()
                        ae = we
                        aprec = expr_prec
                    body_br = 0
                    ti = ipos
                    while ti < iend:
                        bt_t = inl_tok[ti if ti >= 0 else _neg(inl_tok, ti)]
                        if 1 if (1 if bt_t == 63 or bt_t == 24 else 0) or bt_t == 25 else 0:
                            body_br = 1
                            break
                        ti += 1
                    can_direct = 0
                    if 1 if (1 if arg_cs[k if k >= 0 else _neg(arg_cs, k)] and (0 if need_pconv else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if (0 if need_pconv else 1) and uses == 1 else 0) and nargs == 1 else 0) and (1 if arg_vars[k if k >= 0 else _neg(arg_vars, k)] or (0 if body_br else 1) else 0) else 0:
                        can_direct = 1
                    if sub_len >= sub_cap:
                        sub_cap = sub_cap * 2
                        sub_name = grow_i32(sub_name, sub_len, sub_cap)
                        sub_ebuf = grow_i32(sub_ebuf, sub_len, sub_cap)
                        sub_prec = grow_i32(sub_prec, sub_len, sub_cap)
                        sub_bt = grow_i32(sub_bt, sub_len, sub_cap)
                        sub_ptr = grow_i32(sub_ptr, sub_len, sub_cap)
                        sub_nn = grow_i32(sub_nn, sub_len, sub_cap)
                        sub_c = grow_i32(sub_c, sub_len, sub_cap)
                        sub_cv = grow_i32(sub_cv, sub_len, sub_cap)
                        sub_u8 = grow_i32(sub_u8, sub_len, sub_cap)
                    sub_name[sub_len if sub_len >= 0 else _neg(sub_name, sub_len)] = pn
                    if can_direct:
                        sub_ebuf[sub_len if sub_len >= 0 else _neg(sub_ebuf, sub_len)] = ae
                        sub_prec[sub_len if sub_len >= 0 else _neg(sub_prec, sub_len)] = aprec
                        sub_c[sub_len if sub_len >= 0 else _neg(sub_c, sub_len)] = arg_cs[k if k >= 0 else _neg(arg_cs, k)]
                        sub_cv[sub_len if sub_len >= 0 else _neg(sub_cv, sub_len)] = arg_cvs[k if k >= 0 else _neg(arg_cvs, k)]
                    else:
                        tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        bind_names[nbind] = tname
                        bind_exprs[nbind] = ae
                        nbind += 1
                        sub_ebuf[sub_len if sub_len >= 0 else _neg(sub_ebuf, sub_len)] = tname
                        sub_prec[sub_len if sub_len >= 0 else _neg(sub_prec, sub_len)] = 100
                        sub_c[sub_len if sub_len >= 0 else _neg(sub_c, sub_len)] = 0
                        sub_cv[sub_len if sub_len >= 0 else _neg(sub_cv, sub_len)] = 0
                    sub_bt[sub_len if sub_len >= 0 else _neg(sub_bt, sub_len)] = 1 if pp else pb
                    sub_ptr[sub_len if sub_len >= 0 else _neg(sub_ptr, sub_len)] = pp
                    sub_nn[sub_len if sub_len >= 0 else _neg(sub_nn, sub_len)] = 1 if (1 if pp == 0 and (1 if bt_is_uns(pb) or (1 if (0 if need_pconv else 1) and arg_nns[k if k >= 0 else _neg(arg_nns, k)] else 0) else 0) else 0) else 0
                    sub_u8[sub_len if sub_len >= 0 else _neg(sub_u8, sub_len)] = 1 if (1 if pp == 0 and (1 if (1 if bt_is_uns(pb) and bt_bits(pb) <= 8 else 0) or (1 if (0 if need_pconv else 1) and arg_u8s[k if k >= 0 else _neg(arg_u8s, k)] else 0) else 0) else 0) else 0
                    sub_len += 1
                    k += 1
                sv_tok = tok
                sv_num = tok_num
                sv_id = tok_id
                sv_uns = tok_is_uns
                sv_nstr = tok_num_str
                sv_line = src_line
                fn_inl_busy[inl_fi if inl_fi >= 0 else _neg(fn_inl_busy, inl_fi)] = 1
                inl_pos_st[inl_sp if inl_sp >= 0 else _neg(inl_pos_st, inl_sp)] = ipos
                inl_end_st[inl_sp if inl_sp >= 0 else _neg(inl_end_st, inl_sp)] = iend
                inl_sbase_st[inl_sp if inl_sp >= 0 else _neg(inl_sbase_st, inl_sp)] = sbase
                inl_np_st[inl_sp if inl_sp >= 0 else _neg(inl_np_st, inl_sp)] = nargs
                inl_sp += 1
                next_tok()
                body_e = parse_expr()
                body_prec = expr_prec
                body_bt = expr_bt
                body_nn = expr_nonneg
                body_c = expr_is_const
                body_cv = expr_cval
                body_u8 = expr_u8_ok
                inl_sp -= 1
                fn_inl_busy[inl_fi if inl_fi >= 0 else _neg(fn_inl_busy, inl_fi)] = 0
                sub_len = sbase
                tok = sv_tok
                tok_num = sv_num
                tok_id = sv_id
                tok_is_uns = sv_uns
                tok_num_str = sv_nstr
                src_line = sv_line
                rptr = fn_ret[inl_fi if inl_fi >= 0 else _neg(fn_ret, inl_fi)]
                rbt = 1 if rptr else fn_ret_bt[inl_fi if inl_fi >= 0 else _neg(fn_ret_bt, inl_fi)]
                if 1 if (1 if (1 if rptr == 0 and rbt != 7 else 0) and needs_conv(body_bt, rbt) else 0) and (0 if (1 if body_c and const_fits_bt(body_cv, rbt) else 0) else 1) else 0:
                    we = epos
                    e_wrap_bt(body_e, body_prec, rbt)
                    eend()
                    body_e = we
                    body_prec = expr_prec
                    body_c = 0
                res_e = body_e
                res_prec = body_prec
                if nbind > 0:
                    res_e = epos
                    ech(40)
                    bi = 0
                    while bi < nbind:
                        ech(40)
                        ecopy(bind_names[bi])
                        e_s4(32, 58, 61, 32)
                        ecopy(bind_exprs[bi])
                        e_s4(41, 44, 32, 0)
                        bi += 1
                    ecopy(body_e)
                    e_s6(41, 91, 45, 49, 93, 0)
                    eend()
                    res_prec = 100
                _free(bind_names, 3525)
                _free(bind_exprs, 3525)
                _free(args, 3526)
                _free(arg_precs, 3526)
                _free(arg_bts, 3526)
                _free(arg_ptrs, 3526)
                _free(arg_cs, 3527)
                _free(arg_cvs, 3527)
                _free(arg_u8s, 3527)
                _free(arg_nns, 3527)
                _free(arg_vars, 3527)
                expr_is_ptr = rptr
                expr_bt = rbt
                expr_sz = 8 if rptr else bt_size(rbt)
                expr_prec = res_prec
                expr_nonneg = 1 if (1 if rptr == 0 and (1 if bt_is_uns(rbt) or body_nn else 0) else 0) else 0
                expr_is_const = body_c if nbind == 0 else 0
                expr_cval = body_cv
                expr_u8_ok = 1 if (1 if rptr == 0 and (1 if (1 if bt_is_uns(rbt) and bt_bits(rbt) <= 8 else 0) or body_u8 else 0) else 0) else 0
                expr_is_var = 0
                return res_e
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
            _free(args, 3560)
            _free(arg_precs, 3560)
            _free(arg_bts, 3560)
            _free(arg_ptrs, 3560)
            _free(arg_cs, 3561)
            _free(arg_cvs, 3561)
            _free(arg_u8s, 3561)
            _free(arg_nns, 3561)
            _free(arg_vars, 3561)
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
                na = epos
                e_py_ident(name)
                eend()
                return e_mem_inc(na, -1, vbt, is_inc, 0)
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
            cur = -1
            if inl_sp > 0:
                sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
                snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
                si = 0
                while si < snp:
                    if pool_eq(sub_name[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_name, _i0)], name):
                        apk = sub_ptr[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_ptr, _i0)]
                        cur = sub_ebuf[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_ebuf, _i0)]
                        break
                    si += 1
            if cur < 0:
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
                    ebt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
                    return e_mem_inc(cur, idx, ebt, is_inc, 0)
                nxt = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if idx_nn else 1) else 0:
                    if 1 if depth == 1 and (0 if opt_no_inline else 1) else 0:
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
        if inl_sp > 0:
            sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
            snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
            si = 0
            while si < snp:
                if pool_eq(sub_name[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_name, _i0)], name):
                    k = sb + si
                    expr_is_ptr = sub_ptr[k if k >= 0 else _neg(sub_ptr, k)]
                    expr_bt = sub_bt[k if k >= 0 else _neg(sub_bt, k)]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = sub_prec[k if k >= 0 else _neg(sub_prec, k)]
                    expr_nonneg = sub_nn[k if k >= 0 else _neg(sub_nn, k)]
                    expr_is_const = sub_c[k if k >= 0 else _neg(sub_c, k)]
                    expr_cval = sub_cv[k if k >= 0 else _neg(sub_cv, k)]
                    expr_u8_ok = sub_u8[k if k >= 0 else _neg(sub_u8, k)]
                    expr_is_var = 0
                    return sub_ebuf[k if k >= 0 else _neg(sub_ebuf, k)]
                si += 1
        eu_note_read(name)
        s = epos
        lesc = is_loc_esc(name)
        if lesc:
            e_py_ident(name)
            ech(91)
            ech(48)
            ech(93)
        elif 1 if inl_sp > 0 and find_loc(name) >= 0 else 0:
            e_s6(103, 108, 111, 98, 97, 108)
            e_s6(115, 40, 41, 91, 39, 0)
            e_py_ident(name)
            ech(39)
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
            saved_ft = cur_tok_pos()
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
                tok_restore(saved_ft)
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
        saved_ft = cur_tok_pos()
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
        if 1 if ft_mode or inl_sp > 0 else 0:
            tok_restore(saved_ft)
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
        if tok == 42:
            next_tok()
            p_e = parse_unary()
            p_bt = expr_is_ptr
            return e_mem_inc(p_e, -1, p_bt, is_inc, 1)
        if tok == 40:
            next_tok()
            if tok == 42:
                next_tok()
                p_e = parse_unary()
                p_bt = expr_is_ptr
                expect(41)
                return e_mem_inc(p_e, -1, p_bt, is_inc, 1)
            if tok == 3:
                aname = tok_id
                next_tok()
                if tok == 91:
                    next_tok()
                    idx = parse_expr()
                    expect(93)
                    expect(41)
                    cur = epos
                    e_py_ident(aname)
                    eend()
                    return e_mem_inc(cur, idx, is_sym_ptr(aname), is_inc, 1)
            err_loc()
            _fprintf(stderr, "invalid lvalue for prefix ++/--\n")
            _exit(1)
        name = tok_id
        eu_note_mod(name)
        next_tok()
        if tok == 91:
            next_tok()
            idx = parse_expr()
            expect(93)
            apk = is_sym_ptr(name)
            cur = epos
            e_py_ident(name)
            eend()
            return e_mem_inc(cur, idx, apk, is_inc, 1)
        vpk = is_sym_ptr(name)
        vbt = get_sym_bt(name)
        vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
        vn = bt_bits(vbt)
        s = epos
        if is_loc_esc(name):
            na = epos
            e_py_ident(name)
            eend()
            return e_mem_inc(na, -1, vbt, is_inc, 1)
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
        saved_ft = cur_tok_pos()
        saved_epos = epos
        next_tok()
        lhs = parse_unary()
        lptr_bt = expr_is_ptr
        lhs_var = 0
        if is_assign_op(tok):
            op = tok
            next_tok()
            rhs = parse_assign()
            rbt = expr_bt
            rprec = expr_prec
            rc = expr_is_const
            rcv = expr_cval
            ru8 = expr_u8_ok
            if op != 61:
                return e_mem_aug(lhs, lhs_var, -1, 1, 1, lptr_bt, op, rhs, rbt, rprec)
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
        tok_restore(saved_ft)
        epos = saved_epos
    if tok == 3:
        saved_ft = cur_tok_pos()
        name = tok_id
        next_tok()
        if is_assign_op(tok):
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
                elif op == 36:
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
                elif op == 141:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 38, 32)
                    ecopy_p(rhs, rprec, 8)
                elif op == 142:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 124, 32)
                    ecopy_p(rhs, rprec, 6)
                else:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 94, 32)
                    ecopy_p(rhs, rprec, 7)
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
                elif op == 36:
                    if 1 if lu and opt_trap else 0:
                        e_s6(95, 115, 104, 114, 117, 40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(rhs)
                        ech(44)
                        ech(32)
                        e_int(ln)
                        ech(41)
                    elif do_t:
                        if ln == 32:
                            e_s6(95, 115, 104, 114, 51, 50)
                            ech(40)
                        else:
                            e_s6(95, 115, 104, 114, 115, 40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(rhs)
                        if ln != 32:
                            ech(44)
                            ech(32)
                            e_int(ln)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(32, 62, 62, 32)
                        ecopy_p(rhs, rprec, 10)
                elif op == 141:
                    e_py_ident(name)
                    e_s4(32, 38, 32, 0)
                    ecopy_p(rhs, rprec, 8)
                elif op == 142:
                    if lu:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(rhs, rprec, 6)
                        e_s4(41, 32, 38, 32)
                        e_mask(ln)
                    else:
                        e_py_ident(name)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(rhs, rprec, 6)
                else:
                    if lu:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(rhs, rprec, 7)
                        e_s4(41, 32, 38, 32)
                        e_mask(ln)
                    else:
                        e_py_ident(name)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(rhs, rprec, 7)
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
            p = cur_tok_pos()
            pend = cur_tok_end()
            while 1 if p < pend and depth > 0 else 0:
                if tok_at(p) == 91:
                    depth += 1
                elif tok_at(p) == 93:
                    depth -= 1
                p += 1
            if 1 if p < pend and is_assign_op(tok_at(p)) else 0:
                next_tok()
                idx = parse_expr()
                idx_nn = expr_nonneg
                idx_var = 1 if (1 if expr_is_var or expr_is_const else 0) else 0
                expect(93)
                op = tok
                next_tok()
                rhs = parse_assign()
                rbt = expr_bt
                rprec = expr_prec
                rc = expr_is_const
                rcv = expr_cval
                ru8 = expr_u8_ok
                apk = is_sym_ptr(name)
                if op != 61:
                    arr_e = epos
                    e_py_ident(name)
                    eend()
                    return e_mem_aug(arr_e, 1, idx, idx_var, idx_nn, apk, op, rhs, rbt, rprec)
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
        tok_restore(saved_ft)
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
        if is_assign_op(tok):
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
            elif op == 36:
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
            elif op == 141:
                o_str(_str(b" &= "))
                print_ebuf(rhs)
            elif op == 142:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" | "))
                    if rprec < 6:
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
                    o_str(_str(b" | "))
                    if rprec < 6:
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
                else:
                    o_str(_str(b" |= "))
                    print_ebuf(rhs)
            else:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" ^ "))
                    if rprec < 7:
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
                    o_str(_str(b" ^ "))
                    if rprec < 7:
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
                else:
                    o_str(_str(b" ^= "))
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
                need_w = 1 if (1 if (1 if (1 if (1 if apk != 0 and apk != 7 else 0) and needs_conv(rbt, apk) else 0) and (0 if (1 if rc and const_fits_bt(rcv, apk) else 0) else 1) else 0) and (0 if (1 if apk == 3 and ru8 else 0) else 1) else 0) else 0
                if 1 if (1 if opt_no_inline and (0 if opt_no_asan else 1) else 0) and (0 if idx_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(idx)
                    o_str(_str(b", "))
                    if need_w:
                        o_wrap_bt(rhs, rprec, apk)
                    else:
                        print_ebuf(rhs)
                    o_ch(41)
                    return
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
                if need_w:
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
                    if 1 if (1 if nt == 61 or (1 if nt >= 28 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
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
        cond_save = _cast(_malloc((clen + 1) * 4, 5775), _I32)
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
        _free(cond_save, 5888)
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, n_glb, glb_cap, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, n_esc, n_nn_loc, fn_has_stack, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_ret_bt, cur_fn_ret_ptr, cur_fn_idx
    while tok != 0:
        is_ext = 0
        is_stat = 0
        is_inl = 0
        while 1 if (1 if tok == 135 or tok == 136 else 0) or tok == 140 else 0:
            if tok == 135:
                is_ext = 1
            if tok == 136:
                is_stat = 1
            if tok == 140:
                is_inl = 1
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
            pnames = _cast(_malloc(32 * 4, 5999), _I32)
            pptr = _cast(_malloc(32 * 4, 6000), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 6001), _I32)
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
                _free(pnames, 6046)
                _free(pptr, 6047)
                _free(pbt_arr, 6048)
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
                if 1 if (1 if (1 if (1 if (1 if (1 if is_inl and (0 if fn_has_stack else 1) else 0) and n_ft >= 4 else 0) and ft_tok[0] == 123 else 0) and ft_tok[1] == 16 else 0) and ft_tok[_i0 if (_i0 := n_ft - 2) >= 0 else _neg(ft_tok, _i0)] == 59 else 0) and ft_tok[_i0 if (_i0 := n_ft - 1) >= 0 else _neg(ft_tok, _i0)] == 125 else 0:
                    ok_inl = 1
                    gi = 0
                    while gi < n_glb:
                        if glb_written[gi]:
                            ok_inl = 0
                            break
                        gi += 1
                    ti = 2
                    while 1 if ok_inl and ti < n_ft - 2 else 0:
                        if 1 if ft_tok[ti] == 59 or ft_tok[ti] == 2 else 0:
                            ok_inl = 0
                        ti += 1
                    if ok_inl:
                        ip_start = inl_len
                        ti = 2
                        while ti < n_ft - 1:
                            if inl_len >= inl_cap:
                                inl_cap = inl_cap * 2
                                inl_tok = grow_i32(inl_tok, inl_len, inl_cap)
                                inl_num = grow_i32(inl_num, inl_len, inl_cap)
                                inl_id = grow_i32(inl_id, inl_len, inl_cap)
                                inl_uns = grow_i32(inl_uns, inl_len, inl_cap)
                                inl_nstr = grow_i32(inl_nstr, inl_len, inl_cap)
                                inl_line = grow_i32(inl_line, inl_len, inl_cap)
                            inl_tok[inl_len if inl_len >= 0 else _neg(inl_tok, inl_len)] = ft_tok[ti]
                            inl_num[inl_len if inl_len >= 0 else _neg(inl_num, inl_len)] = ft_num[ti]
                            inl_id[inl_len if inl_len >= 0 else _neg(inl_id, inl_len)] = ft_id[ti]
                            inl_uns[inl_len if inl_len >= 0 else _neg(inl_uns, inl_len)] = ft_uns[ti]
                            inl_nstr[inl_len if inl_len >= 0 else _neg(inl_nstr, inl_len)] = ft_nstr[ti]
                            inl_line[inl_len if inl_len >= 0 else _neg(inl_line, inl_len)] = ft_line[ti]
                            inl_len += 1
                            ti += 1
                        pb_start = inl_plen
                        pi = 0
                        while pi < nparams:
                            if inl_plen >= inl_pcap:
                                inl_pcap = inl_pcap * 2
                                inl_pname = grow_i32(inl_pname, inl_plen, inl_pcap)
                                inl_pptr = grow_i32(inl_pptr, inl_plen, inl_pcap)
                                inl_pbt = grow_i32(inl_pbt, inl_plen, inl_pcap)
                            inl_pname[inl_plen if inl_plen >= 0 else _neg(inl_pname, inl_plen)] = pnames[pi]
                            inl_pptr[inl_plen if inl_plen >= 0 else _neg(inl_pptr, inl_plen)] = pptr[pi]
                            inl_pbt[inl_plen if inl_plen >= 0 else _neg(inl_pbt, inl_plen)] = pbt_arr[pi]
                            inl_plen += 1
                            pi += 1
                        fn_is_inl[this_fi if this_fi >= 0 else _neg(fn_is_inl, this_fi)] = 1
                        fn_inl_pos[this_fi if this_fi >= 0 else _neg(fn_inl_pos, this_fi)] = ip_start
                        fn_inl_end[this_fi if this_fi >= 0 else _neg(fn_inl_end, this_fi)] = inl_len - 1
                        fn_inl_np[this_fi if this_fi >= 0 else _neg(fn_inl_np, this_fi)] = nparams
                        fn_inl_pbase[this_fi if this_fi >= 0 else _neg(fn_inl_pbase, this_fi)] = pb_start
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
            _free(pnames, 6205)
            _free(pptr, 6206)
            _free(pbt_arr, 6207)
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
    _printf("def _wr(a, i, v):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer write')\n")
    _printf("    a[i] = v\n\n")
    _printf("def _wu(v, m):\n")
    _printf("    return v & m\n\n")
    _printf("def _ws(v, m, sb):\n")
    _printf("    return ((v & m) ^ sb) - sb\n\n")
    _printf("def _ainc(a, i, d):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = old + d\n")
    _printf("    return old\n\n")
    _printf("def _ainc_u(a, i, d, m):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = (old + d) & m\n")
    _printf("    return old\n\n")
    _printf("def _ainc_s(a, i, d, m, sb):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = ((old + d) & m ^ sb) - sb\n")
    _printf("    return old\n\n")
    _printf("def _ainc_t(a, i, d, n):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = _chks(old + d, n)\n")
    _printf("    return old\n\n")
    _printf("def _apre(a, i, d):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    nv = a[i] + d\n")
    _printf("    a[i] = nv\n")
    _printf("    return nv\n\n")
    _printf("def _apre_u(a, i, d, m):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    nv = (a[i] + d) & m\n")
    _printf("    a[i] = nv\n")
    _printf("    return nv\n\n")
    _printf("def _apre_s(a, i, d, m, sb):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    nv = ((a[i] + d) & m ^ sb) - sb\n")
    _printf("    a[i] = nv\n")
    _printf("    return nv\n\n")
    _printf("def _apre_t(a, i, d, n):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not isinstance(a, _Ptr):\n")
        _printf("        raise IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    nv = _chks(a[i] + d, n)\n")
    _printf("    a[i] = nv\n")
    _printf("    return nv\n\n")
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
        _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_neg','_rd','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wr','_wu','_ws','_aset','_ainc','_ainc_u','_ainc_s','_ainc_t','_apre','_apre_u','_apre_s','_apre_t','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['bisect','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_Ptr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wr','_wu','_ws','_aset','_ainc','_ainc_u','_ainc_s','_ainc_t','_apre','_apre_u','_apre_s','_apre_t','_arr','_slot','_malloc','_calloc','_free','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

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
    u_wr = obuf_has_live(_str(b"_wr"))
    u_wu = obuf_has_live(_str(b"_wu"))
    u_ws = obuf_has_live(_str(b"_ws"))
    u_aset = obuf_has_live(_str(b"_aset"))
    u_ainc = obuf_has_live(_str(b"_ainc"))
    u_ainc_u = obuf_has_live(_str(b"_ainc_u"))
    u_ainc_s = obuf_has_live(_str(b"_ainc_s"))
    u_apre = obuf_has_live(_str(b"_apre"))
    u_apre_u = obuf_has_live(_str(b"_apre_u"))
    u_apre_s = obuf_has_live(_str(b"_apre_s"))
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
    if u_wr:
        _printf("def _wr(a,i,v):a[i]=v\n")
    if u_wu:
        _printf("def _wu(v,m):return v&m\n")
    if u_ws:
        _printf("def _ws(v,m,s):return((v&m)^s)-s\n")
    if u_aset:
        _printf("def _aset(a,i,v):a[i]=v;return v\n")
    if u_ainc:
        _printf("def _ainc(a,i,d):o=a[i];a[i]=o+d;return o\n")
    if u_ainc_u:
        _printf("def _ainc_u(a,i,d,m):o=a[i];a[i]=(o+d)&m;return o\n")
    if u_ainc_s:
        _printf("def _ainc_s(a,i,d,m,s):o=a[i];a[i]=((o+d)&m^s)-s;return o\n")
    if u_apre:
        _printf("def _apre(a,i,d):v=a[i]+d;a[i]=v;return v\n")
    if u_apre_u:
        _printf("def _apre_u(a,i,d,m):v=(a[i]+d)&m;a[i]=v;return v\n")
    if u_apre_s:
        _printf("def _apre_s(a,i,d,m,s):v=((a[i]+d)&m^s)-s;a[i]=v;return v\n")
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, loc_cap, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_cap, opt_no_inline, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_u8, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, cg_from, cg_to, n_cg, cg_cap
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
    src = _cast(_malloc(src_cap * 4, 7117), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 7119), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 7121), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 7123), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 7125), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 7126), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 7127), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 7128), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 7129), _I32)
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 7131), _I32)
    glb_ptr = _cast(_malloc(glb_cap * 4, 7132), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 7133), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 7134), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 7135), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 7136), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 7137), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 7138), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 7140), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 7141), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 7142), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 7143), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 7144), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 7145), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 7146), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 7147), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 7148), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 7149), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 7150), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 7151), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 7152), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 7153), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 7154), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 7155), _I32)
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 7159), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 7160), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 7161), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 7162), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 7163), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 7164), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 7167), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 7168), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 7169), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 7172), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 7173), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 7174), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 7175), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 7178), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 7179), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 7180), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 7181), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 7182), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 7183), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 7184), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 7185), _I32)
    sub_u8 = _cast(_malloc(sub_cap * 4, 7186), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 7188), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 7191), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 7194), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 7195), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 7196), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 7197), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 7198), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 7200), _I32)
    pp_taken = _cast(_malloc(64 * 4, 7201), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 7205), _I32)
    in_pos = _cast(_malloc(32 * 4, 7206), _I32)
    in_end = _cast(_malloc(32 * 4, 7207), _I32)
    in_mac = _cast(_malloc(32 * 4, 7208), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 7212), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 7213), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 7214), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 7215), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 7216), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 7217), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 7219), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 7227), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 7228), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 7229), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 7230), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 7232), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 7235), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 7236), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 7238), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 7240), _I32)
    eu_mod = _cast(_malloc(128 * 4, 7241), _I32)
    eu_read = _cast(_malloc(128 * 4, 7242), _I32)
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"894"))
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
            elif 1 if (1 if (1 if argv[ai][2] == 110 and argv[ai][3] == 111 else 0) and argv[ai][4] == 45 else 0) and argv[ai][5] == 105 else 0:
                opt_no_inline = 1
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
        out_buf = _cast(_malloc(out_cap, 7436), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 7437), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 7438), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 7439), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 7441), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 7442), _I32)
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
        _free(out_buf, 7576)
        _free(fn_out_s, 7576)
        _free(fn_out_e, 7576)
        _free(fn_live, 7576)
        _free(cg_from, 7576)
        _free(cg_to, 7576)
    _free(src, 7577)
    _free(pool, 7577)
    _free(ebuf, 7577)
    _free(str_buf, 7577)
    _free(loc_name, 7578)
    _free(loc_ptr, 7578)
    _free(loc_bt, 7578)
    _free(loc_arr, 7578)
    _free(loc_esc, 7578)
    _free(glb_name, 7579)
    _free(glb_ptr, 7579)
    _free(glb_bt, 7579)
    _free(glb_arr, 7579)
    _free(glb_file, 7579)
    _free(glb_line, 7579)
    _free(glb_stat, 7579)
    _free(glb_written, 7579)
    _free(fn_name, 7580)
    _free(fn_ret, 7580)
    _free(fn_ret_bt, 7580)
    _free(fn_def, 7580)
    _free(fn_file, 7580)
    _free(fn_line, 7580)
    _free(fn_stat, 7580)
    _free(fn_called, 7581)
    _free(fn_cfile, 7581)
    _free(fn_cline, 7581)
    _free(fn_is_inl, 7582)
    _free(fn_inl_pos, 7582)
    _free(fn_inl_end, 7582)
    _free(fn_inl_np, 7582)
    _free(fn_inl_pbase, 7582)
    _free(fn_inl_busy, 7582)
    _free(inl_tok, 7583)
    _free(inl_num, 7583)
    _free(inl_id, 7583)
    _free(inl_uns, 7583)
    _free(inl_nstr, 7583)
    _free(inl_line, 7583)
    _free(inl_pname, 7584)
    _free(inl_pptr, 7584)
    _free(inl_pbt, 7584)
    _free(inl_pos_st, 7585)
    _free(inl_end_st, 7585)
    _free(inl_sbase_st, 7585)
    _free(inl_np_st, 7585)
    _free(sub_name, 7586)
    _free(sub_ebuf, 7586)
    _free(sub_prec, 7586)
    _free(sub_bt, 7586)
    _free(sub_ptr, 7586)
    _free(sub_nn, 7586)
    _free(sub_c, 7586)
    _free(sub_cv, 7586)
    _free(sub_u8, 7586)
    _free(esc_name, 7587)
    _free(nn_loc_name, 7587)
    _free(mac_name, 7588)
    _free(mac_body, 7588)
    _free(mac_blen, 7588)
    _free(mac_def, 7588)
    _free(mac_busy, 7588)
    _free(pp_active, 7589)
    _free(pp_taken, 7589)
    _free(in_is_pool, 7590)
    _free(in_pos, 7590)
    _free(in_end, 7590)
    _free(in_mac, 7590)
    _free(ft_tok, 7591)
    _free(ft_num, 7591)
    _free(ft_id, 7591)
    _free(ft_uns, 7591)
    _free(ft_nstr, 7591)
    _free(ft_line, 7591)
    _free(ft_sbuf, 7591)
    _free(ext_name, 7592)
    _free(ext_mod, 7592)
    _free(ext_ptr, 7592)
    _free(ext_bt, 7592)
    _free(imp_mod, 7592)
    _free(lmap_py, 7593)
    _free(lmap_c, 7593)
    _free(inc_dirs, 7593)
    _free(eu_calls, 7593)
    _free(eu_mod, 7593)
    _free(eu_read, 7593)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(194,265),(195,266),(196,267),(197,268),(198,270),(199,271),(201,272),(202,273),(204,276),(205,277),(206,278),(207,279),(208,281),(209,282),(211,283),(212,284),(214,287),(216,288),(217,289),(218,290),(219,292),(221,295),(223,296),(224,297),(225,298),(226,300),(228,303),(230,304),(231,305),(232,306),(233,308),(235,312),(236,313),(237,314),(238,315),(240,316),(242,317),(243,319),(245,322),(246,323),(248,324),(250,325),(252,326),(254,327),(256,328),(258,329),(260,330),(262,331),(264,332),(266,333),(268,334),(270,335),(272,336),(274,337),(276,338),(278,339),(280,340),(282,343),(284,344),(285,345),(286,346),(287,348),(288,349),(290,352),(291,353),(293,356),(295,357),(296,358),(297,359),(300,360),(301,361),(303,365),(305,366),(306,367),(307,368),(310,369),(311,370),(313,374),(314,375),(315,376),(316,377),(317,378),(322,379),(327,380),(328,382),(329,384),(331,385),(333,388),(334,389),(335,390),(338,393),(339,394),(340,395),(342,396),(344,397),(347,400),(348,401),(349,402),(351,403),(353,404),(355,405),(357,406),(360,409),(362,410),(363,411),(364,412),(365,413),(366,415),(367,416),(369,418),(371,422),(372,423),(373,424),(374,425),(375,426),(377,430),(378,431),(379,432),(380,433),(383,434),(384,436),(386,437),(388,440),(389,441),(390,442),(391,443),(392,444),(394,448),(395,449),(396,450),(397,451),(398,452),(400,456),(401,457),(403,458),(405,459),(407,460),(409,461),(411,462),(413,463),(415,464),(417,465),(419,466),(421,467),(423,468),(425,469),(427,470),(429,471),(431,472),(433,473),(435,474),(437,475),(439,476),(441,477),(443,478),(445,484),(446,485),(447,486),(448,487),(450,488),(451,490),(453,493),(455,494),(456,495),(459,497),(460,498),(462,502),(464,503),(465,504),(466,505),(467,506),(468,507),(469,509),(470,510),(471,511),(473,515),(474,516),(475,517),(476,518),(477,519),(479,523),(480,524),(481,525),(483,528),(485,529),(486,530),(487,531),(488,532),(490,534),(492,538),(494,539),(495,540),(496,541),(498,544),(499,545),(500,546),(501,547),(503,548),(504,550),(506,553),(508,554),(510,555),(511,556),(512,557),(513,558),(514,559),(515,561),(516,562),(518,566),(520,567),(522,568),(523,569),(524,570),(525,571),(526,572),(527,574),(528,575),(530,579),(531,580),(533,581),(535,582),(537,583),(541,584),(543,585),(545,586),(547,587),(549,588),(551,589),(553,590),(555,591),(557,592),(559,593),(561,594),(563,595),(565,596),(567,597),(569,598),(571,599),(573,600),(575,601),(577,602),(579,603),(582,604),(584,607),(586,608),(588,609),(589,610),(590,611),(591,612),(592,613),(593,614),(594,616),(595,617),(596,618),(597,619),(598,620),(600,623),(602,624),(603,625),(604,626),(606,627),(607,629),(608,630),(609,631),(610,632),(611,634),(612,635),(613,636),(614,637),(615,638),(617,641),(618,642),(619,643),(620,644),(621,645),(622,646),(623,649),(624,650),(625,651),(626,653),(628,656),(629,657),(630,658),(631,659),(632,660),(633,661),(634,664),(636,665),(638,668),(639,669),(640,670),(641,671),(642,672),(643,673),(645,677),(646,678),(647,679),(648,680),(649,681),(651,683),(653,687),(654,688),(655,689),(656,690),(657,691),(659,692),(660,694),(662,697),(663,698),(664,699),(665,700),(666,701),(667,702),(670,703),(673,704),(676,705),(679,706),(682,707),(683,708),(684,709),(685,710),(687,711),(688,712),(690,714),(691,716),(692,718),(694,721),(695,722),(696,723),(697,724),(699,728),(700,729),(702,730),(704,731),(706,732),(708,735),(709,736),(711,737),(713,740),(714,741),(716,742),(718,743),(720,744),(722,747),(723,748),(725,749),(727,750),(729,753),(730,754),(732,757),(734,758),(735,759),(736,760),(738,761),(740,762),(742,763),(744,764),(745,765),(746,766),(747,767),(748,768),(749,770),(750,772),(752,776),(753,777),(754,778),(755,779),(757,780),(758,782),(760,785),(761,786),(762,787),(764,788),(766,791),(768,792),(769,793),(770,794),(771,795),(772,796),(773,797),(774,799),(775,800),(776,801),(777,802),(778,803),(779,804),(780,805),(781,807),(782,808),(783,809),(784,810),(785,811),(786,812),(788,815),(789,816),(790,817),(791,818),(794,819),(795,820),(796,821),(797,822),(800,823),(801,824),(803,827),(804,828),(805,829),(808,832),(810,833),(813,836),(815,837),(817,838),(818,839),(819,840),(821,844),(823,845),(824,846),(825,847),(826,848),(827,850),(828,851),(830,854),(832,855),(834,856),(835,857),(836,858),(837,859),(838,860),(840,864),(842,865),(843,866),(844,867),(845,868),(846,869),(847,871),(848,872),(849,873),(850,874),(851,876),(852,877),(853,878),(854,879),(855,881),(856,882),(857,883),(858,884),(860,885),(861,887),(862,888),(864,890),(865,891),(866,892),(867,894),(868,896),(870,900),(871,901),(873,902),(874,903),(876,904),(878,905),(880,910),(882,911),(883,912),(885,913),(886,914),(887,915),(888,917),(889,918),(890,919),(891,920),(892,921),(894,922),(895,923),(896,924),(897,925),(898,927),(899,928),(900,930),(901,931),(902,932),(903,933),(904,934),(905,936),(906,937),(907,938),(908,939),(909,940),(910,941),(911,943),(913,945),(914,946),(915,948),(916,949),(917,950),(918,952),(919,953),(921,954),(922,955),(923,957),(924,958),(925,959),(926,960),(927,961),(928,962),(929,963),(930,964),(931,965),(932,966),(933,968),(934,969),(935,970),(936,971),(937,973),(939,974),(940,975),(941,976),(942,977),(943,978),(944,979),(945,981),(946,982),(947,983),(948,985),(951,987),(952,988),(953,989),(954,990),(955,993),(956,994),(957,995),(958,996),(961,997),(962,998),(963,1000),(964,1001),(965,1002),(966,1004),(967,1005),(968,1006),(969,1008),(970,1009),(971,1011),(972,1012),(973,1013),(974,1014),(975,1015),(976,1016),(977,1017),(978,1018),(979,1019),(980,1020),(981,1021),(982,1023),(983,1024),(984,1025),(985,1027),(986,1028),(987,1029),(988,1030),(989,1031),(990,1032),(991,1033),(992,1034),(993,1036),(994,1038),(995,1039),(996,1041),(997,1042),(998,1043),(999,1045),(1000,1046),(1002,1049),(1004,1050),(1005,1051),(1007,1052),(1008,1053),(1009,1054),(1010,1056),(1011,1057),(1012,1058),(1013,1059),(1014,1060),(1016,1061),(1017,1063),(1020,1064),(1023,1065),(1028,1066),(1030,1069),(1032,1070),(1033,1071),(1034,1072),(1035,1073),(1036,1074),(1038,1075),(1039,1076),(1040,1077),(1041,1078),(1042,1079),(1043,1080),(1045,1081),(1046,1082),(1047,1083),(1050,1084),(1052,1086),(1053,1087),(1054,1088),(1055,1089),(1056,1091),(1057,1092),(1058,1093),(1059,1094),(1060,1095),(1062,1097),(1063,1100),(1065,1102),(1066,1105),(1067,1106),(1069,1109),(1071,1110),(1072,1111),(1073,1112),(1074,1113),(1075,1114),(1077,1115),(1078,1116),(1079,1117),(1080,1118),(1081,1119),(1082,1120),(1084,1121),(1085,1122),(1086,1123),(1088,1125),(1089,1127),(1091,1129),(1092,1132),(1093,1133),(1095,1136),(1097,1137),(1098,1138),(1099,1139),(1100,1140),(1101,1141),(1103,1142),(1104,1143),(1105,1144),(1106,1145),(1107,1146),(1108,1147),(1110,1148),(1113,1149),(1114,1150),(1115,1151),(1116,1152),(1117,1153),(1119,1154),(1122,1155),(1124,1157),(1125,1160),(1126,1161),(1128,1164),(1130,1165),(1131,1166),(1132,1167),(1133,1168),(1134,1169),(1136,1170),(1137,1171),(1138,1172),(1139,1173),(1142,1174),(1145,1175),(1148,1176),(1152,1177),(1153,1178),(1154,1179),(1155,1180),(1156,1181),(1158,1182),(1160,1183),(1163,1184),(1165,1186),(1167,1187),(1169,1188),(1172,1189),(1173,1191),(1174,1193),(1175,1194),(1177,1197),(1179,1198),(1180,1199),(1181,1200),(1182,1201),(1183,1202),(1185,1203),(1186,1204),(1187,1205),(1188,1206),(1189,1207),(1190,1208),(1191,1209),(1192,1210),(1193,1211),(1194,1212),(1195,1213),(1196,1214),(1198,1216),(1199,1219),(1200,1220),(1202,1223),(1204,1224),(1205,1225),(1206,1226),(1207,1227),(1208,1228),(1210,1229),(1211,1230),(1212,1231),(1213,1232),(1214,1233),(1215,1234),(1216,1235),(1218,1237),(1219,1240),(1220,1241),(1222,1244),(1224,1245),(1225,1246),(1226,1247),(1227,1248),(1228,1249),(1230,1250),(1231,1251),(1232,1252),(1233,1253),(1234,1254),(1236,1256),(1237,1259),(1238,1260),(1240,1263),(1242,1264),(1243,1265),(1244,1266),(1245,1267),(1246,1268),(1248,1269),(1249,1270),(1250,1271),(1251,1272),(1252,1273),(1253,1274),(1254,1275),(1256,1277),(1257,1280),(1258,1281),(1260,1284),(1262,1285),(1263,1286),(1264,1287),(1265,1288),(1266,1289),(1268,1290),(1269,1291),(1270,1292),(1271,1293),(1272,1294),(1273,1295),(1275,1296),(1276,1297),(1277,1298),(1278,1299),(1280,1301),(1281,1304),(1282,1305),(1284,1308),(1286,1309),(1287,1310),(1288,1311),(1289,1312),(1290,1313),(1292,1314),(1293,1315),(1294,1316),(1295,1317),(1296,1318),(1297,1319),(1299,1320),(1300,1321),(1301,1322),(1302,1323),(1304,1325),(1305,1328),(1306,1329),(1308,1332),(1310,1333),(1311,1334),(1312,1335),(1314,1336),(1315,1337),(1316,1338),(1317,1339),(1318,1340),(1320,1341),(1321,1342),(1322,1343),(1323,1344),(1325,1345),(1326,1346),(1327,1347),(1328,1348),(1329,1350),(1330,1351),(1332,1352),(1333,1353),(1334,1354),(1335,1355),(1336,1356),(1337,1358),(1338,1359),(1340,1362),(1342,1363),(1343,1364),(1344,1365),(1345,1367),(1347,1370),(1349,1371),(1350,1372),(1351,1373),(1352,1374),(1353,1375),(1354,1376),(1355,1377),(1356,1378),(1357,1379),(1358,1380),(1359,1381),(1360,1382),(1361,1383),(1362,1384),(1363,1385),(1364,1386),(1365,1387),(1366,1390),(1367,1392),(1368,1393),(1369,1394),(1370,1395),(1371,1396),(1372,1397),(1374,1398),(1375,1399),(1376,1401),(1377,1402),(1378,1403),(1379,1404),(1380,1405),(1383,1406),(1384,1407),(1385,1408),(1387,1409),(1388,1410),(1389,1412),(1390,1413),(1391,1414),(1392,1415),(1393,1416),(1394,1417),(1396,1418),(1397,1419),(1398,1422),(1399,1423),(1400,1424),(1402,1425),(1403,1426),(1404,1428),(1405,1430),(1406,1431),(1407,1432),(1408,1433),(1409,1434),(1411,1435),(1412,1436),(1413,1437),(1415,1439),(1416,1440),(1419,1442),(1420,1444),(1421,1445),(1423,1449),(1425,1450),(1426,1451),(1427,1452),(1428,1453),(1429,1454),(1430,1455),(1431,1456),(1432,1457),(1433,1458),(1434,1459),(1437,1461),(1438,1462),(1441,1464),(1442,1465),(1443,1466),(1444,1467),(1446,1468),(1447,1470),(1448,1471),(1449,1472),(1452,1473),(1454,1475),(1455,1476),(1456,1478),(1457,1480),(1458,1481),(1459,1482),(1462,1483),(1464,1484),(1465,1485),(1466,1486),(1469,1487),(1470,1488),(1471,1489),(1474,1490),(1475,1491),(1476,1492),(1477,1495),(1478,1497),(1481,1498),(1482,1499),(1483,1501),(1484,1502),(1485,1503),(1486,1504),(1487,1505),(1488,1507),(1492,1508),(1496,1509),(1497,1510),(1498,1511),(1499,1512),(1500,1513),(1501,1514),(1502,1515),(1503,1516),(1504,1517),(1505,1518),(1506,1522),(1510,1523),(1511,1524),(1512,1525),(1513,1526),(1515,1529),(1517,1530),(1518,1531),(1519,1532),(1520,1533),(1521,1534),(1522,1535),(1523,1536),(1524,1537),(1525,1538),(1526,1539),(1527,1540),(1528,1541),(1529,1543),(1530,1544),(1531,1545),(1532,1546),(1533,1547),(1534,1548),(1535,1549),(1536,1550),(1537,1551),(1538,1552),(1539,1553),(1540,1555),(1541,1556),(1542,1557),(1543,1558),(1544,1559),(1545,1560),(1547,1561),(1548,1562),(1549,1563),(1550,1564),(1551,1565),(1552,1567),(1553,1568),(1554,1569),(1555,1570),(1556,1571),(1557,1572),(1558,1573),(1559,1574),(1560,1575),(1561,1576),(1564,1578),(1565,1581),(1566,1582),(1567,1583),(1568,1584),(1569,1585),(1570,1587),(1571,1588),(1573,1589),(1574,1590),(1575,1591),(1576,1592),(1577,1593),(1578,1594),(1579,1595),(1581,1597),(1582,1598),(1583,1599),(1584,1600),(1585,1601),(1586,1602),(1587,1603),(1589,1605),(1590,1606),(1591,1607),(1592,1608),(1593,1609),(1594,1610),(1595,1611),(1596,1612),(1599,1614),(1600,1615),(1603,1617),(1604,1618),(1605,1619),(1606,1620),(1608,1621),(1609,1623),(1613,1624),(1615,1625),(1616,1627),(1617,1628),(1618,1629),(1620,1630),(1621,1631),(1622,1632),(1623,1633),(1624,1634),(1625,1635),(1626,1636),(1627,1639),(1628,1641),(1629,1642),(1630,1644),(1632,1645),(1633,1646),(1634,1647),(1636,1651),(1637,1652),(1638,1653),(1639,1654),(1640,1655),(1641,1657),(1642,1658),(1643,1659),(1644,1660),(1645,1661),(1646,1662),(1647,1663),(1648,1664),(1649,1665),(1650,1666),(1651,1667),(1652,1669),(1653,1670),(1654,1671),(1656,1672),(1657,1675),(1658,1676),(1659,1677),(1660,1678),(1662,1679),(1663,1681),(1664,1682),(1665,1683),(1666,1684),(1667,1685),(1668,1687),(1669,1689),(1670,1690),(1671,1691),(1672,1692),(1673,1693),(1674,1695),(1675,1698),(1676,1699),(1677,1700),(1678,1701),(1679,1702),(1680,1703),(1682,1704),(1683,1706),(1684,1707),(1685,1708),(1686,1709),(1689,1710),(1690,1711),(1692,1712),(1693,1713),(1694,1715),(1695,1716),(1696,1718),(1697,1719),(1698,1720),(1699,1721),(1700,1722),(1702,1723),(1704,1724),(1705,1725),(1707,1726),(1708,1727),(1709,1728),(1710,1730),(1711,1731),(1712,1732),(1713,1733),(1714,1734),(1715,1735),(1716,1736),(1717,1737),(1718,1739),(1719,1740),(1720,1741),(1721,1742),(1722,1743),(1723,1744),(1725,1745),(1726,1746),(1727,1747),(1728,1749),(1729,1750),(1730,1752),(1731,1753),(1735,1754),(1738,1755),(1740,1756),(1742,1757),(1746,1758),(1748,1759),(1749,1760),(1750,1761),(1751,1762),(1755,1763),(1758,1764),(1760,1765),(1762,1766),(1763,1767),(1764,1771),(1766,1774),(1767,1775),(1769,1776),(1771,1777),(1773,1778),(1775,1781),(1776,1782),(1778,1783),(1780,1784),(1782,1785),(1784,1786),(1786,1789),(1788,1790),(1789,1791),(1790,1792),(1791,1793),(1792,1794),(1793,1795),(1794,1796),(1795,1797),(1796,1799),(1797,1800),(1800,1801),(1801,1802),(1802,1803),(1803,1804),(1805,1806),(1806,1807),(1807,1808),(1808,1809),(1810,1813),(1812,1814),(1813,1815),(1814,1816),(1815,1817),(1816,1818),(1817,1819),(1819,1822),(1821,1823),(1822,1824),(1824,1827),(1825,1828),(1827,1829),(1829,1832),(1830,1833),(1832,1834),(1834,1837),(1835,1838),(1837,1839),(1839,1842),(1840,1843),(1841,1844),(1842,1845),(1844,1847),(1846,1851),(1847,1852),(1849,1855),(1851,1856),(1852,1857),(1853,1858),(1854,1859),(1855,1860),(1857,1862),(1858,1864),(1859,1866),(1860,1867),(1861,1868),(1862,1869),(1864,1871),(1865,1873),(1866,1875),(1867,1876),(1868,1877),(1869,1878),(1871,1879),(1872,1881),(1873,1882),(1874,1883),(1875,1884),(1876,1885),(1877,1886),(1878,1887),(1879,1888),(1880,1889),(1881,1891),(1882,1892),(1883,1894),(1884,1895),(1885,1896),(1886,1898),(1887,1899),(1888,1900),(1889,1902),(1890,1903),(1892,1904),(1893,1906),(1894,1907),(1895,1908),(1896,1909),(1898,1910),(1899,1912),(1901,1913),(1902,1915),(1903,1918),(1904,1921),(1905,1922),(1906,1923),(1907,1924),(1908,1925),(1909,1926),(1910,1927),(1911,1928),(1912,1929),(1913,1930),(1915,1931),(1916,1933),(1917,1934),(1918,1935),(1919,1936),(1920,1937),(1921,1938),(1922,1939),(1924,1940),(1926,1943),(1927,1944),(1928,1945),(1930,1946),(1931,1949),(1932,1950),(1933,1951),(1934,1952),(1935,1953),(1936,1954),(1937,1955),(1940,1956),(1943,1957),(1944,1958),(1947,1959),(1948,1961),(1949,1962),(1950,1963),(1951,1964),(1952,1966),(1953,1967),(1954,1968),(1955,1969),(1956,1970),(1957,1971),(1960,1972),(1964,1973),(1967,1974),(1969,1975),(1971,1977),(1972,1979),(1973,1980),(1974,1984),(1975,1985),(1976,1986),(1977,1987),(1978,1988),(1979,1989),(1981,1991),(1982,1992),(1983,1994),(1985,1995),(1987,1996),(1988,1997),(1989,1998),(1990,1999),(1991,2000),(1992,2004),(1993,2005),(1994,2006),(1995,2007),(1996,2008),(1997,2009),(1998,2010),(1999,2011),(2001,2013),(2002,2014),(2003,2016),(2004,2018),(2006,2019),(2007,2020),(2008,2024),(2009,2025),(2010,2026),(2011,2027),(2014,2028),(2015,2029),(2016,2031),(2019,2032),(2020,2035),(2021,2036),(2022,2037),(2023,2038),(2024,2039),(2025,2040),(2026,2041),(2027,2042),(2028,2043),(2029,2045),(2030,2046),(2031,2047),(2032,2048),(2033,2049),(2034,2050),(2035,2051),(2036,2052),(2037,2053),(2038,2054),(2039,2055),(2040,2058),(2041,2059),(2044,2060),(2047,2061),(2050,2062),(2053,2063),(2056,2064),(2059,2065),(2062,2066),(2065,2067),(2068,2068),(2071,2069),(2074,2070),(2077,2071),(2080,2072),(2083,2073),(2086,2074),(2089,2075),(2092,2076),(2095,2077),(2098,2078),(2101,2079),(2102,2080),(2103,2084),(2104,2085),(2106,2086),(2110,2087),(2114,2088),(2118,2089),(2122,2090),(2126,2091),(2130,2092),(2131,2093),(2133,2094),(2137,2095),(2141,2096),(2145,2097),(2149,2098),(2153,2099),(2157,2100),(2161,2101),(2165,2102),(2169,2103),(2173,2104),(2177,2105),(2181,2106),(2185,2107),(2189,2109),(2190,2110),(2191,2111),(2193,2115),(2194,2116),(2195,2117),(2196,2118),(2197,2119),(2198,2120),(2199,2121),(2200,2122),(2201,2123),(2202,2125),(2204,2131),(2205,2132),(2207,2133),(2209,2134),(2211,2135),(2213,2138),(2214,2139),(2216,2142),(2217,2143),(2219,2144),(2221,2145),(2223,2148),(2224,2149),(2226,2150),(2228,2151),(2230,2152),(2232,2153),(2234,2154),(2236,2157),(2237,2158),(2238,2159),(2240,2160),(2242,2161),(2244,2162),(2246,2163),(2248,2166),(2249,2167),(2251,2171),(2252,2172),(2254,2173),(2256,2177),(2257,2178),(2258,2179),(2259,2180),(2261,2181),(2262,2182),(2263,2183),(2264,2184),(2265,2185),(2266,2186),(2267,2187),(2269,2188),(2271,2189),(2272,2191),(2273,2192),(2274,2193),(2275,2194),(2276,2195),(2277,2196),(2278,2197),(2280,2198),(2282,2200),(2284,2203),(2285,2204),(2287,2205),(2288,2206),(2289,2207),(2290,2208),(2291,2209),(2292,2210),(2294,2211),(2295,2213),(2297,2214),(2299,2215),(2301,2218),(2302,2219),(2303,2220),(2304,2221),(2306,2222),(2308,2223),(2309,2225),(2311,2226),(2312,2227),(2314,2230),(2315,2231),(2316,2232),(2317,2233),(2318,2234),(2319,2235),(2320,2236),(2321,2237),(2322,2239),(2324,2243),(2325,2244),(2326,2245),(2327,2246),(2328,2247),(2329,2248),(2330,2249),(2331,2250),(2332,2252),(2334,2256),(2335,2257),(2340,2258),(2343,2259),(2345,2260),(2346,2261),(2347,2262),(2349,2264),(2350,2265),(2351,2266),(2353,2270),(2354,2271),(2357,2272),(2360,2273),(2361,2274),(2362,2275),(2363,2276),(2365,2278),(2366,2279),(2367,2280),(2369,2284),(2370,2285),(2375,2286),(2378,2287),(2380,2288),(2381,2289),(2382,2290),(2384,2292),(2385,2293),(2386,2294),(2388,2298),(2389,2299),(2392,2300),(2395,2301),(2396,2302),(2397,2303),(2398,2304),(2400,2306),(2401,2307),(2402,2308),(2404,2313),(2406,2314),(2407,2315),(2408,2316),(2409,2317),(2413,2318),(2414,2319),(2415,2320),(2421,2321),(2423,2323),(2424,2324),(2425,2325),(2426,2326),(2428,2329),(2429,2330),(2433,2331),(2434,2332),(2435,2333),(2438,2334),(2439,2335),(2440,2336),(2445,2337),(2449,2338),(2451,2340),(2452,2341),(2453,2342),(2454,2343),(2455,2344),(2456,2345),(2457,2346),(2458,2347),(2459,2348),(2461,2353),(2462,2354),(2463,2355),(2464,2356),(2465,2357),(2468,2358),(2469,2359),(2475,2361),(2480,2362),(2481,2363),(2484,2366),(2485,2367),(2488,2368),(2489,2369),(2492,2370),(2493,2371),(2501,2373),(2502,2374),(2507,2375),(2508,2376),(2510,2377),(2512,2378),(2515,2384),(2517,2385),(2519,2386),(2520,2387),(2521,2388),(2522,2389),(2523,2390),(2526,2391),(2527,2392),(2529,2393),(2532,2394),(2536,2395),(2538,2396),(2543,2397),(2547,2398),(2548,2399),(2551,2400),(2552,2401),(2554,2402),(2557,2403),(2561,2404),(2563,2405),(2568,2406),(2572,2407),(2573,2408),(2576,2409),(2577,2410),(2579,2411),(2582,2412),(2586,2413),(2588,2414),(2593,2415),(2596,2416),(2601,2418),(2604,2419),(2605,2420),(2608,2421),(2612,2422),(2614,2423),(2619,2424),(2620,2426),(2621,2427),(2622,2428),(2623,2429),(2624,2430),(2625,2431),(2626,2432),(2627,2433),(2628,2434),(2629,2435),(2631,2440),(2633,2441),(2635,2442),(2636,2443),(2637,2444),(2638,2445),(2639,2447),(2640,2448),(2641,2449),(2642,2452),(2643,2453),(2644,2454),(2645,2455),(2648,2456),(2649,2458),(2650,2459),(2651,2460),(2652,2461),(2655,2462),(2656,2466),(2657,2467),(2658,2468),(2662,2469),(2663,2470),(2664,2471),(2671,2473),(2673,2474),(2676,2475),(2678,2476),(2684,2477),(2686,2480),(2690,2482),(2691,2485),(2692,2486),(2693,2487),(2694,2488),(2695,2489),(2699,2490),(2700,2491),(2703,2492),(2707,2493),(2710,2495),(2714,2497),(2715,2498),(2716,2499),(2720,2500),(2721,2501),(2724,2502),(2728,2503),(2731,2505),(2735,2507),(2736,2508),(2737,2509),(2741,2510),(2742,2511),(2745,2512),(2749,2513),(2752,2515),(2756,2517),(2757,2518),(2763,2519),(2769,2520),(2775,2521),(2776,2522),(2777,2523),(2783,2524),(2784,2525),(2785,2526),(2786,2527),(2795,2528),(2796,2529),(2797,2530),(2801,2531),(2802,2532),(2806,2533),(2810,2534),(2813,2536),(2817,2538),(2818,2539),(2819,2540),(2828,2541),(2829,2542),(2830,2543),(2834,2544),(2835,2545),(2839,2546),(2843,2547),(2846,2549),(2850,2551),(2851,2552),(2855,2553),(2856,2554),(2861,2556),(2865,2558),(2866,2561),(2867,2562),(2868,2563),(2870,2564),(2871,2565),(2873,2568),(2874,2569),(2875,2570),(2876,2571),(2877,2572),(2878,2575),(2879,2576),(2880,2577),(2882,2578),(2887,2579),(2890,2580),(2891,2582),(2892,2583),(2895,2584),(2899,2585),(2901,2586),(2902,2587),(2903,2588),(2904,2589),(2905,2591),(2906,2592),(2907,2593),(2908,2594),(2909,2595),(2910,2596),(2911,2597),(2912,2598),(2913,2599),(2914,2600),(2916,2603),(2918,2604),(2919,2605),(2920,2606),(2921,2607),(2922,2608),(2923,2609),(2925,2610),(2927,2611),(2929,2612),(2931,2613),(2933,2614),(2934,2615),(2935,2616),(2936,2617),(2937,2618),(2938,2619),(2939,2620),(2940,2622),(2941,2624),(2942,2625),(2943,2626),(2944,2627),(2945,2629),(2946,2630),(2947,2631),(2948,2632),(2949,2633),(2950,2634),(2951,2635),(2952,2636),(2953,2637),(2954,2638),(2955,2639),(2956,2640),(2957,2641),(2958,2642),(2959,2643),(2960,2644),(2961,2646),(2962,2648),(2964,2649),(2966,2650),(2968,2651),(2970,2654),(2972,2655),(2973,2656),(2974,2657),(2975,2658),(2976,2659),(2977,2660),(2979,2664),(2980,2665),(2981,2666),(2982,2667),(2986,2668),(2990,2669),(2996,2670),(3000,2673),(3001,2674),(3002,2675),(3003,2676),(3005,2677),(3007,2678),(3010,2679),(3012,2683),(3013,2684),(3014,2685),(3015,2686),(3017,2687),(3018,2689),(3020,2692),(3021,2693),(3022,2694),(3023,2695),(3025,2696),(3026,2698),(3028,2701),(3030,2702),(3031,2703),(3032,2704),(3033,2705),(3034,2706),(3035,2707),(3036,2708),(3037,2710),(3038,2711),(3039,2712),(3040,2713),(3041,2714),(3042,2715),(3044,2718),(3045,2719),(3046,2720),(3047,2721),(3049,2722),(3050,2724),(3052,2727),(3053,2728),(3055,2729),(3056,2730),(3058,2731),(3060,2734),(3061,2735),(3062,2736),(3063,2737),(3064,2738),(3066,2740),(3067,2741),(3069,2742),(3070,2743),(3072,2744),(3074,2747),(3075,2748),(3076,2749),(3078,2750),(3079,2751),(3081,2752),(3083,2755),(3085,2756),(3086,2757),(3087,2758),(3088,2759),(3089,2760),(3090,2761),(3091,2762),(3092,2763),(3093,2764),(3094,2765),(3095,2766),(3096,2767),(3097,2769),(3098,2770),(3099,2771),(3100,2772),(3101,2773),(3102,2774),(3103,2776),(3104,2777),(3105,2778),(3106,2779),(3107,2780),(3108,2781),(3109,2782),(3111,2785),(3112,2786),(3113,2787),(3114,2788),(3115,2790),(3116,2791),(3118,2792),(3119,2793),(3120,2794),(3122,2796),(3123,2798),(3125,2801),(3127,2802),(3128,2803),(3129,2804),(3130,2805),(3133,2806),(3134,2807),(3135,2808),(3136,2809),(3137,2810),(3138,2811),(3139,2812),(3140,2813),(3141,2814),(3142,2815),(3143,2816),(3144,2817),(3145,2818),(3146,2819),(3147,2821),(3148,2822),(3150,2823),(3151,2824),(3152,2825),(3153,2827),(3154,2828),(3155,2829),(3156,2830),(3157,2831),(3158,2832),(3160,2833),(3161,2834),(3163,2835),(3165,2836),(3166,2839),(3167,2841),(3168,2842),(3169,2843),(3170,2844),(3171,2845),(3172,2846),(3173,2847),(3174,2848),(3175,2849),(3176,2851),(3177,2852),(3178,2855),(3179,2856),(3180,2857),(3181,2859),(3182,2860),(3183,2861),(3184,2863),(3185,2864),(3186,2865),(3187,2866),(3188,2867),(3189,2868),(3190,2869),(3191,2871),(3193,2874),(3194,2875),(3195,2876),(3196,2877),(3197,2878),(3198,2879),(3201,2880),(3202,2882),(3203,2883),(3204,2884),(3205,2885),(3206,2886),(3208,2888),(3210,2892),(3211,2893),(3212,2894),(3213,2896),(3214,2897),(3215,2899),(3217,2902),(3218,2903),(3219,2904),(3220,2905),(3222,2906),(3223,2908),(3225,2912),(3226,2913),(3227,2914),(3230,2915),(3232,2916),(3233,2917),(3234,2918),(3236,2919),(3238,2921),(3240,2922),(3242,2926),(3243,2927),(3245,2928),(3246,2929),(3247,2930),(3248,2933),(3250,2936),(3252,2937),(3253,2938),(3254,2939),(3255,2940),(3256,2941),(3257,2942),(3258,2943),(3259,2944),(3260,2945),(3261,2946),(3262,2947),(3263,2948),(3264,2949),(3265,2950),(3266,2951),(3267,2952),(3268,2954),(3269,2955),(3271,2956),(3272,2957),(3273,2958),(3274,2960),(3275,2961),(3276,2962),(3277,2963),(3278,2964),(3279,2965),(3281,2966),(3282,2967),(3284,2968),(3286,2969),(3287,2972),(3288,2974),(3289,2975),(3290,2976),(3291,2977),(3292,2978),(3293,2979),(3297,2980),(3298,2981),(3299,2982),(3303,2983),(3304,2984),(3305,2985),(3306,2986),(3307,2988),(3308,2989),(3311,2991),(3312,2992),(3313,2993),(3314,2994),(3315,2996),(3316,2997),(3317,2998),(3319,3001),(3321,3003),(3323,3004),(3324,3005),(3325,3006),(3326,3008),(3327,3009),(3328,3010),(3329,3011),(3332,3012),(3333,3013),(3334,3014),(3336,3015),(3338,3016),(3339,3017),(3341,3018),(3342,3019),(3344,3020),(3345,3021),(3346,3022),(3347,3023),(3348,3026),(3349,3028),(3350,3030),(3351,3031),(3352,3032),(3353,3034),(3354,3035),(3355,3037),(3356,3038),(3357,3039),(3358,3040),(3359,3041),(3360,3042),(3361,3044),(3362,3046),(3363,3048),(3364,3049),(3366,3052),(3367,3053),(3368,3054),(3369,3055),(3371,3056),(3372,3058),(3374,3061),(3376,3062),(3377,3063),(3378,3064),(3379,3065),(3380,3066),(3381,3067),(3382,3068),(3383,3069),(3384,3070),(3385,3071),(3386,3072),(3387,3073),(3388,3074),(3390,3076),(3391,3077),(3392,3078),(3393,3079),(3394,3081),(3395,3082),(3396,3084),(3397,3086),(3398,3087),(3399,3088),(3400,3089),(3401,3090),(3402,3091),(3403,3092),(3404,3093),(3405,3094),(3406,3095),(3407,3096),(3408,3097),(3409,3098),(3410,3099),(3411,3100),(3412,3101),(3413,3102),(3414,3103),(3415,3104),(3416,3105),(3417,3106),(3418,3107),(3419,3108),(3420,3109),(3421,3110),(3426,3113),(3427,3114),(3428,3115),(3429,3116),(3430,3117),(3431,3118),(3432,3119),(3433,3120),(3434,3121),(3435,3122),(3436,3123),(3437,3124),(3438,3125),(3439,3126),(3440,3127),(3441,3128),(3442,3129),(3443,3130),(3445,3133),(3446,3134),(3448,3135),(3450,3136),(3452,3137),(3454,3138),(3456,3139),(3458,3140),(3459,3141),(3460,3142),(3462,3143),(3463,3145),(3465,3148),(3466,3149),(3467,3150),(3468,3151),(3470,3152),(3471,3154),(3473,3157),(3474,3158),(3475,3159),(3476,3160),(3477,3161),(3479,3163),(3480,3164),(3482,3165),(3483,3166),(3485,3167),(3487,3170),(3488,3171),(3490,3172),(3492,3173),(3494,3174),(3496,3175),(3498,3176),(3500,3177),(3502,3178),(3504,3179),(3506,3180),(3508,3181),(3510,3182),(3512,3183),(3514,3184),(3516,3185),(3518,3186),(3520,3193),(3522,3194),(3523,3195),(3524,3196),(3527,3197),(3528,3198),(3529,3199),(3530,3200),(3533,3201),(3534,3202),(3535,3203),(3536,3204),(3537,3205),(3538,3206),(3539,3207),(3540,3208),(3541,3209),(3542,3210),(3543,3212),(3544,3213),(3545,3214),(3546,3215),(3547,3216),(3548,3217),(3549,3218),(3551,3219),(3552,3220),(3553,3221),(3554,3222),(3555,3223),(3556,3224),(3557,3226),(3558,3227),(3559,3228),(3560,3229),(3561,3230),(3562,3231),(3563,3232),(3564,3233),(3565,3234),(3566,3235),(3567,3236),(3568,3237),(3569,3238),(3570,3239),(3571,3242),(3572,3243),(3573,3245),(3574,3246),(3575,3247),(3576,3248),(3579,3249),(3580,3250),(3581,3251),(3582,3252),(3583,3253),(3584,3254),(3585,3255),(3586,3256),(3587,3257),(3588,3258),(3589,3259),(3590,3260),(3591,3261),(3592,3262),(3593,3263),(3595,3264),(3596,3265),(3598,3267),(3599,3268),(3600,3269),(3601,3270),(3602,3272),(3603,3273),(3604,3274),(3605,3275),(3606,3276),(3607,3277),(3608,3278),(3609,3279),(3610,3280),(3611,3281),(3612,3283),(3613,3284),(3614,3285),(3617,3286),(3618,3287),(3619,3288),(3620,3289),(3621,3290),(3622,3292),(3623,3293),(3624,3294),(3625,3297),(3626,3298),(3627,3299),(3628,3300),(3629,3301),(3630,3302),(3631,3303),(3632,3304),(3633,3305),(3634,3306),(3635,3307),(3636,3308),(3637,3309),(3638,3310),(3639,3311),(3640,3312),(3641,3313),(3642,3314),(3643,3315),(3644,3316),(3645,3317),(3646,3318),(3647,3319),(3648,3320),(3649,3321),(3650,3322),(3652,3323),(3655,3324),(3657,3325),(3658,3326),(3659,3327),(3662,3328),(3663,3331),(3664,3332),(3665,3333),(3666,3334),(3667,3336),(3668,3337),(3669,3338),(3670,3339),(3671,3340),(3672,3341),(3673,3342),(3674,3343),(3675,3344),(3676,3345),(3677,3346),(3680,3347),(3681,3350),(3682,3351),(3683,3352),(3684,3353),(3685,3354),(3686,3355),(3687,3356),(3688,3358),(3689,3359),(3690,3360),(3691,3361),(3692,3362),(3693,3364),(3694,3365),(3695,3366),(3696,3368),(3697,3369),(3698,3370),(3699,3371),(3700,3372),(3701,3374),(3703,3376),(3704,3377),(3705,3378),(3706,3379),(3707,3380),(3708,3381),(3709,3382),(3710,3383),(3711,3384),(3712,3385),(3713,3386),(3717,3387),(3722,3388),(3723,3389),(3726,3390),(3727,3391),(3728,3392),(3729,3393),(3730,3394),(3731,3397),(3732,3398),(3733,3399),(3734,3400),(3735,3401),(3736,3402),(3737,3403),(3738,3404),(3739,3405),(3740,3406),(3741,3407),(3742,3408),(3743,3409),(3744,3410),(3745,3411),(3746,3412),(3747,3413),(3748,3414),(3750,3415),(3751,3417),(3752,3418),(3753,3419),(3754,3420),(3755,3421),(3756,3422),(3757,3423),(3758,3424),(3759,3425),(3760,3427),(3761,3428),(3762,3429),(3763,3430),(3764,3431),(3767,3432),(3768,3434),(3769,3435),(3771,3436),(3773,3438),(3774,3439),(3775,3440),(3776,3441),(3777,3442),(3778,3443),(3779,3444),(3780,3445),(3781,3446),(3782,3447),(3783,3448),(3784,3450),(3785,3451),(3786,3452),(3787,3453),(3788,3454),(3789,3455),(3791,3457),(3792,3458),(3793,3459),(3794,3460),(3795,3461),(3796,3462),(3797,3463),(3798,3464),(3799,3465),(3800,3466),(3801,3467),(3802,3469),(3803,3470),(3804,3471),(3805,3472),(3806,3473),(3807,3474),(3808,3478),(3811,3479),(3814,3480),(3815,3481),(3816,3482),(3817,3483),(3818,3484),(3819,3485),(3820,3486),(3821,3487),(3822,3488),(3823,3489),(3824,3490),(3825,3491),(3826,3492),(3827,3493),(3828,3494),(3829,3495),(3830,3496),(3831,3497),(3834,3498),(3837,3500),(3838,3501),(3839,3502),(3840,3503),(3841,3504),(3842,3505),(3843,3506),(3844,3507),(3845,3508),(3846,3510),(3847,3511),(3848,3512),(3849,3513),(3850,3514),(3851,3515),(3852,3516),(3853,3517),(3858,3518),(3859,3520),(3860,3521),(3861,3522),(3862,3523),(3863,3525),(3865,3526),(3869,3527),(3874,3528),(3875,3529),(3876,3530),(3877,3531),(3878,3532),(3879,3533),(3880,3534),(3881,3535),(3882,3536),(3883,3537),(3884,3540),(3885,3541),(3886,3542),(3887,3543),(3889,3545),(3890,3547),(3891,3548),(3892,3549),(3893,3550),(3896,3551),(3897,3552),(3898,3554),(3899,3555),(3902,3556),(3903,3558),(3904,3559),(3905,3560),(3909,3561),(3914,3562),(3915,3563),(3916,3564),(3917,3565),(3918,3566),(3919,3567),(3920,3568),(3921,3569),(3922,3570),(3923,3574),(3924,3575),(3925,3576),(3926,3577),(3927,3578),(3928,3579),(3929,3580),(3930,3581),(3931,3582),(3932,3583),(3933,3584),(3934,3585),(3937,3586),(3938,3587),(3939,3588),(3941,3589),(3942,3590),(3943,3591),(3945,3592),(3948,3593),(3949,3594),(3951,3595),(3952,3596),(3955,3597),(3956,3598),(3958,3599),(3959,3600),(3961,3601),(3962,3602),(3963,3603),(3967,3604),(3968,3605),(3969,3606),(3972,3607),(3973,3608),(3977,3609),(3979,3610),(3982,3611),(3984,3613),(3986,3614),(3987,3615),(3988,3616),(3989,3617),(3992,3618),(3993,3619),(3996,3620),(3997,3622),(3998,3623),(3999,3624),(4000,3625),(4001,3626),(4002,3627),(4003,3628),(4004,3629),(4005,3630),(4006,3631),(4007,3635),(4008,3636),(4009,3637),(4010,3638),(4011,3639),(4012,3640),(4013,3641),(4014,3642),(4015,3643),(4016,3644),(4017,3645),(4018,3646),(4019,3648),(4020,3651),(4021,3652),(4022,3653),(4023,3654),(4024,3656),(4025,3657),(4026,3658),(4027,3659),(4028,3660),(4029,3661),(4030,3662),(4031,3663),(4032,3665),(4033,3666),(4034,3667),(4035,3668),(4036,3669),(4037,3671),(4038,3672),(4039,3673),(4040,3674),(4041,3675),(4042,3676),(4043,3677),(4044,3678),(4045,3679),(4046,3680),(4047,3681),(4048,3682),(4049,3683),(4050,3684),(4052,3685),(4053,3686),(4055,3688),(4056,3689),(4057,3690),(4058,3691),(4059,3692),(4060,3693),(4061,3694),(4062,3695),(4063,3696),(4064,3698),(4066,3700),(4067,3701),(4068,3702),(4070,3703),(4071,3704),(4073,3707),(4074,3708),(4075,3709),(4076,3710),(4077,3712),(4078,3713),(4079,3715),(4080,3716),(4081,3717),(4082,3718),(4083,3719),(4084,3720),(4085,3721),(4086,3722),(4087,3723),(4088,3727),(4089,3728),(4090,3729),(4091,3730),(4092,3731),(4093,3732),(4094,3733),(4095,3734),(4096,3735),(4097,3736),(4098,3737),(4099,3738),(4100,3739),(4101,3740),(4102,3741),(4103,3742),(4104,3743),(4105,3745),(4106,3750),(4107,3751),(4108,3752),(4109,3753),(4110,3754),(4111,3755),(4114,3756),(4115,3757),(4116,3758),(4117,3759),(4118,3760),(4121,3762),(4122,3764),(4123,3765),(4124,3766),(4125,3767),(4126,3768),(4127,3769),(4128,3770),(4130,3771),(4133,3772),(4134,3773),(4135,3774),(4136,3775),(4137,3776),(4138,3777),(4139,3778),(4140,3781),(4141,3782),(4142,3783),(4143,3784),(4144,3785),(4145,3786),(4147,3789),(4149,3790),(4150,3791),(4151,3792),(4152,3793),(4153,3794),(4154,3795),(4155,3796),(4156,3797),(4157,3798),(4158,3799),(4163,3800),(4164,3801),(4167,3802),(4169,3804),(4170,3805),(4171,3806),(4172,3807),(4173,3808),(4174,3809),(4175,3810),(4177,3813),(4178,3814),(4179,3815),(4180,3816),(4181,3817),(4182,3818),(4183,3820),(4184,3821),(4185,3822),(4186,3823),(4187,3824),(4188,3825),(4191,3826),(4192,3827),(4193,3828),(4194,3829),(4195,3830),(4196,3832),(4197,3833),(4198,3834),(4199,3835),(4200,3836),(4201,3837),(4202,3838),(4207,3839),(4208,3840),(4209,3841),(4210,3842),(4211,3843),(4212,3844),(4215,3845),(4216,3846),(4217,3847),(4218,3848),(4219,3849),(4220,3850),(4222,3851),(4223,3852),(4224,3853),(4226,3855),(4227,3856),(4228,3858),(4229,3859),(4230,3860),(4231,3861),(4233,3862),(4234,3863),(4235,3864),(4236,3866),(4237,3867),(4238,3868),(4240,3869),(4242,3870),(4244,3871),(4245,3872),(4246,3873),(4248,3875),(4249,3877),(4250,3878),(4251,3879),(4252,3880),(4253,3881),(4254,3882),(4256,3884),(4257,3885),(4261,3886),(4263,3888),(4264,3889),(4265,3890),(4266,3891),(4267,3893),(4268,3894),(4270,3896),(4271,3897),(4272,3898),(4273,3901),(4274,3902),(4275,3903),(4276,3904),(4277,3905),(4278,3906),(4279,3907),(4280,3908),(4281,3909),(4282,3910),(4283,3911),(4284,3912),(4285,3913),(4287,3914),(4288,3915),(4289,3916),(4290,3917),(4291,3918),(4293,3919),(4296,3920),(4297,3921),(4298,3922),(4299,3924),(4300,3925),(4301,3926),(4302,3927),(4303,3928),(4306,3929),(4307,3930),(4308,3931),(4309,3933),(4310,3934),(4311,3935),(4312,3936),(4313,3937),(4316,3938),(4317,3940),(4318,3941),(4319,3942),(4320,3944),(4321,3945),(4322,3946),(4323,3947),(4324,3948),(4325,3949),(4326,3950),(4327,3951),(4328,3952),(4329,3953),(4330,3954),(4331,3955),(4332,3956),(4337,3957),(4339,3959),(4341,3960),(4343,3961),(4344,3963),(4345,3964),(4352,3965),(4359,3966),(4361,3968),(4363,3969),(4364,3971),(4365,3972),(4366,3973),(4367,3974),(4368,3975),(4369,3976),(4370,3977),(4371,3978),(4372,3979),(4373,3980),(4374,3982),(4375,3983),(4376,3984),(4377,3985),(4378,3986),(4379,3987),(4380,3989),(4381,3990),(4382,3991),(4383,3992),(4384,3993),(4385,3994),(4386,3995),(4387,3996),(4388,3997),(4389,3998),(4390,3999),(4391,4000),(4392,4001),(4393,4002),(4394,4003),(4395,4004),(4397,4005),(4398,4006),(4399,4008),(4400,4009),(4401,4010),(4402,4011),(4403,4012),(4404,4013),(4405,4014),(4406,4015),(4407,4016),(4408,4017),(4409,4018),(4414,4019),(4416,4021),(4418,4022),(4420,4023),(4422,4026),(4424,4027),(4425,4029),(4426,4030),(4427,4031),(4428,4032),(4429,4033),(4430,4034),(4431,4035),(4432,4036),(4433,4037),(4434,4039),(4435,4040),(4436,4041),(4437,4042),(4438,4043),(4439,4044),(4440,4045),(4441,4046),(4444,4047),(4445,4048),(4446,4049),(4447,4050),(4448,4051),(4449,4052),(4450,4053),(4451,4054),(4452,4055),(4453,4056),(4454,4058),(4455,4059),(4456,4060),(4457,4062),(4458,4063),(4459,4064),(4460,4065),(4461,4066),(4462,4068),(4463,4069),(4464,4070),(4465,4071),(4466,4072),(4467,4073),(4468,4074),(4469,4075),(4470,4078),(4471,4079),(4472,4080),(4473,4081),(4474,4082),(4475,4083),(4476,4084),(4477,4085),(4478,4086),(4481,4087),(4482,4090),(4485,4092),(4486,4093),(4487,4094),(4488,4096),(4489,4097),(4490,4098),(4491,4099),(4492,4100),(4493,4101),(4496,4102),(4497,4104),(4498,4105),(4499,4106),(4500,4107),(4501,4108),(4502,4109),(4503,4110),(4506,4111),(4507,4112),(4508,4113),(4509,4114),(4510,4115),(4511,4116),(4513,4117),(4516,4118),(4517,4119),(4519,4120),(4520,4121),(4521,4122),(4522,4123),(4523,4124),(4524,4125),(4528,4126),(4529,4127),(4530,4128),(4533,4129),(4534,4130),(4538,4131),(4541,4133),(4542,4134),(4543,4135),(4544,4136),(4545,4137),(4548,4138),(4549,4139),(4550,4141),(4551,4142),(4552,4143),(4553,4144),(4554,4145),(4555,4146),(4556,4147),(4557,4148),(4558,4149),(4559,4150),(4560,4152),(4562,4155),(4564,4156),(4565,4157),(4566,4158),(4567,4159),(4568,4160),(4569,4161),(4570,4162),(4573,4163),(4574,4164),(4575,4165),(4576,4166),(4577,4167),(4578,4168),(4579,4169),(4580,4170),(4581,4171),(4582,4172),(4583,4173),(4584,4174),(4585,4175),(4586,4176),(4587,4177),(4589,4178),(4592,4179),(4595,4181),(4599,4182),(4601,4183),(4602,4185),(4603,4186),(4607,4187),(4608,4188),(4611,4189),(4615,4190),(4618,4192),(4621,4193),(4622,4195),(4623,4196),(4624,4197),(4628,4198),(4629,4200),(4630,4201),(4633,4202),(4634,4203),(4636,4204),(4639,4205),(4640,4206),(4641,4207),(4642,4208),(4646,4209),(4647,4211),(4649,4213),(4650,4214),(4653,4215),(4654,4216),(4656,4217),(4659,4218),(4660,4219),(4661,4220),(4662,4222),(4663,4223),(4664,4224),(4665,4225),(4666,4226),(4667,4227),(4668,4228),(4670,4229),(4671,4230),(4672,4232),(4673,4233),(4674,4234),(4675,4235),(4676,4236),(4677,4237),(4680,4238),(4682,4241),(4684,4242),(4685,4243),(4686,4244),(4687,4245),(4688,4246),(4689,4247),(4690,4248),(4693,4249),(4694,4250),(4695,4251),(4696,4252),(4697,4253),(4698,4254),(4699,4255),(4700,4256),(4701,4257),(4702,4258),(4703,4259),(4704,4260),(4705,4261),(4707,4262),(4711,4263),(4712,4264),(4713,4265),(4714,4266),(4715,4267),(4716,4268),(4717,4269),(4718,4270),(4719,4271),(4723,4273),(4724,4274),(4725,4275),(4726,4276),(4727,4277),(4728,4278),(4730,4279),(4735,4280),(4738,4282),(4744,4283),(4746,4284),(4747,4286),(4748,4287),(4752,4288),(4753,4289),(4758,4290),(4762,4291),(4765,4293),(4770,4294),(4771,4296),(4772,4297),(4773,4298),(4774,4299),(4775,4300),(4776,4301),(4777,4302),(4779,4303),(4780,4304),(4781,4307),(4782,4308),(4783,4309),(4784,4310),(4785,4311),(4786,4312),(4789,4313),(4791,4316),(4793,4317),(4794,4318),(4795,4319),(4796,4320),(4797,4321),(4798,4322),(4799,4323),(4802,4324),(4803,4325),(4804,4326),(4805,4327),(4806,4328),(4807,4329),(4808,4330),(4809,4331),(4810,4332),(4811,4333),(4812,4334),(4813,4335),(4814,4336),(4817,4337),(4818,4338),(4825,4340),(4828,4341),(4829,4342),(4838,4345),(4841,4346),(4842,4347),(4850,4349),(4852,4351),(4853,4352),(4854,4353),(4855,4354),(4857,4355),(4860,4356),(4863,4358),(4867,4359),(4869,4360),(4871,4363),(4872,4364),(4875,4365),(4876,4366),(4877,4367),(4878,4370),(4879,4371),(4880,4372),(4881,4373),(4882,4374),(4883,4375),(4884,4376),(4886,4377),(4887,4378),(4888,4380),(4889,4381),(4890,4382),(4891,4383),(4892,4384),(4893,4385),(4896,4386),(4898,4389),(4900,4390),(4901,4391),(4902,4392),(4903,4393),(4904,4394),(4905,4395),(4906,4396),(4909,4397),(4910,4398),(4911,4399),(4912,4400),(4913,4401),(4914,4402),(4915,4403),(4916,4404),(4917,4405),(4918,4406),(4919,4407),(4920,4408),(4921,4409),(4922,4410),(4923,4411),(4924,4412),(4925,4415),(4926,4416),(4927,4417),(4928,4418),(4929,4419),(4931,4421),(4932,4423),(4934,4424),(4936,4425),(4939,4426),(4940,4427),(4941,4428),(4942,4429),(4943,4430),(4945,4432),(4946,4434),(4947,4435),(4948,4436),(4949,4437),(4950,4438),(4951,4439),(4952,4440),(4956,4442),(4957,4443),(4958,4444),(4959,4445),(4960,4446),(4961,4447),(4964,4448),(4967,4449),(4969,4452),(4971,4453),(4972,4454),(4973,4455),(4974,4456),(4975,4457),(4976,4458),(4977,4459),(4980,4460),(4981,4461),(4982,4462),(4983,4463),(4984,4464),(4985,4465),(4986,4466),(4987,4467),(4988,4468),(4989,4469),(4990,4470),(4991,4471),(4992,4472),(4993,4473),(4994,4474),(4995,4475),(4996,4478),(4997,4479),(4998,4480),(4999,4481),(5000,4482),(5002,4484),(5003,4486),(5006,4487),(5007,4488),(5008,4489),(5009,4490),(5010,4491),(5012,4493),(5013,4495),(5014,4496),(5015,4497),(5016,4498),(5017,4499),(5018,4500),(5019,4501),(5023,4503),(5024,4504),(5025,4505),(5026,4506),(5027,4507),(5028,4508),(5031,4509),(5034,4510),(5036,4513),(5038,4514),(5039,4515),(5040,4516),(5041,4517),(5042,4518),(5043,4519),(5044,4520),(5047,4521),(5048,4522),(5049,4523),(5050,4524),(5051,4525),(5052,4526),(5053,4527),(5056,4528),(5057,4529),(5058,4530),(5059,4531),(5062,4532),(5063,4533),(5064,4534),(5067,4535),(5068,4536),(5069,4537),(5070,4538),(5071,4539),(5072,4540),(5073,4541),(5074,4542),(5075,4543),(5076,4544),(5078,4545),(5079,4547),(5080,4548),(5081,4549),(5082,4550),(5083,4551),(5084,4552),(5087,4553),(5089,4556),(5091,4557),(5092,4558),(5093,4559),(5094,4560),(5095,4561),(5096,4562),(5097,4563),(5100,4564),(5101,4565),(5102,4566),(5103,4567),(5104,4568),(5105,4569),(5106,4570),(5107,4571),(5108,4572),(5109,4573),(5110,4574),(5113,4575),(5114,4576),(5115,4577),(5118,4578),(5119,4579),(5120,4580),(5121,4581),(5122,4582),(5123,4583),(5124,4584),(5125,4585),(5126,4586),(5127,4587),(5129,4588),(5130,4590),(5131,4591),(5132,4592),(5133,4593),(5134,4594),(5135,4595),(5138,4596),(5140,4599),(5142,4600),(5143,4601),(5144,4602),(5145,4603),(5146,4604),(5147,4605),(5148,4606),(5151,4607),(5152,4608),(5153,4609),(5154,4610),(5155,4611),(5156,4612),(5157,4613),(5158,4614),(5159,4615),(5160,4616),(5161,4617),(5164,4618),(5165,4619),(5166,4620),(5169,4621),(5170,4622),(5171,4623),(5172,4624),(5173,4625),(5174,4626),(5175,4627),(5176,4628),(5177,4629),(5178,4630),(5180,4631),(5181,4633),(5182,4634),(5183,4635),(5184,4636),(5185,4637),(5186,4638),(5189,4639),(5191,4642),(5193,4643),(5194,4644),(5195,4645),(5196,4646),(5197,4647),(5198,4648),(5199,4649),(5202,4650),(5203,4651),(5204,4652),(5205,4653),(5206,4654),(5207,4655),(5208,4656),(5209,4657),(5210,4658),(5211,4659),(5212,4660),(5213,4661),(5214,4662),(5215,4663),(5216,4664),(5217,4665),(5218,4666),(5219,4667),(5220,4668),(5224,4669),(5225,4671),(5226,4672),(5227,4673),(5228,4674),(5229,4675),(5230,4676),(5233,4677),(5235,4680),(5237,4681),(5238,4682),(5239,4683),(5240,4684),(5241,4685),(5242,4686),(5243,4687),(5246,4688),(5247,4689),(5248,4690),(5249,4691),(5250,4692),(5251,4693),(5252,4694),(5253,4695),(5254,4696),(5255,4697),(5256,4698),(5257,4699),(5258,4700),(5259,4701),(5260,4702),(5261,4703),(5262,4704),(5263,4705),(5264,4706),(5268,4707),(5269,4709),(5270,4710),(5271,4711),(5272,4712),(5273,4713),(5274,4714),(5277,4715),(5279,4718),(5281,4719),(5282,4720),(5283,4721),(5284,4722),(5285,4723),(5286,4724),(5287,4725),(5290,4726),(5291,4727),(5292,4728),(5293,4729),(5294,4730),(5295,4731),(5296,4732),(5297,4733),(5298,4734),(5299,4735),(5300,4736),(5301,4737),(5302,4738),(5303,4739),(5304,4740),(5305,4741),(5306,4742),(5307,4743),(5308,4744),(5309,4745),(5312,4746),(5313,4747),(5314,4748),(5315,4749),(5316,4750),(5319,4751),(5320,4752),(5321,4753),(5322,4754),(5323,4755),(5324,4756),(5325,4757),(5326,4758),(5327,4759),(5328,4760),(5329,4761),(5330,4763),(5331,4764),(5332,4765),(5333,4766),(5334,4767),(5335,4768),(5338,4769),(5340,4772),(5342,4773),(5343,4774),(5344,4775),(5345,4776),(5346,4777),(5347,4778),(5348,4779),(5349,4780),(5350,4781),(5351,4782),(5352,4783),(5353,4784),(5355,4785),(5358,4786),(5359,4787),(5360,4789),(5361,4790),(5362,4791),(5363,4792),(5364,4793),(5365,4794),(5366,4797),(5368,4799),(5369,4801),(5370,4802),(5371,4803),(5372,4804),(5373,4805),(5374,4806),(5375,4807),(5376,4808),(5378,4809),(5379,4810),(5380,4812),(5381,4813),(5382,4815),(5383,4816),(5384,4817),(5385,4818),(5386,4821),(5387,4822),(5388,4823),(5389,4824),(5390,4825),(5391,4826),(5392,4827),(5393,4828),(5394,4829),(5395,4831),(5397,4832),(5398,4833),(5399,4834),(5402,4835),(5403,4836),(5404,4837),(5405,4838),(5406,4839),(5407,4840),(5408,4841),(5409,4842),(5410,4843),(5411,4844),(5412,4845),(5413,4846),(5414,4847),(5415,4848),(5416,4849),(5418,4850),(5419,4851),(5420,4852),(5423,4853),(5426,4854),(5428,4855),(5429,4856),(5432,4857),(5435,4858),(5437,4859),(5438,4860),(5441,4861),(5444,4862),(5446,4863),(5447,4864),(5450,4865),(5456,4866),(5458,4867),(5459,4868),(5465,4869),(5466,4870),(5467,4871),(5469,4872),(5475,4874),(5479,4876),(5480,4877),(5481,4878),(5483,4879),(5489,4881),(5493,4883),(5494,4884),(5497,4885),(5498,4886),(5502,4888),(5505,4890),(5507,4892),(5508,4893),(5509,4894),(5510,4895),(5511,4896),(5512,4897),(5513,4898),(5514,4899),(5516,4900),(5517,4901),(5518,4902),(5519,4903),(5521,4905),(5522,4907),(5523,4908),(5526,4909),(5529,4910),(5531,4911),(5532,4912),(5535,4913),(5538,4914),(5540,4915),(5541,4916),(5544,4917),(5547,4918),(5549,4919),(5550,4920),(5553,4921),(5559,4922),(5561,4923),(5562,4924),(5568,4925),(5569,4926),(5570,4927),(5572,4928),(5578,4930),(5581,4932),(5582,4933),(5583,4934),(5592,4935),(5593,4936),(5597,4937),(5598,4938),(5602,4939),(5606,4940),(5608,4942),(5611,4944),(5612,4945),(5615,4946),(5616,4947),(5624,4948),(5628,4950),(5636,4951),(5639,4953),(5640,4955),(5641,4956),(5642,4957),(5643,4958),(5644,4959),(5645,4960),(5646,4961),(5648,4962),(5649,4963),(5650,4967),(5651,4968),(5652,4969),(5653,4970),(5654,4971),(5655,4972),(5657,4973),(5659,4974),(5660,4976),(5661,4977),(5662,4978),(5663,4979),(5664,4980),(5665,4981),(5666,4982),(5667,4983),(5668,4984),(5669,4985),(5671,4986),(5674,4987),(5675,4988),(5676,4989),(5679,4990),(5680,4992),(5681,4993),(5682,4994),(5683,4995),(5685,4996),(5686,4997),(5688,4998),(5689,5001),(5691,5003),(5692,5005),(5693,5006),(5694,5007),(5695,5008),(5696,5009),(5697,5010),(5698,5011),(5699,5012),(5701,5013),(5702,5014),(5703,5019),(5704,5021),(5706,5024),(5707,5025),(5709,5029),(5711,5030),(5712,5031),(5713,5032),(5714,5033),(5715,5034),(5716,5035),(5717,5036),(5718,5037),(5719,5038),(5720,5039),(5721,5040),(5723,5041),(5726,5042),(5731,5043),(5732,5044),(5733,5045),(5734,5048),(5736,5050),(5737,5052),(5738,5054),(5739,5055),(5740,5057),(5741,5058),(5742,5059),(5743,5060),(5744,5063),(5745,5064),(5746,5065),(5747,5066),(5748,5067),(5749,5068),(5750,5069),(5751,5070),(5752,5071),(5753,5072),(5754,5073),(5755,5074),(5757,5075),(5758,5076),(5759,5077),(5760,5078),(5762,5079),(5765,5080),(5766,5081),(5767,5082),(5768,5083),(5771,5084),(5772,5085),(5773,5086),(5775,5087),(5778,5088),(5779,5089),(5782,5090),(5784,5092),(5787,5093),(5788,5095),(5789,5100),(5790,5101),(5791,5102),(5792,5103),(5793,5104),(5794,5105),(5795,5106),(5796,5107),(5797,5108),(5798,5110),(5800,5111),(5803,5112),(5804,5113),(5805,5114),(5807,5115),(5808,5116),(5809,5117),(5810,5118),(5811,5119),(5812,5120),(5813,5121),(5814,5122),(5815,5123),(5820,5124),(5821,5125),(5824,5127),(5826,5130),(5827,5131),(5841,5132),(5859,5133),(5874,5134),(5876,5136),(5877,5137),(5891,5138),(5909,5139),(5924,5140),(5926,5142),(5927,5143),(5941,5144),(5959,5145),(5974,5146),(5976,5148),(5977,5149),(5984,5150),(5990,5151),(5995,5153),(5996,5154),(6003,5156),(6004,5157),(6014,5158),(6028,5159),(6043,5160),(6045,5162),(6046,5163),(6056,5164),(6071,5165),(6073,5167),(6074,5168),(6076,5170),(6077,5171),(6091,5172),(6110,5173),(6113,5176),(6127,5177),(6146,5178),(6148,5180),(6149,5184),(6150,5185),(6151,5186),(6152,5187),(6153,5188),(6155,5189),(6157,5190),(6158,5192),(6159,5193),(6160,5194),(6161,5195),(6162,5196),(6163,5197),(6164,5198),(6165,5199),(6166,5200),(6168,5201),(6171,5202),(6172,5203),(6173,5206),(6174,5207),(6175,5208),(6176,5209),(6177,5210),(6178,5211),(6179,5212),(6182,5213),(6183,5214),(6184,5215),(6185,5217),(6186,5218),(6187,5219),(6188,5220),(6189,5221),(6190,5222),(6191,5223),(6192,5224),(6193,5225),(6194,5226),(6195,5227),(6196,5228),(6198,5230),(6199,5231),(6200,5232),(6201,5233),(6202,5234),(6204,5237),(6205,5239),(6206,5240),(6209,5241),(6210,5242),(6211,5247),(6212,5250),(6213,5251),(6215,5257),(6216,5258),(6217,5259),(6218,5260),(6219,5261),(6220,5262),(6221,5264),(6223,5265),(6224,5266),(6225,5267),(6227,5270),(6228,5271),(6231,5272),(6234,5273),(6237,5274),(6240,5275),(6242,5278),(6243,5279),(6244,5280),(6245,5281),(6247,5282),(6248,5283),(6250,5284),(6252,5286),(6254,5289),(6255,5290),(6256,5291),(6257,5292),(6259,5293),(6260,5294),(6261,5296),(6263,5299),(6264,5300),(6265,5301),(6266,5302),(6268,5303),(6269,5304),(6270,5306),(6272,5309),(6273,5310),(6274,5311),(6275,5312),(6277,5313),(6278,5314),(6280,5315),(6283,5316),(6284,5318),(6286,5322),(6288,5323),(6289,5324),(6290,5325),(6291,5326),(6292,5327),(6297,5328),(6299,5329),(6300,5330),(6301,5331),(6302,5332),(6303,5333),(6304,5334),(6305,5335),(6306,5336),(6307,5338),(6308,5339),(6309,5340),(6310,5341),(6311,5342),(6312,5343),(6313,5344),(6314,5345),(6317,5346),(6318,5347),(6319,5348),(6320,5349),(6321,5350),(6323,5352),(6324,5354),(6325,5355),(6326,5356),(6327,5357),(6328,5358),(6329,5359),(6331,5360),(6334,5361),(6335,5362),(6336,5363),(6337,5364),(6338,5365),(6340,5366),(6341,5367),(6342,5368),(6343,5369),(6344,5370),(6346,5372),(6347,5374),(6349,5376),(6350,5377),(6351,5378),(6352,5379),(6353,5380),(6354,5381),(6356,5383),(6357,5385),(6358,5387),(6359,5388),(6360,5389),(6361,5390),(6362,5391),(6364,5392),(6367,5393),(6368,5394),(6369,5395),(6370,5396),(6371,5397),(6372,5398),(6373,5399),(6374,5400),(6375,5401),(6376,5402),(6377,5403),(6379,5405),(6380,5406),(6381,5407),(6383,5410),(6384,5411),(6385,5413),(6386,5414),(6389,5415),(6390,5417),(6392,5420),(6394,5421),(6395,5422),(6396,5423),(6397,5424),(6398,5425),(6401,5426),(6404,5427),(6405,5428),(6406,5430),(6407,5431),(6408,5432),(6409,5433),(6410,5435),(6411,5436),(6413,5439),(6414,5440),(6416,5441),(6418,5442),(6419,5443),(6420,5444),(6421,5445),(6422,5446),(6424,5447),(6426,5448),(6428,5449),(6429,5451),(6431,5454),(6432,5455),(6433,5456),(6434,5457),(6435,5458),(6436,5459),(6438,5460),(6440,5461),(6441,5463),(6442,5465),(6444,5466),(6445,5467),(6446,5468),(6447,5469),(6448,5470),(6450,5471),(6452,5472),(6454,5473),(6456,5474),(6457,5476),(6459,5479),(6460,5480),(6461,5481),(6462,5482),(6463,5483),(6464,5484),(6465,5485),(6466,5486),(6467,5487),(6468,5488),(6470,5489),(6471,5490),(6472,5491),(6473,5493),(6474,5494),(6475,5495),(6476,5497),(6477,5498),(6478,5499),(6479,5500),(6481,5501),(6482,5502),(6483,5503),(6485,5506),(6486,5507),(6487,5508),(6488,5510),(6489,5511),(6490,5513),(6492,5516),(6493,5517),(6494,5518),(6495,5519),(6496,5520),(6497,5521),(6498,5522),(6499,5523),(6505,5524),(6511,5525),(6515,5526),(6516,5527),(6517,5528),(6518,5529),(6519,5530),(6520,5532),(6521,5533),(6522,5534),(6523,5536),(6524,5537),(6525,5538),(6526,5539),(6527,5540),(6528,5542),(6529,5543),(6530,5544),(6531,5545),(6532,5546),(6533,5547),(6534,5548),(6537,5549),(6540,5550),(6541,5552),(6543,5554),(6544,5556),(6547,5558),(6548,5560),(6550,5563),(6551,5564),(6552,5565),(6553,5566),(6554,5567),(6555,5568),(6556,5569),(6557,5570),(6559,5572),(6561,5576),(6563,5577),(6564,5578),(6565,5579),(6568,5580),(6571,5581),(6572,5583),(6573,5584),(6574,5585),(6575,5586),(6576,5587),(6577,5588),(6578,5589),(6579,5590),(6580,5591),(6581,5592),(6583,5593),(6584,5594),(6585,5595),(6586,5596),(6587,5597),(6588,5598),(6589,5599),(6590,5600),(6591,5601),(6592,5602),(6593,5603),(6594,5604),(6595,5605),(6596,5606),(6597,5607),(6598,5608),(6599,5609),(6600,5610),(6602,5611),(6603,5612),(6604,5613),(6605,5614),(6607,5616),(6608,5617),(6610,5618),(6611,5619),(6612,5620),(6613,5621),(6614,5624),(6615,5627),(6616,5628),(6617,5629),(6618,5630),(6619,5631),(6620,5632),(6621,5633),(6622,5634),(6623,5635),(6624,5636),(6626,5637),(6627,5638),(6628,5639),(6630,5640),(6631,5641),(6632,5642),(6633,5643),(6634,5644),(6635,5645),(6636,5646),(6637,5649),(6638,5650),(6639,5651),(6640,5652),(6641,5653),(6642,5656),(6643,5657),(6644,5658),(6645,5659),(6646,5660),(6649,5661),(6650,5662),(6651,5663),(6652,5664),(6653,5665),(6656,5667),(6658,5669),(6660,5670),(6661,5671),(6665,5672),(6668,5673),(6669,5674),(6672,5675),(6677,5676),(6678,5678),(6682,5679),(6686,5680),(6690,5681),(6693,5682),(6694,5683),(6697,5684),(6702,5685),(6703,5687),(6707,5688),(6708,5689),(6709,5690),(6710,5691),(6714,5692),(6715,5693),(6716,5694),(6718,5695),(6719,5696),(6720,5697),(6724,5698),(6725,5699),(6726,5700),(6730,5701),(6734,5702),(6739,5703),(6741,5704),(6742,5706),(6746,5707),(6747,5708),(6748,5709),(6750,5710),(6752,5711),(6753,5712),(6755,5713),(6757,5716),(6758,5717),(6760,5718),(6761,5719),(6762,5720),(6763,5721),(6764,5722),(6765,5723),(6766,5724),(6769,5725),(6771,5727),(6774,5728),(6775,5729),(6776,5730),(6779,5731),(6780,5733),(6782,5734),(6783,5735),(6785,5736),(6786,5737),(6787,5738),(6788,5739),(6789,5740),(6790,5741),(6791,5742),(6792,5743),(6793,5745),(6794,5747),(6795,5748),(6796,5749),(6797,5750),(6798,5751),(6799,5752),(6800,5753),(6801,5754),(6802,5755),(6804,5757),(6805,5760),(6806,5761),(6807,5762),(6808,5763),(6809,5764),(6810,5765),(6811,5766),(6812,5768),(6813,5771),(6814,5772),(6815,5773),(6817,5775),(6818,5776),(6819,5777),(6820,5778),(6823,5779),(6824,5781),(6825,5784),(6826,5785),(6827,5786),(6828,5787),(6829,5788),(6830,5789),(6832,5790),(6834,5791),(6835,5793),(6836,5795),(6837,5796),(6838,5797),(6839,5798),(6840,5799),(6841,5800),(6845,5801),(6846,5802),(6848,5803),(6849,5804),(6850,5805),(6854,5806),(6855,5807),(6856,5808),(6860,5809),(6861,5810),(6862,5811),(6864,5812),(6865,5814),(6866,5815),(6867,5816),(6868,5817),(6869,5818),(6870,5819),(6871,5820),(6872,5821),(6873,5822),(6874,5823),(6875,5824),(6876,5825),(6877,5826),(6878,5827),(6879,5828),(6880,5829),(6883,5830),(6885,5832),(6886,5833),(6888,5834),(6889,5835),(6890,5836),(6891,5837),(6892,5838),(6893,5839),(6894,5840),(6895,5841),(6896,5842),(6897,5843),(6898,5844),(6899,5845),(6902,5846),(6905,5848),(6907,5850),(6908,5851),(6910,5852),(6911,5853),(6912,5854),(6913,5855),(6914,5856),(6915,5858),(6916,5859),(6917,5860),(6918,5861),(6919,5862),(6920,5863),(6921,5864),(6922,5865),(6923,5866),(6924,5867),(6926,5869),(6927,5870),(6928,5871),(6929,5872),(6930,5873),(6931,5874),(6934,5875),(6937,5877),(6939,5879),(6940,5880),(6942,5881),(6943,5882),(6944,5883),(6945,5884),(6946,5885),(6947,5886),(6948,5888),(6949,5889),(6950,5890),(6951,5893),(6952,5894),(6953,5895),(6954,5896),(6955,5897),(6956,5898),(6957,5899),(6960,5901),(6961,5902),(6963,5903),(6966,5904),(6967,5905),(6968,5906),(6969,5909),(6971,5911),(6972,5913),(6973,5915),(6974,5916),(6975,5919),(6976,5920),(6977,5921),(6978,5922),(6979,5923),(6980,5924),(6982,5925),(6983,5928),(6984,5929),(6985,5930),(6986,5931),(6987,5932),(6988,5933),(6990,5934),(6991,5937),(6992,5938),(6993,5939),(6994,5940),(6995,5941),(6996,5942),(6998,5946),(6999,5947),(7000,5948),(7001,5949),(7002,5950),(7003,5951),(7004,5952),(7005,5953),(7007,5954),(7008,5956),(7009,5957),(7010,5958),(7011,5959),(7012,5960),(7014,5962),(7015,5964),(7016,5966),(7017,5968),(7020,5971),(7022,5972),(7023,5973),(7024,5974),(7025,5975),(7026,5976),(7027,5977),(7029,5978),(7031,5979),(7033,5980),(7034,5982),(7035,5983),(7036,5984),(7037,5985),(7038,5986),(7039,5987),(7040,5988),(7041,5990),(7042,5991),(7043,5992),(7048,5993),(7050,5994),(7051,5995),(7052,5997),(7053,5998),(7054,5999),(7055,6000),(7056,6001),(7057,6002),(7058,6003),(7059,6004),(7060,6005),(7061,6006),(7063,6007),(7064,6008),(7069,6009),(7070,6010),(7071,6011),(7072,6012),(7073,6013),(7074,6014),(7075,6016),(7076,6017),(7077,6018),(7078,6019),(7079,6020),(7080,6022),(7083,6023),(7084,6026),(7085,6029),(7086,6030),(7087,6031),(7088,6032),(7089,6033),(7090,6034),(7091,6035),(7092,6036),(7093,6037),(7094,6038),(7095,6039),(7096,6040),(7097,6041),(7100,6042),(7102,6044),(7103,6046),(7104,6047),(7105,6048),(7106,6049),(7107,6052),(7108,6053),(7109,6054),(7110,6055),(7111,6056),(7113,6057),(7115,6058),(7116,6059),(7117,6060),(7120,6061),(7123,6062),(7124,6063),(7125,6064),(7126,6065),(7129,6066),(7132,6067),(7133,6068),(7134,6070),(7135,6071),(7136,6072),(7137,6073),(7142,6074),(7143,6075),(7144,6076),(7146,6077),(7147,6079),(7148,6080),(7149,6081),(7150,6082),(7151,6083),(7152,6084),(7153,6085),(7154,6086),(7155,6087),(7156,6088),(7157,6089),(7158,6090),(7159,6092),(7160,6093),(7161,6094),(7162,6095),(7163,6096),(7164,6097),(7165,6098),(7166,6099),(7167,6101),(7168,6102),(7169,6103),(7170,6104),(7171,6105),(7172,6106),(7173,6107),(7174,6108),(7175,6110),(7176,6111),(7177,6112),(7178,6113),(7179,6114),(7180,6116),(7181,6117),(7182,6118),(7183,6119),(7184,6120),(7185,6123),(7186,6124),(7187,6125),(7188,6126),(7190,6128),(7193,6130),(7194,6131),(7195,6132),(7196,6133),(7197,6134),(7198,6135),(7199,6136),(7200,6137),(7202,6138),(7203,6139),(7204,6140),(7205,6141),(7206,6143),(7208,6144),(7209,6145),(7210,6146),(7211,6147),(7212,6148),(7213,6149),(7215,6150),(7216,6151),(7218,6152),(7219,6154),(7220,6155),(7221,6156),(7222,6157),(7223,6158),(7224,6159),(7225,6160),(7226,6161),(7227,6162),(7228,6163),(7229,6164),(7230,6165),(7231,6166),(7232,6167),(7233,6168),(7234,6169),(7236,6171),(7237,6172),(7238,6173),(7239,6174),(7240,6175),(7241,6176),(7242,6177),(7243,6178),(7244,6180),(7245,6182),(7246,6184),(7247,6185),(7248,6186),(7249,6187),(7250,6188),(7251,6189),(7252,6190),(7253,6191),(7254,6192),(7255,6193),(7256,6194),(7257,6195),(7258,6196),(7259,6197),(7262,6199),(7264,6202),(7265,6205),(7266,6206),(7267,6207),(7268,6208),(7269,6209),(7270,6210),(7271,6211),(7274,6212),(7277,6214),(7278,6215),(7279,6216),(7280,6217),(7282,6218),(7283,6219),(7284,6220),(7286,6221),(7287,6223),(7288,6224),(7289,6225),(7291,6226),(7293,6229),(7294,6230),(7295,6231),(7296,6232),(7297,6233),(7298,6234),(7299,6236),(7300,6237),(7301,6238),(7304,6239),(7306,6240),(7307,6241),(7308,6242),(7309,6243),(7310,6244),(7311,6245),(7312,6246),(7313,6247),(7314,6248),(7315,6250),(7316,6251),(7317,6252),(7318,6253),(7319,6254),(7320,6255),(7321,6256),(7322,6257),(7323,6258),(7324,6259),(7327,6260),(7328,6261),(7329,6262),(7330,6263),(7331,6264),(7332,6265),(7333,6266),(7334,6267),(7335,6268),(7336,6269),(7337,6270),(7338,6271),(7340,6273),(7341,6274),(7342,6275),(7343,6276),(7344,6277),(7345,6278),(7346,6279),(7347,6280),(7348,6281),(7349,6282),(7350,6284),(7351,6285),(7352,6286),(7353,6287),(7354,6288),(7355,6289),(7356,6290),(7357,6291),(7358,6292),(7359,6293),(7360,6294),(7363,6295),(7364,6296),(7367,6298),(7368,6299),(7369,6300),(7370,6301),(7371,6302),(7373,6304),(7374,6306),(7376,6314),(7377,6315),(7378,6316),(7379,6317),(7380,6318),(7381,6319),(7382,6320),(7383,6321),(7384,6322),(7385,6323),(7386,6324),(7387,6325),(7388,6326),(7389,6327),(7390,6328),(7391,6330),(7392,6331),(7393,6333),(7394,6334),(7395,6336),(7396,6337),(7397,6338),(7399,6340),(7400,6343),(7401,6344),(7402,6345),(7403,6346),(7404,6347),(7405,6348),(7406,6349),(7407,6350),(7408,6351),(7409,6352),(7410,6353),(7411,6354),(7412,6355),(7413,6356),(7414,6357),(7415,6358),(7416,6360),(7417,6361),(7418,6362),(7419,6363),(7420,6365),(7421,6366),(7422,6367),(7423,6368),(7425,6370),(7426,6371),(7427,6372),(7428,6373),(7429,6376),(7430,6377),(7431,6378),(7432,6379),(7433,6381),(7434,6382),(7435,6383),(7436,6384),(7437,6385),(7438,6386),(7439,6387),(7440,6388),(7441,6389),(7442,6390),(7443,6391),(7444,6392),(7445,6393),(7446,6395),(7447,6397),(7448,6398),(7449,6399),(7450,6400),(7451,6401),(7452,6402),(7453,6403),(7454,6404),(7455,6405),(7456,6407),(7457,6408),(7458,6410),(7459,6411),(7460,6413),(7461,6414),(7462,6415),(7463,6416),(7464,6418),(7465,6419),(7466,6420),(7467,6421),(7468,6422),(7469,6423),(7470,6424),(7471,6425),(7472,6426),(7473,6428),(7474,6429),(7475,6430),(7476,6431),(7477,6432),(7478,6433),(7479,6434),(7480,6435),(7481,6436),(7482,6437),(7483,6438),(7484,6439),(7485,6440),(7486,6441),(7487,6442),(7488,6443),(7489,6444),(7490,6445),(7491,6446),(7492,6447),(7493,6448),(7494,6449),(7495,6450),(7496,6451),(7497,6452),(7498,6453),(7499,6454),(7500,6455),(7501,6456),(7502,6457),(7503,6459),(7504,6460),(7505,6461),(7506,6462),(7507,6463),(7508,6465),(7509,6466),(7510,6467),(7511,6468),(7512,6469),(7513,6471),(7514,6472),(7515,6473),(7516,6474),(7517,6476),(7518,6477),(7519,6479),(7520,6480),(7521,6481),(7522,6482),(7523,6484),(7524,6486),(7525,6487),(7526,6489),(7527,6490),(7528,6492),(7529,6493),(7530,6494),(7531,6495),(7532,6497),(7533,6498),(7534,6499),(7535,6501),(7536,6502),(7537,6503),(7538,6504),(7539,6506),(7540,6507),(7541,6508),(7542,6510),(7543,6511),(7544,6512),(7545,6513),(7546,6515),(7547,6516),(7548,6517),(7549,6519),(7550,6520),(7551,6521),(7552,6522),(7553,6524),(7554,6525),(7555,6526),(7556,6528),(7557,6529),(7558,6530),(7559,6531),(7560,6533),(7561,6534),(7562,6535),(7563,6537),(7564,6538),(7565,6539),(7566,6540),(7567,6542),(7568,6543),(7569,6544),(7570,6546),(7571,6547),(7572,6548),(7573,6549),(7574,6551),(7575,6552),(7576,6553),(7577,6555),(7578,6556),(7579,6557),(7580,6558),(7581,6560),(7582,6561),(7583,6562),(7584,6564),(7585,6565),(7586,6567),(7587,6568),(7588,6569),(7589,6570),(7590,6572),(7591,6573),(7592,6574),(7593,6575),(7594,6576),(7595,6577),(7596,6578),(7597,6580),(7598,6581),(7599,6583),(7600,6584),(7601,6585),(7602,6586),(7603,6587),(7604,6588),(7605,6589),(7606,6590),(7607,6591),(7608,6592),(7609,6593),(7610,6594),(7611,6595),(7612,6596),(7613,6597),(7614,6598),(7615,6599),(7616,6600),(7617,6601),(7618,6602),(7619,6604),(7620,6605),(7621,6606),(7622,6607),(7623,6608),(7624,6609),(7625,6610),(7626,6611),(7627,6612),(7629,6614),(7630,6615),(7631,6617),(7632,6618),(7633,6620),(7634,6621),(7635,6624),(7636,6625),(7637,6626),(7638,6627),(7639,6628),(7640,6629),(7641,6630),(7642,6631),(7643,6632),(7644,6633),(7645,6635),(7646,6636),(7647,6637),(7648,6638),(7649,6639),(7650,6640),(7651,6641),(7652,6642),(7653,6644),(7654,6645),(7655,6646),(7656,6647),(7657,6648),(7658,6649),(7659,6650),(7660,6651),(7661,6653),(7662,6654),(7663,6655),(7664,6656),(7665,6657),(7666,6658),(7667,6660),(7668,6661),(7669,6662),(7670,6663),(7671,6664),(7672,6665),(7673,6666),(7674,6667),(7675,6668),(7676,6669),(7677,6670),(7678,6671),(7679,6672),(7680,6673),(7681,6675),(7682,6676),(7683,6677),(7684,6678),(7685,6679),(7686,6680),(7687,6681),(7688,6682),(7689,6683),(7690,6684),(7691,6685),(7692,6687),(7693,6688),(7694,6689),(7695,6690),(7696,6691),(7697,6692),(7698,6693),(7699,6694),(7700,6695),(7701,6696),(7702,6698),(7703,6699),(7704,6700),(7705,6702),(7706,6703),(7707,6705),(7708,6706),(7709,6707),(7710,6709),(7711,6710),(7712,6711),(7713,6712),(7714,6713),(7715,6714),(7716,6715),(7717,6716),(7718,6717),(7719,6718),(7720,6719),(7721,6720),(7722,6721),(7723,6722),(7724,6723),(7725,6724),(7726,6726),(7727,6727),(7728,6728),(7729,6729),(7730,6730),(7731,6731),(7732,6733),(7733,6734),(7734,6735),(7735,6736),(7736,6737),(7737,6738),(7738,6739),(7739,6740),(7740,6741),(7741,6743),(7742,6744),(7743,6745),(7744,6746),(7745,6747),(7746,6748),(7747,6749),(7748,6750),(7749,6751),(7750,6752),(7751,6753),(7752,6754),(7753,6755),(7754,6756),(7755,6757),(7756,6758),(7757,6759),(7758,6760),(7759,6761),(7760,6762),(7761,6763),(7762,6764),(7763,6765),(7764,6766),(7765,6767),(7766,6768),(7767,6769),(7768,6770),(7769,6771),(7770,6772),(7771,6773),(7772,6774),(7773,6775),(7774,6776),(7775,6777),(7776,6778),(7777,6779),(7778,6780),(7779,6781),(7780,6782),(7781,6783),(7782,6784),(7783,6786),(7784,6787),(7785,6788),(7786,6789),(7787,6790),(7788,6791),(7789,6793),(7790,6794),(7791,6795),(7792,6796),(7793,6797),(7794,6798),(7795,6799),(7796,6800),(7797,6801),(7798,6802),(7799,6804),(7800,6805),(7801,6806),(7802,6807),(7803,6808),(7804,6810),(7805,6812),(7806,6813),(7807,6814),(7808,6815),(7809,6816),(7810,6817),(7811,6819),(7812,6820),(7813,6821),(7814,6822),(7815,6823),(7816,6824),(7817,6825),(7818,6826),(7819,6827),(7820,6828),(7821,6829),(7822,6830),(7823,6831),(7824,6832),(7825,6833),(7826,6834),(7827,6835),(7828,6836),(7829,6837),(7830,6838),(7831,6839),(7832,6840),(7833,6841),(7834,6842),(7835,6843),(7836,6844),(7837,6845),(7838,6846),(7839,6847),(7840,6848),(7841,6849),(7842,6850),(7843,6851),(7844,6852),(7845,6853),(7846,6854),(7847,6855),(7848,6856),(7849,6857),(7850,6858),(7851,6859),(7852,6860),(7853,6861),(7854,6862),(7855,6863),(7856,6864),(7857,6865),(7858,6866),(7859,6867),(7860,6868),(7861,6869),(7862,6870),(7863,6871),(7864,6872),(7866,6874),(7867,6875),(7869,6880),(7870,6881),(7871,6882),(7872,6883),(7873,6884),(7875,6886),(7876,6888),(7878,6891),(7879,6892),(7880,6893),(7882,6894),(7883,6895),(7884,6896),(7885,6897),(7888,6898),(7889,6899),(7890,6900),(7892,6901),(7894,6902),(7895,6903),(7896,6904),(7897,6905),(7900,6906),(7901,6908),(7903,6911),(7904,6913),(7906,6916),(7907,6917),(7908,6918),(7909,6919),(7910,6920),(7913,6921),(7914,6922),(7916,6926),(7917,6927),(7918,6928),(7921,6929),(7922,6930),(7923,6931),(7924,6932),(7927,6934),(7929,6936),(7930,6938),(7931,6939),(7932,6940),(7933,6941),(7934,6942),(7935,6943),(7936,6944),(7937,6945),(7938,6946),(7939,6947),(7940,6949),(7942,6954),(7943,6955),(7944,6956),(7945,6957),(7946,6958),(7947,6959),(7948,6960),(7949,6961),(7950,6962),(7951,6963),(7952,6964),(7953,6965),(7954,6966),(7955,6967),(7956,6968),(7957,6969),(7958,6970),(7959,6971),(7960,6972),(7961,6973),(7962,6974),(7963,6975),(7964,6976),(7965,6977),(7966,6978),(7967,6979),(7968,6980),(7969,6981),(7970,6982),(7971,6983),(7972,6984),(7973,6985),(7974,6986),(7975,6987),(7976,6988),(7977,6989),(7978,6990),(7979,6991),(7980,6992),(7981,6994),(7982,6995),(7983,6996),(7984,6997),(7985,6998),(7986,6999),(7987,7000),(7988,7002),(7990,7003),(7992,7004),(7995,7005),(7998,7006),(8002,7007),(8004,7008),(8006,7009),(8008,7011),(8009,7012),(8012,7013),(8013,7014),(8014,7015),(8015,7016),(8016,7017),(8017,7019),(8019,7020),(8021,7021),(8023,7022),(8025,7023),(8027,7024),(8029,7025),(8031,7026),(8033,7027),(8034,7028),(8035,7029),(8036,7031),(8037,7032),(8038,7034),(8039,7035),(8040,7037),(8042,7038),(8044,7039),(8046,7040),(8048,7041),(8050,7042),(8052,7043),(8054,7044),(8056,7045),(8058,7046),(8060,7047),(8062,7048),(8064,7049),(8066,7050),(8068,7051),(8070,7052),(8072,7053),(8074,7054),(8076,7055),(8078,7056),(8079,7057),(8080,7059),(8082,7060),(8084,7061),(8086,7062),(8087,7063),(8088,7065),(8089,7066),(8090,7067),(8092,7068),(8093,7070),(8095,7071),(8097,7072),(8099,7073),(8101,7074),(8103,7075),(8105,7076),(8106,7077),(8107,7079),(8109,7080),(8111,7081),(8113,7082),(8115,7085),(8117,7086),(8118,7087),(8119,7088),(8120,7089),(8121,7090),(8122,7091),(8123,7092),(8124,7093),(8125,7094),(8126,7095),(8127,7096),(8128,7097),(8129,7098),(8130,7100),(8131,7101),(8132,7102),(8133,7103),(8134,7104),(8135,7105),(8136,7106),(8137,7107),(8138,7108),(8139,7109),(8141,7110),(8142,7112),(8143,7113),(8144,7116),(8145,7117),(8146,7118),(8147,7119),(8148,7120),(8149,7121),(8150,7122),(8151,7123),(8152,7124),(8153,7125),(8154,7126),(8155,7127),(8156,7128),(8157,7129),(8158,7130),(8159,7131),(8160,7132),(8161,7133),(8162,7134),(8163,7135),(8164,7136),(8165,7137),(8166,7138),(8167,7139),(8168,7140),(8169,7141),(8170,7142),(8171,7143),(8172,7144),(8173,7145),(8174,7146),(8175,7147),(8176,7148),(8177,7149),(8178,7150),(8179,7151),(8180,7152),(8181,7153),(8182,7154),(8183,7155),(8184,7156),(8185,7157),(8186,7158),(8187,7159),(8188,7160),(8189,7161),(8190,7162),(8191,7163),(8192,7164),(8193,7165),(8194,7166),(8195,7167),(8196,7168),(8197,7169),(8198,7170),(8199,7171),(8200,7172),(8201,7173),(8202,7174),(8203,7175),(8204,7176),(8205,7177),(8206,7178),(8207,7179),(8208,7180),(8209,7181),(8210,7182),(8211,7183),(8212,7184),(8213,7185),(8214,7186),(8215,7187),(8216,7188),(8217,7189),(8218,7190),(8219,7191),(8220,7192),(8221,7193),(8222,7194),(8223,7195),(8224,7196),(8225,7197),(8226,7198),(8227,7199),(8228,7200),(8229,7201),(8230,7202),(8231,7203),(8232,7204),(8233,7205),(8234,7206),(8235,7207),(8236,7208),(8237,7209),(8238,7210),(8239,7211),(8240,7212),(8241,7213),(8242,7214),(8243,7215),(8244,7216),(8245,7217),(8246,7218),(8247,7219),(8248,7220),(8249,7221),(8250,7222),(8251,7223),(8252,7224),(8253,7225),(8254,7226),(8255,7227),(8256,7228),(8257,7229),(8258,7230),(8259,7231),(8260,7232),(8261,7233),(8262,7234),(8263,7235),(8264,7236),(8265,7237),(8266,7238),(8267,7239),(8268,7240),(8269,7241),(8270,7242),(8271,7243),(8272,7246),(8273,7247),(8274,7248),(8275,7249),(8276,7251),(8277,7252),(8278,7253),(8279,7254),(8280,7255),(8281,7256),(8282,7257),(8283,7258),(8284,7259),(8287,7260),(8288,7261),(8289,7262),(8290,7263),(8293,7264),(8294,7265),(8295,7266),(8296,7267),(8297,7268),(8298,7269),(8299,7270),(8300,7271),(8301,7272),(8302,7273),(8303,7274),(8304,7275),(8305,7276),(8306,7277),(8307,7278),(8308,7279),(8309,7280),(8310,7281),(8311,7282),(8312,7283),(8313,7284),(8314,7285),(8315,7287),(8316,7288),(8317,7289),(8318,7291),(8319,7292),(8320,7293),(8321,7295),(8323,7297),(8324,7298),(8325,7300),(8326,7301),(8327,7302),(8328,7303),(8329,7304),(8330,7305),(8331,7306),(8332,7307),(8333,7308),(8334,7310),(8335,7311),(8336,7312),(8337,7314),(8338,7315),(8339,7316),(8340,7317),(8341,7319),(8342,7320),(8344,7321),(8345,7322),(8346,7323),(8347,7324),(8348,7325),(8350,7326),(8351,7327),(8353,7329),(8354,7330),(8355,7331),(8356,7332),(8357,7333),(8358,7334),(8360,7335),(8362,7336),(8363,7337),(8364,7338),(8365,7340),(8366,7341),(8367,7342),(8368,7343),(8369,7345),(8370,7346),(8371,7347),(8372,7348),(8373,7349),(8374,7350),(8375,7351),(8376,7352),(8378,7355),(8379,7356),(8380,7358),(8381,7359),(8383,7362),(8384,7363),(8386,7366),(8387,7368),(8388,7371),(8389,7372),(8390,7373),(8391,7374),(8392,7375),(8393,7377),(8394,7381),(8395,7382),(8396,7383),(8397,7384),(8399,7385),(8400,7386),(8401,7387),(8402,7388),(8404,7389),(8405,7390),(8406,7391),(8407,7392),(8409,7393),(8413,7395),(8416,7396),(8419,7397),(8421,7402),(8422,7403),(8423,7404),(8424,7405),(8425,7406),(8426,7407),(8427,7409),(8428,7410),(8429,7411),(8431,7412),(8434,7413),(8435,7415),(8437,7417),(8438,7418),(8439,7419),(8441,7420),(8444,7421),(8445,7424),(8446,7425),(8447,7426),(8448,7427),(8449,7430),(8450,7431),(8451,7432),(8452,7433),(8453,7434),(8454,7435),(8455,7436),(8456,7437),(8457,7438),(8458,7439),(8459,7440),(8460,7441),(8461,7442),(8462,7443),(8463,7444),(8469,7446),(8470,7447),(8472,7449),(8473,7450),(8474,7451),(8475,7452),(8476,7453),(8477,7455),(8478,7456),(8479,7457),(8480,7458),(8481,7460),(8482,7461),(8483,7463),(8484,7464),(8485,7467),(8486,7468),(8487,7469),(8488,7470),(8489,7471),(8490,7472),(8491,7473),(8492,7474),(8493,7476),(8494,7479),(8495,7480),(8496,7481),(8497,7482),(8498,7483),(8499,7484),(8501,7486),(8502,7487),(8503,7489),(8504,7490),(8505,7491),(8506,7492),(8507,7493),(8508,7494),(8509,7495),(8510,7496),(8511,7497),(8512,7498),(8514,7499),(8517,7500),(8518,7502),(8519,7504),(8520,7505),(8521,7506),(8522,7507),(8524,7508),(8527,7509),(8528,7511),(8529,7513),(8530,7514),(8532,7516),(8533,7517),(8534,7518),(8536,7519),(8538,7521),(8539,7522),(8542,7523),(8543,7525),(8544,7526),(8547,7527),(8548,7528),(8551,7529),(8552,7530),(8554,7534),(8555,7535),(8556,7536),(8557,7537),(8558,7538),(8560,7539),(8561,7540),(8562,7542),(8563,7545),(8564,7546),(8565,7547),(8566,7548),(8567,7549),(8568,7550),(8569,7551),(8571,7552),(8574,7553),(8575,7555),(8576,7557),(8577,7558),(8578,7559),(8579,7560),(8581,7561),(8584,7562),(8585,7564),(8586,7566),(8587,7569),(8588,7570),(8589,7571),(8591,7572),(8592,7576),(8599,7577),(8603,7578),(8608,7579),(8616,7580),(8623,7581),(8626,7582),(8632,7583),(8638,7584),(8641,7585),(8645,7586),(8654,7587),(8656,7588),(8661,7589),(8663,7590),(8667,7591),(8674,7592),(8679,7593),(8685,7594),(8687,7595)]
if __name__ == '__main__':
    _run_main(main, 2)
