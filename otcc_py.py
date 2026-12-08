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
loc_py = 0
n_loc = 0
loc_cap = 0
seen_loc = 0
n_seen_loc = 0
seen_loc_cap = 0
loc_uid = 0
block_depth = 0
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
    nb = _cast(_malloc(new_cap * 4, 276), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 278)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 287), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 289)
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

def e_raw_py_ident(off):
    if is_py_kw(off):
        ech(118)
        ech(95)
    epool(off)

def e_py_ident(off):
    li = find_loc(off)
    if inl_sp > 0:
        if 1 if li >= 0 and loc_py[li if li >= 0 else _neg(loc_py, li)] < 0 else 0:
            e_s6(103, 108, 111, 98, 97, 108)
            e_s6(115, 40, 41, 91, 39, 0)
            e_raw_py_ident(off)
            ech(39)
            ech(93)
            return
        if find_glb(off) < 0:
            ei = find_ext(off)
            if ei >= 0:
                epool(ext_mod[ei if ei >= 0 else _neg(ext_mod, ei)])
                ech(46)
        e_raw_py_ident(off)
        return
    if li >= 0:
        if loc_py[li if li >= 0 else _neg(loc_py, li)] >= 0:
            epool(loc_py[li if li >= 0 else _neg(loc_py, li)])
            return
        e_raw_py_ident(off)
        return
    if find_glb(off) < 0:
        ei__1 = find_ext(off)
        if ei__1 >= 0:
            epool(ext_mod[ei__1 if ei__1 >= 0 else _neg(ext_mod, ei__1)])
            ech(46)
    e_raw_py_ident(off)

def print_py_ident(off):
    li = find_loc(off)
    if li >= 0:
        if loc_py[li if li >= 0 else _neg(loc_py, li)] >= 0:
            print_pool(loc_py[li if li >= 0 else _neg(loc_py, li)])
            return
        if is_py_kw(off):
            o_str(_str(b"v_"))
        print_pool(off)
        return
    if find_glb(off) < 0:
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
        v__1 = 0
        if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 92:
            src_pos += 1
            if pp_at_eol():
                pp_fail(_str(b"unterminated escape in character literal"))
                return 0
            v__1 = parse_esc()
        else:
            v__1 = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
            src_pos += 1
        if 1 if src_pos >= src_len or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 39 else 0:
            pp_fail(_str(b"invalid character literal in preprocessor expression"))
            return 0
        src_pos += 1
        if 1 if v__1 >= 128 and v__1 < 256 else 0:
            v__1 = v__1 - 256
        pp_uns = 0
        return v__1
    if is_digit(c):
        v__2 = 0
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
                v__2 = _i32(_u32(_u32(v__2) << 4) | _u32(d))
                src_pos += 1
            if _u32(v__2) >= 0x80000000:
                hi_bit = 1
        elif c == 48:
            is_hex_lit = 1
            while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] >= 48 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] <= 55 else 0:
                d__3 = src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48
                v__2 = _i32(_u32(_u32(v__2) << 3) | _u32(d__3))
                src_pos += 1
            if 1 if src_pos < src_len and (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 56 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 57 else 0) else 0:
                pp_fail(_str(b"invalid octal literal in preprocessor expression"))
                return 0
            if _u32(v__2) >= 0x80000000:
                hi_bit = 1
        else:
            while 1 if src_pos < src_len and is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                d__4 = src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48
                v__2 = _i32(_u32(_u32(_u32(v__2) * 10) + _u32(d__4)))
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
        return v__2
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
        v__1 = pp_e_un()
        pp_uns = 0
        return 0 if v__1 else 1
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
            r__1 = pp_e_add()
            if pp_err:
                return 0
            if vu:
                v = _i32(_u32(v) >> r__1)
            else:
                v = v >> r__1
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
            r__1 = pp_e_rel()
            v = 1 if _u32(v) != _u32(r__1) else 0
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
                ch__1 = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                if 1 if (0 if is_alpha(ch__1) else 1) and (0 if is_digit(ch__1) else 1) else 0:
                    break
                pool_push(ch__1)
                i += 1
            pool_push(0)
            if pool_eq_lit(spl, 100, 101, 102, 105, 110, 101, 100, 0):
                pool_len = spl
                k = v_is
                while k < i:
                    if_exp_push(pool[k if k >= 0 else _neg(pool, k)] if is_pool else buf[k if k >= 0 else _neg(buf, k)])
                    k += 1
                while i < end:
                    ch__2 = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                    if 1 if ch__2 != 32 and ch__2 != 9 else 0:
                        break
                    if_exp_push(ch__2)
                    i += 1
                if 1 if i < end and (pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]) == 40 else 0:
                    if_exp_push(40)
                    i += 1
                    while i < end:
                        ch__3 = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                        if 1 if ch__3 != 32 and ch__3 != 9 else 0:
                            break
                        if_exp_push(ch__3)
                        i += 1
                while i < end:
                    ch__4 = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                    if 1 if (0 if is_alpha(ch__4) else 1) and (0 if is_digit(ch__4) else 1) else 0:
                        break
                    if_exp_push(ch__4)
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
                k__5 = v_is
                while k__5 < i:
                    if_exp_push(pool[k__5 if k__5 >= 0 else _neg(pool, k__5)] if is_pool else buf[k__5 if k__5 >= 0 else _neg(buf, k__5)])
                    k__5 += 1
            continue
        if_exp_push(c)
        i += 1

def pp_eval_if():
    global src, src_pos, src_len, src_line, pp_allow_undef, pp_err, pp_report_err, pp_eval_live, pp_uns, cur_in_pool, if_exp_buf, if_exp_len, if_exp_cap
    rcap = 4096
    if_raw = _cast(_malloc(rcap * 4, 1499), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1550), _I32)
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
    _free(if_raw, 1571)
    _free(if_exp_buf, 1572)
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
        id__1 = pp_read_ident()
        a__2 = 1 if (1 if cur_act and (0 if is_mac_def(id__1) else 1) else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = a__2
        pp_taken[pp_sp if pp_sp >= 0 else _neg(pp_taken, pp_sp)] = a__2
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 0, 0, 0, 0, 0, 0):
        cond = 0
        if cur_act:
            cond = pp_eval_if()
        a__3 = 1 if (1 if cur_act and cond else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = a__3
        pp_taken[pp_sp if pp_sp >= 0 else _neg(pp_taken, pp_sp)] = a__3
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 105, 102, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = pp_active[_i0 if (_i0 := pp_sp - 2) >= 0 else _neg(pp_active, _i0)] if pp_sp > 1 else 1
            if 1 if parent and (0 if pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] else 1) else 0:
                cond__4 = pp_eval_if()
                pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 1 if cond__4 else 0
                if cond__4:
                    pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] = 1
            else:
                pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 0
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if pp_sp > 0:
            parent__5 = pp_active[_i0 if (_i0 := pp_sp - 2) >= 0 else _neg(pp_active, _i0)] if pp_sp > 1 else 1
            pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 1 if (1 if parent__5 and (0 if pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] else 1) else 0) else 0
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
                id__6 = pp_read_ident()
                if 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 40 else 0:
                    err_loc()
                    _fprintf(stderr, "function-like macro '")
                    err_str(id__6)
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
                        def_mac_text(id__6, bs, bl)
    elif pool_eq_lit(dir, 117, 110, 100, 101, 102, 0, 0, 0):
        if cur_act:
            pp_skip_hspace()
            id__7 = pp_read_ident()
            undef_mac(id__7)
    elif pool_eq_lit(dir, 105, 110, 99, 108, 117, 100, 101, 0):
        if cur_act:
            pp_skip_hspace()
            if 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 34 else 0:
                src_pos += 1
                fname = _cast(_malloc(256, 1710), 'B')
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
                pbuf = _cast(_malloc(512, 1747), 'B')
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
                    pl__8 = 0
                    d = inc_dirs[ii]
                    while 1 if pool[d if d >= 0 else _neg(pool, d)] != 0 and pl__8 < 250 else 0:
                        pbuf[_i0 if (_i0 := ((pl__8 := pl__8 + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = pool[_i0 if (_i0 := ((d := d + 1) - 1)) >= 0 else _neg(pool, _i0)] & 255
                    if 1 if pl__8 > 0 and pbuf[_i0 if (_i0 := pl__8 - 1) >= 0 else _neg(pbuf, _i0)] != 47 else 0:
                        pbuf[_i0 if (_i0 := ((pl__8 := pl__8 + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = 47
                    k = 0
                    while 1 if k < fl and pl__8 < 500 else 0:
                        pbuf[_i0 if (_i0 := ((pl__8 := pl__8 + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = fname[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(fname, _i0)]
                    pbuf[pl__8] = 0
                    fp = _cast(___fopen_r(pbuf), _I32)
                    ii += 1
                _free(pbuf, 1778)
                _free(fname, 1779)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 1788), _I32)
                hlen = 0
                while 1:
                    ch__9 = ___fgetc(fp)
                    if ch__9 < 0:
                        break
                    if hlen >= hcap:
                        hcap = hcap * 2
                        hbuf = grow_i32(hbuf, hlen, hcap)
                    hbuf[hlen] = ch__9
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
                _free(hbuf, 1814)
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
            v__1 = 0
            if in_ch(src_pos) == 92:
                src_pos += 1
                v__1 = parse_esc()
            else:
                v__1 = in_ch(src_pos)
                src_pos += 1
            if 1 if src_pos < src_len and in_ch(src_pos) == 39 else 0:
                src_pos += 1
            if 1 if v__1 >= 128 and v__1 < 256 else 0:
                v__1 = v__1 - 256
            tok = 1
            tok_num = v__1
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

def is_seen_loc(name_off):
    i = 0
    while i < n_seen_loc:
        if pool_eq(seen_loc[i], name_off):
            return 1
        i += 1
    return 0

def note_seen_loc(name_off):
    global seen_loc, n_seen_loc, seen_loc_cap
    if is_seen_loc(name_off):
        return
    if n_seen_loc >= seen_loc_cap:
        seen_loc_cap = seen_loc_cap * 2
        seen_loc = grow_i32(seen_loc, n_seen_loc, seen_loc_cap)
    seen_loc[_i0 if (_i0 := ((n_seen_loc := n_seen_loc + 1) - 1)) >= 0 else _neg(seen_loc, _i0)] = name_off

def make_renamed_ident(name_off):
    global loc_uid
    _stk = []
    try:
        loc_uid += 1
        start = pool_len
        if is_py_kw(name_off):
            pool_push(118)
            pool_push(95)
        k = 0
        while pool[_i0 if (_i0 := name_off + k) >= 0 else _neg(pool, _i0)] != 0:
            ch = pool[_i0 if (_i0 := name_off + k) >= 0 else _neg(pool, _i0)]
            pool_push(ch)
            k += 1
        pool_push(95)
        pool_push(95)
        u = loc_uid
        digs = _arr(12, _I32); _stk.append(digs)
        nd = 0
        while u > 0:
            digs[_i0 if (_i0 := ((nd := nd + 1) - 1)) >= 0 else _neg(digs, _i0)] = 48 + _cmod(u, 10)
            u = _cdiv(u, 10)
        while nd > 0:
            nd -= 1
            pool_push(digs[nd if nd >= 0 else _neg(digs, nd)])
        pool_push(0)
        return start
    finally:
        for _v in _stk: _v.release()

def add_loc_ex(name_off, is_ptr, bt, arr_n, is_esc, is_param):
    global loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, loc_py, n_loc, loc_cap
    py_off = -1
    if 0 if is_param else 1:
        need_ren = 0
        if find_loc(name_off) >= 0:
            need_ren = 1
        elif 1 if find_glb(name_off) >= 0 or find_ext(name_off) >= 0 else 0:
            need_ren = 1
        elif find_fn(name_off) >= 0:
            need_ren = 1
        elif 1 if block_depth > 1 and is_seen_loc(name_off) else 0:
            need_ren = 1
        if need_ren:
            py_off = make_renamed_ident(name_off)
    note_seen_loc(name_off)
    if n_loc >= loc_cap:
        loc_cap = loc_cap * 2
        loc_name = grow_i32(loc_name, n_loc, loc_cap)
        loc_ptr = grow_i32(loc_ptr, n_loc, loc_cap)
        loc_bt = grow_i32(loc_bt, n_loc, loc_cap)
        loc_arr = grow_i32(loc_arr, n_loc, loc_cap)
        loc_esc = grow_i32(loc_esc, n_loc, loc_cap)
        loc_py = grow_i32(loc_py, n_loc, loc_cap)
    loc_name[n_loc if n_loc >= 0 else _neg(loc_name, n_loc)] = name_off
    loc_ptr[n_loc if n_loc >= 0 else _neg(loc_ptr, n_loc)] = is_ptr
    loc_bt[n_loc if n_loc >= 0 else _neg(loc_bt, n_loc)] = bt
    loc_arr[n_loc if n_loc >= 0 else _neg(loc_arr, n_loc)] = arr_n
    loc_esc[n_loc if n_loc >= 0 else _neg(loc_esc, n_loc)] = is_esc
    loc_py[n_loc if n_loc >= 0 else _neg(loc_py, n_loc)] = py_off
    n_loc += 1

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    add_loc_ex(name_off, is_ptr, bt, arr_n, is_esc, 0)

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
    floc = _cast(_malloc(floc_cap * 4, 2913), _I32)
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
            id_s__1 = ft_id[k]
            if after_type:
                if 1 if k + 1 >= k_end or ft_tok[k + 1] != 41 else 0:
                    if n_floc >= floc_cap:
                        floc_cap = floc_cap * 2
                        floc = grow_i32(floc, n_floc, floc_cap)
                    floc[_i0 if (_i0 := ((n_floc := n_floc + 1) - 1)) >= 0 else _neg(floc, _i0)] = id_s__1
            else:
                gidx = find_glb(id_s__1)
                if 1 if gidx >= 0 and glb_arr[gidx if gidx >= 0 else _neg(glb_arr, gidx)] == 0 else 0:
                    is_fl = 0
                    fi = 0
                    while fi < n_floc:
                        if pool_eq(floc[fi], id_s__1):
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
    _free(floc, 3005)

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
    cname = _cast(_malloc(c_cap * 4, 3045), _I32)
    cok = _cast(_malloc(c_cap * 4, 3046), _I32)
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
            ci__1 = 0
            while ci__1 < nc:
                if 1 if cok[ci__1] and pool_eq(cname[ci__1], id_s) else 0:
                    if prev_t == 29:
                        cok[ci__1] = 0
                        break
                    if k + 1 < k_end:
                        nt = ft_tok[k + 1]
                        if nt == 29:
                            cok[ci__1] = 0
                        elif nt == 28:
                            pass
                        elif nt == 30:
                            if 0 if is_nonneg_atom_tok(k + 2, k_end) else 1:
                                cok[ci__1] = 0
                        elif nt == 61:
                            if 0 if is_nonneg_rhs_tok(k + 2, k_end, cname[ci__1]) else 1:
                                cok[ci__1] = 0
                        elif 1 if nt >= 31 and nt <= 36 else 0:
                            cok[ci__1] = 0
                        elif 1 if nt >= 141 and nt <= 143 else 0:
                            cok[ci__1] = 0
                    break
                ci__1 += 1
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
    _free(cname, 3154)
    _free(cok, 3155)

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
        s__1 = epos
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
        return s__1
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
            args = _cast(_malloc(32 * 4, 3407), _I32)
            arg_precs = _cast(_malloc(32 * 4, 3408), _I32)
            arg_bts = _cast(_malloc(32 * 4, 3409), _I32)
            arg_ptrs = _cast(_malloc(32 * 4, 3410), _I32)
            arg_cs = _cast(_malloc(32 * 4, 3411), _I32)
            arg_cvs = _cast(_malloc(32 * 4, 3412), _I32)
            arg_u8s = _cast(_malloc(32 * 4, 3413), _I32)
            arg_nns = _cast(_malloc(32 * 4, 3414), _I32)
            arg_vars = _cast(_malloc(32 * 4, 3415), _I32)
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
                s__2 = epos
                ech(40)
                ecopy_p(args[0], arg_precs[0], 8)
                e_s6(32, 38, 32, 52, 50, 57)
                e_s6(52, 57, 54, 55, 50, 57)
                e_s6(53, 41, 46, 98, 105, 116)
                e_s6(95, 108, 101, 110, 103, 116)
                e_s4(104, 40, 41, 0)
                eend()
                _free(args, 3492)
                _free(arg_precs, 3492)
                _free(arg_bts, 3492)
                _free(arg_ptrs, 3492)
                _free(arg_cs, 3493)
                _free(arg_cvs, 3493)
                _free(arg_u8s, 3493)
                _free(arg_nns, 3493)
                _free(arg_vars, 3493)
                expr_is_ptr = 0
                expr_bt = 1
                expr_is_const = 0
                expr_u8_ok = 0
                expr_sz = 4
                expr_prec = 100
                expr_nonneg = 1
                expr_is_var = 0
                return s__2
            inl_fi = find_fn(name)
            if 1 if (1 if (1 if (1 if (1 if (1 if (0 if opt_no_inline else 1) and (0 if in_sizeof else 1) else 0) and inl_fi >= 0 else 0) and fn_is_inl[inl_fi if inl_fi >= 0 else _neg(fn_is_inl, inl_fi)] else 0) and (0 if fn_inl_busy[inl_fi if inl_fi >= 0 else _neg(fn_inl_busy, inl_fi)] else 1) else 0) and nargs == fn_inl_np[inl_fi if inl_fi >= 0 else _neg(fn_inl_np, inl_fi)] else 0) and inl_sp < 16 else 0:
                pbase = fn_inl_pbase[inl_fi if inl_fi >= 0 else _neg(fn_inl_pbase, inl_fi)]
                ipos = fn_inl_pos[inl_fi if inl_fi >= 0 else _neg(fn_inl_pos, inl_fi)]
                iend = fn_inl_end[inl_fi if inl_fi >= 0 else _neg(fn_inl_end, inl_fi)]
                sbase = sub_len
                bind_names = _cast(_malloc(32 * 4, 3509), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 3510), _I32)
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
                    we__3 = epos
                    e_wrap_bt(body_e, body_prec, rbt)
                    eend()
                    body_e = we__3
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
                _free(bind_names, 3631)
                _free(bind_exprs, 3631)
                _free(args, 3632)
                _free(arg_precs, 3632)
                _free(arg_bts, 3632)
                _free(arg_ptrs, 3632)
                _free(arg_cs, 3633)
                _free(arg_cvs, 3633)
                _free(arg_u8s, 3633)
                _free(arg_nns, 3633)
                _free(arg_vars, 3633)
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
            s__4 = epos
            if is_builtin_fn(name):
                ech(95)
                epool(name)
            elif 1 if (1 if inl_sp > 0 and find_loc(name) >= 0 else 0) and loc_py[_i0 if (_i0 := find_loc(name)) >= 0 else _neg(loc_py, _i0)] < 0 else 0:
                e_s6(103, 108, 111, 98, 97, 108)
                e_s6(115, 40, 41, 91, 39, 0)
                e_raw_py_ident(name)
                ech(39)
                ech(93)
            else:
                e_raw_py_ident(name)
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
            _free(args, 3671)
            _free(arg_precs, 3671)
            _free(arg_bts, 3671)
            _free(arg_ptrs, 3671)
            _free(arg_cs, 3672)
            _free(arg_cvs, 3672)
            _free(arg_u8s, 3672)
            _free(arg_nns, 3672)
            _free(arg_vars, 3672)
            expr_is_ptr = get_fn_ret(name)
            expr_bt = 1 if expr_is_ptr else get_fn_ret_bt(name)
            expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = 1 if (1 if (0 if expr_is_ptr else 1) and bt_is_uns(expr_bt) else 0) else 0
            expr_is_const = 0
            expr_u8_ok = 1 if (1 if (1 if (0 if expr_is_ptr else 1) and bt_is_uns(expr_bt) else 0) and bt_bits(expr_bt) <= 8 else 0) else 0
            expr_is_var = 0
            return s__4
        if 1 if tok == 28 or tok == 29 else 0:
            is_inc__5 = tok == 28
            eu_note_mod(name)
            next_tok()
            vpk = is_sym_ptr(name)
            vbt = get_sym_bt(name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            do_t = 1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) else 0
            s__6 = epos
            if is_loc_esc(name):
                na = epos
                e_py_ident(name)
                eend()
                return e_mem_inc(na, -1, vbt, is_inc__5, 0)
            elif vu:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                ech(40)
                e_py_ident(name)
                if is_inc__5:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                e_s4(41, 32, 38, 32)
                e_mask(vn)
                ech(41)
                if is_inc__5:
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
                if is_inc__5:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                if vn != 32:
                    ech(44)
                    ech(32)
                    e_int(vn)
                ech(41)
                ech(41)
                if is_inc__5:
                    e_s6(32, 45, 32, 49, 41, 0)
                else:
                    e_s6(32, 43, 32, 49, 41, 0)
            else:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                e_py_ident(name)
                if is_inc__5:
                    e_s6(32, 43, 32, 49, 41, 32)
                else:
                    e_s6(32, 45, 32, 49, 41, 32)
                if is_inc__5:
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
            return s__6
        if tok == 91:
            apk = is_sym_ptr(name)
            cur__7 = -1
            if inl_sp > 0:
                sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
                snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
                si = 0
                while si < snp:
                    if pool_eq(sub_name[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_name, _i0)], name):
                        apk = sub_ptr[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_ptr, _i0)]
                        cur__7 = sub_ebuf[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_ebuf, _i0)]
                        break
                    si += 1
            if cur__7 < 0:
                cur__7 = epos
                e_py_ident(name)
                eend()
            depth = 0
            while tok == 91:
                next_tok()
                idx__8 = parse_expr()
                idx_nn__9 = expr_nonneg
                idx_var = expr_is_var
                expect(93)
                depth += 1
                if 1 if tok == 28 or tok == 29 else 0:
                    is_inc__10 = tok == 28
                    next_tok()
                    ebt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
                    return e_mem_inc(cur__7, idx__8, ebt, is_inc__10, 0)
                nxt__11 = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if idx_nn__9 else 1) else 0:
                    if 1 if depth == 1 and (0 if opt_no_inline else 1) else 0:
                        ecopy(cur__7)
                        ech(91)
                        if idx_var:
                            ecopy(idx__8)
                            e_s6(32, 105, 102, 32, 0, 0)
                            ecopy(idx__8)
                            e_s6(32, 62, 61, 32, 48, 32)
                            e_s6(101, 108, 115, 101, 32, 95)
                            e_s4(110, 101, 103, 40)
                            ecopy(cur__7)
                            ech(44)
                            ech(32)
                            ecopy(idx__8)
                            ech(41)
                        else:
                            e_s6(95, 105, 48, 32, 105, 102)
                            e_s6(32, 40, 95, 105, 48, 32)
                            e_s4(58, 61, 32, 0)
                            ecopy(idx__8)
                            e_s6(41, 32, 62, 61, 32, 48)
                            e_s6(32, 101, 108, 115, 101, 32)
                            e_s6(95, 110, 101, 103, 40, 0)
                            ecopy(cur__7)
                            e_s6(44, 32, 95, 105, 48, 41)
                        ech(93)
                    else:
                        e_s4(95, 114, 100, 40)
                        ecopy(cur__7)
                        ech(44)
                        ech(32)
                        ecopy(idx__8)
                        ech(41)
                else:
                    ecopy(cur__7)
                    ech(91)
                    ecopy(idx__8)
                    ech(93)
                eend()
                cur__7 = nxt__11
            expr_is_ptr = 0
            expr_bt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
            expr_sz = bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_u8_ok = 1 if (1 if bt_is_uns(expr_bt) and bt_bits(expr_bt) <= 8 else 0) else 0
            expr_is_var = 0
            return cur__7
        if inl_sp > 0:
            sb__12 = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
            snp__13 = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
            si__14 = 0
            while si__14 < snp__13:
                if pool_eq(sub_name[_i0 if (_i0 := sb__12 + si__14) >= 0 else _neg(sub_name, _i0)], name):
                    k__15 = sb__12 + si__14
                    expr_is_ptr = sub_ptr[k__15 if k__15 >= 0 else _neg(sub_ptr, k__15)]
                    expr_bt = sub_bt[k__15 if k__15 >= 0 else _neg(sub_bt, k__15)]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = sub_prec[k__15 if k__15 >= 0 else _neg(sub_prec, k__15)]
                    expr_nonneg = sub_nn[k__15 if k__15 >= 0 else _neg(sub_nn, k__15)]
                    expr_is_const = sub_c[k__15 if k__15 >= 0 else _neg(sub_c, k__15)]
                    expr_cval = sub_cv[k__15 if k__15 >= 0 else _neg(sub_cv, k__15)]
                    expr_u8_ok = sub_u8[k__15 if k__15 >= 0 else _neg(sub_u8, k__15)]
                    expr_is_var = 0
                    return sub_ebuf[k__15 if k__15 >= 0 else _neg(sub_ebuf, k__15)]
                si__14 += 1
        eu_note_read(name)
        s__16 = epos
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
        return s__16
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
            saved_epos__1 = epos
            in_sizeof += 1
            parse_unary()
            sz = expr_sz
            in_sizeof -= 1
            epos = saved_epos__1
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
        saved_ft__2 = cur_tok_pos()
        next_tok()
        if is_type_tok(tok):
            bt__3 = parse_base_type()
            is_p__4 = 0
            while tok == 42:
                is_p__4 = 1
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
            s__5 = epos
            if is_p__4:
                if 1 if bt__3 != 0 and bt__3 != 7 else 0:
                    e_s6(95, 99, 97, 115, 116, 40)
                    ecopy(a)
                    ech(44)
                    ech(32)
                    e_fmt_tok(bt__3)
                    ech(41)
                    expr_prec = 100
                else:
                    ecopy(a)
                    expr_prec = aprec
                eend()
                expr_is_ptr = bt__3
                expr_bt = 1
                expr_is_const = 0
                expr_u8_ok = 0
                expr_sz = 8
                expr_nonneg = 0
                return s__5
            if bt__3 != 7:
                skip_w = 0
                if 1 if bt__3 != 1 and (0 if needs_conv(abt, bt__3) else 1) else 0:
                    skip_w = 1
                elif 1 if ac and const_fits_bt(acv, bt__3) else 0:
                    skip_w = 1
                elif 1 if au8 and (1 if (1 if bt_is_uns(bt__3) and bt_bits(bt__3) >= 8 else 0) or (1 if (0 if bt_is_uns(bt__3) else 1) and bt_bits(bt__3) > 8 else 0) else 0) else 0:
                    skip_w = 1
                if skip_w:
                    ecopy(a)
                    expr_prec = aprec
                else:
                    e_wrap_bt(a, aprec, bt__3)
                expr_bt = bt__3
                expr_sz = bt_size(bt__3)
                expr_nonneg = bt_is_uns(bt__3)
                expr_is_const = 1 if (1 if skip_w and ac else 0) else 0
                expr_cval = acv
                expr_u8_ok = 1 if (1 if au8 or (1 if bt_is_uns(bt__3) and bt_bits(bt__3) <= 8 else 0) else 0) else 0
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
            return s__5
        if 1 if ft_mode or inl_sp > 0 else 0:
            tok_restore(saved_ft__2)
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
                s__6 = epos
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
                return s__6
            s__7 = epos
            e_py_ident(name)
            eend()
            expr_is_ptr = get_sym_bt(name)
            expr_bt = 1
            expr_is_const = 0
            expr_u8_ok = 0
            expr_sz = 8
            expr_prec = 100
            return s__7
        if tok == 42:
            next_tok()
            a__8 = parse_unary()
            expr_sz = 8
            expr_bt = 1
            expr_is_const = 0
            expr_u8_ok = 0
            return a__8
        err_loc()
        _fprintf(stderr, "unsupported operand to unary '&'\n")
        _exit(1)
    if tok == 45:
        next_tok()
        a__9 = parse_unary()
        abt__10 = bt_promote(expr_bt)
        au = bt_is_uns(abt__10)
        an = bt_bits(abt__10)
        aprec__11 = expr_prec
        ac__12 = expr_is_const
        acv__13 = expr_cval
        s__14 = epos
        if au:
            if abt__10 == 6:
                e_s4(95, 117, 51, 50)
                ech(40)
                ech(45)
                ecopy_p(a__9, aprec__11, 13)
                ech(41)
                expr_prec = 100
            else:
                ech(45)
                ecopy_p(a__9, aprec__11, 13)
                e_s4(32, 38, 32, 0)
                e_mask(an)
                expr_prec = 8
        elif opt_trap:
            if an == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
                ech(45)
                ecopy_p(a__9, aprec__11, 13)
                ech(41)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
                ech(45)
                ecopy_p(a__9, aprec__11, 13)
                ech(44)
                ech(32)
                e_int(an)
                ech(41)
            expr_prec = 100
        else:
            ech(45)
            ecopy_p(a__9, aprec__11, 13)
            expr_prec = 12
        eend()
        expr_is_ptr = 0
        expr_bt = abt__10
        expr_sz = bt_size(abt__10)
        expr_nonneg = au
        expr_is_const = 1 if (1 if (0 if au else 1) and ac__12 else 0) else 0
        expr_cval = -acv__13
        expr_u8_ok = 1 if (1 if au and an <= 8 else 0) else 0
        expr_is_var = 0
        return s__14
    if tok == 43:
        next_tok()
        a__15 = parse_unary()
        expr_bt = bt_promote(expr_bt)
        expr_sz = bt_size(expr_bt)
        return a__15
    if tok == 33:
        next_tok()
        a__16 = parse_unary()
        aprec__17 = expr_prec
        s__18 = epos
        e_s6(48, 32, 105, 102, 32, 0)
        ecopy_p(a__16, aprec__17, 2)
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
        return s__18
    if tok == 126:
        next_tok()
        a__19 = parse_unary()
        abt__20 = bt_promote(expr_bt)
        au__21 = bt_is_uns(abt__20)
        an__22 = bt_bits(abt__20)
        aprec__23 = expr_prec
        s__24 = epos
        if au__21:
            if abt__20 == 6:
                e_s4(95, 117, 51, 50)
                ech(40)
                ech(126)
                ecopy_p(a__19, aprec__23, 13)
                ech(41)
                expr_prec = 100
            else:
                ech(126)
                ecopy_p(a__19, aprec__23, 13)
                e_s4(32, 38, 32, 0)
                e_mask(an__22)
                expr_prec = 8
        else:
            ech(126)
            ecopy_p(a__19, aprec__23, 13)
            expr_prec = 12
        eend()
        expr_is_ptr = 0
        expr_bt = abt__20
        expr_sz = bt_size(abt__20)
        expr_nonneg = au__21
        expr_is_const = 0
        expr_u8_ok = 1 if (1 if au__21 and an__22 <= 8 else 0) else 0
        expr_is_var = 0
        return s__24
    if tok == 42:
        next_tok()
        a__25 = parse_unary()
        ap = expr_is_ptr
        aprec__26 = expr_prec
        s__27 = epos
        ecopy_p(a__25, aprec__26, 100)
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
        return s__27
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
                p_e__28 = parse_unary()
                p_bt__29 = expr_is_ptr
                expect(41)
                return e_mem_inc(p_e__28, -1, p_bt__29, is_inc, 1)
            if tok == 3:
                aname = tok_id
                next_tok()
                if tok == 91:
                    next_tok()
                    idx__30 = parse_expr()
                    expect(93)
                    expect(41)
                    cur__31 = epos
                    e_py_ident(aname)
                    eend()
                    return e_mem_inc(cur__31, idx__30, is_sym_ptr(aname), is_inc, 1)
            err_loc()
            _fprintf(stderr, "invalid lvalue for prefix ++/--\n")
            _exit(1)
        name__32 = tok_id
        eu_note_mod(name__32)
        next_tok()
        if tok == 91:
            next_tok()
            idx__33 = parse_expr()
            expect(93)
            apk = is_sym_ptr(name__32)
            cur__34 = epos
            e_py_ident(name__32)
            eend()
            return e_mem_inc(cur__34, idx__33, apk, is_inc, 1)
        vpk = is_sym_ptr(name__32)
        vbt = get_sym_bt(name__32)
        vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
        vn = bt_bits(vbt)
        s__35 = epos
        if is_loc_esc(name__32):
            na = epos
            e_py_ident(name__32)
            eend()
            return e_mem_inc(na, -1, vbt, is_inc, 1)
        elif vu:
            ech(40)
            e_py_ident(name__32)
            e_s4(32, 58, 61, 32)
            ech(40)
            e_py_ident(name__32)
            if is_inc:
                e_s4(32, 43, 32, 49)
            else:
                e_s4(32, 45, 32, 49)
            e_s4(41, 32, 38, 32)
            e_mask(vn)
            ech(41)
        elif 1 if opt_trap and vpk == 0 else 0:
            ech(40)
            e_py_ident(name__32)
            e_s4(32, 58, 61, 32)
            if vn == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
            e_py_ident(name__32)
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
            e_py_ident(name__32)
            e_s4(32, 58, 61, 32)
            e_py_ident(name__32)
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
        return s__35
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
            saved_p__1 = expr_prec
            e_wrap_bt(b, rprec, res_bt)
            expr_prec = saved_p__1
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
            saved_p__1 = expr_prec
            e_wrap_bt(b, rprec, res_bt)
            expr_prec = saved_p__1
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
        saved_ft__1 = cur_tok_pos()
        name = tok_id
        next_tok()
        if is_assign_op(tok):
            op__2 = tok
            next_tok()
            rhs__3 = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            if 1 if n_eu_mod < 120 and (0 if eu_has(eu_mod, n_eu_mod, name) else 1) else 0:
                eu_mod[_i0 if (_i0 := ((n_eu_mod := n_eu_mod + 1) - 1)) >= 0 else _neg(eu_mod, _i0)] = name
            rbt__4 = expr_bt
            rprec__5 = expr_prec
            rc__6 = expr_is_const
            rcv__7 = expr_cval
            ru8__8 = expr_u8_ok
            lpk = is_sym_ptr(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            lesc = is_loc_esc(name)
            do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            s__9 = epos
            if lesc:
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                e_s4(44, 32, 48, 44)
                ech(32)
                if op__2 == 61:
                    if 1 if (1 if (1 if lpk == 0 and needs_conv(rbt__4, lbt) else 0) and (0 if (1 if rc__6 and const_fits_bt(rcv__7, lbt) else 0) else 1) else 0) and (0 if (1 if lbt == 3 and ru8__8 else 0) else 1) else 0:
                        e_wrap_bt(rhs__3, rprec__5, lbt)
                    else:
                        ecopy(rhs__3)
                elif op__2 == 30:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 43, 32)
                    ecopy_p(rhs__3, rprec__5, 11)
                    if do_t:
                        ech(41)
                elif op__2 == 31:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 45, 32)
                    ecopy_p(rhs__3, rprec__5, 11)
                    if do_t:
                        ech(41)
                elif op__2 == 32:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 42, 32)
                    ecopy_p(rhs__3, rprec__5, 12)
                    if do_t:
                        ech(41)
                elif op__2 == 33:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_s6(95, 99, 100, 105, 118, 40)
                    e_py_ident(name)
                    e_s4(91, 48, 93, 44)
                    ech(32)
                    ecopy(rhs__3)
                    ech(41)
                    if do_t:
                        ech(41)
                elif op__2 == 34:
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    e_s4(91, 48, 93, 44)
                    ech(32)
                    ecopy(rhs__3)
                    ech(41)
                elif op__2 == 35:
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 44)
                        ech(32)
                        ecopy(rhs__3)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(60, 60, 32, 0)
                        ecopy_p(rhs__3, rprec__5, 10)
                elif op__2 == 36:
                    if do_t:
                        e_s6(95, 115, 104, 114, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 44)
                        ech(32)
                        ecopy(rhs__3)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(62, 62, 32, 0)
                        ecopy_p(rhs__3, rprec__5, 10)
                elif op__2 == 141:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 38, 32)
                    ecopy_p(rhs__3, rprec__5, 8)
                elif op__2 == 142:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 124, 32)
                    ecopy_p(rhs__3, rprec__5, 6)
                else:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 94, 32)
                    ecopy_p(rhs__3, rprec__5, 7)
                ech(41)
            else:
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                if op__2 == 61:
                    if 1 if (1 if lpk != 0 and lpk != 7 else 0) and expr_is_ptr != lpk else 0:
                        e_s6(95, 99, 97, 115, 116, 40)
                        ecopy(rhs__3)
                        ech(44)
                        ech(32)
                        e_fmt_tok(lpk)
                        ech(41)
                    elif 1 if (1 if (1 if lpk == 0 and needs_conv(rbt__4, lbt) else 0) and (0 if (1 if rc__6 and const_fits_bt(rcv__7, lbt) else 0) else 1) else 0) and (0 if (1 if lbt == 3 and ru8__8 else 0) else 1) else 0:
                        e_wrap_bt(rhs__3, rprec__5, lbt)
                    else:
                        ecopy(rhs__3)
                elif op__2 == 30:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 43, 32, 0)
                    ecopy_p(rhs__3, rprec__5, 11)
                    if do_t:
                        ech(41)
                elif op__2 == 31:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 45, 32, 0)
                    ecopy_p(rhs__3, rprec__5, 11)
                    if do_t:
                        ech(41)
                elif op__2 == 32:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(rhs__3, rprec__5, 12)
                    if do_t:
                        ech(41)
                elif op__2 == 33:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_s6(95, 99, 100, 105, 118, 40)
                    e_py_ident(name)
                    ech(44)
                    ech(32)
                    ecopy(rhs__3)
                    ech(41)
                    if do_t:
                        ech(41)
                elif op__2 == 34:
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    ech(44)
                    ech(32)
                    ecopy(rhs__3)
                    ech(41)
                elif op__2 == 35:
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(rhs__3)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(32, 60, 60, 32)
                        ecopy_p(rhs__3, rprec__5, 10)
                elif op__2 == 36:
                    if 1 if lu and opt_trap else 0:
                        e_s6(95, 115, 104, 114, 117, 40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(rhs__3)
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
                        ecopy(rhs__3)
                        if ln != 32:
                            ech(44)
                            ech(32)
                            e_int(ln)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(32, 62, 62, 32)
                        ecopy_p(rhs__3, rprec__5, 10)
                elif op__2 == 141:
                    e_py_ident(name)
                    e_s4(32, 38, 32, 0)
                    ecopy_p(rhs__3, rprec__5, 8)
                elif op__2 == 142:
                    if lu:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(rhs__3, rprec__5, 6)
                        e_s4(41, 32, 38, 32)
                        e_mask(ln)
                    else:
                        e_py_ident(name)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(rhs__3, rprec__5, 6)
                else:
                    if lu:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(rhs__3, rprec__5, 7)
                        e_s4(41, 32, 38, 32)
                        e_mask(ln)
                    else:
                        e_py_ident(name)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(rhs__3, rprec__5, 7)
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
            return s__9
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
                op__10 = tok
                next_tok()
                rhs__11 = parse_assign()
                rbt__12 = expr_bt
                rprec__13 = expr_prec
                rc__14 = expr_is_const
                rcv__15 = expr_cval
                ru8__16 = expr_u8_ok
                apk = is_sym_ptr(name)
                if op__10 != 61:
                    arr_e = epos
                    e_py_ident(name)
                    eend()
                    return e_mem_aug(arr_e, 1, idx, idx_var, idx_nn, apk, op__10, rhs__11, rbt__12, rprec__13)
                s__17 = epos
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(idx)
                ech(44)
                ech(32)
                if 1 if (1 if (1 if (1 if apk != 0 and apk != 7 else 0) and needs_conv(rbt__12, apk) else 0) and (0 if (1 if rc__14 and const_fits_bt(rcv__15, apk) else 0) else 1) else 0) and (0 if (1 if apk == 3 and ru8__16 else 0) else 1) else 0:
                    e_wrap_bt(rhs__11, rprec__13, apk)
                else:
                    ecopy(rhs__11)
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
                return s__17
        tok_restore(saved_ft__1)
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
        saved_ft__1 = ft_pos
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
            rhs__2 = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            rbt__3 = expr_bt
            rprec__4 = expr_prec
            rc__5 = expr_is_const
            rcv__6 = expr_cval
            ru8__7 = expr_u8_ok
            lesc__8 = is_loc_esc(name)
            print_py_ident(name)
            if lesc__8:
                o_str(_str(b"[0]"))
            lpk = is_sym_ptr(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            do_t__9 = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            snr = 1 if (1 if (1 if (0 if lu else 1) and lpk == 0 else 0) and needs_conv(bt_uac(lbt, rbt__3), lbt) else 0) else 0
            if op == 61:
                if 1 if (1 if lpk != 0 and lpk != 7 else 0) and expr_is_ptr != lpk else 0:
                    o_str(_str(b" = _cast("))
                    print_ebuf(rhs__2)
                    o_str(_str(b", "))
                    print_fmt_tok(lpk)
                    o_ch(41)
                elif 1 if (1 if (1 if lpk == 0 and needs_conv(rbt__3, lbt) else 0) and (0 if (1 if rc__5 and const_fits_bt(rcv__6, lbt) else 0) else 1) else 0) and (0 if (1 if lbt == 3 and ru8__7 else 0) else 1) else 0:
                    o_str(_str(b" = "))
                    o_wrap_bt(rhs__2, rprec__4, lbt)
                else:
                    o_str(_str(b" = "))
                    print_ebuf(rhs__2)
            elif op == 30:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    if rprec__4 < 11:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    if rprec__4 < 11:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif do_t__9:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    print_ebuf(rhs__2)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" += "))
                    print_ebuf(rhs__2)
            elif op == 31:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    if rprec__4 < 11:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    if rprec__4 < 11:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif do_t__9:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    print_ebuf(rhs__2)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" -= "))
                    print_ebuf(rhs__2)
            elif op == 32:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    if rprec__4 < 12:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    if rprec__4 < 12:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif do_t__9:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    print_ebuf(rhs__2)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" *= "))
                    print_ebuf(rhs__2)
            elif op == 33:
                if do_t__9:
                    if ln == 32:
                        o_str(_str(b" = _chk32(_cdiv("))
                    else:
                        o_str(_str(b" = _chks(_cdiv("))
                else:
                    o_str(_str(b" = _cdiv("))
                print_py_ident(name)
                if lesc__8:
                    o_str(_str(b"[0]"))
                o_str(_str(b", "))
                print_ebuf(rhs__2)
                o_ch(41)
                if do_t__9:
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
            elif op == 34:
                o_str(_str(b" = _cmod("))
                print_py_ident(name)
                if lesc__8:
                    o_str(_str(b"[0]"))
                o_str(_str(b", "))
                print_ebuf(rhs__2)
                o_ch(41)
            elif op == 35:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shlu("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs__2)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" << "))
                    if rprec__4 < 10:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif do_t__9:
                    if ln == 32:
                        o_str(_str(b" = _shl32("))
                    else:
                        o_str(_str(b" = _shls("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs__2)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" <<= "))
                    print_ebuf(rhs__2)
            elif op == 36:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shru("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs__2)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif do_t__9:
                    if ln == 32:
                        o_str(_str(b" = _shr32("))
                    else:
                        o_str(_str(b" = _shrs("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(rhs__2)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" >>= "))
                    print_ebuf(rhs__2)
            elif op == 141:
                o_str(_str(b" &= "))
                print_ebuf(rhs__2)
            elif op == 142:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" | "))
                    if rprec__4 < 6:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" | "))
                    if rprec__4 < 6:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" |= "))
                    print_ebuf(rhs__2)
            else:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" ^ "))
                    if rprec__4 < 7:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if lesc__8:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" ^ "))
                    if rprec__4 < 7:
                        o_ch(40)
                        print_ebuf(rhs__2)
                        o_ch(41)
                    else:
                        print_ebuf(rhs__2)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" ^= "))
                    print_ebuf(rhs__2)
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
                rhs__10 = parse_assign()
                rbt__11 = expr_bt
                rprec__12 = expr_prec
                rc__13 = expr_is_const
                rcv__14 = expr_cval
                ru8__15 = expr_u8_ok
                apk = is_sym_ptr(name)
                need_w = 1 if (1 if (1 if (1 if (1 if apk != 0 and apk != 7 else 0) and needs_conv(rbt__11, apk) else 0) and (0 if (1 if rc__13 and const_fits_bt(rcv__14, apk) else 0) else 1) else 0) and (0 if (1 if apk == 3 and ru8__15 else 0) else 1) else 0) else 0
                if 1 if (1 if opt_no_inline and (0 if opt_no_asan else 1) else 0) and (0 if idx_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(idx)
                    o_str(_str(b", "))
                    if need_w:
                        o_wrap_bt(rhs__10, rprec__12, apk)
                    else:
                        print_ebuf(rhs__10)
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
                    o_wrap_bt(rhs__10, rprec__12, apk)
                else:
                    print_ebuf(rhs__10)
                return
        ft_restore(saved_ft__1)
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
            init__1 = parse_assign()
            ibt__2 = expr_bt
            iprec__3 = expr_prec
            ic__4 = expr_is_const
            icv__5 = expr_cval
            iu8__6 = expr_u8_ok
            if 1 if (1 if pk != 0 and pk != 7 else 0) and expr_is_ptr != pk else 0:
                o_str(_str(b" = _cast("))
                print_ebuf(init__1)
                o_str(_str(b", "))
                print_fmt_tok(pk)
                o_ch(41)
                nl()
            elif 1 if (1 if (1 if pk == 0 and needs_conv(ibt__2, bt) else 0) and (0 if (1 if ic__4 and const_fits_bt(icv__5, bt) else 0) else 1) else 0) and (0 if (1 if bt == 3 and iu8__6 else 0) else 1) else 0:
                o_str(_str(b" = "))
                o_wrap_bt(init__1, iprec__3, bt)
                nl()
            else:
                o_str(_str(b" = "))
                print_ebuf(init__1)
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
    global n_loc, block_depth
    expect(123)
    block_depth += 1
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
    block_depth -= 1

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
            id_s__1 = ft_id[p if p >= 0 else _neg(ft_id, p)]
            if 1 if pool_eq(id_s__1, v1) or (1 if v2 >= 0 and pool_eq(id_s__1, v2) else 0) else 0:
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
        cond__1 = parse_expr()
        expect(41)
        rec_line(st_line)
        emit_indent()
        o_str(_str(b"while "))
        print_ebuf(cond__1)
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
                    if 1 if (1 if (1 if (1 if (1 if is_esc_name(r_var) or find_loc(r_var) >= 0 else 0) or find_glb(r_var) >= 0 else 0) or find_ext(r_var) >= 0 else 0) or find_fn(r_var) >= 0 else 0) or is_seen_loc(r_var) else 0:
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
                saved_ols__2 = outer_loop_start
                if loop_depth == 0:
                    outer_loop_start = ft_pos
                loop_depth += 1
                indent += 1
                parse_stmt_or_block()
                indent -= 1
                loop_depth -= 1
                outer_loop_start = saved_ols__2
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
        cond_save = _cast(_malloc((clen + 1) * 4, 5883), _I32)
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
                k__3 = 0
                while k__3 < clen:
                    o_ch(cond_save[k__3])
                    k__3 += 1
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
            after_ft__4 = ft_pos
            ft_restore(step_ft)
            rec_line(step_line)
            eu_reset()
            emit_indent()
            emit_expr_stmt_body()
            nl()
            epos = 0
            ft_restore(after_ft__4)
            indent -= 1
        else:
            rec_line(cond_line)
            emit_indent()
            if has_cond:
                o_str(_str(b"while "))
                k__5 = 0
                while k__5 < clen:
                    o_ch(cond_save[k__5])
                    k__5 += 1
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
        _free(cond_save, 5996)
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, n_seen_loc, loc_uid, block_depth, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, n_glb, glb_cap, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, n_esc, n_nn_loc, fn_has_stack, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_ret_bt, cur_fn_ret_ptr, cur_fn_idx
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
            pnames = _cast(_malloc(32 * 4, 6107), _I32)
            pptr = _cast(_malloc(32 * 4, 6108), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 6109), _I32)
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
                _free(pnames, 6154)
                _free(pptr, 6155)
                _free(pbt_arr, 6156)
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
            n_seen_loc = 0
            loc_uid = 0
            block_depth = 0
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
                add_loc_ex(pnames[i], pptr[i], pbt_arr[i], 0, pesc, 1)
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
            _free(pnames, 6316)
            _free(pptr, 6317)
            _free(pbt_arr, 6318)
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, loc_py, loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, block_depth, glb_name, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_cap, opt_no_inline, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_u8, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, cg_from, cg_to, n_cg, cg_cap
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
    src = _cast(_malloc(src_cap * 4, 7228), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 7230), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 7232), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 7234), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 7236), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 7237), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 7238), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 7239), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 7240), _I32)
    loc_py = _cast(_malloc(loc_cap * 4, 7241), _I32)
    seen_loc_cap = 128
    seen_loc = _cast(_malloc(seen_loc_cap * 4, 7243), _I32)
    n_seen_loc = 0
    loc_uid = 0
    block_depth = 0
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 7248), _I32)
    glb_ptr = _cast(_malloc(glb_cap * 4, 7249), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 7250), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 7251), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 7252), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 7253), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 7254), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 7255), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 7257), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 7258), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 7259), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 7260), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 7261), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 7262), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 7263), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 7264), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 7265), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 7266), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 7267), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 7268), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 7269), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 7270), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 7271), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 7272), _I32)
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 7276), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 7277), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 7278), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 7279), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 7280), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 7281), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 7284), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 7285), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 7286), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 7289), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 7290), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 7291), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 7292), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 7295), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 7296), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 7297), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 7298), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 7299), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 7300), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 7301), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 7302), _I32)
    sub_u8 = _cast(_malloc(sub_cap * 4, 7303), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 7305), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 7308), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 7311), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 7312), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 7313), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 7314), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 7315), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 7317), _I32)
    pp_taken = _cast(_malloc(64 * 4, 7318), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 7322), _I32)
    in_pos = _cast(_malloc(32 * 4, 7323), _I32)
    in_end = _cast(_malloc(32 * 4, 7324), _I32)
    in_mac = _cast(_malloc(32 * 4, 7325), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 7329), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 7330), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 7331), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 7332), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 7333), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 7334), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 7336), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 7344), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 7345), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 7346), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 7347), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 7349), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 7352), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 7353), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 7355), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 7357), _I32)
    eu_mod = _cast(_malloc(128 * 4, 7358), _I32)
    eu_read = _cast(_malloc(128 * 4, 7359), _I32)
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"895"))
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
                    ns__1 = pool_len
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
                    def_mac_text(ns__1, bs, bl)
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", argv[ai])
                return 1
        else:
            arg_file_idx = ai
        ai += 1
    if arg_mod_idx >= 0:
        self_mod = pool_len
        k__2 = 0
        while _rd(argv[arg_mod_idx if arg_mod_idx >= 0 else _neg(argv, arg_mod_idx)], k__2) != 0:
            pool_push(_rd(argv[arg_mod_idx if arg_mod_idx >= 0 else _neg(argv, arg_mod_idx)], ((k__2 := k__2 + 1) - 1)))
        pool_push(0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        k__3 = 0
        while _rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], k__3) != 0:
            pool_push(_rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], ((k__3 := k__3 + 1) - 1)))
        pool_push(0)
    elif arg_file_idx >= 0:
        k__4 = 0
        while _rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], k__4) != 0:
            pool_push(_rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], ((k__4 := k__4 + 1) - 1)))
        pool_push(0)
    elif self_mod >= 0:
        k__5 = self_mod
        while pool[k__5 if k__5 >= 0 else _neg(pool, k__5)] != 0:
            pool_push(pool[_i0 if (_i0 := ((k__5 := k__5 + 1) - 1)) >= 0 else _neg(pool, _i0)])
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
            ch__6 = ___fgetc(fp)
            if ch__6 < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = ch__6
        ___fclose(fp)
    else:
        while 1:
            ch__7 = _getchar()
            if ch__7 < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = ch__7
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
        out_buf = _cast(_malloc(out_cap, 7553), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 7554), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 7555), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 7556), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 7558), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 7559), _I32)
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
                first_ex__8 = 1
                fi = 0
                while fi < n_fn:
                    if 1 if fn_def[fi] == 1 and (0 if fn_stat[fi] else 1) else 0:
                        if 0 if first_ex__8 else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(fn_name[fi])
                        _putchar(39)
                        first_ex__8 = 0
                    fi += 1
                gi__9 = 0
                while gi__9 < n_glb:
                    if 0 if glb_stat[gi__9] else 1:
                        if 0 if first_ex__8 else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(glb_name[gi__9])
                        _putchar(39)
                        first_ex__8 = 0
                    gi__9 += 1
                _printf("])\n")
            if out_mode != 1:
                _printf("if __name__ == '__main__':\n")
                if opt_linebuf:
                    _printf("    _linebuf_on()\n")
                _printf("    _run_main(main, %d)\n", main_nparams)
    if opt_compact:
        _free(out_buf, 7693)
        _free(fn_out_s, 7693)
        _free(fn_out_e, 7693)
        _free(fn_live, 7693)
        _free(cg_from, 7693)
        _free(cg_to, 7693)
    _free(src, 7694)
    _free(pool, 7694)
    _free(ebuf, 7694)
    _free(str_buf, 7694)
    _free(loc_name, 7695)
    _free(loc_ptr, 7695)
    _free(loc_bt, 7695)
    _free(loc_arr, 7695)
    _free(loc_esc, 7695)
    _free(loc_py, 7695)
    _free(seen_loc, 7695)
    _free(glb_name, 7696)
    _free(glb_ptr, 7696)
    _free(glb_bt, 7696)
    _free(glb_arr, 7696)
    _free(glb_file, 7696)
    _free(glb_line, 7696)
    _free(glb_stat, 7696)
    _free(glb_written, 7696)
    _free(fn_name, 7697)
    _free(fn_ret, 7697)
    _free(fn_ret_bt, 7697)
    _free(fn_def, 7697)
    _free(fn_file, 7697)
    _free(fn_line, 7697)
    _free(fn_stat, 7697)
    _free(fn_called, 7698)
    _free(fn_cfile, 7698)
    _free(fn_cline, 7698)
    _free(fn_is_inl, 7699)
    _free(fn_inl_pos, 7699)
    _free(fn_inl_end, 7699)
    _free(fn_inl_np, 7699)
    _free(fn_inl_pbase, 7699)
    _free(fn_inl_busy, 7699)
    _free(inl_tok, 7700)
    _free(inl_num, 7700)
    _free(inl_id, 7700)
    _free(inl_uns, 7700)
    _free(inl_nstr, 7700)
    _free(inl_line, 7700)
    _free(inl_pname, 7701)
    _free(inl_pptr, 7701)
    _free(inl_pbt, 7701)
    _free(inl_pos_st, 7702)
    _free(inl_end_st, 7702)
    _free(inl_sbase_st, 7702)
    _free(inl_np_st, 7702)
    _free(sub_name, 7703)
    _free(sub_ebuf, 7703)
    _free(sub_prec, 7703)
    _free(sub_bt, 7703)
    _free(sub_ptr, 7703)
    _free(sub_nn, 7703)
    _free(sub_c, 7703)
    _free(sub_cv, 7703)
    _free(sub_u8, 7703)
    _free(esc_name, 7704)
    _free(nn_loc_name, 7704)
    _free(mac_name, 7705)
    _free(mac_body, 7705)
    _free(mac_blen, 7705)
    _free(mac_def, 7705)
    _free(mac_busy, 7705)
    _free(pp_active, 7706)
    _free(pp_taken, 7706)
    _free(in_is_pool, 7707)
    _free(in_pos, 7707)
    _free(in_end, 7707)
    _free(in_mac, 7707)
    _free(ft_tok, 7708)
    _free(ft_num, 7708)
    _free(ft_id, 7708)
    _free(ft_uns, 7708)
    _free(ft_nstr, 7708)
    _free(ft_line, 7708)
    _free(ft_sbuf, 7708)
    _free(ext_name, 7709)
    _free(ext_mod, 7709)
    _free(ext_ptr, 7709)
    _free(ext_bt, 7709)
    _free(imp_mod, 7709)
    _free(lmap_py, 7710)
    _free(lmap_c, 7710)
    _free(inc_dirs, 7710)
    _free(eu_calls, 7710)
    _free(eu_mod, 7710)
    _free(eu_read, 7710)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(200,271),(201,272),(202,273),(203,274),(204,276),(205,277),(207,278),(208,279),(210,282),(211,283),(212,284),(213,285),(214,287),(215,288),(217,289),(218,290),(220,293),(222,294),(223,295),(224,296),(225,298),(227,301),(229,302),(230,303),(231,304),(232,306),(234,309),(236,310),(237,311),(238,312),(239,314),(241,318),(242,319),(243,320),(244,321),(246,322),(248,323),(249,325),(251,328),(252,329),(254,330),(256,331),(258,332),(260,333),(262,334),(264,335),(266,336),(268,337),(270,338),(272,339),(274,340),(276,341),(278,342),(280,343),(282,344),(284,345),(286,346),(288,349),(290,350),(291,351),(292,352),(293,354),(294,355),(296,358),(297,359),(299,362),(301,363),(302,364),(303,365),(306,366),(307,367),(309,371),(311,372),(312,373),(313,374),(316,375),(317,376),(319,380),(320,381),(321,382),(322,383),(323,384),(328,385),(333,386),(334,388),(335,390),(337,391),(339,394),(340,395),(341,396),(344,399),(345,400),(346,401),(348,402),(350,403),(353,406),(354,407),(355,408),(357,409),(359,410),(361,411),(363,412),(366,415),(368,416),(369,417),(370,418),(371,419),(372,421),(373,422),(375,424),(377,428),(378,429),(379,430),(380,431),(381,432),(383,436),(384,437),(385,438),(386,439),(389,440),(390,442),(392,443),(394,446),(395,447),(396,448),(397,449),(398,450),(400,454),(401,455),(402,456),(403,457),(404,458),(406,462),(407,463),(409,464),(411,465),(413,466),(415,467),(417,468),(419,469),(421,470),(423,471),(425,472),(427,473),(429,474),(431,475),(433,476),(435,477),(437,478),(439,479),(441,480),(443,481),(445,482),(447,483),(449,484),(451,491),(452,492),(453,493),(454,494),(456,495),(457,497),(459,500),(461,501),(462,502),(465,504),(466,505),(468,509),(470,510),(471,511),(472,512),(473,513),(474,514),(475,516),(476,517),(477,518),(479,522),(480,523),(481,524),(482,525),(483,526),(485,530),(486,531),(487,532),(489,535),(491,536),(492,537),(493,538),(494,539),(496,541),(498,545),(500,546),(501,547),(502,548),(504,551),(505,552),(506,553),(507,554),(509,555),(510,557),(512,560),(514,561),(516,562),(517,563),(518,564),(519,565),(520,566),(521,568),(522,569),(524,573),(526,574),(528,575),(529,576),(530,577),(531,578),(532,579),(533,581),(534,582),(536,586),(537,587),(539,588),(541,589),(543,590),(547,591),(549,592),(551,593),(553,594),(555,595),(557,596),(559,597),(561,598),(563,599),(565,600),(567,601),(569,602),(571,603),(573,604),(575,605),(577,606),(579,607),(581,608),(583,609),(585,610),(588,611),(590,614),(592,615),(594,616),(595,617),(596,618),(597,619),(598,620),(599,621),(600,623),(601,624),(602,625),(603,626),(604,627),(606,630),(608,631),(609,632),(610,633),(612,634),(613,636),(614,637),(615,638),(616,639),(617,641),(618,642),(619,643),(620,644),(621,645),(623,648),(624,649),(625,650),(626,651),(627,653),(629,656),(630,657),(631,658),(632,659),(633,660),(634,661),(635,662),(636,663),(638,664),(639,666),(640,667),(641,668),(642,669),(643,670),(644,673),(645,674),(646,676),(647,677),(648,678),(649,679),(650,681),(651,682),(652,684),(653,685),(654,686),(655,687),(656,688),(657,691),(659,694),(660,695),(661,696),(662,697),(663,698),(664,699),(665,701),(667,702),(668,703),(669,705),(670,706),(671,707),(672,708),(673,709),(674,712),(676,713),(678,716),(679,717),(680,718),(681,719),(682,720),(683,721),(685,725),(686,726),(687,727),(688,728),(689,729),(691,731),(693,735),(694,736),(695,737),(696,738),(697,739),(699,740),(700,742),(702,745),(703,746),(704,747),(705,748),(706,749),(707,750),(710,751),(713,752),(716,753),(719,754),(722,755),(723,756),(724,757),(725,758),(727,759),(728,760),(730,762),(731,764),(732,766),(734,769),(735,770),(736,771),(737,772),(739,776),(740,777),(742,778),(744,779),(746,780),(748,783),(749,784),(751,785),(753,788),(754,789),(756,790),(758,791),(760,792),(762,795),(763,796),(765,797),(767,798),(769,801),(770,802),(772,805),(774,806),(775,807),(776,808),(778,809),(780,810),(782,811),(784,812),(785,813),(786,814),(787,815),(788,816),(789,818),(790,820),(792,824),(793,825),(794,826),(795,827),(797,828),(798,830),(800,833),(801,834),(802,835),(804,836),(806,839),(808,840),(809,841),(810,842),(811,843),(812,844),(813,845),(814,847),(815,848),(816,849),(817,850),(818,851),(819,852),(820,853),(821,855),(822,856),(823,857),(824,858),(825,859),(826,860),(828,863),(829,864),(830,865),(831,866),(834,867),(835,868),(836,869),(837,870),(840,871),(841,872),(843,875),(844,876),(845,877),(848,880),(850,881),(853,884),(855,885),(857,886),(858,887),(859,888),(861,892),(863,893),(864,894),(865,895),(866,896),(867,898),(868,899),(870,902),(872,903),(874,904),(875,905),(876,906),(877,907),(878,908),(880,912),(882,913),(883,914),(884,915),(885,916),(886,917),(887,919),(888,920),(889,921),(890,922),(891,924),(892,925),(893,926),(894,927),(895,929),(896,930),(897,931),(898,932),(900,933),(901,935),(902,936),(904,938),(905,939),(906,940),(907,942),(908,944),(910,948),(911,949),(913,950),(914,951),(916,952),(918,953),(920,958),(922,959),(923,960),(925,961),(926,962),(927,963),(928,965),(929,966),(930,967),(931,968),(932,969),(934,970),(935,971),(936,972),(937,973),(938,975),(939,976),(940,978),(941,979),(942,980),(943,981),(944,982),(945,984),(946,985),(947,986),(948,987),(949,988),(950,989),(951,991),(953,993),(954,994),(955,996),(956,997),(957,998),(958,1000),(959,1001),(961,1002),(962,1003),(963,1005),(964,1006),(965,1007),(966,1008),(967,1009),(968,1010),(969,1011),(970,1012),(971,1013),(972,1014),(973,1016),(974,1017),(975,1018),(976,1019),(977,1021),(979,1022),(980,1023),(981,1024),(982,1025),(983,1026),(984,1027),(985,1029),(986,1030),(987,1031),(988,1033),(991,1035),(992,1036),(993,1037),(994,1038),(995,1041),(996,1042),(997,1043),(998,1044),(1001,1045),(1002,1046),(1003,1048),(1004,1049),(1005,1050),(1006,1052),(1007,1053),(1008,1054),(1009,1056),(1010,1057),(1011,1059),(1012,1060),(1013,1061),(1014,1062),(1015,1063),(1016,1064),(1017,1065),(1018,1066),(1019,1067),(1020,1068),(1021,1069),(1022,1071),(1023,1072),(1024,1073),(1025,1075),(1026,1076),(1027,1077),(1028,1078),(1029,1079),(1030,1080),(1031,1081),(1032,1082),(1033,1084),(1034,1086),(1035,1087),(1036,1089),(1037,1090),(1038,1091),(1039,1093),(1040,1094),(1042,1097),(1044,1098),(1045,1099),(1047,1100),(1048,1101),(1049,1102),(1050,1104),(1051,1105),(1052,1106),(1053,1107),(1054,1108),(1056,1109),(1057,1111),(1060,1112),(1063,1113),(1068,1114),(1070,1117),(1072,1118),(1073,1119),(1074,1120),(1075,1121),(1076,1122),(1078,1123),(1079,1124),(1080,1125),(1081,1126),(1082,1127),(1083,1128),(1085,1129),(1086,1130),(1087,1131),(1090,1132),(1092,1134),(1093,1135),(1094,1136),(1095,1137),(1096,1139),(1097,1140),(1098,1141),(1099,1142),(1100,1143),(1102,1145),(1103,1148),(1105,1150),(1106,1153),(1107,1154),(1109,1157),(1111,1158),(1112,1159),(1113,1160),(1114,1161),(1115,1162),(1117,1163),(1118,1164),(1119,1165),(1120,1166),(1121,1167),(1122,1168),(1124,1169),(1125,1170),(1126,1171),(1128,1173),(1129,1175),(1131,1177),(1132,1180),(1133,1181),(1135,1184),(1137,1185),(1138,1186),(1139,1187),(1140,1188),(1141,1189),(1143,1190),(1144,1191),(1145,1192),(1146,1193),(1147,1194),(1148,1195),(1150,1196),(1153,1197),(1154,1198),(1155,1199),(1156,1200),(1157,1201),(1159,1202),(1162,1203),(1164,1205),(1165,1208),(1166,1209),(1168,1212),(1170,1213),(1171,1214),(1172,1215),(1173,1216),(1174,1217),(1176,1218),(1177,1219),(1178,1220),(1179,1221),(1182,1222),(1185,1223),(1188,1224),(1192,1225),(1193,1226),(1194,1227),(1195,1228),(1196,1229),(1198,1230),(1200,1231),(1203,1232),(1205,1234),(1207,1235),(1209,1236),(1212,1237),(1213,1239),(1214,1241),(1215,1242),(1217,1245),(1219,1246),(1220,1247),(1221,1248),(1222,1249),(1223,1250),(1225,1251),(1226,1252),(1227,1253),(1228,1254),(1229,1255),(1230,1256),(1231,1257),(1232,1258),(1233,1259),(1234,1260),(1235,1261),(1236,1262),(1238,1264),(1239,1267),(1240,1268),(1242,1271),(1244,1272),(1245,1273),(1246,1274),(1247,1275),(1248,1276),(1250,1277),(1251,1278),(1252,1279),(1253,1280),(1254,1281),(1255,1282),(1256,1283),(1258,1285),(1259,1288),(1260,1289),(1262,1292),(1264,1293),(1265,1294),(1266,1295),(1267,1296),(1268,1297),(1270,1298),(1271,1299),(1272,1300),(1273,1301),(1274,1302),(1276,1304),(1277,1307),(1278,1308),(1280,1311),(1282,1312),(1283,1313),(1284,1314),(1285,1315),(1286,1316),(1288,1317),(1289,1318),(1290,1319),(1291,1320),(1292,1321),(1293,1322),(1294,1323),(1296,1325),(1297,1328),(1298,1329),(1300,1332),(1302,1333),(1303,1334),(1304,1335),(1305,1336),(1306,1337),(1308,1338),(1309,1339),(1310,1340),(1311,1341),(1312,1342),(1313,1343),(1315,1344),(1316,1345),(1317,1346),(1318,1347),(1320,1349),(1321,1352),(1322,1353),(1324,1356),(1326,1357),(1327,1358),(1328,1359),(1329,1360),(1330,1361),(1332,1362),(1333,1363),(1334,1364),(1335,1365),(1336,1366),(1337,1367),(1339,1368),(1340,1369),(1341,1370),(1342,1371),(1344,1373),(1345,1376),(1346,1377),(1348,1380),(1350,1381),(1351,1382),(1352,1383),(1354,1384),(1355,1385),(1356,1386),(1357,1387),(1358,1388),(1360,1389),(1361,1390),(1362,1391),(1363,1392),(1365,1393),(1366,1394),(1367,1395),(1368,1396),(1369,1398),(1370,1399),(1372,1400),(1373,1401),(1374,1402),(1375,1403),(1376,1404),(1377,1406),(1378,1407),(1380,1410),(1382,1411),(1383,1412),(1384,1413),(1385,1415),(1387,1418),(1389,1419),(1390,1420),(1391,1421),(1392,1422),(1393,1423),(1394,1424),(1395,1425),(1396,1426),(1397,1427),(1398,1428),(1399,1429),(1400,1430),(1401,1431),(1402,1432),(1403,1433),(1404,1434),(1405,1435),(1406,1438),(1407,1440),(1408,1441),(1409,1442),(1410,1443),(1411,1444),(1412,1445),(1414,1446),(1415,1447),(1416,1449),(1417,1450),(1418,1451),(1419,1452),(1420,1453),(1423,1454),(1424,1455),(1425,1456),(1427,1457),(1428,1458),(1429,1460),(1430,1461),(1431,1462),(1432,1463),(1433,1464),(1434,1465),(1436,1466),(1437,1467),(1438,1470),(1439,1471),(1440,1472),(1442,1473),(1443,1474),(1444,1476),(1445,1478),(1446,1479),(1447,1480),(1448,1481),(1449,1482),(1451,1483),(1452,1484),(1453,1485),(1455,1487),(1456,1488),(1459,1490),(1460,1492),(1461,1493),(1463,1497),(1465,1498),(1466,1499),(1467,1500),(1468,1501),(1469,1502),(1470,1503),(1471,1504),(1472,1505),(1473,1506),(1474,1507),(1477,1509),(1478,1510),(1481,1512),(1482,1513),(1483,1514),(1484,1515),(1486,1516),(1487,1518),(1488,1519),(1489,1520),(1492,1521),(1494,1523),(1495,1524),(1496,1526),(1497,1528),(1498,1529),(1499,1530),(1502,1531),(1504,1532),(1505,1533),(1506,1534),(1509,1535),(1510,1536),(1511,1537),(1514,1538),(1515,1539),(1516,1540),(1517,1543),(1518,1545),(1521,1546),(1522,1547),(1523,1549),(1524,1550),(1525,1551),(1526,1552),(1527,1553),(1528,1555),(1532,1556),(1536,1557),(1537,1558),(1538,1559),(1539,1560),(1540,1561),(1541,1562),(1542,1563),(1543,1564),(1544,1565),(1545,1566),(1546,1570),(1550,1571),(1551,1572),(1552,1573),(1553,1574),(1555,1577),(1557,1578),(1558,1579),(1559,1580),(1560,1581),(1561,1582),(1562,1583),(1563,1584),(1564,1585),(1565,1586),(1566,1587),(1567,1588),(1568,1589),(1569,1591),(1570,1592),(1571,1593),(1572,1594),(1573,1595),(1574,1596),(1575,1597),(1576,1598),(1577,1599),(1578,1600),(1579,1601),(1580,1603),(1581,1604),(1582,1605),(1583,1606),(1584,1607),(1585,1608),(1587,1609),(1588,1610),(1589,1611),(1590,1612),(1591,1613),(1592,1615),(1593,1616),(1594,1617),(1595,1618),(1596,1619),(1597,1620),(1598,1621),(1599,1622),(1600,1623),(1601,1624),(1604,1626),(1605,1629),(1606,1630),(1607,1631),(1608,1632),(1609,1633),(1610,1635),(1611,1636),(1613,1637),(1614,1638),(1615,1639),(1616,1640),(1617,1641),(1618,1642),(1619,1643),(1621,1645),(1622,1646),(1623,1647),(1624,1648),(1625,1649),(1626,1650),(1627,1651),(1629,1653),(1630,1654),(1631,1655),(1632,1656),(1633,1657),(1634,1658),(1635,1659),(1636,1660),(1639,1662),(1640,1663),(1643,1665),(1644,1666),(1645,1667),(1646,1668),(1648,1669),(1649,1671),(1653,1672),(1655,1673),(1656,1675),(1657,1676),(1658,1677),(1660,1678),(1661,1679),(1662,1680),(1663,1681),(1664,1682),(1665,1683),(1666,1684),(1667,1687),(1668,1689),(1669,1690),(1670,1692),(1672,1693),(1673,1694),(1674,1695),(1676,1699),(1677,1700),(1678,1701),(1679,1702),(1680,1703),(1681,1705),(1682,1706),(1683,1707),(1684,1708),(1685,1709),(1686,1710),(1687,1711),(1688,1712),(1689,1713),(1690,1714),(1691,1715),(1692,1717),(1693,1718),(1694,1719),(1696,1720),(1697,1723),(1698,1724),(1699,1725),(1700,1726),(1702,1727),(1703,1729),(1704,1730),(1705,1731),(1706,1732),(1707,1733),(1708,1735),(1709,1737),(1710,1738),(1711,1739),(1712,1740),(1713,1741),(1714,1743),(1715,1746),(1716,1747),(1717,1748),(1718,1749),(1719,1750),(1720,1751),(1722,1752),(1723,1754),(1724,1755),(1725,1756),(1726,1757),(1729,1758),(1730,1759),(1732,1760),(1733,1761),(1734,1763),(1735,1764),(1736,1766),(1737,1767),(1738,1768),(1739,1769),(1740,1770),(1742,1771),(1744,1772),(1745,1773),(1747,1774),(1748,1775),(1749,1776),(1750,1778),(1751,1779),(1752,1780),(1753,1781),(1754,1782),(1755,1783),(1756,1784),(1757,1785),(1758,1787),(1759,1788),(1760,1789),(1761,1790),(1762,1791),(1763,1792),(1765,1793),(1766,1794),(1767,1795),(1768,1797),(1769,1798),(1770,1800),(1771,1801),(1775,1802),(1778,1803),(1780,1804),(1782,1805),(1786,1806),(1788,1807),(1789,1808),(1790,1809),(1791,1810),(1795,1811),(1798,1812),(1800,1813),(1802,1814),(1803,1815),(1804,1819),(1806,1822),(1807,1823),(1809,1824),(1811,1825),(1813,1826),(1815,1829),(1816,1830),(1818,1831),(1820,1832),(1822,1833),(1824,1834),(1826,1837),(1828,1838),(1829,1839),(1830,1840),(1831,1841),(1832,1842),(1833,1843),(1834,1844),(1835,1845),(1836,1847),(1837,1848),(1840,1849),(1841,1850),(1842,1851),(1843,1852),(1845,1854),(1846,1855),(1847,1856),(1848,1857),(1850,1861),(1852,1862),(1853,1863),(1854,1864),(1855,1865),(1856,1866),(1857,1867),(1859,1870),(1861,1871),(1862,1872),(1864,1875),(1865,1876),(1867,1877),(1869,1880),(1870,1881),(1872,1882),(1874,1885),(1875,1886),(1877,1887),(1879,1890),(1880,1891),(1881,1892),(1882,1893),(1884,1895),(1886,1899),(1887,1900),(1889,1903),(1891,1904),(1892,1905),(1893,1906),(1894,1907),(1895,1908),(1897,1910),(1898,1912),(1899,1914),(1900,1915),(1901,1916),(1902,1917),(1904,1919),(1905,1921),(1906,1923),(1907,1924),(1908,1925),(1909,1926),(1911,1927),(1912,1929),(1913,1930),(1914,1931),(1915,1932),(1916,1933),(1917,1934),(1918,1935),(1919,1936),(1920,1937),(1921,1939),(1922,1940),(1923,1942),(1924,1943),(1925,1944),(1926,1946),(1927,1947),(1928,1948),(1929,1950),(1930,1951),(1932,1952),(1933,1954),(1934,1955),(1935,1956),(1936,1957),(1938,1958),(1939,1960),(1941,1961),(1942,1963),(1943,1966),(1944,1969),(1945,1970),(1946,1971),(1947,1972),(1948,1973),(1949,1974),(1950,1975),(1951,1976),(1952,1977),(1953,1978),(1955,1979),(1956,1981),(1957,1982),(1958,1983),(1959,1984),(1960,1985),(1961,1986),(1962,1987),(1964,1988),(1966,1991),(1967,1992),(1968,1993),(1970,1994),(1971,1997),(1972,1998),(1973,1999),(1974,2000),(1975,2001),(1976,2002),(1977,2003),(1980,2004),(1983,2005),(1984,2006),(1987,2007),(1988,2009),(1989,2010),(1990,2011),(1991,2012),(1992,2014),(1993,2015),(1994,2016),(1995,2017),(1996,2018),(1997,2019),(2000,2020),(2004,2021),(2007,2022),(2009,2023),(2011,2025),(2012,2027),(2013,2028),(2014,2032),(2015,2033),(2016,2034),(2017,2035),(2018,2036),(2019,2037),(2021,2039),(2022,2040),(2023,2042),(2025,2043),(2027,2044),(2028,2045),(2029,2046),(2030,2047),(2031,2048),(2032,2052),(2033,2053),(2034,2054),(2035,2055),(2036,2056),(2037,2057),(2038,2058),(2039,2059),(2041,2061),(2042,2062),(2043,2064),(2044,2066),(2046,2067),(2047,2068),(2048,2072),(2049,2073),(2050,2074),(2051,2075),(2054,2076),(2055,2077),(2056,2079),(2059,2080),(2060,2083),(2061,2084),(2062,2085),(2063,2086),(2064,2087),(2065,2088),(2066,2089),(2067,2090),(2068,2091),(2069,2093),(2070,2094),(2071,2095),(2072,2096),(2073,2097),(2074,2098),(2075,2099),(2076,2100),(2077,2101),(2078,2102),(2079,2103),(2080,2106),(2081,2107),(2084,2108),(2087,2109),(2090,2110),(2093,2111),(2096,2112),(2099,2113),(2102,2114),(2105,2115),(2108,2116),(2111,2117),(2114,2118),(2117,2119),(2120,2120),(2123,2121),(2126,2122),(2129,2123),(2132,2124),(2135,2125),(2138,2126),(2141,2127),(2142,2128),(2143,2132),(2144,2133),(2146,2134),(2150,2135),(2154,2136),(2158,2137),(2162,2138),(2166,2139),(2170,2140),(2171,2141),(2173,2142),(2177,2143),(2181,2144),(2185,2145),(2189,2146),(2193,2147),(2197,2148),(2201,2149),(2205,2150),(2209,2151),(2213,2152),(2217,2153),(2221,2154),(2225,2155),(2229,2157),(2230,2158),(2231,2159),(2233,2163),(2234,2164),(2235,2165),(2236,2166),(2237,2167),(2238,2168),(2239,2169),(2240,2170),(2241,2171),(2242,2173),(2244,2179),(2245,2180),(2247,2181),(2249,2182),(2251,2183),(2253,2186),(2254,2187),(2256,2190),(2257,2191),(2259,2192),(2261,2193),(2263,2196),(2264,2197),(2266,2198),(2268,2199),(2270,2200),(2272,2201),(2274,2202),(2276,2205),(2277,2206),(2278,2207),(2280,2208),(2282,2209),(2284,2210),(2286,2211),(2288,2214),(2289,2215),(2291,2219),(2292,2220),(2294,2221),(2296,2225),(2297,2226),(2298,2227),(2299,2228),(2301,2229),(2302,2230),(2303,2231),(2304,2232),(2305,2233),(2306,2234),(2307,2235),(2309,2236),(2311,2237),(2312,2239),(2313,2240),(2314,2241),(2315,2242),(2316,2243),(2317,2244),(2318,2245),(2320,2246),(2322,2248),(2324,2251),(2325,2252),(2327,2253),(2328,2254),(2329,2255),(2330,2256),(2331,2257),(2332,2258),(2334,2259),(2335,2261),(2337,2262),(2339,2263),(2341,2266),(2342,2267),(2343,2268),(2344,2269),(2346,2270),(2348,2271),(2349,2273),(2351,2274),(2352,2275),(2354,2278),(2355,2279),(2356,2280),(2357,2281),(2358,2282),(2359,2283),(2360,2284),(2361,2285),(2362,2287),(2364,2291),(2365,2292),(2366,2293),(2367,2294),(2368,2295),(2369,2296),(2370,2297),(2371,2298),(2372,2300),(2374,2304),(2375,2305),(2380,2306),(2383,2307),(2385,2308),(2386,2309),(2387,2310),(2389,2312),(2390,2313),(2391,2314),(2393,2318),(2394,2319),(2397,2320),(2400,2321),(2401,2322),(2402,2323),(2403,2324),(2405,2326),(2406,2327),(2407,2328),(2409,2332),(2410,2333),(2415,2334),(2418,2335),(2420,2336),(2421,2337),(2422,2338),(2424,2340),(2425,2341),(2426,2342),(2428,2346),(2429,2347),(2432,2348),(2435,2349),(2436,2350),(2437,2351),(2438,2352),(2440,2354),(2441,2355),(2442,2356),(2444,2361),(2446,2362),(2447,2363),(2448,2364),(2449,2365),(2453,2366),(2454,2367),(2455,2368),(2461,2369),(2463,2371),(2464,2372),(2465,2373),(2466,2374),(2468,2377),(2469,2378),(2473,2379),(2474,2380),(2475,2381),(2478,2382),(2479,2383),(2480,2384),(2485,2385),(2489,2386),(2491,2388),(2492,2389),(2493,2390),(2494,2391),(2495,2392),(2496,2393),(2497,2394),(2498,2395),(2499,2396),(2501,2401),(2502,2402),(2503,2403),(2504,2404),(2505,2405),(2508,2406),(2509,2407),(2515,2409),(2520,2410),(2521,2411),(2524,2414),(2525,2415),(2528,2416),(2529,2417),(2532,2418),(2533,2419),(2541,2421),(2542,2422),(2547,2423),(2548,2424),(2550,2425),(2552,2426),(2555,2432),(2557,2433),(2559,2434),(2560,2435),(2561,2436),(2562,2437),(2563,2438),(2566,2439),(2567,2440),(2569,2441),(2572,2442),(2576,2443),(2578,2444),(2583,2445),(2587,2446),(2588,2447),(2591,2448),(2592,2449),(2594,2450),(2597,2451),(2601,2452),(2603,2453),(2608,2454),(2612,2455),(2613,2456),(2616,2457),(2617,2458),(2619,2459),(2622,2460),(2626,2461),(2628,2462),(2633,2463),(2636,2464),(2641,2466),(2644,2467),(2645,2468),(2648,2469),(2652,2470),(2654,2471),(2659,2472),(2660,2474),(2661,2475),(2662,2476),(2663,2477),(2664,2478),(2665,2479),(2666,2480),(2667,2481),(2668,2482),(2669,2483),(2671,2488),(2673,2489),(2675,2490),(2676,2491),(2677,2492),(2678,2493),(2679,2495),(2680,2496),(2681,2497),(2682,2500),(2683,2501),(2684,2502),(2685,2503),(2688,2504),(2689,2506),(2690,2507),(2691,2508),(2692,2509),(2695,2510),(2696,2514),(2697,2515),(2698,2516),(2702,2517),(2703,2518),(2704,2519),(2711,2521),(2713,2522),(2716,2523),(2718,2524),(2724,2525),(2726,2528),(2730,2530),(2731,2533),(2732,2534),(2733,2535),(2734,2536),(2735,2537),(2739,2538),(2740,2539),(2743,2540),(2747,2541),(2750,2543),(2754,2545),(2755,2546),(2756,2547),(2760,2548),(2761,2549),(2764,2550),(2768,2551),(2771,2553),(2775,2555),(2776,2556),(2777,2557),(2781,2558),(2782,2559),(2785,2560),(2789,2561),(2792,2563),(2796,2565),(2797,2566),(2803,2567),(2809,2568),(2815,2569),(2816,2570),(2817,2571),(2823,2572),(2824,2573),(2825,2574),(2826,2575),(2835,2576),(2836,2577),(2837,2578),(2841,2579),(2842,2580),(2846,2581),(2850,2582),(2853,2584),(2857,2586),(2858,2587),(2859,2588),(2868,2589),(2869,2590),(2870,2591),(2874,2592),(2875,2593),(2879,2594),(2883,2595),(2886,2597),(2890,2599),(2891,2600),(2895,2601),(2896,2602),(2901,2604),(2905,2606),(2906,2609),(2907,2610),(2908,2611),(2910,2612),(2911,2613),(2913,2616),(2914,2617),(2915,2618),(2916,2619),(2917,2620),(2918,2623),(2919,2624),(2920,2625),(2922,2626),(2927,2627),(2930,2628),(2931,2630),(2932,2631),(2935,2632),(2939,2633),(2941,2634),(2942,2635),(2943,2636),(2944,2637),(2945,2639),(2946,2640),(2947,2641),(2948,2642),(2949,2643),(2950,2644),(2951,2645),(2952,2646),(2953,2647),(2954,2648),(2956,2651),(2958,2652),(2959,2653),(2960,2654),(2961,2655),(2962,2656),(2963,2657),(2965,2658),(2967,2659),(2969,2660),(2971,2661),(2973,2662),(2974,2663),(2975,2664),(2976,2665),(2977,2666),(2978,2667),(2979,2668),(2980,2670),(2981,2672),(2982,2673),(2983,2674),(2984,2675),(2985,2677),(2986,2678),(2987,2679),(2988,2680),(2989,2681),(2990,2682),(2991,2683),(2992,2684),(2993,2685),(2994,2686),(2995,2687),(2996,2688),(2997,2689),(2998,2690),(2999,2691),(3000,2692),(3001,2694),(3002,2696),(3004,2697),(3006,2698),(3008,2699),(3010,2702),(3012,2703),(3013,2704),(3014,2705),(3015,2706),(3016,2707),(3017,2708),(3019,2712),(3020,2713),(3021,2714),(3022,2715),(3026,2716),(3030,2717),(3036,2718),(3040,2721),(3041,2722),(3042,2723),(3043,2724),(3045,2725),(3047,2726),(3050,2727),(3052,2731),(3053,2732),(3054,2733),(3055,2734),(3057,2735),(3058,2737),(3060,2740),(3061,2741),(3062,2742),(3063,2743),(3065,2744),(3066,2746),(3068,2749),(3069,2750),(3070,2751),(3071,2752),(3073,2753),(3074,2755),(3076,2758),(3078,2759),(3080,2760),(3081,2761),(3082,2762),(3083,2764),(3085,2767),(3089,2768),(3090,2769),(3091,2770),(3092,2771),(3093,2772),(3094,2774),(3095,2775),(3096,2776),(3097,2777),(3098,2778),(3099,2780),(3100,2781),(3101,2782),(3102,2783),(3103,2784),(3104,2785),(3107,2786),(3110,2787),(3111,2788),(3115,2791),(3117,2792),(3118,2793),(3119,2794),(3120,2795),(3122,2796),(3124,2797),(3126,2798),(3128,2799),(3130,2801),(3131,2802),(3132,2803),(3133,2804),(3134,2805),(3135,2806),(3136,2807),(3137,2808),(3138,2809),(3139,2811),(3140,2812),(3141,2813),(3142,2814),(3143,2815),(3144,2816),(3145,2817),(3147,2820),(3148,2821),(3150,2824),(3151,2825),(3152,2826),(3153,2827),(3155,2828),(3156,2830),(3158,2833),(3159,2834),(3161,2835),(3162,2836),(3164,2837),(3166,2840),(3167,2841),(3168,2842),(3169,2843),(3170,2844),(3172,2846),(3173,2847),(3175,2848),(3176,2849),(3178,2850),(3180,2853),(3181,2854),(3182,2855),(3184,2856),(3185,2857),(3187,2858),(3189,2861),(3191,2862),(3192,2863),(3193,2864),(3194,2865),(3195,2866),(3196,2867),(3197,2868),(3198,2869),(3199,2870),(3200,2871),(3201,2872),(3202,2873),(3203,2875),(3204,2876),(3205,2877),(3206,2878),(3207,2879),(3208,2880),(3209,2882),(3210,2883),(3211,2884),(3212,2885),(3213,2886),(3214,2887),(3215,2888),(3217,2891),(3218,2892),(3219,2893),(3220,2894),(3221,2896),(3222,2897),(3224,2898),(3225,2899),(3226,2900),(3228,2902),(3229,2904),(3231,2907),(3233,2908),(3234,2909),(3235,2910),(3236,2911),(3239,2912),(3240,2913),(3241,2914),(3242,2915),(3243,2916),(3244,2917),(3245,2918),(3246,2919),(3247,2920),(3248,2921),(3249,2922),(3250,2923),(3251,2924),(3252,2925),(3253,2927),(3254,2928),(3256,2929),(3257,2930),(3258,2931),(3259,2933),(3260,2934),(3261,2935),(3262,2936),(3263,2937),(3264,2938),(3266,2939),(3267,2940),(3269,2941),(3271,2942),(3272,2945),(3273,2947),(3274,2948),(3275,2949),(3276,2950),(3277,2951),(3278,2952),(3279,2953),(3280,2954),(3281,2955),(3282,2957),(3283,2958),(3284,2961),(3285,2962),(3286,2963),(3287,2965),(3288,2966),(3289,2967),(3290,2969),(3291,2970),(3292,2971),(3293,2972),(3294,2973),(3295,2974),(3296,2975),(3297,2977),(3299,2980),(3300,2981),(3301,2982),(3302,2983),(3303,2984),(3304,2985),(3307,2986),(3308,2988),(3309,2989),(3310,2990),(3311,2991),(3312,2992),(3314,2994),(3316,2998),(3317,2999),(3318,3000),(3319,3002),(3320,3003),(3321,3005),(3323,3008),(3324,3009),(3325,3010),(3326,3011),(3328,3012),(3329,3014),(3331,3018),(3332,3019),(3333,3020),(3336,3021),(3338,3022),(3339,3023),(3340,3024),(3342,3025),(3344,3027),(3346,3028),(3348,3032),(3349,3033),(3351,3034),(3352,3035),(3353,3036),(3354,3039),(3356,3042),(3358,3043),(3359,3044),(3360,3045),(3361,3046),(3362,3047),(3363,3048),(3364,3049),(3365,3050),(3366,3051),(3367,3052),(3368,3053),(3369,3054),(3370,3055),(3371,3056),(3372,3057),(3373,3058),(3374,3060),(3375,3061),(3377,3062),(3378,3063),(3379,3064),(3380,3066),(3381,3067),(3382,3068),(3383,3069),(3384,3070),(3385,3071),(3387,3072),(3388,3073),(3390,3074),(3392,3075),(3393,3078),(3394,3080),(3395,3081),(3396,3082),(3397,3083),(3398,3084),(3399,3085),(3403,3086),(3404,3087),(3405,3088),(3409,3089),(3410,3090),(3411,3091),(3412,3092),(3413,3094),(3414,3095),(3417,3097),(3418,3098),(3419,3099),(3420,3100),(3421,3102),(3422,3103),(3423,3104),(3425,3107),(3427,3109),(3429,3110),(3430,3111),(3431,3112),(3432,3114),(3433,3115),(3434,3116),(3435,3117),(3438,3118),(3439,3119),(3440,3120),(3442,3121),(3444,3122),(3445,3123),(3447,3124),(3448,3125),(3450,3126),(3451,3127),(3452,3128),(3453,3129),(3454,3132),(3455,3134),(3456,3136),(3457,3137),(3458,3138),(3459,3140),(3460,3141),(3461,3143),(3462,3144),(3463,3145),(3464,3146),(3465,3147),(3466,3148),(3467,3150),(3468,3152),(3469,3154),(3470,3155),(3472,3158),(3473,3159),(3474,3160),(3475,3161),(3477,3162),(3478,3164),(3480,3167),(3482,3168),(3483,3169),(3484,3170),(3485,3171),(3486,3172),(3487,3173),(3488,3174),(3489,3175),(3490,3176),(3491,3177),(3492,3178),(3493,3179),(3494,3180),(3496,3182),(3497,3183),(3498,3184),(3499,3185),(3500,3187),(3501,3188),(3502,3190),(3503,3192),(3504,3193),(3505,3194),(3506,3195),(3507,3196),(3508,3197),(3509,3198),(3510,3199),(3511,3200),(3512,3201),(3513,3202),(3514,3203),(3515,3204),(3516,3205),(3517,3206),(3518,3207),(3519,3208),(3520,3209),(3521,3210),(3522,3211),(3523,3212),(3524,3213),(3525,3214),(3526,3215),(3527,3216),(3532,3219),(3533,3220),(3534,3221),(3535,3222),(3536,3223),(3537,3224),(3538,3225),(3539,3226),(3540,3227),(3541,3228),(3542,3229),(3543,3230),(3544,3231),(3545,3232),(3546,3233),(3547,3234),(3548,3235),(3549,3236),(3551,3239),(3552,3240),(3554,3241),(3556,3242),(3558,3243),(3560,3244),(3562,3245),(3564,3246),(3565,3247),(3566,3248),(3568,3249),(3569,3251),(3571,3254),(3572,3255),(3573,3256),(3574,3257),(3576,3258),(3577,3260),(3579,3263),(3580,3264),(3581,3265),(3582,3266),(3583,3267),(3585,3269),(3586,3270),(3588,3271),(3589,3272),(3591,3273),(3593,3276),(3594,3277),(3596,3278),(3598,3279),(3600,3280),(3602,3281),(3604,3282),(3606,3283),(3608,3284),(3610,3285),(3612,3286),(3614,3287),(3616,3288),(3618,3289),(3620,3290),(3622,3291),(3624,3292),(3626,3299),(3628,3300),(3629,3301),(3630,3302),(3633,3303),(3634,3304),(3635,3305),(3636,3306),(3639,3307),(3640,3308),(3641,3309),(3642,3310),(3643,3311),(3644,3312),(3645,3313),(3646,3314),(3647,3315),(3648,3316),(3649,3318),(3650,3319),(3651,3320),(3652,3321),(3653,3322),(3654,3323),(3655,3324),(3657,3325),(3658,3326),(3659,3327),(3660,3328),(3661,3329),(3662,3330),(3663,3332),(3664,3333),(3665,3334),(3666,3335),(3667,3336),(3668,3337),(3669,3338),(3670,3339),(3671,3340),(3672,3341),(3673,3342),(3674,3343),(3675,3344),(3676,3345),(3677,3348),(3678,3349),(3679,3351),(3680,3352),(3681,3353),(3682,3354),(3685,3355),(3686,3356),(3687,3357),(3688,3358),(3689,3359),(3690,3360),(3691,3361),(3692,3362),(3693,3363),(3694,3364),(3695,3365),(3696,3366),(3697,3367),(3698,3368),(3699,3369),(3701,3370),(3702,3371),(3704,3373),(3705,3374),(3706,3375),(3707,3376),(3708,3378),(3709,3379),(3710,3380),(3711,3381),(3712,3382),(3713,3383),(3714,3384),(3715,3385),(3716,3386),(3717,3387),(3718,3389),(3719,3390),(3720,3391),(3723,3392),(3724,3393),(3725,3394),(3726,3395),(3727,3396),(3728,3398),(3729,3399),(3730,3400),(3731,3403),(3732,3404),(3733,3405),(3734,3406),(3735,3407),(3736,3408),(3737,3409),(3738,3410),(3739,3411),(3740,3412),(3741,3413),(3742,3414),(3743,3415),(3744,3416),(3745,3417),(3746,3418),(3747,3419),(3748,3420),(3749,3421),(3750,3422),(3751,3423),(3752,3424),(3753,3425),(3754,3426),(3755,3427),(3756,3428),(3758,3429),(3761,3430),(3763,3431),(3764,3432),(3765,3433),(3768,3434),(3769,3437),(3770,3438),(3771,3439),(3772,3440),(3773,3442),(3774,3443),(3775,3444),(3776,3445),(3777,3446),(3778,3447),(3779,3448),(3780,3449),(3781,3450),(3782,3451),(3783,3452),(3786,3453),(3787,3456),(3788,3457),(3789,3458),(3790,3459),(3791,3460),(3792,3461),(3793,3462),(3794,3464),(3795,3465),(3796,3466),(3797,3467),(3798,3468),(3799,3470),(3800,3471),(3801,3472),(3802,3474),(3803,3475),(3804,3476),(3805,3477),(3806,3478),(3807,3480),(3809,3482),(3810,3483),(3811,3484),(3812,3485),(3813,3486),(3814,3487),(3815,3488),(3816,3489),(3817,3490),(3818,3491),(3819,3492),(3823,3493),(3828,3494),(3829,3495),(3832,3496),(3833,3497),(3834,3498),(3835,3499),(3836,3500),(3837,3503),(3838,3504),(3839,3505),(3840,3506),(3841,3507),(3842,3508),(3843,3509),(3844,3510),(3845,3511),(3846,3512),(3847,3513),(3848,3514),(3849,3515),(3850,3516),(3851,3517),(3852,3518),(3853,3519),(3854,3520),(3856,3521),(3857,3523),(3858,3524),(3859,3525),(3860,3526),(3861,3527),(3862,3528),(3863,3529),(3864,3530),(3865,3531),(3866,3533),(3867,3534),(3868,3535),(3869,3536),(3870,3537),(3873,3538),(3874,3540),(3875,3541),(3877,3542),(3879,3544),(3880,3545),(3881,3546),(3882,3547),(3883,3548),(3884,3549),(3885,3550),(3886,3551),(3887,3552),(3888,3553),(3889,3554),(3890,3556),(3891,3557),(3892,3558),(3893,3559),(3894,3560),(3895,3561),(3897,3563),(3898,3564),(3899,3565),(3900,3566),(3901,3567),(3902,3568),(3903,3569),(3904,3570),(3905,3571),(3906,3572),(3907,3573),(3908,3575),(3909,3576),(3910,3577),(3911,3578),(3912,3579),(3913,3580),(3914,3584),(3917,3585),(3920,3586),(3921,3587),(3922,3588),(3923,3589),(3924,3590),(3925,3591),(3926,3592),(3927,3593),(3928,3594),(3929,3595),(3930,3596),(3931,3597),(3932,3598),(3933,3599),(3934,3600),(3935,3601),(3936,3602),(3937,3603),(3940,3604),(3943,3606),(3944,3607),(3945,3608),(3946,3609),(3947,3610),(3948,3611),(3949,3612),(3950,3613),(3951,3614),(3952,3616),(3953,3617),(3954,3618),(3955,3619),(3956,3620),(3957,3621),(3958,3622),(3959,3623),(3964,3624),(3965,3626),(3966,3627),(3967,3628),(3968,3629),(3969,3631),(3971,3632),(3975,3633),(3980,3634),(3981,3635),(3982,3636),(3983,3637),(3984,3638),(3985,3639),(3986,3640),(3987,3641),(3988,3642),(3989,3643),(3990,3646),(3991,3647),(3992,3648),(3993,3649),(3994,3650),(3995,3651),(3996,3652),(3997,3653),(3998,3654),(4001,3656),(4002,3658),(4003,3659),(4004,3660),(4005,3661),(4008,3662),(4009,3663),(4010,3665),(4011,3666),(4014,3667),(4015,3669),(4016,3670),(4017,3671),(4021,3672),(4026,3673),(4027,3674),(4028,3675),(4029,3676),(4030,3677),(4031,3678),(4032,3679),(4033,3680),(4034,3681),(4035,3685),(4036,3686),(4037,3687),(4038,3688),(4039,3689),(4040,3690),(4041,3691),(4042,3692),(4043,3693),(4044,3694),(4045,3695),(4046,3696),(4049,3697),(4050,3698),(4051,3699),(4053,3700),(4054,3701),(4055,3702),(4057,3703),(4060,3704),(4061,3705),(4063,3706),(4064,3707),(4067,3708),(4068,3709),(4070,3710),(4071,3711),(4073,3712),(4074,3713),(4075,3714),(4079,3715),(4080,3716),(4081,3717),(4084,3718),(4085,3719),(4089,3720),(4091,3721),(4094,3722),(4096,3724),(4098,3725),(4099,3726),(4100,3727),(4101,3728),(4104,3729),(4105,3730),(4108,3731),(4109,3733),(4110,3734),(4111,3735),(4112,3736),(4113,3737),(4114,3738),(4115,3739),(4116,3740),(4117,3741),(4118,3742),(4119,3746),(4120,3747),(4121,3748),(4122,3749),(4123,3750),(4124,3751),(4125,3752),(4126,3753),(4127,3754),(4128,3755),(4129,3756),(4130,3757),(4131,3759),(4132,3762),(4133,3763),(4134,3764),(4135,3765),(4136,3767),(4137,3768),(4138,3769),(4139,3770),(4140,3771),(4141,3772),(4142,3773),(4143,3774),(4144,3776),(4145,3777),(4146,3778),(4147,3779),(4148,3780),(4149,3782),(4150,3783),(4151,3784),(4152,3785),(4153,3786),(4154,3787),(4155,3788),(4156,3789),(4157,3790),(4158,3791),(4159,3792),(4160,3793),(4161,3794),(4162,3795),(4164,3796),(4165,3797),(4167,3799),(4168,3800),(4169,3801),(4170,3802),(4171,3803),(4172,3804),(4173,3805),(4174,3806),(4175,3807),(4176,3809),(4178,3811),(4179,3812),(4180,3813),(4182,3814),(4183,3815),(4185,3818),(4186,3819),(4187,3820),(4188,3821),(4189,3823),(4190,3824),(4191,3826),(4192,3827),(4193,3828),(4194,3829),(4195,3830),(4196,3831),(4197,3832),(4198,3833),(4199,3834),(4200,3838),(4201,3839),(4202,3840),(4203,3841),(4204,3842),(4205,3843),(4206,3844),(4207,3845),(4208,3846),(4209,3847),(4210,3848),(4211,3849),(4212,3850),(4213,3851),(4214,3852),(4215,3853),(4216,3854),(4217,3856),(4218,3861),(4219,3862),(4220,3863),(4221,3864),(4222,3865),(4223,3866),(4227,3868),(4228,3870),(4229,3871),(4230,3872),(4231,3873),(4232,3874),(4233,3875),(4234,3876),(4236,3877),(4239,3878),(4240,3879),(4241,3880),(4242,3881),(4243,3882),(4244,3883),(4245,3884),(4246,3887),(4247,3888),(4248,3889),(4249,3890),(4250,3891),(4251,3892),(4253,3895),(4255,3896),(4256,3897),(4257,3898),(4258,3899),(4259,3900),(4260,3901),(4261,3902),(4262,3903),(4263,3904),(4264,3905),(4269,3906),(4270,3907),(4273,3908),(4275,3910),(4276,3911),(4277,3912),(4278,3913),(4279,3914),(4280,3915),(4281,3916),(4283,3919),(4284,3920),(4285,3921),(4286,3922),(4287,3923),(4288,3924),(4289,3926),(4290,3927),(4291,3928),(4292,3929),(4293,3930),(4294,3931),(4297,3932),(4298,3933),(4299,3934),(4300,3935),(4301,3936),(4302,3938),(4303,3939),(4304,3940),(4305,3941),(4306,3942),(4307,3943),(4308,3944),(4313,3945),(4314,3946),(4315,3947),(4316,3948),(4317,3949),(4318,3950),(4321,3951),(4322,3952),(4323,3953),(4324,3954),(4325,3955),(4326,3956),(4328,3957),(4329,3958),(4330,3959),(4332,3961),(4333,3962),(4334,3964),(4335,3965),(4336,3966),(4337,3967),(4339,3968),(4340,3969),(4341,3970),(4342,3972),(4343,3973),(4344,3974),(4346,3975),(4348,3976),(4350,3977),(4351,3978),(4352,3979),(4354,3981),(4355,3983),(4356,3984),(4357,3985),(4358,3986),(4359,3987),(4360,3988),(4362,3990),(4363,3991),(4367,3992),(4369,3994),(4370,3995),(4371,3996),(4372,3997),(4373,3999),(4374,4000),(4376,4002),(4377,4003),(4378,4004),(4379,4007),(4380,4008),(4381,4009),(4382,4010),(4383,4011),(4384,4012),(4385,4013),(4386,4014),(4387,4015),(4388,4016),(4389,4017),(4390,4018),(4391,4019),(4393,4020),(4394,4021),(4395,4022),(4396,4023),(4397,4024),(4399,4025),(4402,4026),(4403,4027),(4404,4028),(4405,4030),(4406,4031),(4407,4032),(4408,4033),(4409,4034),(4412,4035),(4413,4036),(4414,4037),(4415,4039),(4416,4040),(4417,4041),(4418,4042),(4419,4043),(4422,4044),(4423,4046),(4424,4047),(4425,4048),(4426,4050),(4427,4051),(4428,4052),(4429,4053),(4430,4054),(4431,4055),(4432,4056),(4433,4057),(4434,4058),(4435,4059),(4436,4060),(4437,4061),(4438,4062),(4443,4063),(4445,4065),(4447,4066),(4449,4067),(4450,4069),(4451,4070),(4458,4071),(4465,4072),(4467,4074),(4469,4075),(4470,4077),(4471,4078),(4472,4079),(4473,4080),(4474,4081),(4475,4082),(4476,4083),(4477,4084),(4478,4085),(4479,4086),(4480,4088),(4481,4089),(4482,4090),(4483,4091),(4484,4092),(4485,4093),(4486,4095),(4487,4096),(4488,4097),(4489,4098),(4490,4099),(4491,4100),(4492,4101),(4493,4102),(4494,4103),(4495,4104),(4496,4105),(4497,4106),(4498,4107),(4499,4108),(4500,4109),(4501,4110),(4503,4111),(4504,4112),(4505,4114),(4506,4115),(4507,4116),(4508,4117),(4509,4118),(4510,4119),(4511,4120),(4512,4121),(4513,4122),(4514,4123),(4515,4124),(4520,4125),(4522,4127),(4524,4128),(4526,4129),(4528,4132),(4530,4133),(4531,4135),(4532,4136),(4533,4137),(4534,4138),(4535,4139),(4536,4140),(4537,4141),(4538,4142),(4539,4143),(4540,4145),(4541,4146),(4542,4147),(4543,4148),(4544,4149),(4545,4150),(4546,4151),(4547,4152),(4550,4153),(4551,4154),(4552,4155),(4553,4156),(4554,4157),(4555,4158),(4556,4159),(4557,4160),(4558,4161),(4559,4162),(4560,4164),(4561,4165),(4562,4166),(4563,4168),(4564,4169),(4565,4170),(4566,4171),(4567,4172),(4568,4174),(4569,4175),(4570,4176),(4571,4177),(4572,4178),(4573,4179),(4574,4180),(4575,4181),(4576,4184),(4577,4185),(4578,4186),(4579,4187),(4580,4188),(4581,4189),(4582,4190),(4583,4191),(4584,4192),(4587,4193),(4588,4196),(4591,4198),(4592,4199),(4593,4200),(4594,4202),(4595,4203),(4596,4204),(4597,4205),(4598,4206),(4599,4207),(4602,4208),(4603,4210),(4604,4211),(4605,4212),(4606,4213),(4607,4214),(4608,4215),(4609,4216),(4612,4217),(4613,4218),(4614,4219),(4615,4220),(4616,4221),(4617,4222),(4619,4223),(4622,4224),(4623,4225),(4625,4226),(4626,4227),(4627,4228),(4628,4229),(4629,4230),(4630,4231),(4634,4232),(4635,4233),(4636,4234),(4639,4235),(4640,4236),(4644,4237),(4647,4239),(4648,4240),(4649,4241),(4650,4242),(4651,4243),(4654,4244),(4655,4245),(4656,4247),(4657,4248),(4658,4249),(4659,4250),(4660,4251),(4661,4252),(4662,4253),(4663,4254),(4664,4255),(4665,4256),(4666,4258),(4668,4261),(4670,4262),(4671,4263),(4672,4264),(4673,4265),(4674,4266),(4675,4267),(4676,4268),(4679,4269),(4680,4270),(4681,4271),(4682,4272),(4683,4273),(4684,4274),(4685,4275),(4686,4276),(4687,4277),(4688,4278),(4689,4279),(4690,4280),(4691,4281),(4692,4282),(4693,4283),(4695,4284),(4698,4285),(4701,4287),(4705,4288),(4707,4289),(4708,4291),(4709,4292),(4713,4293),(4714,4294),(4717,4295),(4721,4296),(4724,4298),(4727,4299),(4728,4301),(4729,4302),(4730,4303),(4734,4304),(4735,4306),(4736,4307),(4739,4308),(4740,4309),(4742,4310),(4745,4311),(4746,4312),(4747,4313),(4748,4314),(4752,4315),(4753,4317),(4755,4319),(4756,4320),(4759,4321),(4760,4322),(4762,4323),(4765,4324),(4766,4325),(4767,4326),(4768,4328),(4769,4329),(4770,4330),(4771,4331),(4772,4332),(4773,4333),(4774,4334),(4776,4335),(4777,4336),(4778,4338),(4779,4339),(4780,4340),(4781,4341),(4782,4342),(4783,4343),(4786,4344),(4788,4347),(4790,4348),(4791,4349),(4792,4350),(4793,4351),(4794,4352),(4795,4353),(4796,4354),(4799,4355),(4800,4356),(4801,4357),(4802,4358),(4803,4359),(4804,4360),(4805,4361),(4806,4362),(4807,4363),(4808,4364),(4809,4365),(4810,4366),(4811,4367),(4813,4368),(4817,4369),(4818,4370),(4819,4371),(4820,4372),(4821,4373),(4822,4374),(4823,4375),(4824,4376),(4825,4377),(4829,4379),(4830,4380),(4831,4381),(4832,4382),(4833,4383),(4834,4384),(4836,4385),(4841,4386),(4844,4388),(4850,4389),(4852,4390),(4853,4392),(4854,4393),(4858,4394),(4859,4395),(4864,4396),(4868,4397),(4871,4399),(4876,4400),(4877,4402),(4878,4403),(4879,4404),(4880,4405),(4881,4406),(4882,4407),(4883,4408),(4885,4409),(4886,4410),(4887,4413),(4888,4414),(4889,4415),(4890,4416),(4891,4417),(4892,4418),(4895,4419),(4897,4422),(4899,4423),(4900,4424),(4901,4425),(4902,4426),(4903,4427),(4904,4428),(4905,4429),(4908,4430),(4909,4431),(4910,4432),(4911,4433),(4912,4434),(4913,4435),(4914,4436),(4915,4437),(4916,4438),(4917,4439),(4918,4440),(4919,4441),(4920,4442),(4923,4443),(4924,4444),(4931,4446),(4934,4447),(4935,4448),(4944,4451),(4947,4452),(4948,4453),(4956,4455),(4958,4457),(4959,4458),(4960,4459),(4961,4460),(4963,4461),(4966,4462),(4969,4464),(4973,4465),(4975,4466),(4977,4469),(4978,4470),(4981,4471),(4982,4472),(4983,4473),(4984,4476),(4985,4477),(4986,4478),(4987,4479),(4988,4480),(4989,4481),(4990,4482),(4992,4483),(4993,4484),(4994,4486),(4995,4487),(4996,4488),(4997,4489),(4998,4490),(4999,4491),(5002,4492),(5004,4495),(5006,4496),(5007,4497),(5008,4498),(5009,4499),(5010,4500),(5011,4501),(5012,4502),(5015,4503),(5016,4504),(5017,4505),(5018,4506),(5019,4507),(5020,4508),(5021,4509),(5022,4510),(5023,4511),(5024,4512),(5025,4513),(5026,4514),(5027,4515),(5028,4516),(5029,4517),(5030,4518),(5031,4521),(5032,4522),(5033,4523),(5034,4524),(5035,4525),(5037,4527),(5038,4529),(5040,4530),(5042,4531),(5045,4532),(5046,4533),(5047,4534),(5048,4535),(5049,4536),(5051,4538),(5052,4540),(5053,4541),(5054,4542),(5055,4543),(5056,4544),(5057,4545),(5058,4546),(5062,4548),(5063,4549),(5064,4550),(5065,4551),(5066,4552),(5067,4553),(5070,4554),(5073,4555),(5075,4558),(5077,4559),(5078,4560),(5079,4561),(5080,4562),(5081,4563),(5082,4564),(5083,4565),(5086,4566),(5087,4567),(5088,4568),(5089,4569),(5090,4570),(5091,4571),(5092,4572),(5093,4573),(5094,4574),(5095,4575),(5096,4576),(5097,4577),(5098,4578),(5099,4579),(5100,4580),(5101,4581),(5102,4584),(5103,4585),(5104,4586),(5105,4587),(5106,4588),(5108,4590),(5109,4592),(5112,4593),(5113,4594),(5114,4595),(5115,4596),(5116,4597),(5118,4599),(5119,4601),(5120,4602),(5121,4603),(5122,4604),(5123,4605),(5124,4606),(5125,4607),(5129,4609),(5130,4610),(5131,4611),(5132,4612),(5133,4613),(5134,4614),(5137,4615),(5140,4616),(5142,4619),(5144,4620),(5145,4621),(5146,4622),(5147,4623),(5148,4624),(5149,4625),(5150,4626),(5153,4627),(5154,4628),(5155,4629),(5156,4630),(5157,4631),(5158,4632),(5159,4633),(5162,4634),(5163,4635),(5164,4636),(5165,4637),(5168,4638),(5169,4639),(5170,4640),(5173,4641),(5174,4642),(5175,4643),(5176,4644),(5177,4645),(5178,4646),(5179,4647),(5180,4648),(5181,4649),(5182,4650),(5184,4651),(5185,4653),(5186,4654),(5187,4655),(5188,4656),(5189,4657),(5190,4658),(5193,4659),(5195,4662),(5197,4663),(5198,4664),(5199,4665),(5200,4666),(5201,4667),(5202,4668),(5203,4669),(5206,4670),(5207,4671),(5208,4672),(5209,4673),(5210,4674),(5211,4675),(5212,4676),(5213,4677),(5214,4678),(5215,4679),(5216,4680),(5219,4681),(5220,4682),(5221,4683),(5224,4684),(5225,4685),(5226,4686),(5227,4687),(5228,4688),(5229,4689),(5230,4690),(5231,4691),(5232,4692),(5233,4693),(5235,4694),(5236,4696),(5237,4697),(5238,4698),(5239,4699),(5240,4700),(5241,4701),(5244,4702),(5246,4705),(5248,4706),(5249,4707),(5250,4708),(5251,4709),(5252,4710),(5253,4711),(5254,4712),(5257,4713),(5258,4714),(5259,4715),(5260,4716),(5261,4717),(5262,4718),(5263,4719),(5264,4720),(5265,4721),(5266,4722),(5267,4723),(5270,4724),(5271,4725),(5272,4726),(5275,4727),(5276,4728),(5277,4729),(5278,4730),(5279,4731),(5280,4732),(5281,4733),(5282,4734),(5283,4735),(5284,4736),(5286,4737),(5287,4739),(5288,4740),(5289,4741),(5290,4742),(5291,4743),(5292,4744),(5295,4745),(5297,4748),(5299,4749),(5300,4750),(5301,4751),(5302,4752),(5303,4753),(5304,4754),(5305,4755),(5308,4756),(5309,4757),(5310,4758),(5311,4759),(5312,4760),(5313,4761),(5314,4762),(5315,4763),(5316,4764),(5317,4765),(5318,4766),(5319,4767),(5320,4768),(5321,4769),(5322,4770),(5323,4771),(5324,4772),(5325,4773),(5326,4774),(5330,4775),(5331,4777),(5332,4778),(5333,4779),(5334,4780),(5335,4781),(5336,4782),(5339,4783),(5341,4786),(5343,4787),(5344,4788),(5345,4789),(5346,4790),(5347,4791),(5348,4792),(5349,4793),(5352,4794),(5353,4795),(5354,4796),(5355,4797),(5356,4798),(5357,4799),(5358,4800),(5359,4801),(5360,4802),(5361,4803),(5362,4804),(5363,4805),(5364,4806),(5365,4807),(5366,4808),(5367,4809),(5368,4810),(5369,4811),(5370,4812),(5374,4813),(5375,4815),(5376,4816),(5377,4817),(5378,4818),(5379,4819),(5380,4820),(5383,4821),(5385,4824),(5387,4825),(5388,4826),(5389,4827),(5390,4828),(5391,4829),(5392,4830),(5393,4831),(5396,4832),(5397,4833),(5398,4834),(5399,4835),(5400,4836),(5401,4837),(5402,4838),(5403,4839),(5404,4840),(5405,4841),(5406,4842),(5407,4843),(5408,4844),(5409,4845),(5410,4846),(5411,4847),(5412,4848),(5413,4849),(5414,4850),(5415,4851),(5418,4852),(5419,4853),(5420,4854),(5421,4855),(5422,4856),(5425,4857),(5426,4858),(5427,4859),(5428,4860),(5429,4861),(5430,4862),(5431,4863),(5432,4864),(5433,4865),(5434,4866),(5435,4867),(5436,4869),(5437,4870),(5438,4871),(5439,4872),(5440,4873),(5441,4874),(5444,4875),(5446,4878),(5448,4879),(5449,4880),(5450,4881),(5451,4882),(5452,4883),(5453,4884),(5454,4885),(5455,4886),(5456,4887),(5457,4888),(5458,4889),(5459,4890),(5461,4891),(5464,4892),(5465,4893),(5466,4895),(5467,4896),(5468,4897),(5469,4898),(5470,4899),(5471,4900),(5472,4903),(5474,4905),(5475,4907),(5476,4908),(5477,4909),(5478,4910),(5479,4911),(5480,4912),(5481,4913),(5482,4914),(5484,4915),(5485,4916),(5486,4918),(5487,4919),(5488,4921),(5489,4922),(5490,4923),(5491,4924),(5492,4927),(5493,4928),(5494,4929),(5495,4930),(5496,4931),(5497,4932),(5498,4933),(5499,4934),(5500,4935),(5501,4937),(5503,4938),(5504,4939),(5505,4940),(5508,4941),(5509,4942),(5510,4943),(5511,4944),(5512,4945),(5513,4946),(5514,4947),(5515,4948),(5516,4949),(5517,4950),(5518,4951),(5519,4952),(5520,4953),(5521,4954),(5522,4955),(5524,4956),(5525,4957),(5526,4958),(5529,4959),(5532,4960),(5534,4961),(5535,4962),(5538,4963),(5541,4964),(5543,4965),(5544,4966),(5547,4967),(5550,4968),(5552,4969),(5553,4970),(5556,4971),(5562,4972),(5564,4973),(5565,4974),(5571,4975),(5572,4976),(5573,4977),(5575,4978),(5581,4980),(5585,4982),(5586,4983),(5587,4984),(5589,4985),(5595,4987),(5599,4989),(5600,4990),(5603,4991),(5604,4992),(5608,4994),(5611,4996),(5613,4998),(5614,4999),(5615,5000),(5616,5001),(5617,5002),(5618,5003),(5619,5004),(5620,5005),(5622,5006),(5623,5007),(5624,5008),(5625,5009),(5627,5011),(5628,5013),(5629,5014),(5632,5015),(5635,5016),(5637,5017),(5638,5018),(5641,5019),(5644,5020),(5646,5021),(5647,5022),(5650,5023),(5653,5024),(5655,5025),(5656,5026),(5659,5027),(5665,5028),(5667,5029),(5668,5030),(5674,5031),(5675,5032),(5676,5033),(5678,5034),(5684,5036),(5687,5038),(5688,5039),(5689,5040),(5698,5041),(5699,5042),(5703,5043),(5704,5044),(5708,5045),(5712,5046),(5714,5048),(5717,5050),(5718,5051),(5721,5052),(5722,5053),(5730,5054),(5734,5056),(5742,5057),(5745,5059),(5746,5061),(5747,5062),(5748,5063),(5749,5064),(5750,5065),(5751,5066),(5752,5067),(5754,5068),(5755,5069),(5756,5073),(5757,5074),(5758,5075),(5759,5076),(5760,5077),(5761,5078),(5763,5079),(5765,5080),(5766,5082),(5767,5083),(5768,5084),(5769,5085),(5770,5086),(5771,5087),(5772,5088),(5773,5089),(5774,5090),(5775,5091),(5777,5092),(5780,5093),(5781,5094),(5782,5095),(5785,5096),(5786,5098),(5787,5099),(5788,5100),(5789,5101),(5791,5102),(5792,5103),(5794,5104),(5795,5107),(5797,5109),(5798,5111),(5799,5112),(5800,5113),(5801,5114),(5802,5115),(5803,5116),(5804,5117),(5805,5118),(5807,5119),(5808,5120),(5809,5125),(5810,5127),(5812,5130),(5813,5131),(5815,5135),(5817,5136),(5818,5137),(5819,5138),(5820,5139),(5821,5140),(5822,5141),(5823,5142),(5824,5143),(5825,5144),(5826,5145),(5827,5146),(5829,5147),(5832,5148),(5837,5149),(5838,5150),(5839,5151),(5840,5154),(5842,5156),(5843,5158),(5844,5160),(5845,5161),(5846,5163),(5847,5164),(5848,5165),(5849,5166),(5850,5169),(5851,5170),(5852,5171),(5853,5172),(5854,5173),(5855,5174),(5856,5175),(5857,5176),(5858,5177),(5859,5178),(5860,5179),(5861,5180),(5863,5181),(5864,5182),(5865,5183),(5866,5184),(5868,5185),(5871,5186),(5872,5187),(5873,5188),(5874,5189),(5877,5190),(5878,5191),(5879,5192),(5881,5193),(5884,5194),(5885,5195),(5888,5196),(5890,5198),(5893,5199),(5894,5201),(5895,5206),(5896,5207),(5897,5208),(5898,5209),(5899,5210),(5900,5211),(5901,5212),(5902,5213),(5903,5214),(5904,5216),(5906,5217),(5909,5218),(5910,5219),(5911,5220),(5913,5221),(5914,5222),(5915,5223),(5916,5224),(5917,5225),(5918,5226),(5919,5227),(5920,5228),(5921,5229),(5926,5230),(5927,5231),(5930,5233),(5932,5236),(5933,5237),(5947,5238),(5965,5239),(5980,5240),(5982,5242),(5983,5243),(5997,5244),(6015,5245),(6030,5246),(6032,5248),(6033,5249),(6047,5250),(6065,5251),(6080,5252),(6082,5254),(6083,5255),(6090,5256),(6096,5257),(6101,5259),(6102,5260),(6109,5262),(6110,5263),(6120,5264),(6134,5265),(6149,5266),(6151,5268),(6152,5269),(6162,5270),(6177,5271),(6179,5273),(6180,5274),(6182,5276),(6183,5277),(6197,5278),(6216,5279),(6219,5282),(6233,5283),(6252,5284),(6254,5286),(6255,5290),(6256,5291),(6257,5292),(6258,5293),(6259,5294),(6261,5295),(6263,5296),(6264,5298),(6265,5299),(6266,5300),(6267,5301),(6268,5302),(6269,5303),(6270,5304),(6271,5305),(6272,5306),(6274,5307),(6277,5308),(6278,5309),(6279,5312),(6280,5313),(6281,5314),(6282,5315),(6283,5316),(6284,5317),(6285,5318),(6288,5319),(6289,5320),(6290,5321),(6291,5323),(6292,5324),(6293,5325),(6294,5326),(6295,5327),(6296,5328),(6297,5329),(6298,5330),(6299,5331),(6300,5332),(6301,5333),(6302,5334),(6304,5336),(6305,5337),(6306,5338),(6307,5339),(6308,5340),(6310,5343),(6311,5345),(6312,5346),(6315,5347),(6316,5348),(6317,5353),(6318,5356),(6319,5357),(6321,5363),(6322,5364),(6323,5365),(6324,5366),(6325,5367),(6326,5368),(6327,5370),(6329,5371),(6330,5372),(6331,5373),(6333,5376),(6334,5377),(6337,5378),(6340,5379),(6343,5380),(6346,5381),(6348,5384),(6349,5385),(6350,5386),(6351,5387),(6353,5388),(6354,5389),(6356,5390),(6358,5392),(6360,5395),(6361,5396),(6362,5397),(6363,5398),(6365,5399),(6366,5400),(6367,5402),(6369,5405),(6370,5406),(6371,5407),(6372,5408),(6374,5409),(6375,5410),(6376,5412),(6378,5415),(6379,5416),(6380,5417),(6381,5418),(6383,5419),(6384,5420),(6386,5421),(6389,5422),(6390,5424),(6392,5428),(6394,5429),(6395,5430),(6396,5431),(6397,5432),(6398,5433),(6403,5434),(6405,5435),(6406,5436),(6407,5437),(6408,5438),(6409,5439),(6410,5440),(6411,5441),(6412,5442),(6413,5444),(6414,5445),(6415,5446),(6416,5447),(6417,5448),(6418,5449),(6419,5450),(6420,5451),(6423,5452),(6424,5453),(6425,5454),(6426,5455),(6427,5456),(6429,5458),(6430,5460),(6431,5461),(6432,5462),(6433,5463),(6434,5464),(6435,5465),(6437,5466),(6440,5467),(6441,5468),(6442,5469),(6443,5470),(6444,5471),(6446,5472),(6447,5473),(6448,5474),(6449,5475),(6450,5476),(6452,5478),(6453,5480),(6455,5482),(6456,5483),(6457,5484),(6458,5485),(6459,5486),(6460,5487),(6462,5489),(6463,5491),(6464,5493),(6465,5494),(6466,5495),(6467,5496),(6468,5497),(6470,5498),(6473,5499),(6474,5500),(6475,5501),(6476,5502),(6477,5503),(6478,5504),(6479,5505),(6480,5506),(6481,5507),(6482,5508),(6483,5509),(6485,5511),(6486,5512),(6487,5513),(6489,5516),(6490,5517),(6491,5519),(6492,5520),(6495,5521),(6496,5523),(6498,5526),(6500,5527),(6501,5528),(6502,5529),(6503,5530),(6504,5531),(6505,5532),(6508,5533),(6511,5534),(6512,5535),(6513,5537),(6514,5538),(6515,5539),(6516,5540),(6517,5542),(6518,5543),(6519,5544),(6521,5547),(6522,5548),(6524,5549),(6526,5550),(6527,5551),(6528,5552),(6529,5553),(6530,5554),(6532,5555),(6534,5556),(6536,5557),(6537,5559),(6539,5562),(6540,5563),(6541,5564),(6542,5565),(6543,5566),(6544,5567),(6546,5568),(6548,5569),(6549,5571),(6550,5573),(6552,5574),(6553,5575),(6554,5576),(6555,5577),(6556,5578),(6558,5579),(6560,5580),(6562,5581),(6564,5582),(6565,5584),(6567,5587),(6568,5588),(6569,5589),(6570,5590),(6571,5591),(6572,5592),(6573,5593),(6574,5594),(6575,5595),(6576,5596),(6578,5597),(6579,5598),(6580,5599),(6581,5601),(6582,5602),(6583,5603),(6584,5605),(6585,5606),(6586,5607),(6587,5608),(6589,5609),(6590,5610),(6591,5611),(6593,5614),(6594,5615),(6595,5616),(6596,5618),(6597,5619),(6598,5621),(6600,5624),(6601,5625),(6602,5626),(6603,5627),(6604,5628),(6605,5629),(6606,5630),(6607,5631),(6613,5632),(6619,5633),(6623,5634),(6624,5635),(6625,5636),(6626,5637),(6627,5638),(6628,5640),(6629,5641),(6630,5642),(6631,5644),(6632,5645),(6633,5646),(6634,5647),(6635,5648),(6636,5650),(6637,5651),(6638,5652),(6639,5653),(6640,5654),(6641,5655),(6642,5656),(6645,5657),(6648,5658),(6649,5660),(6651,5662),(6652,5664),(6655,5666),(6656,5668),(6658,5671),(6659,5672),(6660,5673),(6661,5674),(6662,5675),(6663,5676),(6664,5677),(6665,5678),(6667,5680),(6669,5684),(6671,5685),(6672,5686),(6673,5687),(6676,5688),(6679,5689),(6680,5691),(6681,5692),(6682,5693),(6683,5694),(6684,5695),(6685,5696),(6686,5697),(6687,5698),(6688,5699),(6689,5700),(6691,5701),(6692,5702),(6693,5703),(6694,5704),(6695,5705),(6696,5706),(6697,5707),(6698,5708),(6699,5709),(6700,5710),(6701,5711),(6702,5712),(6703,5713),(6704,5714),(6705,5715),(6706,5716),(6707,5717),(6708,5718),(6710,5719),(6711,5720),(6712,5721),(6713,5722),(6715,5724),(6716,5725),(6718,5726),(6719,5727),(6720,5728),(6721,5729),(6722,5732),(6723,5735),(6724,5736),(6725,5737),(6726,5738),(6727,5739),(6728,5740),(6729,5741),(6730,5742),(6731,5743),(6732,5744),(6734,5745),(6735,5746),(6736,5747),(6738,5748),(6739,5749),(6740,5750),(6741,5751),(6742,5752),(6743,5753),(6744,5754),(6745,5757),(6746,5758),(6747,5759),(6748,5760),(6749,5761),(6750,5764),(6751,5765),(6752,5766),(6753,5767),(6754,5768),(6757,5769),(6758,5770),(6759,5771),(6760,5772),(6761,5773),(6764,5775),(6766,5777),(6768,5778),(6769,5779),(6773,5780),(6776,5781),(6777,5782),(6780,5783),(6785,5784),(6786,5786),(6790,5787),(6794,5788),(6798,5789),(6801,5790),(6802,5791),(6805,5792),(6810,5793),(6811,5795),(6815,5796),(6816,5797),(6817,5798),(6818,5799),(6822,5800),(6823,5801),(6824,5802),(6826,5803),(6827,5804),(6828,5805),(6832,5806),(6833,5807),(6834,5808),(6838,5809),(6842,5810),(6847,5811),(6849,5812),(6850,5814),(6854,5815),(6855,5816),(6856,5817),(6858,5818),(6860,5819),(6861,5820),(6863,5821),(6865,5824),(6866,5825),(6868,5826),(6869,5827),(6870,5828),(6871,5829),(6872,5830),(6873,5831),(6874,5832),(6877,5833),(6879,5835),(6882,5836),(6883,5837),(6884,5838),(6887,5839),(6888,5841),(6890,5842),(6891,5843),(6893,5844),(6894,5845),(6895,5846),(6896,5847),(6897,5848),(6898,5849),(6899,5850),(6900,5851),(6901,5853),(6902,5855),(6903,5856),(6904,5857),(6905,5858),(6906,5859),(6907,5860),(6908,5861),(6909,5862),(6910,5863),(6912,5865),(6913,5868),(6914,5869),(6915,5870),(6916,5871),(6917,5872),(6918,5873),(6919,5874),(6920,5876),(6921,5879),(6922,5880),(6923,5881),(6925,5883),(6926,5884),(6927,5885),(6928,5886),(6931,5887),(6932,5889),(6933,5892),(6934,5893),(6935,5894),(6936,5895),(6937,5896),(6938,5897),(6940,5898),(6942,5899),(6943,5901),(6944,5903),(6945,5904),(6946,5905),(6947,5906),(6948,5907),(6949,5908),(6953,5909),(6954,5910),(6956,5911),(6957,5912),(6958,5913),(6962,5914),(6963,5915),(6964,5916),(6968,5917),(6969,5918),(6970,5919),(6972,5920),(6973,5922),(6974,5923),(6975,5924),(6976,5925),(6977,5926),(6978,5927),(6979,5928),(6980,5929),(6981,5930),(6982,5931),(6983,5932),(6984,5933),(6985,5934),(6986,5935),(6987,5936),(6988,5937),(6991,5938),(6993,5940),(6994,5941),(6996,5942),(6997,5943),(6998,5944),(6999,5945),(7000,5946),(7001,5947),(7002,5948),(7003,5949),(7004,5950),(7005,5951),(7006,5952),(7007,5953),(7010,5954),(7013,5956),(7015,5958),(7016,5959),(7018,5960),(7019,5961),(7020,5962),(7021,5963),(7022,5964),(7023,5966),(7024,5967),(7025,5968),(7026,5969),(7027,5970),(7028,5971),(7029,5972),(7030,5973),(7031,5974),(7032,5975),(7034,5977),(7035,5978),(7036,5979),(7037,5980),(7038,5981),(7039,5982),(7042,5983),(7045,5985),(7047,5987),(7048,5988),(7050,5989),(7051,5990),(7052,5991),(7053,5992),(7054,5993),(7055,5994),(7056,5996),(7057,5997),(7058,5998),(7059,6001),(7060,6002),(7061,6003),(7062,6004),(7063,6005),(7064,6006),(7065,6007),(7068,6009),(7069,6010),(7071,6011),(7074,6012),(7075,6013),(7076,6014),(7077,6017),(7079,6019),(7080,6021),(7081,6023),(7082,6024),(7083,6027),(7084,6028),(7085,6029),(7086,6030),(7087,6031),(7088,6032),(7090,6033),(7091,6036),(7092,6037),(7093,6038),(7094,6039),(7095,6040),(7096,6041),(7098,6042),(7099,6045),(7100,6046),(7101,6047),(7102,6048),(7103,6049),(7104,6050),(7106,6054),(7107,6055),(7108,6056),(7109,6057),(7110,6058),(7111,6059),(7112,6060),(7113,6061),(7115,6062),(7116,6064),(7117,6065),(7118,6066),(7119,6067),(7120,6068),(7122,6070),(7123,6072),(7124,6074),(7125,6076),(7128,6079),(7130,6080),(7131,6081),(7132,6082),(7133,6083),(7134,6084),(7135,6085),(7137,6086),(7139,6087),(7141,6088),(7142,6090),(7143,6091),(7144,6092),(7145,6093),(7146,6094),(7147,6095),(7148,6096),(7149,6098),(7150,6099),(7151,6100),(7156,6101),(7158,6102),(7159,6103),(7160,6105),(7161,6106),(7162,6107),(7163,6108),(7164,6109),(7165,6110),(7166,6111),(7167,6112),(7168,6113),(7169,6114),(7171,6115),(7172,6116),(7177,6117),(7178,6118),(7179,6119),(7180,6120),(7181,6121),(7182,6122),(7183,6124),(7184,6125),(7185,6126),(7186,6127),(7187,6128),(7188,6130),(7191,6131),(7192,6134),(7193,6137),(7194,6138),(7195,6139),(7196,6140),(7197,6141),(7198,6142),(7199,6143),(7200,6144),(7201,6145),(7202,6146),(7203,6147),(7204,6148),(7205,6149),(7208,6150),(7210,6152),(7211,6154),(7212,6155),(7213,6156),(7214,6157),(7215,6160),(7216,6161),(7217,6162),(7218,6163),(7219,6164),(7221,6165),(7223,6166),(7224,6167),(7225,6168),(7226,6169),(7227,6170),(7228,6171),(7231,6172),(7234,6173),(7235,6174),(7236,6175),(7237,6176),(7240,6177),(7243,6178),(7244,6179),(7245,6181),(7246,6182),(7247,6183),(7248,6184),(7253,6185),(7254,6186),(7255,6187),(7257,6188),(7258,6190),(7259,6191),(7260,6192),(7261,6193),(7262,6194),(7263,6195),(7264,6196),(7265,6197),(7266,6198),(7267,6199),(7268,6200),(7269,6201),(7270,6203),(7271,6204),(7272,6205),(7273,6206),(7274,6207),(7275,6208),(7276,6209),(7277,6210),(7278,6212),(7279,6213),(7280,6214),(7281,6215),(7282,6216),(7283,6217),(7284,6218),(7285,6219),(7286,6221),(7287,6222),(7288,6223),(7289,6224),(7290,6225),(7291,6227),(7292,6228),(7293,6229),(7294,6230),(7295,6231),(7296,6234),(7297,6235),(7298,6236),(7299,6237),(7301,6239),(7304,6241),(7305,6242),(7306,6243),(7307,6244),(7308,6245),(7309,6246),(7310,6247),(7311,6248),(7313,6249),(7314,6250),(7315,6251),(7316,6252),(7317,6254),(7319,6255),(7320,6256),(7321,6257),(7322,6258),(7323,6259),(7324,6260),(7326,6261),(7327,6262),(7329,6263),(7330,6265),(7331,6266),(7332,6267),(7333,6268),(7334,6269),(7335,6270),(7336,6271),(7337,6272),(7338,6273),(7339,6274),(7340,6275),(7341,6276),(7342,6277),(7343,6278),(7344,6279),(7345,6280),(7347,6282),(7348,6283),(7349,6284),(7350,6285),(7351,6286),(7352,6287),(7353,6288),(7354,6289),(7355,6291),(7356,6293),(7357,6295),(7358,6296),(7359,6297),(7360,6298),(7361,6299),(7362,6300),(7363,6301),(7364,6302),(7365,6303),(7366,6304),(7367,6305),(7368,6306),(7369,6307),(7370,6308),(7373,6310),(7375,6313),(7376,6316),(7377,6317),(7378,6318),(7379,6319),(7380,6320),(7381,6321),(7382,6322),(7385,6323),(7388,6325),(7389,6326),(7390,6327),(7391,6328),(7393,6329),(7394,6330),(7395,6331),(7397,6332),(7398,6334),(7399,6335),(7400,6336),(7402,6337),(7404,6340),(7405,6341),(7406,6342),(7407,6343),(7408,6344),(7409,6345),(7410,6347),(7411,6348),(7412,6349),(7415,6350),(7417,6351),(7418,6352),(7419,6353),(7420,6354),(7421,6355),(7422,6356),(7423,6357),(7424,6358),(7425,6359),(7426,6361),(7427,6362),(7428,6363),(7429,6364),(7430,6365),(7431,6366),(7432,6367),(7433,6368),(7434,6369),(7435,6370),(7438,6371),(7439,6372),(7440,6373),(7441,6374),(7442,6375),(7443,6376),(7444,6377),(7445,6378),(7446,6379),(7447,6380),(7448,6381),(7449,6382),(7451,6384),(7452,6385),(7453,6386),(7454,6387),(7455,6388),(7456,6389),(7457,6390),(7458,6391),(7459,6392),(7460,6393),(7461,6395),(7462,6396),(7463,6397),(7464,6398),(7465,6399),(7466,6400),(7467,6401),(7468,6402),(7469,6403),(7470,6404),(7471,6405),(7474,6406),(7475,6407),(7478,6409),(7479,6410),(7480,6411),(7481,6412),(7482,6413),(7484,6415),(7485,6417),(7487,6425),(7488,6426),(7489,6427),(7490,6428),(7491,6429),(7492,6430),(7493,6431),(7494,6432),(7495,6433),(7496,6434),(7497,6435),(7498,6436),(7499,6437),(7500,6438),(7501,6439),(7502,6441),(7503,6442),(7504,6444),(7505,6445),(7506,6447),(7507,6448),(7508,6449),(7510,6451),(7511,6454),(7512,6455),(7513,6456),(7514,6457),(7515,6458),(7516,6459),(7517,6460),(7518,6461),(7519,6462),(7520,6463),(7521,6464),(7522,6465),(7523,6466),(7524,6467),(7525,6468),(7526,6469),(7527,6471),(7528,6472),(7529,6473),(7530,6474),(7531,6476),(7532,6477),(7533,6478),(7534,6479),(7536,6481),(7537,6482),(7538,6483),(7539,6484),(7540,6487),(7541,6488),(7542,6489),(7543,6490),(7544,6492),(7545,6493),(7546,6494),(7547,6495),(7548,6496),(7549,6497),(7550,6498),(7551,6499),(7552,6500),(7553,6501),(7554,6502),(7555,6503),(7556,6504),(7557,6506),(7558,6508),(7559,6509),(7560,6510),(7561,6511),(7562,6512),(7563,6513),(7564,6514),(7565,6515),(7566,6516),(7567,6518),(7568,6519),(7569,6521),(7570,6522),(7571,6524),(7572,6525),(7573,6526),(7574,6527),(7575,6529),(7576,6530),(7577,6531),(7578,6532),(7579,6533),(7580,6534),(7581,6535),(7582,6536),(7583,6537),(7584,6539),(7585,6540),(7586,6541),(7587,6542),(7588,6543),(7589,6544),(7590,6545),(7591,6546),(7592,6547),(7593,6548),(7594,6549),(7595,6550),(7596,6551),(7597,6552),(7598,6553),(7599,6554),(7600,6555),(7601,6556),(7602,6557),(7603,6558),(7604,6559),(7605,6560),(7606,6561),(7607,6562),(7608,6563),(7609,6564),(7610,6565),(7611,6566),(7612,6567),(7613,6568),(7614,6570),(7615,6571),(7616,6572),(7617,6573),(7618,6574),(7619,6576),(7620,6577),(7621,6578),(7622,6579),(7623,6580),(7624,6582),(7625,6583),(7626,6584),(7627,6585),(7628,6587),(7629,6588),(7630,6590),(7631,6591),(7632,6592),(7633,6593),(7634,6595),(7635,6597),(7636,6598),(7637,6600),(7638,6601),(7639,6603),(7640,6604),(7641,6605),(7642,6606),(7643,6608),(7644,6609),(7645,6610),(7646,6612),(7647,6613),(7648,6614),(7649,6615),(7650,6617),(7651,6618),(7652,6619),(7653,6621),(7654,6622),(7655,6623),(7656,6624),(7657,6626),(7658,6627),(7659,6628),(7660,6630),(7661,6631),(7662,6632),(7663,6633),(7664,6635),(7665,6636),(7666,6637),(7667,6639),(7668,6640),(7669,6641),(7670,6642),(7671,6644),(7672,6645),(7673,6646),(7674,6648),(7675,6649),(7676,6650),(7677,6651),(7678,6653),(7679,6654),(7680,6655),(7681,6657),(7682,6658),(7683,6659),(7684,6660),(7685,6662),(7686,6663),(7687,6664),(7688,6666),(7689,6667),(7690,6668),(7691,6669),(7692,6671),(7693,6672),(7694,6673),(7695,6675),(7696,6676),(7697,6678),(7698,6679),(7699,6680),(7700,6681),(7701,6683),(7702,6684),(7703,6685),(7704,6686),(7705,6687),(7706,6688),(7707,6689),(7708,6691),(7709,6692),(7710,6694),(7711,6695),(7712,6696),(7713,6697),(7714,6698),(7715,6699),(7716,6700),(7717,6701),(7718,6702),(7719,6703),(7720,6704),(7721,6705),(7722,6706),(7723,6707),(7724,6708),(7725,6709),(7726,6710),(7727,6711),(7728,6712),(7729,6713),(7730,6715),(7731,6716),(7732,6717),(7733,6718),(7734,6719),(7735,6720),(7736,6721),(7737,6722),(7738,6723),(7740,6725),(7741,6726),(7742,6728),(7743,6729),(7744,6731),(7745,6732),(7746,6735),(7747,6736),(7748,6737),(7749,6738),(7750,6739),(7751,6740),(7752,6741),(7753,6742),(7754,6743),(7755,6744),(7756,6746),(7757,6747),(7758,6748),(7759,6749),(7760,6750),(7761,6751),(7762,6752),(7763,6753),(7764,6755),(7765,6756),(7766,6757),(7767,6758),(7768,6759),(7769,6760),(7770,6761),(7771,6762),(7772,6764),(7773,6765),(7774,6766),(7775,6767),(7776,6768),(7777,6769),(7778,6771),(7779,6772),(7780,6773),(7781,6774),(7782,6775),(7783,6776),(7784,6777),(7785,6778),(7786,6779),(7787,6780),(7788,6781),(7789,6782),(7790,6783),(7791,6784),(7792,6786),(7793,6787),(7794,6788),(7795,6789),(7796,6790),(7797,6791),(7798,6792),(7799,6793),(7800,6794),(7801,6795),(7802,6796),(7803,6798),(7804,6799),(7805,6800),(7806,6801),(7807,6802),(7808,6803),(7809,6804),(7810,6805),(7811,6806),(7812,6807),(7813,6809),(7814,6810),(7815,6811),(7816,6813),(7817,6814),(7818,6816),(7819,6817),(7820,6818),(7821,6820),(7822,6821),(7823,6822),(7824,6823),(7825,6824),(7826,6825),(7827,6826),(7828,6827),(7829,6828),(7830,6829),(7831,6830),(7832,6831),(7833,6832),(7834,6833),(7835,6834),(7836,6835),(7837,6837),(7838,6838),(7839,6839),(7840,6840),(7841,6841),(7842,6842),(7843,6844),(7844,6845),(7845,6846),(7846,6847),(7847,6848),(7848,6849),(7849,6850),(7850,6851),(7851,6852),(7852,6854),(7853,6855),(7854,6856),(7855,6857),(7856,6858),(7857,6859),(7858,6860),(7859,6861),(7860,6862),(7861,6863),(7862,6864),(7863,6865),(7864,6866),(7865,6867),(7866,6868),(7867,6869),(7868,6870),(7869,6871),(7870,6872),(7871,6873),(7872,6874),(7873,6875),(7874,6876),(7875,6877),(7876,6878),(7877,6879),(7878,6880),(7879,6881),(7880,6882),(7881,6883),(7882,6884),(7883,6885),(7884,6886),(7885,6887),(7886,6888),(7887,6889),(7888,6890),(7889,6891),(7890,6892),(7891,6893),(7892,6894),(7893,6895),(7894,6897),(7895,6898),(7896,6899),(7897,6900),(7898,6901),(7899,6902),(7900,6904),(7901,6905),(7902,6906),(7903,6907),(7904,6908),(7905,6909),(7906,6910),(7907,6911),(7908,6912),(7909,6913),(7910,6915),(7911,6916),(7912,6917),(7913,6918),(7914,6919),(7915,6921),(7916,6923),(7917,6924),(7918,6925),(7919,6926),(7920,6927),(7921,6928),(7922,6930),(7923,6931),(7924,6932),(7925,6933),(7926,6934),(7927,6935),(7928,6936),(7929,6937),(7930,6938),(7931,6939),(7932,6940),(7933,6941),(7934,6942),(7935,6943),(7936,6944),(7937,6945),(7938,6946),(7939,6947),(7940,6948),(7941,6949),(7942,6950),(7943,6951),(7944,6952),(7945,6953),(7946,6954),(7947,6955),(7948,6956),(7949,6957),(7950,6958),(7951,6959),(7952,6960),(7953,6961),(7954,6962),(7955,6963),(7956,6964),(7957,6965),(7958,6966),(7959,6967),(7960,6968),(7961,6969),(7962,6970),(7963,6971),(7964,6972),(7965,6973),(7966,6974),(7967,6975),(7968,6976),(7969,6977),(7970,6978),(7971,6979),(7972,6980),(7973,6981),(7974,6982),(7975,6983),(7977,6985),(7978,6986),(7980,6991),(7981,6992),(7982,6993),(7983,6994),(7984,6995),(7986,6997),(7987,6999),(7989,7002),(7990,7003),(7991,7004),(7993,7005),(7994,7006),(7995,7007),(7996,7008),(7999,7009),(8000,7010),(8001,7011),(8003,7012),(8005,7013),(8006,7014),(8007,7015),(8008,7016),(8011,7017),(8012,7019),(8014,7022),(8015,7024),(8017,7027),(8018,7028),(8019,7029),(8020,7030),(8021,7031),(8024,7032),(8025,7033),(8027,7037),(8028,7038),(8029,7039),(8032,7040),(8033,7041),(8034,7042),(8035,7043),(8038,7045),(8040,7047),(8041,7049),(8042,7050),(8043,7051),(8044,7052),(8045,7053),(8046,7054),(8047,7055),(8048,7056),(8049,7057),(8050,7058),(8051,7060),(8053,7065),(8054,7066),(8055,7067),(8056,7068),(8057,7069),(8058,7070),(8059,7071),(8060,7072),(8061,7073),(8062,7074),(8063,7075),(8064,7076),(8065,7077),(8066,7078),(8067,7079),(8068,7080),(8069,7081),(8070,7082),(8071,7083),(8072,7084),(8073,7085),(8074,7086),(8075,7087),(8076,7088),(8077,7089),(8078,7090),(8079,7091),(8080,7092),(8081,7093),(8082,7094),(8083,7095),(8084,7096),(8085,7097),(8086,7098),(8087,7099),(8088,7100),(8089,7101),(8090,7102),(8091,7103),(8092,7105),(8093,7106),(8094,7107),(8095,7108),(8096,7109),(8097,7110),(8098,7111),(8099,7113),(8101,7114),(8103,7115),(8106,7116),(8109,7117),(8113,7118),(8115,7119),(8117,7120),(8119,7122),(8120,7123),(8123,7124),(8124,7125),(8125,7126),(8126,7127),(8127,7128),(8128,7130),(8130,7131),(8132,7132),(8134,7133),(8136,7134),(8138,7135),(8140,7136),(8142,7137),(8144,7138),(8145,7139),(8146,7140),(8147,7142),(8148,7143),(8149,7145),(8150,7146),(8151,7148),(8153,7149),(8155,7150),(8157,7151),(8159,7152),(8161,7153),(8163,7154),(8165,7155),(8167,7156),(8169,7157),(8171,7158),(8173,7159),(8175,7160),(8177,7161),(8179,7162),(8181,7163),(8183,7164),(8185,7165),(8187,7166),(8189,7167),(8190,7168),(8191,7170),(8193,7171),(8195,7172),(8197,7173),(8198,7174),(8199,7176),(8200,7177),(8201,7178),(8203,7179),(8204,7181),(8206,7182),(8208,7183),(8210,7184),(8212,7185),(8214,7186),(8216,7187),(8217,7188),(8218,7190),(8220,7191),(8222,7192),(8224,7193),(8226,7196),(8228,7197),(8229,7198),(8230,7199),(8231,7200),(8232,7201),(8233,7202),(8234,7203),(8235,7204),(8236,7205),(8237,7206),(8238,7207),(8239,7208),(8240,7209),(8241,7211),(8242,7212),(8243,7213),(8244,7214),(8245,7215),(8246,7216),(8247,7217),(8248,7218),(8249,7219),(8250,7220),(8252,7221),(8253,7223),(8254,7224),(8255,7227),(8256,7228),(8257,7229),(8258,7230),(8259,7231),(8260,7232),(8261,7233),(8262,7234),(8263,7235),(8264,7236),(8265,7237),(8266,7238),(8267,7239),(8268,7240),(8269,7241),(8270,7242),(8271,7243),(8272,7244),(8273,7245),(8274,7246),(8275,7247),(8276,7248),(8277,7249),(8278,7250),(8279,7251),(8280,7252),(8281,7253),(8282,7254),(8283,7255),(8284,7256),(8285,7257),(8286,7258),(8287,7259),(8288,7260),(8289,7261),(8290,7262),(8291,7263),(8292,7264),(8293,7265),(8294,7266),(8295,7267),(8296,7268),(8297,7269),(8298,7270),(8299,7271),(8300,7272),(8301,7273),(8302,7274),(8303,7275),(8304,7276),(8305,7277),(8306,7278),(8307,7279),(8308,7280),(8309,7281),(8310,7282),(8311,7283),(8312,7284),(8313,7285),(8314,7286),(8315,7287),(8316,7288),(8317,7289),(8318,7290),(8319,7291),(8320,7292),(8321,7293),(8322,7294),(8323,7295),(8324,7296),(8325,7297),(8326,7298),(8327,7299),(8328,7300),(8329,7301),(8330,7302),(8331,7303),(8332,7304),(8333,7305),(8334,7306),(8335,7307),(8336,7308),(8337,7309),(8338,7310),(8339,7311),(8340,7312),(8341,7313),(8342,7314),(8343,7315),(8344,7316),(8345,7317),(8346,7318),(8347,7319),(8348,7320),(8349,7321),(8350,7322),(8351,7323),(8352,7324),(8353,7325),(8354,7326),(8355,7327),(8356,7328),(8357,7329),(8358,7330),(8359,7331),(8360,7332),(8361,7333),(8362,7334),(8363,7335),(8364,7336),(8365,7337),(8366,7338),(8367,7339),(8368,7340),(8369,7341),(8370,7342),(8371,7343),(8372,7344),(8373,7345),(8374,7346),(8375,7347),(8376,7348),(8377,7349),(8378,7350),(8379,7351),(8380,7352),(8381,7353),(8382,7354),(8383,7355),(8384,7356),(8385,7357),(8386,7358),(8387,7359),(8388,7360),(8389,7363),(8390,7364),(8391,7365),(8392,7366),(8393,7368),(8394,7369),(8395,7370),(8396,7371),(8397,7372),(8398,7373),(8399,7374),(8400,7375),(8401,7376),(8404,7377),(8405,7378),(8406,7379),(8407,7380),(8410,7381),(8411,7382),(8412,7383),(8413,7384),(8414,7385),(8415,7386),(8416,7387),(8417,7388),(8418,7389),(8419,7390),(8420,7391),(8421,7392),(8422,7393),(8423,7394),(8424,7395),(8425,7396),(8426,7397),(8427,7398),(8428,7399),(8429,7400),(8430,7401),(8431,7402),(8432,7404),(8433,7405),(8434,7406),(8435,7408),(8436,7409),(8437,7410),(8438,7412),(8440,7414),(8441,7415),(8442,7417),(8443,7418),(8444,7419),(8445,7420),(8446,7421),(8447,7422),(8448,7423),(8449,7424),(8450,7425),(8451,7427),(8452,7428),(8453,7429),(8454,7431),(8455,7432),(8456,7433),(8457,7434),(8458,7436),(8459,7437),(8461,7438),(8462,7439),(8463,7440),(8464,7441),(8465,7442),(8467,7443),(8468,7444),(8470,7446),(8471,7447),(8472,7448),(8473,7449),(8474,7450),(8475,7451),(8477,7452),(8479,7453),(8480,7454),(8481,7455),(8482,7457),(8483,7458),(8484,7459),(8485,7460),(8486,7462),(8487,7463),(8488,7464),(8489,7465),(8490,7466),(8491,7467),(8492,7468),(8493,7469),(8495,7472),(8496,7473),(8497,7475),(8498,7476),(8500,7479),(8501,7480),(8503,7483),(8504,7485),(8505,7488),(8506,7489),(8507,7490),(8508,7491),(8509,7492),(8510,7494),(8511,7498),(8512,7499),(8513,7500),(8514,7501),(8516,7502),(8517,7503),(8518,7504),(8519,7505),(8521,7506),(8522,7507),(8523,7508),(8524,7509),(8526,7510),(8530,7512),(8533,7513),(8536,7514),(8538,7519),(8539,7520),(8540,7521),(8541,7522),(8542,7523),(8543,7524),(8544,7526),(8545,7527),(8546,7528),(8548,7529),(8551,7530),(8552,7532),(8554,7534),(8555,7535),(8556,7536),(8558,7537),(8561,7538),(8562,7541),(8563,7542),(8564,7543),(8565,7544),(8566,7547),(8567,7548),(8568,7549),(8569,7550),(8570,7551),(8571,7552),(8572,7553),(8573,7554),(8574,7555),(8575,7556),(8576,7557),(8577,7558),(8578,7559),(8579,7560),(8580,7561),(8586,7563),(8587,7564),(8589,7566),(8590,7567),(8591,7568),(8592,7569),(8593,7570),(8594,7572),(8595,7573),(8596,7574),(8597,7575),(8598,7577),(8599,7578),(8600,7580),(8601,7581),(8602,7584),(8603,7585),(8604,7586),(8605,7587),(8606,7588),(8607,7589),(8608,7590),(8609,7591),(8610,7593),(8611,7596),(8612,7597),(8613,7598),(8614,7599),(8615,7600),(8616,7601),(8618,7603),(8619,7604),(8620,7606),(8621,7607),(8622,7608),(8623,7609),(8624,7610),(8625,7611),(8626,7612),(8627,7613),(8628,7614),(8629,7615),(8631,7616),(8634,7617),(8635,7619),(8636,7621),(8637,7622),(8638,7623),(8639,7624),(8641,7625),(8644,7626),(8645,7628),(8646,7630),(8647,7631),(8649,7633),(8650,7634),(8651,7635),(8653,7636),(8655,7638),(8656,7639),(8659,7640),(8660,7642),(8661,7643),(8664,7644),(8665,7645),(8668,7646),(8669,7647),(8671,7651),(8672,7652),(8673,7653),(8674,7654),(8675,7655),(8677,7656),(8678,7657),(8679,7659),(8680,7662),(8681,7663),(8682,7664),(8683,7665),(8684,7666),(8685,7667),(8686,7668),(8688,7669),(8691,7670),(8692,7672),(8693,7674),(8694,7675),(8695,7676),(8696,7677),(8698,7678),(8701,7679),(8702,7681),(8703,7683),(8704,7686),(8705,7687),(8706,7688),(8708,7689),(8709,7693),(8716,7694),(8720,7695),(8727,7696),(8735,7697),(8742,7698),(8745,7699),(8751,7700),(8757,7701),(8760,7702),(8764,7703),(8773,7704),(8775,7705),(8780,7706),(8782,7707),(8786,7708),(8793,7709),(8798,7710),(8804,7711),(8806,7712)]
if __name__ == '__main__':
    _run_main(main, 2)
