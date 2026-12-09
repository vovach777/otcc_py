#!/usr/bin/env python3
import bisect as _bisect, os as _os, sys as _sys
_len,_int,_str_t,_bytes,_bytearray,_mv = len,int,str,bytes,bytearray,memoryview
_isinstance,_hasattr,_getattr,_id,_list,_sum = isinstance,hasattr,getattr,id,list,sum
_chr,_format,_open,_reversed,_frozenset = chr,format,open,reversed,frozenset
_BaseException,_SystemExit,_KeyboardInterrupt = BaseException,SystemExit,KeyboardInterrupt
_IndexError,_OverflowError,_RuntimeError,_OSError = IndexError,OverflowError,RuntimeError,OSError
_ZeroDivisionError,_ValueError,_BrokenPipeError,_Exception = ZeroDivisionError,ValueError,BrokenPipeError,Exception
_sys.setrecursionlimit(20000)
_I32 = 'i' if _mv(_bytearray(4)).cast('i').itemsize == 4 else 'l'
_U32 = 'I' if _mv(_bytearray(4)).cast('I').itemsize == 4 else 'L'
_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, _I32: 4, _U32: 4, 'q': 8, 'Q': 8}
stdout = 1
stderr = 2

_IN = b''
_INLEN = 0
_IPOS = 0
_OUT = _bytearray()
_LINEBUF = -1
_ARGV = [_mv(_bytearray(_os.fsencode(a) + b'\x00')).cast('b') for a in _sys.argv]

def _str(b):
    return _mv(b + b'\x00').cast('b')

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
            raise _IndexError('[ASan] negative out-of-bounds pointer read')
        return self.b[idx]
    def __setitem__(self, i, v):
        idx = self.o + i
        if idx < 0:
            raise _IndexError('[ASan] negative out-of-bounds pointer write')
        self.b[idx] = v

def _neg(p, i):
    if _isinstance(p, _Ptr):
        return i
    raise _IndexError('[ASan] negative out-of-bounds memory access')

def _rd(p, i):
    if i < 0 and not _isinstance(p, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer read')
    return p[i]

def _padd(p, k):
    if _isinstance(p, _Ptr):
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
    ent = _LIVE.get(_id(mv.obj))
    if ent is not None:
        ent[1].append(nmv)
    return nmv

def _cast(p, fmt):
    if _isinstance(p, _Ptr):
        mv = p.b
        bo = p.o * mv.itemsize
        nmv = _mv_cast(mv, fmt)
        return _Ptr(nmv, bo // nmv.itemsize)
    if _isinstance(p, _mv):
        return _mv_cast(p, fmt)
    return p

def _u32(v):
    return v & 4294967295

def _i32(v):
    return ((v & 4294967295) ^ 2147483648) - 2147483648

def _chk32(v):
    if v < -2147483648 or v > 2147483647:
        raise _OverflowError('signed integer overflow')
    return v

def _shl32(a, b):
    if b < 0 or b >= 32:
        raise _OverflowError('shift exponent out of range')
    if a < 0:
        raise _OverflowError('left shift of negative value')
    v = a << b
    if v < -2147483648 or v > 2147483647:
        raise _OverflowError('signed integer overflow')
    return v

def _shr32(a, b):
    if b < 0 or b >= 32:
        raise _OverflowError('shift exponent out of range')
    return a >> b

def _chks(x, n):
    m = 1 << (n - 1)
    if x < -m or x >= m:
        raise _OverflowError('signed integer overflow')
    return x

def _shls(a, b, n):
    if b < 0 or b >= n:
        raise _OverflowError('shift exponent out of range')
    if a < 0:
        raise _OverflowError('left shift of negative value')
    r = a << b
    if r >= (1 << (n - 1)):
        raise _OverflowError('signed integer overflow')
    return r

def _shrs(a, b, n):
    if b < 0 or b >= n:
        raise _OverflowError('shift exponent out of range')
    return a >> b

def _shlu(a, b, n):
    if b < 0 or b >= n:
        raise _OverflowError('shift exponent out of range')
    return (a << b) & ((1 << n) - 1)

def _shru(a, b, n):
    if b < 0 or b >= n:
        raise _OverflowError('shift exponent out of range')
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
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer write')
    a[i] = v
    return v

def _wr(a, i, v):
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer write')
    a[i] = v

def _wu(v, m):
    return v & m

def _ws(v, m, sb):
    return ((v & m) ^ sb) - sb

def _ainc(a, i, d):
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer access')
    old = a[i]
    a[i] = old + d
    return old

def _ainc_u(a, i, d, m):
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer access')
    old = a[i]
    a[i] = (old + d) & m
    return old

def _ainc_s(a, i, d, m, sb):
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer access')
    old = a[i]
    a[i] = ((old + d) & m ^ sb) - sb
    return old

def _ainc_t(a, i, d, n):
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer access')
    old = a[i]
    a[i] = _chks(old + d, n)
    return old

def _apre(a, i, d):
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer access')
    nv = a[i] + d
    a[i] = nv
    return nv

def _apre_u(a, i, d, m):
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer access')
    nv = (a[i] + d) & m
    a[i] = nv
    return nv

def _apre_s(a, i, d, m, sb):
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer access')
    nv = ((a[i] + d) & m ^ sb) - sb
    a[i] = nv
    return nv

def _apre_t(a, i, d, n):
    if i < 0 and not _isinstance(a, _Ptr):
        raise _IndexError('[ASan] negative out-of-bounds pointer access')
    nv = _chks(a[i] + d, n)
    a[i] = nv
    return nv

def _arr(n, fmt):
    return _mv(_bytearray(n * _FMTSZ[fmt])).cast(fmt)

def _slot(fmt, v=0):
    mv = _arr(1, fmt)
    mv[0] = v
    return mv

def _malloc(n, _ln=0):
    sz = (n + 3) & ~3 if n > 0 else 0
    buf = _bytearray(sz)
    mv = _mv(buf).cast(_I32)
    _LIVE[_id(buf)] = [buf, [mv], n if n > 0 else 0, _ln]
    return mv

def _calloc(n, sz, _ln=0):
    return _malloc(n * sz, _ln)

def _free(p, _ln=0):
    if p == 0 or p is None:
        return
    if _isinstance(p, _Ptr):
        if p.o != 0:
            raise _RuntimeError(f'[ASan] invalid free of interior pointer (offset {p.o}) at C line {_ln}')
        mv = p.b
    elif _isinstance(p, _mv):
        mv = p
    else:
        raise _RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')
    try:
        bid = _id(mv.obj)
    except _ValueError:
        raise _RuntimeError(f'[ASan] double free detected at C line {_ln}')
    ent = _LIVE.pop(bid, None)
    if ent is None:
        raise _RuntimeError(f'[ASan] double or invalid free detected at C line {_ln}')
    for v in ent[1]:
        v.release()

def _check_leaks():
    if not _LIVE or _os.environ.get('OTCC_LSAN') == '0':
        return
    items = _list(_LIVE.values())
    tot = _sum(e[2] for e in items)
    parts = [f'line {e[3]} ({e[2]} B)' for e in items[:16]]
    if _len(items) > 16:
        parts.append(f'... +{_len(items) - 16} more')
    _sys.stderr.write(f'[ASan/LSan] leaked {_len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\n')

def _bview(p):
    if _isinstance(p, _Ptr):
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
        db[do:do + n] = _bytes(sb[so:so + n])
        if dr: db.release()
        if sr: sb.release()
    return dst

def _memset(dst, c, n):
    if n > 0:
        db, do, dr = _bview(dst)
        db[do:do + n] = _bytes([c & 255]) * n
        if dr: db.release()
    return dst

def _getchar():
    global _IN, _INLEN, _IPOS
    if _IPOS >= _INLEN:
        if _LINEBUF == 1 and _OUT:
            _flush_out()
        b = _sys.stdin.buffer
        _IN = b.read1(65536) if _hasattr(b, 'read1') else b.read(65536)
        _INLEN = _len(_IN)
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
    bs = _bytearray()
    i = 0
    while p[i] != 0:
        bs.append(p[i] & 255)
        i += 1
    try:
        return _open(_bytes(bs), 'rb')
    except _OSError:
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
            _sys.stdout.buffer.write(_OUT)
            _sys.stdout.buffer.flush()
        except _BrokenPipeError:
            del _OUT[:]
            try:
                fd = _sys.stdout.fileno()
                dn = _os.open(_os.devnull, _os.O_WRONLY)
                _os.dup2(dn, fd)
                _os.close(dn)
            except _Exception:
                pass
            _sys.exit(141)
        del _OUT[:]

def _putchar(c):
    b = c & 255
    _OUT.append(b)
    if (_LINEBUF == 1 and b == 10) or _len(_OUT) >= 65536:
        _flush_out()
    return b

def _cstr(x):
    if _isinstance(x, _str_t):
        return x
    bs = _bytearray()
    i = 0
    while x[i] != 0:
        bs.append(x[i] & 255)
        i += 1
    return bs.decode('latin1')

def _fmt_c(fmt, args):
    if not _isinstance(fmt, _str_t):
        fmt = _cstr(fmt)
    ai = 0
    i = 0
    n = _len(fmt)
    out = []
    while i < n:
        if fmt[i] == '%' and i + 1 < n:
            c = fmt[i + 1]
            if c == '%':
                out.append('%')
                i += 2
                continue
            if c == 'd' or c == 'i':
                out.append(_str_t(_int(args[ai])))
                ai += 1
                i += 2
                continue
            if c == 'u':
                out.append(_str_t(_int(args[ai]) & 4294967295))
                ai += 1
                i += 2
                continue
            if c == 'x':
                out.append(_format(_int(args[ai]) & 4294967295, 'x'))
                ai += 1
                i += 2
                continue
            if c == 's':
                out.append(_cstr(args[ai]))
                ai += 1
                i += 2
                continue
            if c == 'c':
                out.append(_chr(_int(args[ai]) & 255))
                ai += 1
                i += 2
                continue
        out.append(fmt[i])
        i += 1
    return ''.join(out).encode('latin1')

def _printf(fmt, *args):
    data = _fmt_c(fmt, args)
    _OUT.extend(data)
    if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= 65536:
        _flush_out()
    return _len(data)

def _fprintf(stream, fmt, *args):
    data = _fmt_c(fmt, args)
    if stream == 2:
        _sys.stderr.buffer.write(data)
        _sys.stderr.buffer.flush()
    else:
        _OUT.extend(data)
        if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= 65536:
            _flush_out()
    return _len(data)

def _exit(code):
    _flush_out()
    if _int(code) == 0:
        _check_leaks()
    _sys.exit(_int(code))

def _link(mod, name, cfile, cline):
    ex = _getattr(mod, '_EXPORTS', None)
    if (ex is not None and name not in ex) or not _hasattr(mod, name):
        _sys.stderr.write(f"{cfile}:{cline}: link error: undefined reference to '{name}'\n")
        _sys.exit(1)
    return _getattr(mod, name)

def _run_main(fn, nparams):
    global _LINEBUF
    if _LINEBUF < 0:
        _LINEBUF = 1 if (_hasattr(_sys.stdout, 'isatty') and _sys.stdout.isatty()) else 0
    try:
        rc = fn(_len(_ARGV), _ARGV) if nparams == 2 else fn()
    except _BaseException as e:
        if _isinstance(e, _SystemExit):
            raise
        if _isinstance(e, _KeyboardInterrupt):
            if _LINEBUF == 1:
                _flush_out()
            _sys.exit(130)
        tb = e.__traceback__
        frames = []
        while tb is not None:
            frames.append((tb.tb_frame, tb.tb_lineno))
            tb = tb.tb_next
        cfile = '<unknown>'
        cline = 0
        cfunc = '<module>'
        for fr, ln in _reversed(frames):
            g = fr.f_globals
            if '_CFILE' in g and '_LMAP' in g and '_LBASE' in g and ln > g['_LBASE']:
                cfile = g['_CFILE']
                cfunc = fr.f_code.co_name
                lmap = g['_LMAP']
                rel = ln - g['_LBASE']
                if lmap:
                    idx = _bisect.bisect_right(lmap, (rel, 1000000000)) - 1
                    if idx >= 0:
                        cline = lmap[idx][1]
                break
        if _isinstance(e, _IndexError):
            msg = _str_t(e) if '[ASan]' in _str_t(e) else f'out-of-bounds memory access ({e})'
        elif _isinstance(e, _ValueError):
            if 'released' in _str_t(e).lower():
                msg = f'use-after-free ({e})'
            else:
                msg = f'value out of range for typed memory ({e})'
        elif _isinstance(e, _ZeroDivisionError):
            msg = 'integer division by zero'
        elif _isinstance(e, _OverflowError):
            msg = _str_t(e)
        else:
            msg = _str_t(e)
        _sys.stderr.write(f'{cfile}:{cline}: in {cfunc}(): runtime error: {msg}\n')
        _sys.exit(1)
    _flush_out()
    if _isinstance(rc, _int) and rc != 0:
        _sys.exit(rc)
    _check_leaks()

__all__ = ['_bisect','_os','_sys','_len','_int','_isinstance','_hasattr','_frozenset','_RuntimeError','_KeyboardInterrupt','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_neg','_rd','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wr','_wu','_ws','_aset','_ainc','_ainc_u','_ainc_s','_ainc_t','_apre','_apre_u','_apre_s','_apre_t','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

_CFILE = '<stdin>'
_LBASE = _sys._getframe().f_lineno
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
loc_parr = 0
loc_dim = 0
loc_pta = 0
loc_esc = 0
loc_py = 0
loc_has_rng = 0
loc_rlo = 0
loc_rhi = 0
n_loc = 0
loc_cap = 0
ssa_loc_name = 0
n_ssa_loc = 0
ssa_loc_cap = 0
seen_loc = 0
n_seen_loc = 0
seen_loc_cap = 0
loc_uid = 0
stat_loc_uid = 0
last_decl_stat = 0
block_depth = 0
sl_buf = 0
sl_len = 0
sl_cap = 0
glb_name = 0
glb_hnext = 0
glb_hhead = 0
fn_hnext = 0
fn_hhead = 0
id_hhead = 0
id_hnext = 0
id_off = 0
id_len = 0
id_tok = 0
id_mac = 0
ch_cls = 0
scan_hhead = 0
ca_e = 0
ca_prec = 0
ca_bt = 0
ca_ptr = 0
ca_c = 0
ca_cv = 0
ca_hr = 0
ca_rlo = 0
ca_rhi = 0
ca_nn = 0
ca_var = 0
ca_sp = 0
ca_cap = 0
n_id = 0
id_cap = 0
glb_ptr = 0
glb_bt = 0
glb_arr = 0
glb_parr = 0
glb_dim = 0
glb_pta = 0
glb_file = 0
glb_line = 0
glb_stat = 0
glb_written = 0
glb_esc = 0
gesc_name = 0
n_gesc = 0
gesc_cap = 0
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
fn_has_rng = 0
fn_rlo = 0
fn_rhi = 0
fn_is_empty = 0
td_name = 0
td_bt = 0
td_ptr = 0
td_dim = 0
td_pta = 0
n_td = 0
td_cap = 0
last_td_ptr = 0
last_td_dim = 0
last_td_pta = 0
dim_len = 0
dim_stride = 0
dim_next = 0
n_dim = 0
dim_cap = 0
iv_buf = 0
iv_len = 0
iv_cap = 0
stmt_elided = 0
n_fn = 0
fn_cap = 0
cur_fn_ret_seen = 0
cur_fn_ret_ok = 0
cur_fn_rlo = 0
cur_fn_rhi = 0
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
inl_pdim = 0
inl_ppta = 0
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
sub_first = 0
sub_prec = 0
sub_bt = 0
sub_ptr = 0
sub_dim = 0
sub_pta = 0
sub_nn = 0
sub_c = 0
sub_cv = 0
sub_hr = 0
sub_rlo = 0
sub_rhi = 0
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
fn_has_parr = 0
sw_st = 0
sw_has_c = 0
sw_sp = 0
sw_inner_loop = 0
sw_uid = 0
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
expr_dim = 0
expr_pta = 0
expr_bt = 0
expr_is_const = 0
expr_cval = 0
expr_has_rng = 0
expr_lo = 0
expr_hi = 0
expr_dirty = 0
expr_dmul = 0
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
dead_to = 0
dead_ready = 0
cg_from = 0
cg_to = 0
n_cg = 0
cg_cap = 0
def grow_i32(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap * 4, 374), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 376)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 385), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 387)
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
    if a == b:
        return 1
    i = 0
    while 1:
        if pool[_i0 if (_i0 := a + i) >= 0 else _neg(pool, _i0)] != pool[_i0 if (_i0 := b + i) >= 0 else _neg(pool, _i0)]:
            return 0
        if pool[_i0 if (_i0 := a + i) >= 0 else _neg(pool, _i0)] == 0:
            return 1
        i += 1
    return 0

def id_bucket(off):
    return (off * 31 ^ off >> 4) & 4095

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

def c_kw_tok(start):
    c = pool[start if start >= 0 else _neg(pool, start)]
    if c == 105:
        if pool_eq_lit(start, 105, 110, 116, 0, 0, 0, 0, 0):
            return 10
        if pool_eq_lit(start, 105, 102, 0, 0, 0, 0, 0, 0):
            return 12
        if pool_eq_lit(start, 105, 110, 108, 105, 110, 101, 0, 0):
            return 140
        return 3
    if c == 101:
        if pool_eq_lit(start, 101, 108, 115, 101, 0, 0, 0, 0):
            return 13
        if pool_eq_lit(start, 101, 120, 116, 101, 114, 110, 0, 0):
            return 135
        return 3
    if c == 99:
        if pool_eq_lit(start, 99, 104, 97, 114, 0, 0, 0, 0):
            return 130
        if pool_eq_lit(start, 99, 111, 110, 115, 116, 0, 0, 0):
            return 137
        if pool_eq_lit(start, 99, 111, 110, 116, 105, 110, 117, 101):
            return 18
        if pool_eq_lit(start, 99, 97, 115, 101, 0, 0, 0, 0):
            return 145
        return 3
    if c == 100:
        if pool_eq_lit(start, 100, 111, 0, 0, 0, 0, 0, 0):
            return 19
        if pool_eq_lit(start, 100, 101, 102, 97, 117, 108, 116, 0):
            return 146
        return 3
    if c == 115:
        if pool_eq_lit(start, 115, 104, 111, 114, 116, 0, 0, 0):
            return 131
        if pool_eq_lit(start, 115, 105, 103, 110, 101, 100, 0, 0):
            return 133
        if pool_eq_lit(start, 115, 105, 122, 101, 111, 102, 0, 0):
            return 134
        if pool_eq_lit(start, 115, 116, 97, 116, 105, 99, 0, 0):
            return 136
        if pool_eq_lit(start, 115, 119, 105, 116, 99, 104, 0, 0):
            return 144
        return 3
    if c == 118:
        if pool_eq_lit(start, 118, 111, 105, 100, 0, 0, 0, 0):
            return 11
        return 3
    if c == 119:
        if pool_eq_lit(start, 119, 104, 105, 108, 101, 0, 0, 0):
            return 14
        return 3
    if c == 102:
        if pool_eq_lit(start, 102, 111, 114, 0, 0, 0, 0, 0):
            return 15
        return 3
    if c == 114:
        if pool_eq_lit(start, 114, 101, 116, 117, 114, 110, 0, 0):
            return 16
        return 3
    if c == 98:
        if pool_eq_lit(start, 98, 114, 101, 97, 107, 0, 0, 0):
            return 17
        return 3
    if c == 117:
        if pool_eq_lit(start, 117, 110, 115, 105, 103, 110, 101, 100):
            return 132
        return 3
    if c == 108:
        if pool_eq_lit(start, 108, 111, 110, 103, 0, 0, 0, 0):
            return 138
        return 3
    if c == 116:
        if pool_eq_lit(start, 116, 121, 112, 101, 100, 101, 102, 0):
            return 141
        return 3
    if c == 95:
        if pool_eq_lit(start, 95, 66, 105, 116, 73, 110, 116, 0):
            return 139
        return 3
    return 3

def intern_id(start, h, len):
    global pool_len, id_hnext, id_off, id_len, id_tok, id_mac, n_id, id_cap
    c0 = pool[start if start >= 0 else _neg(pool, start)]
    i = id_hhead[h if h >= 0 else _neg(id_hhead, h)]
    while i >= 0:
        if 1 if (1 if id_len[i if i >= 0 else _neg(id_len, i)] == len and pool[_i0 if (_i0 := id_off[i if i >= 0 else _neg(id_off, i)]) >= 0 else _neg(pool, _i0)] == c0 else 0) and pool_eq(id_off[i if i >= 0 else _neg(id_off, i)], start) else 0:
            pool_len = start
            return i
        i = id_hnext[i if i >= 0 else _neg(id_hnext, i)]
    if n_id >= id_cap:
        id_cap = id_cap * 2
        id_hnext = grow_i32(id_hnext, n_id, id_cap)
        id_off = grow_i32(id_off, n_id, id_cap)
        id_len = grow_i32(id_len, n_id, id_cap)
        id_tok = grow_i32(id_tok, n_id, id_cap)
        id_mac = grow_i32(id_mac, n_id, id_cap)
    idx = ((n_id := n_id + 1) - 1)
    id_off[idx if idx >= 0 else _neg(id_off, idx)] = start
    id_len[idx if idx >= 0 else _neg(id_len, idx)] = len
    id_tok[idx if idx >= 0 else _neg(id_tok, idx)] = c_kw_tok(start)
    id_mac[idx if idx >= 0 else _neg(id_mac, idx)] = -1
    id_hnext[idx if idx >= 0 else _neg(id_hnext, idx)] = id_hhead[h if h >= 0 else _neg(id_hhead, h)]
    id_hhead[h if h >= 0 else _neg(id_hhead, h)] = idx
    return idx

def intern_existing(off):
    global id_hnext, id_off, id_len, id_tok, id_mac, n_id, id_cap
    h = 0
    k = 0
    while pool[_i0 if (_i0 := off + k) >= 0 else _neg(pool, _i0)] != 0:
        h = h * 31 + pool[_i0 if (_i0 := off + k) >= 0 else _neg(pool, _i0)] & 4095
        k += 1
    c0 = pool[off if off >= 0 else _neg(pool, off)]
    i = id_hhead[h if h >= 0 else _neg(id_hhead, h)]
    while i >= 0:
        if 1 if (1 if id_len[i if i >= 0 else _neg(id_len, i)] == k and pool[_i0 if (_i0 := id_off[i if i >= 0 else _neg(id_off, i)]) >= 0 else _neg(pool, _i0)] == c0 else 0) and pool_eq(id_off[i if i >= 0 else _neg(id_off, i)], off) else 0:
            return i
        i = id_hnext[i if i >= 0 else _neg(id_hnext, i)]
    if n_id >= id_cap:
        id_cap = id_cap * 2
        id_hnext = grow_i32(id_hnext, n_id, id_cap)
        id_off = grow_i32(id_off, n_id, id_cap)
        id_len = grow_i32(id_len, n_id, id_cap)
        id_tok = grow_i32(id_tok, n_id, id_cap)
        id_mac = grow_i32(id_mac, n_id, id_cap)
    idx = ((n_id := n_id + 1) - 1)
    id_off[idx if idx >= 0 else _neg(id_off, idx)] = off
    id_len[idx if idx >= 0 else _neg(id_len, idx)] = k
    id_tok[idx if idx >= 0 else _neg(id_tok, idx)] = c_kw_tok(off)
    id_mac[idx if idx >= 0 else _neg(id_mac, idx)] = -1
    id_hnext[idx if idx >= 0 else _neg(id_hnext, idx)] = id_hhead[h if h >= 0 else _neg(id_hhead, h)]
    id_hhead[h if h >= 0 else _neg(id_hhead, h)] = idx
    return idx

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
    c = pool[off if off >= 0 else _neg(pool, off)]
    if c == 95:
        return 1
    if c == 118:
        return pool[_i0 if (_i0 := off + 1) >= 0 else _neg(pool, _i0)] == 95
    if c == 70:
        return 1 if pool_eq_lit(off, 70, 97, 108, 115, 101, 0, 0, 0) else 0
    if c == 78:
        return 1 if pool_eq_lit(off, 78, 111, 110, 101, 0, 0, 0, 0) else 0
    if c == 84:
        return 1 if pool_eq_lit(off, 84, 114, 117, 101, 0, 0, 0, 0) else 0
    if c == 97:
        return 1 if (1 if (1 if (1 if (1 if pool_eq_lit(off, 97, 115, 0, 0, 0, 0, 0, 0) or pool_eq_lit(off, 97, 110, 100, 0, 0, 0, 0, 0) else 0) or pool_eq_lit(off, 97, 115, 115, 101, 114, 116, 0, 0) else 0) or pool_eq_lit(off, 97, 115, 121, 110, 99, 0, 0, 0) else 0) or pool_eq_lit(off, 97, 119, 97, 105, 116, 0, 0, 0) else 0) else 0
    if c == 99:
        return 1 if pool_eq_lit(off, 99, 108, 97, 115, 115, 0, 0, 0) else 0
    if c == 100:
        return 1 if (1 if pool_eq_lit(off, 100, 101, 102, 0, 0, 0, 0, 0) or pool_eq_lit(off, 100, 101, 108, 0, 0, 0, 0, 0) else 0) else 0
    if c == 101:
        return 1 if (1 if pool_eq_lit(off, 101, 108, 105, 102, 0, 0, 0, 0) or pool_eq_lit(off, 101, 120, 99, 101, 112, 116, 0, 0) else 0) else 0
    if c == 102:
        return 1 if (1 if pool_eq_lit(off, 102, 114, 111, 109, 0, 0, 0, 0) or pool_eq_lit(off, 102, 105, 110, 97, 108, 108, 121, 0) else 0) else 0
    if c == 103:
        return 1 if (1 if pool_eq_lit(off, 103, 108, 111, 98, 97, 108, 115, 0) or pool_eq_lit(off, 103, 108, 111, 98, 97, 108, 0, 0) else 0) else 0
    if c == 105:
        return 1 if (1 if (1 if pool_eq_lit(off, 105, 110, 0, 0, 0, 0, 0, 0) or pool_eq_lit(off, 105, 115, 0, 0, 0, 0, 0, 0) else 0) or pool_eq_lit(off, 105, 109, 112, 111, 114, 116, 0, 0) else 0) else 0
    if c == 108:
        return 1 if pool_eq_lit(off, 108, 97, 109, 98, 100, 97, 0, 0) else 0
    if c == 110:
        return 1 if (1 if pool_eq_lit(off, 110, 111, 116, 0, 0, 0, 0, 0) or pool_eq_lit(off, 110, 111, 110, 108, 111, 99, 97, 108) else 0) else 0
    if c == 111:
        return 1 if pool_eq_lit(off, 111, 114, 0, 0, 0, 0, 0, 0) else 0
    if c == 112:
        return 1 if pool_eq_lit(off, 112, 97, 115, 115, 0, 0, 0, 0) else 0
    if c == 114:
        return 1 if (1 if pool_eq_lit(off, 114, 97, 110, 103, 101, 0, 0, 0) or pool_eq_lit(off, 114, 97, 105, 115, 101, 0, 0, 0) else 0) else 0
    if c == 116:
        return 1 if pool_eq_lit(off, 116, 114, 121, 0, 0, 0, 0, 0) else 0
    if c == 119:
        return 1 if pool_eq_lit(off, 119, 105, 116, 104, 0, 0, 0, 0) else 0
    if c == 121:
        return 1 if pool_eq_lit(off, 121, 105, 101, 108, 100, 0, 0, 0) else 0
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
    elif t == 19:
        _fprintf(stderr, "'do'")
    elif t == 144:
        _fprintf(stderr, "'switch'")
    elif t == 145:
        _fprintf(stderr, "'case'")
    elif t == 146:
        _fprintf(stderr, "'default'")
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
    elif pool[off if off >= 0 else _neg(pool, off)] == 95:
        _fprintf(stderr, "internal compiler error: unescaped user identifier\n")
        _exit(1)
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
        _L1_ei = find_ext(off)
        if _L1_ei >= 0:
            epool(ext_mod[_L1_ei if _L1_ei >= 0 else _neg(ext_mod, _L1_ei)])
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
    c = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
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
        while 1 if src_pos < src_len and is_hex(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) else 0:
            v = v * 16 + hex_val(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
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
    mid = intern_existing(name_off)
    id_mac[mid if mid >= 0 else _neg(id_mac, mid)] = n_mac
    mac_name[n_mac if n_mac >= 0 else _neg(mac_name, n_mac)] = id_off[mid if mid >= 0 else _neg(id_off, mid)]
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
        _L1_v = 0
        if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 92:
            src_pos += 1
            if pp_at_eol():
                pp_fail(_str(b"unterminated escape in character literal"))
                return 0
            _L1_v = parse_esc()
        else:
            _L1_v = src[src_pos if src_pos >= 0 else _neg(src, src_pos)]
            src_pos += 1
        if 1 if src_pos >= src_len or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 39 else 0:
            pp_fail(_str(b"invalid character literal in preprocessor expression"))
            return 0
        src_pos += 1
        if 1 if _L1_v >= 128 and _L1_v < 256 else 0:
            _L1_v = _L1_v - 256
        pp_uns = 0
        return _L1_v
    if is_digit(c):
        _L2_v = 0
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
                _L2_v = _i32(_u32(_L2_v) << 4 | _u32(d))
                src_pos += 1
            if _u32(_L2_v) >= 0x80000000:
                hi_bit = 1
        elif c == 48:
            is_hex_lit = 1
            while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] >= 48 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] <= 55 else 0:
                _L3_d = src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48
                _L2_v = _i32(_u32(_L2_v) << 3 | _u32(_L3_d))
                src_pos += 1
            if 1 if src_pos < src_len and (1 if src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 56 or src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 57 else 0) else 0:
                pp_fail(_str(b"invalid octal literal in preprocessor expression"))
                return 0
            if _u32(_L2_v) >= 0x80000000:
                hi_bit = 1
        else:
            while 1 if src_pos < src_len and is_digit(src[src_pos if src_pos >= 0 else _neg(src, src_pos)]) else 0:
                _L4_d = src[src_pos if src_pos >= 0 else _neg(src, src_pos)] - 48
                _L2_v = _i32(_u32(_L2_v) * 10 + _u32(_L4_d))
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
        return _L2_v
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
            return _i32(0 - _u32(v))
        return -v
    if c == 43:
        src_pos += 1
        return pp_e_un()
    if c == 126:
        src_pos += 1
        return ~pp_e_un()
    if c == 33:
        src_pos += 1
        _L1_v = pp_e_un()
        pp_uns = 0
        return 0 if _L1_v else 1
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
                    v = _i32(_u32(v) * _u32(r))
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
                v = _i32(_u32(v) + _u32(r)) if c == 43 else _i32(_u32(v) - _u32(r))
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
                v = _i32(_u32(v) << r)
            else:
                v = v << r
        elif 1 if c == 62 and c2 == 62 else 0:
            src_pos += 2
            _L1_r = pp_e_add()
            if pp_err:
                return 0
            if vu:
                v = _i32(_u32(v) >> _L1_r)
            else:
                v = v >> _L1_r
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
            _L1_r = pp_e_rel()
            v = 1 if _u32(v) != _u32(_L1_r) else 0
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
                _L1_ch = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                if 1 if (0 if is_alpha(_L1_ch) else 1) and (0 if is_digit(_L1_ch) else 1) else 0:
                    break
                pool_push(_L1_ch)
                i += 1
            pool_push(0)
            if pool_eq_lit(spl, 100, 101, 102, 105, 110, 101, 100, 0):
                pool_len = spl
                k = v_is
                while k < i:
                    if_exp_push(pool[k if k >= 0 else _neg(pool, k)] if is_pool else buf[k if k >= 0 else _neg(buf, k)])
                    k += 1
                while i < end:
                    _L2_ch = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                    if 1 if _L2_ch != 32 and _L2_ch != 9 else 0:
                        break
                    if_exp_push(_L2_ch)
                    i += 1
                if 1 if i < end and (pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]) == 40 else 0:
                    if_exp_push(40)
                    i += 1
                    while i < end:
                        _L3_ch = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                        if 1 if _L3_ch != 32 and _L3_ch != 9 else 0:
                            break
                        if_exp_push(_L3_ch)
                        i += 1
                while i < end:
                    _L4_ch = pool[i if i >= 0 else _neg(pool, i)] if is_pool else buf[i if i >= 0 else _neg(buf, i)]
                    if 1 if (0 if is_alpha(_L4_ch) else 1) and (0 if is_digit(_L4_ch) else 1) else 0:
                        break
                    if_exp_push(_L4_ch)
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
                _L5_k = v_is
                while _L5_k < i:
                    if_exp_push(pool[_L5_k if _L5_k >= 0 else _neg(pool, _L5_k)] if is_pool else buf[_L5_k if _L5_k >= 0 else _neg(buf, _L5_k)])
                    _L5_k += 1
            continue
        if_exp_push(c)
        i += 1

def pp_eval_if():
    global src, src_pos, src_len, src_line, pp_allow_undef, pp_err, pp_report_err, pp_eval_live, pp_uns, cur_in_pool, if_exp_buf, if_exp_len, if_exp_cap
    rcap = 4096
    if_raw = _cast(_malloc(rcap * 4, 1717), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1768), _I32)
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
    _free(if_raw, 1789)
    _free(if_exp_buf, 1790)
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
        _L1_id = pp_read_ident()
        _L2_a = 1 if (1 if cur_act and (0 if is_mac_def(_L1_id) else 1) else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = _L2_a
        pp_taken[pp_sp if pp_sp >= 0 else _neg(pp_taken, pp_sp)] = _L2_a
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 0, 0, 0, 0, 0, 0):
        cond = 0
        if cur_act:
            cond = pp_eval_if()
        _L3_a = 1 if (1 if cur_act and cond else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        pp_active[pp_sp if pp_sp >= 0 else _neg(pp_active, pp_sp)] = _L3_a
        pp_taken[pp_sp if pp_sp >= 0 else _neg(pp_taken, pp_sp)] = _L3_a
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 105, 102, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = pp_active[_i0 if (_i0 := pp_sp - 2) >= 0 else _neg(pp_active, _i0)] if pp_sp > 1 else 1
            if 1 if parent and (0 if pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] else 1) else 0:
                _L4_cond = pp_eval_if()
                pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 1 if _L4_cond else 0
                if _L4_cond:
                    pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] = 1
            else:
                pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 0
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if pp_sp > 0:
            _L5_parent = pp_active[_i0 if (_i0 := pp_sp - 2) >= 0 else _neg(pp_active, _i0)] if pp_sp > 1 else 1
            pp_active[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_active, _i0)] = 1 if (1 if _L5_parent and (0 if pp_taken[_i0 if (_i0 := pp_sp - 1) >= 0 else _neg(pp_taken, _i0)] else 1) else 0) else 0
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
                _L6_id = pp_read_ident()
                if 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 40 else 0:
                    err_loc()
                    _fprintf(stderr, "function-like macro '")
                    err_str(_L6_id)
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
                        def_mac_text(_L6_id, bs, bl)
    elif pool_eq_lit(dir, 117, 110, 100, 101, 102, 0, 0, 0):
        if cur_act:
            pp_skip_hspace()
            _L7_id = pp_read_ident()
            undef_mac(_L7_id)
    elif pool_eq_lit(dir, 105, 110, 99, 108, 117, 100, 101, 0):
        if cur_act:
            pp_skip_hspace()
            if 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 34 else 0:
                src_pos += 1
                fname = _cast(_malloc(256, 1928), 'B')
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
                pbuf = _cast(_malloc(512, 1965), 'B')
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
                    _L8_pl = 0
                    d = inc_dirs[ii]
                    while 1 if pool[d if d >= 0 else _neg(pool, d)] != 0 and _L8_pl < 250 else 0:
                        pbuf[_i0 if (_i0 := ((_L8_pl := _L8_pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = pool[_i0 if (_i0 := ((d := d + 1) - 1)) >= 0 else _neg(pool, _i0)] & 255
                    if 1 if _L8_pl > 0 and pbuf[_i0 if (_i0 := _L8_pl - 1) >= 0 else _neg(pbuf, _i0)] != 47 else 0:
                        pbuf[_i0 if (_i0 := ((_L8_pl := _L8_pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = 47
                    k = 0
                    while 1 if k < fl and _L8_pl < 500 else 0:
                        pbuf[_i0 if (_i0 := ((_L8_pl := _L8_pl + 1) - 1)) >= 0 else _neg(pbuf, _i0)] = fname[_i0 if (_i0 := ((k := k + 1) - 1)) >= 0 else _neg(fname, _i0)]
                    pbuf[_L8_pl] = 0
                    fp = _cast(___fopen_r(pbuf), _I32)
                    ii += 1
                _free(pbuf, 1996)
                _free(fname, 1997)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 2006), _I32)
                hlen = 0
                while 1:
                    _L9_ch = ___fgetc(fp)
                    if _L9_ch < 0:
                        break
                    if hlen >= hcap:
                        hcap = hcap * 2
                        hbuf = grow_i32(hbuf, hlen, hcap)
                    hbuf[hlen] = _L9_ch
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
                _free(hbuf, 2032)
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
    if 1 if idx < 0 or idx >= n_ft else 0:
        tok = 0
        tok_num = 0
        tok_id = 0
        tok_is_uns = 0
        tok_num_str = -1
        return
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
    global tok, tok_num, tok_id, tok_is_uns, tok_num_str, ft_pos
    ft_pos = pos
    if 1 if pos > 0 and pos <= n_ft else 0:
        ft_load(pos - 1)
    else:
        tok = 0
        tok_num = 0
        tok_id = 0
        tok_is_uns = 0
        tok_num_str = -1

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
            fi = ((ft_pos := ft_pos + 1) - 1)
            tok = ft_tok[fi if fi >= 0 else _neg(ft_tok, fi)]
            src_line = ft_line[fi if fi >= 0 else _neg(ft_line, fi)]
            if tok != 2:
                tok_num = ft_num[fi if fi >= 0 else _neg(ft_num, fi)]
                tok_id = ft_id[fi if fi >= 0 else _neg(ft_id, fi)]
                tok_is_uns = ft_uns[fi if fi >= 0 else _neg(ft_uns, fi)]
                tok_num_str = ft_nstr[fi if fi >= 0 else _neg(ft_nstr, fi)]
                return
            ft_load(fi)
        else:
            tok = 0
        return
    while 1:
        while 1:
            while src_pos < src_len:
                wc = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                if ch_cls[wc & 255] != 1:
                    break
                if 1 if wc == 10 and in_sp == 0 else 0:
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
            if 1 if (1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 47 and src_pos + 1 < src_len else 0) and ((_ia0 := src_pos + 1), pool[_i0 if (_i0 := _ia0) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia0) >= 0 else _neg(src, _i0)])[-1] == 47 else 0:
                while 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) != 10 else 0:
                    src_pos += 1
                continue
            if 1 if (1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 47 and src_pos + 1 < src_len else 0) and ((_ia1 := src_pos + 1), pool[_i0 if (_i0 := _ia1) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia1) >= 0 else _neg(src, _i0)])[-1] == 42 else 0:
                src_pos += 2
                while 1 if src_pos + 1 < src_len and (0 if (1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 42 and ((_ia2 := src_pos + 1), pool[_i0 if (_i0 := _ia2) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia2) >= 0 else _neg(src, _i0)])[-1] == 47 else 0) else 1) else 0:
                    if 1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 10 and in_sp == 0 else 0:
                        src_line += 1
                    src_pos += 1
                if src_pos + 1 < src_len:
                    src_pos += 2
                continue
            break
        c = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
        if ch_cls[c & 255] == 2:
            v = 0
            nstart = pool_len
            if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia3 := src_pos + 1), pool[_i0 if (_i0 := _ia3) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia3) >= 0 else _neg(src, _i0)])[-1] == 120 or ((_ia4 := src_pos + 1), pool[_i0 if (_i0 := _ia4) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia4) >= 0 else _neg(src, _i0)])[-1] == 88 else 0) else 0:
                pool_push(48)
                pool_push(120)
                src_pos += 2
                while 1 if src_pos < src_len and is_hex(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) else 0:
                    pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    if v < 134217728:
                        v = v * 16 + hex_val(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    src_pos += 1
            elif 1 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and ((_ia5 := src_pos + 1), pool[_i0 if (_i0 := _ia5) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia5) >= 0 else _neg(src, _i0)])[-1] >= 48 else 0) and ((_ia6 := src_pos + 1), pool[_i0 if (_i0 := _ia6) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia6) >= 0 else _neg(src, _i0)])[-1] <= 55 else 0:
                pool_push(48)
                pool_push(111)
                src_pos += 1
                while 1 if (1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) >= 48 else 0) and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) <= 55 else 0:
                    pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    if v < 268435456:
                        v = v * 8 + ((pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) - 48)
                    src_pos += 1
            else:
                while src_pos < src_len:
                    dc = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                    if ch_cls[dc & 255] != 2:
                        break
                    pool_push(dc)
                    if v < 214748364:
                        v = v * 10 + (dc - 48)
                    src_pos += 1
            pool_push(0)
            is_u = 0
            l_cnt = 0
            is_wb = 0
            while src_pos < src_len:
                sc = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                if 1 if sc == 117 or sc == 85 else 0:
                    is_u = 1
                    src_pos += 1
                elif 1 if sc == 108 or sc == 76 else 0:
                    l_cnt += 1
                    src_pos += 1
                elif 1 if (1 if (1 if sc == 119 or sc == 87 else 0) and src_pos + 1 < src_len else 0) and (1 if ((_ia7 := src_pos + 1), pool[_i0 if (_i0 := _ia7) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia7) >= 0 else _neg(src, _i0)])[-1] == 98 or ((_ia8 := src_pos + 1), pool[_i0 if (_i0 := _ia8) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia8) >= 0 else _neg(src, _i0)])[-1] == 66 else 0) else 0:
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
            _L1_v = 0
            if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 92:
                src_pos += 1
                _L1_v = parse_esc()
            else:
                _L1_v = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                src_pos += 1
            if 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 39 else 0:
                src_pos += 1
            if 1 if _L1_v >= 128 and _L1_v < 256 else 0:
                _L1_v = _L1_v - 256
            tok = 1
            tok_num = _L1_v
            tok_is_uns = 0
            tok_num_str = -1
            return
        if c == 34:
            src_pos += 1
            str_len = 0
            while 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) != 34 else 0:
                ch = 0
                if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 92:
                    src_pos += 1
                    ch = parse_esc()
                else:
                    ch = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                    src_pos += 1
                str_push(ch)
            if 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 34 else 0:
                src_pos += 1
            tok = 2
            return
        if ch_cls[c & 255] == 3:
            start = pool_len
            h = 0
            while src_pos < src_len:
                _L2_ch = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                if ch_cls[_L2_ch & 255] < 2:
                    break
                if pool_len >= pool_cap:
                    pool_cap = pool_cap * 2
                    pool = grow_i32(pool, pool_len, pool_cap)
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = _L2_ch
                h = h * 31 + _L2_ch & 4095
                src_pos += 1
            ilen = pool_len - start
            if 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 34 else 0:
                if 1 if (1 if ilen == 1 and (1 if (1 if c == 85 or c == 117 else 0) or c == 76 else 0) else 0) or (1 if (1 if ilen == 2 and c == 117 else 0) and pool[_i0 if (_i0 := start + 1) >= 0 else _neg(pool, _i0)] == 56 else 0) else 0:
                    pool_len = start
                    err_loc()
                    _fprintf(stderr, "wide/UTF string literal prefix is not supported\n")
                    err_count += 1
                    src_pos += 1
                    while 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) != 34 else 0:
                        if 1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 92 and src_pos + 1 < src_len else 0:
                            src_pos += 2
                        else:
                            if 1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 10 and in_sp == 0 else 0:
                                src_line += 1
                            src_pos += 1
                    if src_pos < src_len:
                        src_pos += 1
                    str_len = 0
                    tok = 2
                    return
            if pool_len >= pool_cap:
                pool_cap = pool_cap * 2
                pool = grow_i32(pool, pool_len, pool_cap)
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
            id = intern_id(start, h, ilen)
            ioff = id_off[id if id >= 0 else _neg(id_off, id)]
            midx = id_mac[id if id >= 0 else _neg(id_mac, id)]
            if 1 if (1 if midx >= 0 and mac_def[midx if midx >= 0 else _neg(mac_def, midx)] else 0) and (0 if mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] else 1) else 0:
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
            tok_id = ioff
            tok = id_tok[id if id >= 0 else _neg(id_tok, id)]
            return
        c2 = 0
        if src_pos + 1 < src_len:
            c2 = ((_ia9 := src_pos + 1), pool[_i0 if (_i0 := _ia9) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia9) >= 0 else _neg(src, _i0)])[-1]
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
            c3 = ((_ia10 := src_pos + 2), pool[_i0 if (_i0 := _ia10) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia10) >= 0 else _neg(src, _i0)])[-1]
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

def find_td(name_off):
    i = n_td - 1
    while i >= 0:
        if td_name[i if i >= 0 else _neg(td_name, i)] == name_off:
            return -1 if td_bt[i if i >= 0 else _neg(td_bt, i)] < 0 else i
        i -= 1
    return -1

def add_td(name_off, bt, ptr):
    global td_name, td_bt, td_ptr, td_dim, td_pta, n_td, td_cap
    if n_td >= td_cap:
        td_cap = td_cap * 2
        td_name = grow_i32(td_name, n_td, td_cap)
        td_bt = grow_i32(td_bt, n_td, td_cap)
        td_ptr = grow_i32(td_ptr, n_td, td_cap)
        td_dim = grow_i32(td_dim, n_td, td_cap)
        td_pta = grow_i32(td_pta, n_td, td_cap)
    td_name[n_td if n_td >= 0 else _neg(td_name, n_td)] = name_off
    td_bt[n_td if n_td >= 0 else _neg(td_bt, n_td)] = bt
    td_ptr[n_td if n_td >= 0 else _neg(td_ptr, n_td)] = ptr
    td_dim[n_td if n_td >= 0 else _neg(td_dim, n_td)] = 0
    td_pta[n_td if n_td >= 0 else _neg(td_pta, n_td)] = 0
    n_td += 1

def dim_new(len, next_id):
    global dim_len, dim_stride, dim_next, n_dim, dim_cap
    if n_dim >= dim_cap:
        dim_cap = dim_cap * 2
        dim_len = grow_i32(dim_len, n_dim, dim_cap)
        dim_stride = grow_i32(dim_stride, n_dim, dim_cap)
        dim_next = grow_i32(dim_next, n_dim, dim_cap)
    id = ((n_dim := n_dim + 1) - 1)
    dim_len[id if id >= 0 else _neg(dim_len, id)] = len
    dim_stride[id if id >= 0 else _neg(dim_stride, id)] = dim_len[next_id if next_id >= 0 else _neg(dim_len, next_id)] * dim_stride[next_id if next_id >= 0 else _neg(dim_stride, next_id)] if next_id > 0 else 1
    dim_next[id if id >= 0 else _neg(dim_next, id)] = next_id
    return id

def dim_total(d):
    if d <= 0:
        return 1
    return dim_len[d if d >= 0 else _neg(dim_len, d)] * dim_stride[d if d >= 0 else _neg(dim_stride, d)]

def dim_build(dims, start_i, nd):
    d = 0
    i = nd - 1
    while i >= start_i:
        d = dim_new(dims[i if i >= 0 else _neg(dims, i)], d)
        i -= 1
    return d

def ptr_elem_stride(d, pta):
    if d <= 0:
        return 1
    if pta != 0:
        return dim_total(d)
    return dim_stride[d if d >= 0 else _neg(dim_stride, d)]

def e_mul_stride(idx_e, idx_prec, stride):
    if stride <= 1:
        ecopy(idx_e)
    else:
        ecopy_p(idx_e, idx_prec, 12)
        e_s4(32, 42, 32, 0)
        e_int(stride)

def o_mul_stride(idx_e, idx_prec, stride):
    if stride <= 1:
        print_ebuf(idx_e)
    else:
        if idx_prec < 12:
            o_ch(40)
            print_ebuf(idx_e)
            o_ch(41)
        else:
            print_ebuf(idx_e)
        o_str(_str(b" * "))
        o_int(stride)

def iv_push(v):
    global iv_buf, iv_len, iv_cap
    if iv_len >= iv_cap:
        iv_cap = iv_cap * 2
        iv_buf = grow_i32(iv_buf, iv_len, iv_cap)
    iv_buf[_i0 if (_i0 := ((iv_len := iv_len + 1) - 1)) >= 0 else _neg(iv_buf, _i0)] = v

def is_type_tok(t):
    if 1 if t == 10 or t == 11 else 0:
        return 1
    if 1 if t >= 130 and t <= 133 else 0:
        return 1
    if 1 if (1 if (1 if t == 136 or t == 137 else 0) or t == 138 else 0) or t == 139 else 0:
        return 1
    return 0

def is_type_start():
    if is_type_tok(tok):
        return 1
    if 1 if tok == 3 and find_td(tok_id) >= 0 else 0:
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

def rng_safe(x):
    return 1 if (1 if x >= -1073741824 and x <= 1073741823 else 0) else 0

def bt_has_safe_rng(bt):
    return 1 if (1 if (1 if bt != 0 and bt != 7 else 0) and bt_bits(bt) <= 30 else 0) else 0

def bt_rng_lo(bt):
    if bt_is_uns(bt):
        return 0
    n = bt_bits(bt)
    if n <= 30:
        return -(1 << n - 1)
    return -1073741824

def bt_rng_hi(bt):
    n = bt_bits(bt)
    if bt_is_uns(bt):
        if n == 30:
            return 1073741823
        if n < 30:
            return (1 << n) - 1
        return 1073741823
    if n <= 30:
        return (1 << n - 1) - 1
    return 1073741823

def rng_fits_bt(lo, hi, dst_bt):
    if 1 if dst_bt == 0 or dst_bt == 7 else 0:
        return 1
    dn = bt_bits(dst_bt)
    if bt_is_uns(dst_bt):
        if lo < 0:
            return 0
        if dn >= 30:
            return 1
        return 1 if hi < 1 << dn else 0
    if dn >= 31:
        return 1
    lim = 1 << dn - 1
    return 1 if (1 if lo >= -lim and hi < lim else 0) else 0

def c_asr(x, k):
    if k <= 0:
        return x
    if x >= 0:
        return x >> k
    return -(-x - 1 >> k) - 1

def safe_add_ok(a, b):
    if 1 if b > 0 and a > 1073741823 - b else 0:
        return 0
    if 1 if b < 0 and a < -1073741824 - b else 0:
        return 0
    return 1

def safe_sub_ok(a, b):
    if 1 if b < 0 and a > 1073741823 + b else 0:
        return 0
    if 1 if b > 0 and a < -1073741824 + b else 0:
        return 0
    return 1

def rng_mul_ok(la, ha, lb, hb):
    if 1 if (1 if (1 if la < -32767 or ha > 32767 else 0) or lb < -32767 else 0) or hb > 32767 else 0:
        return 0
    return 1

def rng_bitor_hi(m):
    p = 1
    while 1 if p <= m and p < 536870912 else 0:
        p = p * 2
    if p <= m:
        return 1073741823
    return p - 1

def set_expr_bt_rng(bt):
    global expr_has_rng, expr_lo, expr_hi
    if bt_has_safe_rng(bt):
        expr_has_rng = 1
        expr_lo = bt_rng_lo(bt)
        expr_hi = bt_rng_hi(bt)
    else:
        expr_has_rng = 0
        expr_lo = 0
        expr_hi = 0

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
        m = _i32(0xffffffff) if n == 32 else _i32((1 << n) - 1)
        e_hex_u32(m, 0)
    else:
        hi = _i32(0xffffffff) if n == 64 else _i32((1 << n - 32) - 1)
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
        m = _i32(0xffffffff) if n == 32 else _i32((1 << n) - 1)
        o_hex_u32(m, 0)
    else:
        hi = _i32(0xffffffff) if n == 64 else _i32((1 << n - 32) - 1)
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
        sb = _i32(1 << n - 1)
        e_hex_u32(sb, 0)
    else:
        hi = _i32(1 << n - 33)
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
        sb = _i32(1 << n - 1)
        o_hex_u32(sb, 0)
    else:
        hi = _i32(1 << n - 33)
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

def e_mat(e, prec, bt, dirty):
    global expr_prec
    if 0 if dirty else 1:
        expr_prec = prec
        return e
    s = epos
    e_wrap_bt(e, prec, bt)
    eend()
    return s

def e_mat_cur(e):
    global expr_dirty, expr_dmul
    if 0 if expr_dirty else 1:
        return e
    s = e_mat(e, expr_prec, expr_bt, 1)
    expr_dirty = 0
    expr_dmul = 0
    if 1 if (0 if expr_has_rng else 1) and bt_has_safe_rng(expr_bt) else 0:
        set_expr_bt_rng(expr_bt)
    elif 1 if expr_has_rng and (0 if rng_fits_bt(expr_lo, expr_hi, expr_bt) else 1) else 0:
        set_expr_bt_rng(expr_bt)
    return s

def e_conv_to(e, prec, src_bt, src_dirty, src_hr, src_lo, src_hi, dst_bt):
    global expr_prec
    if 1 if dst_bt == 0 or dst_bt == 7 else 0:
        r = e_mat(e, prec, src_bt, src_dirty)
        return r
    if src_dirty:
        dn_ = bt_bits(dst_bt)
        sn_ = bt_bits(src_bt)
        if dn_ <= sn_:
            s = epos
            e_wrap_bt(e, prec, dst_bt)
            eend()
            return s
        e = e_mat(e, prec, src_bt, 1)
        prec = expr_prec
        src_dirty = 0
        if bt_has_safe_rng(src_bt):
            src_hr = 1
            src_lo = bt_rng_lo(src_bt)
            src_hi = bt_rng_hi(src_bt)
        else:
            src_hr = 0
    if 1 if needs_conv(src_bt, dst_bt) and (0 if (1 if src_hr and rng_fits_bt(src_lo, src_hi, dst_bt) else 0) else 1) else 0:
        _L1_s = epos
        e_wrap_bt(e, prec, dst_bt)
        eend()
        return _L1_s
    expr_prec = prec
    return e

def o_conv_to(e, prec, src_bt, src_dirty, src_hr, src_lo, src_hi, dst_bt):
    if 1 if dst_bt == 0 or dst_bt == 7 else 0:
        if src_dirty:
            o_wrap_bt(e, prec, src_bt)
        else:
            print_ebuf(e)
        return
    if src_dirty:
        dn_ = bt_bits(dst_bt)
        sn_ = bt_bits(src_bt)
        if dn_ <= sn_:
            o_wrap_bt(e, prec, dst_bt)
            return
        e = e_mat(e, prec, src_bt, 1)
        prec = expr_prec
        if bt_has_safe_rng(src_bt):
            src_hr = 1
            src_lo = bt_rng_lo(src_bt)
            src_hi = bt_rng_hi(src_bt)
        else:
            src_hr = 0
    if 1 if needs_conv(src_bt, dst_bt) and (0 if (1 if src_hr and rng_fits_bt(src_lo, src_hi, dst_bt) else 0) else 1) else 0:
        o_wrap_bt(e, prec, dst_bt)
    else:
        print_ebuf(e)

def e_mem_inc(arr_off, idx_off, ebt, is_inc, is_pre):
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
    expr_dim = 0
    expr_pta = 0
    expr_bt = ebt
    expr_sz = bt_size(ebt)
    expr_prec = 100
    expr_nonneg = eu
    expr_is_const = 0
    expr_dirty = 0
    expr_dmul = 0
    set_expr_bt_rng(ebt)
    expr_is_var = 0
    return s

def e_mem_aug(arr_off, arr_var, idx_off, idx_var, idx_nn, ebt, op, rhs, rbt, rprec):
    global inl_uid, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
    expr_dim = 0
    expr_pta = 0
    expr_bt = ebt
    expr_sz = bt_size(ebt)
    expr_prec = 100
    expr_nonneg = eu
    expr_is_const = 0
    expr_dirty = 0
    expr_dmul = 0
    set_expr_bt_rng(ebt)
    expr_is_var = 0
    return s

def parse_base_type():
    global last_decl_stat, last_td_ptr, last_td_dim, last_td_pta, err_count
    last_decl_stat = 0
    last_td_ptr = 0
    last_td_dim = 0
    last_td_pta = 0
    is_uns = 0
    has_spec = 0
    kind = 0
    l_cnt = 0
    bi_w = 0
    td_res_bt = 1
    while 1 if is_type_tok(tok) or (1 if (1 if (0 if has_spec else 1) and tok == 3 else 0) and find_td(tok_id) >= 0 else 0) else 0:
        if tok == 3:
            tdi = find_td(tok_id)
            td_res_bt = td_bt[tdi if tdi >= 0 else _neg(td_bt, tdi)]
            last_td_ptr = td_ptr[tdi if tdi >= 0 else _neg(td_ptr, tdi)]
            last_td_dim = td_dim[tdi if tdi >= 0 else _neg(td_dim, tdi)]
            last_td_pta = td_pta[tdi if tdi >= 0 else _neg(td_pta, tdi)]
            kind = 5
            has_spec = 1
            next_tok()
            continue
        if tok == 132:
            is_uns = 1
            has_spec = 1
        elif tok == 133:
            has_spec = 1
        elif tok == 10:
            has_spec = 1
        elif tok == 136:
            last_decl_stat = 1
        elif tok == 130:
            kind = 1
            has_spec = 1
        elif tok == 131:
            kind = 2
            has_spec = 1
        elif tok == 11:
            kind = 3
            has_spec = 1
        elif tok == 138:
            l_cnt += 1
            has_spec = 1
        elif tok == 139:
            kind = 4
            has_spec = 1
            next_tok()
            expect(40)
            bi_w = pc_bor()
            expect(41)
            continue
        next_tok()
    if kind == 5:
        return td_res_bt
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
        if loc_name[i if i >= 0 else _neg(loc_name, i)] == name_off:
            return i
        i -= 1
    return -1

def find_glb(name_off):
    i = glb_hhead[id_bucket(name_off)]
    while i >= 0:
        if glb_name[i if i >= 0 else _neg(glb_name, i)] == name_off:
            return i
        i = glb_hnext[i if i >= 0 else _neg(glb_hnext, i)]
    return -1

def is_seen_loc(name_off):
    i = 0
    while i < n_seen_loc:
        if seen_loc[i] == name_off:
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
        pool_push(95)
        pool_push(76)
        u = loc_uid
        digs = _arr(12, _I32); _stk.append(digs)
        nd = 0
        while u > 0:
            digs[_i0 if (_i0 := ((nd := nd + 1) - 1)) >= 0 else _neg(digs, _i0)] = 48 + _cmod(u, 10)
            u = _cdiv(u, 10)
        while nd > 0:
            nd -= 1
            pool_push(digs[nd if nd >= 0 else _neg(digs, nd)])
        pool_push(95)
        k = 0
        while pool[_i0 if (_i0 := name_off + k) >= 0 else _neg(pool, _i0)] != 0:
            ch = pool[_i0 if (_i0 := name_off + k) >= 0 else _neg(pool, _i0)]
            pool_push(ch)
            k += 1
        pool_push(0)
        return start
    finally:
        for _v in _stk: _v.release()

def make_static_ident(name_off):
    global stat_loc_uid
    _stk = []
    try:
        stat_loc_uid += 1
        start = pool_len
        pool_push(95)
        pool_push(83)
        u = stat_loc_uid
        digs = _arr(12, _I32); _stk.append(digs)
        nd = 0
        while u > 0:
            digs[_i0 if (_i0 := ((nd := nd + 1) - 1)) >= 0 else _neg(digs, _i0)] = 48 + _cmod(u, 10)
            u = _cdiv(u, 10)
        while nd > 0:
            nd -= 1
            pool_push(digs[nd if nd >= 0 else _neg(digs, nd)])
        pool_push(95)
        k = 0
        while pool[_i0 if (_i0 := name_off + k) >= 0 else _neg(pool, _i0)] != 0:
            ch = pool[_i0 if (_i0 := name_off + k) >= 0 else _neg(pool, _i0)]
            pool_push(ch)
            k += 1
        pool_push(0)
        return start
    finally:
        for _v in _stk: _v.release()

def sl_ch(c):
    global sl_buf, sl_len, sl_cap
    if sl_len >= sl_cap:
        sl_cap = sl_cap * 2
        sl_buf = grow_u8(sl_buf, sl_len, sl_cap)
    sl_buf[_i0 if (_i0 := ((sl_len := sl_len + 1) - 1)) >= 0 else _neg(sl_buf, _i0)] = c & 255

def sl_str(st):
    i = 0
    while st[i] != 0:
        sl_ch(st[i] & 255)
        i += 1

def sl_int(v):
    _stk = []
    try:
        if v < 0:
            sl_ch(45)
            v = -v
        if v == 0:
            sl_ch(48)
            return
        d = _arr(12, _I32); _stk.append(d)
        nd = 0
        while v > 0:
            d[_i0 if (_i0 := ((nd := nd + 1) - 1)) >= 0 else _neg(d, _i0)] = 48 + _cmod(v, 10)
            v = _cdiv(v, 10)
        while nd > 0:
            nd -= 1
            sl_ch(d[nd if nd >= 0 else _neg(d, nd)])
    finally:
        for _v in _stk: _v.release()

def sl_pool(off):
    i = 0
    while pool[_i0 if (_i0 := off + i) >= 0 else _neg(pool, _i0)] != 0:
        sl_ch(pool[_i0 if (_i0 := off + i) >= 0 else _neg(pool, _i0)])
        i += 1

def sl_ebuf(off):
    i = 0
    while ebuf[_i0 if (_i0 := off + i) >= 0 else _neg(ebuf, _i0)] != 0:
        sl_ch(ebuf[_i0 if (_i0 := off + i) >= 0 else _neg(ebuf, _i0)])
        i += 1

def sl_fmt_tok(bt):
    n = bt_bits(bt)
    u = bt_is_uns(bt)
    if n <= 8:
        sl_str(_str(b"'B'") if u else _str(b"'b'"))
    elif n <= 16:
        sl_str(_str(b"'H'") if u else _str(b"'h'"))
    elif n <= 32:
        sl_str(_str(b"_U32") if u else _str(b"_I32"))
    else:
        sl_str(_str(b"'Q'") if u else _str(b"'q'"))

def add_loc_ex(name_off, is_ptr, bt, arr_n, is_esc, is_param):
    global loc_name, loc_ptr, loc_bt, loc_arr, loc_parr, loc_dim, loc_pta, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, n_loc, loc_cap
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
        loc_parr = grow_i32(loc_parr, n_loc, loc_cap)
        loc_dim = grow_i32(loc_dim, n_loc, loc_cap)
        loc_pta = grow_i32(loc_pta, n_loc, loc_cap)
        loc_esc = grow_i32(loc_esc, n_loc, loc_cap)
        loc_py = grow_i32(loc_py, n_loc, loc_cap)
        loc_has_rng = grow_i32(loc_has_rng, n_loc, loc_cap)
        loc_rlo = grow_i32(loc_rlo, n_loc, loc_cap)
        loc_rhi = grow_i32(loc_rhi, n_loc, loc_cap)
    loc_name[n_loc if n_loc >= 0 else _neg(loc_name, n_loc)] = name_off
    loc_ptr[n_loc if n_loc >= 0 else _neg(loc_ptr, n_loc)] = is_ptr
    loc_bt[n_loc if n_loc >= 0 else _neg(loc_bt, n_loc)] = bt
    loc_arr[n_loc if n_loc >= 0 else _neg(loc_arr, n_loc)] = arr_n
    loc_parr[n_loc if n_loc >= 0 else _neg(loc_parr, n_loc)] = 0
    loc_dim[n_loc if n_loc >= 0 else _neg(loc_dim, n_loc)] = 0
    loc_pta[n_loc if n_loc >= 0 else _neg(loc_pta, n_loc)] = 0
    loc_esc[n_loc if n_loc >= 0 else _neg(loc_esc, n_loc)] = is_esc
    loc_py[n_loc if n_loc >= 0 else _neg(loc_py, n_loc)] = py_off
    if 1 if is_ptr == 0 and bt_has_safe_rng(bt) else 0:
        loc_has_rng[n_loc if n_loc >= 0 else _neg(loc_has_rng, n_loc)] = 1
        loc_rlo[n_loc if n_loc >= 0 else _neg(loc_rlo, n_loc)] = bt_rng_lo(bt)
        loc_rhi[n_loc if n_loc >= 0 else _neg(loc_rhi, n_loc)] = bt_rng_hi(bt)
    else:
        loc_has_rng[n_loc if n_loc >= 0 else _neg(loc_has_rng, n_loc)] = 0
        loc_rlo[n_loc if n_loc >= 0 else _neg(loc_rlo, n_loc)] = 0
        loc_rhi[n_loc if n_loc >= 0 else _neg(loc_rhi, n_loc)] = 0
    n_loc += 1
    if find_td(name_off) >= 0:
        add_td(name_off, -1, 0)

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    add_loc_ex(name_off, is_ptr, bt, arr_n, is_esc, 0)

def is_esc_name(name_off):
    i = 0
    while i < n_esc:
        if esc_name[i] == name_off:
            return 1
        i += 1
    return 0

def is_gesc_name(name_off):
    i = 0
    while i < n_gesc:
        if gesc_name[i] == name_off:
            return 1
        i += 1
    return 0

def prescan_addr_of():
    global pool_len, gesc_name, n_gesc, gesc_cap
    p = 0
    prev_c = 0
    while p < src_len:
        c = src[p if p >= 0 else _neg(src, p)] & 255
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] & 255 == 47 else 0:
            p = p + 2
            while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] & 255 != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] & 255 == 42 else 0:
            p = p + 2
            while 1 if p + 1 < src_len and (0 if (1 if src[p if p >= 0 else _neg(src, p)] & 255 == 42 and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] & 255 == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p = p + 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] & 255 != q else 0:
                if 1 if src[p if p >= 0 else _neg(src, p)] & 255 == 92 and p + 1 < src_len else 0:
                    p = p + 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            prev_c = q
            continue
        if c == 38:
            nc = src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] & 255 if p + 1 < src_len else 0
            is_un = 1 if (1 if (1 if (1 if (1 if nc != 38 and nc != 61 else 0) and (0 if is_alpha(prev_c) else 1) else 0) and (0 if is_digit(prev_c) else 1) else 0) and prev_c != 41 else 0) and prev_c != 93 else 0
            if is_un:
                _L1_q = p + 1
                while 1 if _L1_q < src_len and (1 if (1 if (1 if src[_L1_q if _L1_q >= 0 else _neg(src, _L1_q)] & 255 == 32 or src[_L1_q if _L1_q >= 0 else _neg(src, _L1_q)] & 255 == 9 else 0) or src[_L1_q if _L1_q >= 0 else _neg(src, _L1_q)] & 255 == 10 else 0) or src[_L1_q if _L1_q >= 0 else _neg(src, _L1_q)] & 255 == 13 else 0) else 0:
                    _L1_q += 1
                if 1 if _L1_q < src_len and is_alpha(src[_L1_q if _L1_q >= 0 else _neg(src, _L1_q)] & 255) else 0:
                    start = pool_len
                    h = 0
                    ilen = 0
                    while 1 if _L1_q < src_len and (1 if is_alpha(src[_L1_q if _L1_q >= 0 else _neg(src, _L1_q)] & 255) or is_digit(src[_L1_q if _L1_q >= 0 else _neg(src, _L1_q)] & 255) else 0) else 0:
                        ch = src[_L1_q if _L1_q >= 0 else _neg(src, _L1_q)] & 255
                        pool_push(ch)
                        h = h * 31 + ch & 4095
                        ilen += 1
                        _L1_q += 1
                    pool_push(0)
                    r = _L1_q
                    while 1 if r < src_len and (1 if src[r if r >= 0 else _neg(src, r)] & 255 == 32 or src[r if r >= 0 else _neg(src, r)] & 255 == 9 else 0) else 0:
                        r += 1
                    if 1 if r >= src_len or src[r if r >= 0 else _neg(src, r)] & 255 != 91 else 0:
                        idx_v = intern_id(start, h, ilen)
                        id_off_v = id_off[idx_v if idx_v >= 0 else _neg(id_off, idx_v)]
                        if 0 if is_gesc_name(id_off_v) else 1:
                            if n_gesc >= gesc_cap:
                                gesc_cap = gesc_cap * 2
                                gesc_name = grow_i32(gesc_name, n_gesc, gesc_cap)
                            gesc_name[_i0 if (_i0 := ((n_gesc := n_gesc + 1) - 1)) >= 0 else _neg(gesc_name, _i0)] = id_off_v
                    else:
                        pool_len = start
                    p = _L1_q
                    prev_c = 97
                    continue
            if 1 if nc == 38 or nc == 61 else 0:
                p = p + 2
                prev_c = 38
                continue
            p += 1
            prev_c = 38
            continue
        if 1 if (1 if (1 if c != 32 and c != 9 else 0) and c != 10 else 0) and c != 13 else 0:
            prev_c = c
        p += 1

def is_loc_esc(name_off):
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return loc_esc[idx if idx >= 0 else _neg(loc_esc, idx)]
    g = find_glb(name_off)
    if g >= 0:
        return glb_esc[g if g >= 0 else _neg(glb_esc, g)]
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
    global esc_name, n_esc, esc_cap, fn_has_stack, fn_has_parr
    n_esc = 0
    fn_has_stack = 0
    fn_has_parr = 0
    gi = 0
    while gi < n_glb:
        glb_written[gi] = 0
        gi += 1
    floc_cap = 256
    floc = _cast(_malloc(floc_cap * 4, 3585), _I32)
    n_floc = 0
    k = 1
    k_end = fn_end_pos
    prev_t = 123
    in_decl_stmt = 0
    in_decl_init = 0
    paren_d = 0
    saw_static = 0
    decl_star = 0
    decl_td_ptr = 0
    while k < k_end:
        t = ft_tok[k]
        if 1 if (1 if t == 123 or t == 125 else 0) or t == 59 else 0:
            in_decl_stmt = 0
            in_decl_init = 0
            saw_static = 0
            decl_star = 0
            decl_td_ptr = 0
            prev_t = t
            k += 1
            continue
        if t == 40:
            paren_d += 1
            prev_t = t
            k += 1
            continue
        if t == 41:
            if paren_d > 0:
                paren_d -= 1
            prev_t = t
            k += 1
            continue
        if t == 61:
            if 1 if in_decl_stmt and paren_d == 0 else 0:
                in_decl_init = 1
            prev_t = t
            k += 1
            continue
        if t == 44:
            if 1 if in_decl_stmt and paren_d == 0 else 0:
                in_decl_init = 0
                decl_star = decl_td_ptr
            prev_t = t
            k += 1
            continue
        if t == 42:
            if 1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and paren_d == 0 else 0:
                decl_star = 1
            prev_t = t
            k += 1
            continue
        if t == 91:
            if 1 if (1 if (1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and (0 if saw_static else 1) else 0) and paren_d == 0 else 0) and prev_t != 41 else 0:
                if decl_star:
                    fn_has_parr = 1
                else:
                    fn_has_stack = 1
            prev_t = t
            k += 1
            continue
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if t == 10 or t == 130 else 0) or t == 131 else 0) or t == 132 else 0) or t == 133 else 0) or t == 136 else 0) or t == 137 else 0) or t == 138 else 0) or t == 139 else 0) or t == 141 else 0:
            if t == 136:
                saw_static = 1
            if 1 if paren_d == 0 and t != 141 else 0:
                in_decl_stmt = 1
                in_decl_init = 0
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
            _L1_id_s = ft_id[k]
            if 1 if (1 if (1 if (0 if in_decl_stmt else 1) and paren_d == 0 else 0) and (1 if (1 if prev_t == 123 or prev_t == 59 else 0) or prev_t == 125 else 0) else 0) and find_td(_L1_id_s) >= 0 else 0:
                tdi = find_td(_L1_id_s)
                in_decl_stmt = 1
                in_decl_init = 0
                decl_td_ptr = 1 if td_ptr[tdi if tdi >= 0 else _neg(td_ptr, tdi)] != 0 else 0
                decl_star = decl_td_ptr
                prev_t = 3
                k += 1
                continue
            if 1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and (1 if paren_d == 0 or (1 if paren_d == 1 and prev_t == 42 else 0) else 0) else 0:
                if 1 if (1 if paren_d == 1 or k + 1 >= k_end else 0) or (1 if ft_tok[k + 1] != 41 and ft_tok[k + 1] != 40 else 0) else 0:
                    if n_floc >= floc_cap:
                        floc_cap = floc_cap * 2
                        floc = grow_i32(floc, n_floc, floc_cap)
                    floc[_i0 if (_i0 := ((n_floc := n_floc + 1) - 1)) >= 0 else _neg(floc, _i0)] = _L1_id_s
            else:
                gidx = find_glb(_L1_id_s)
                if 1 if gidx >= 0 and glb_arr[gidx if gidx >= 0 else _neg(glb_arr, gidx)] == 0 else 0:
                    is_fl = 0
                    fi = 0
                    while fi < n_floc:
                        if floc[fi] == _L1_id_s:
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
    _free(floc, 3730)

def is_nn_loc(name_off):
    i = 0
    while i < n_nn_loc:
        if nn_loc_name[i] == name_off:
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
    if 1 if (1 if q < p_end and ft_tok[q if q >= 0 else _neg(ft_tok, q)] == 3 else 0) and ft_id[q if q >= 0 else _neg(ft_id, q)] == vname else 0:
        if 1 if q + 1 < p_end and ft_tok[_i0 if (_i0 := q + 1) >= 0 else _neg(ft_tok, _i0)] == 43 else 0:
            return is_nonneg_atom_tok(q + 2, p_end)
    return 0

def is_ssa_loc(name_off):
    i = 0
    while i < n_ssa_loc:
        if ssa_loc_name[i] == name_off:
            return 1
        i += 1
    return 0

def scan_fn_nonneg_ssa(pnames, nparams):
    global ssa_loc_name, n_ssa_loc, ssa_loc_cap, nn_loc_name, n_nn_loc, nn_loc_cap
    n_nn_loc = 0
    n_ssa_loc = 0
    cap = 128
    nm = _cast(_malloc(cap * 4, 3783), _I32)
    hnext = _cast(_malloc(cap * 4, 3784), _I32)
    nn_seen = _cast(_malloc(cap * 4, 3785), _I32)
    cok = _cast(_malloc(cap * 4, 3786), _I32)
    ssa_seen = _cast(_malloc(cap * 4, 3787), _I32)
    wcnt = _cast(_malloc(cap * 4, 3788), _I32)
    wpos = _cast(_malloc(cap * 4, 3789), _I32)
    wstmt = _cast(_malloc(cap * 4, 3790), _I32)
    fpos = _cast(_malloc(cap * 4, 3791), _I32)
    bad = _cast(_malloc(cap * 4, 3792), _I32)
    hhead = scan_hhead
    nc = 0
    k = 1
    k_end = fn_end_pos
    in_int_decl = 0
    in_ssa_decl = 0
    saw_static = 0
    prev_t = 123
    stmt_id = 0
    while k < k_end:
        t = ft_tok[k]
        if 1 if (1 if t == 59 or t == 123 else 0) or t == 125 else 0:
            in_int_decl = 0
            in_ssa_decl = 0
            saw_static = 0
            stmt_id += 1
            prev_t = t
            k += 1
            continue
        if 1 if t == 40 or t == 41 else 0:
            in_int_decl = 0
            prev_t = t
            k += 1
            continue
        if t == 42:
            in_int_decl = 0
            prev_t = t
            k += 1
            continue
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if t == 10 or t == 11 else 0) or t == 130 else 0) or t == 131 else 0) or t == 132 else 0) or t == 133 else 0) or t == 136 else 0) or t == 137 else 0) or t == 138 else 0) or t == 139 else 0:
            if t == 136:
                saw_static = 1
                in_int_decl = 0
                in_ssa_decl = 0
            elif saw_static:
                in_int_decl = 0
                in_ssa_decl = 0
            elif t == 10:
                if 1 if (1 if k + 1 < k_end and ft_tok[k + 1] != 41 else 0) and ft_tok[k + 1] != 42 else 0:
                    in_int_decl = 1
                in_ssa_decl = 1
            else:
                in_int_decl = 0
                if t != 11:
                    in_ssa_decl = 1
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
            id = ft_id[k]
            hb = id_bucket(id) & 255
            ci = hhead[hb]
            while ci >= 0:
                if nm[ci if ci >= 0 else _neg(nm, ci)] == id:
                    break
                ci = hnext[ci if ci >= 0 else _neg(hnext, ci)]
            is_p = 0
            if 1 if in_int_decl or in_ssa_decl else 0:
                pi = 0
                while pi < nparams:
                    if pnames[pi] == id:
                        is_p = 1
                        break
                    pi += 1
            nt = ft_tok[k + 1] if k + 1 < k_end else 0
            if in_int_decl:
                if 1 if (1 if (0 if is_p else 1) and (0 if is_esc_name(id) else 1) else 0) and nt != 91 else 0:
                    ok_init = 1
                    if nt == 61:
                        ok_init = is_nonneg_atom_tok(k + 2, k_end)
                    if ci < 0:
                        if nc >= cap:
                            cap = cap * 2
                            nm = grow_i32(nm, nc, cap)
                            hnext = grow_i32(hnext, nc, cap)
                            nn_seen = grow_i32(nn_seen, nc, cap)
                            cok = grow_i32(cok, nc, cap)
                            ssa_seen = grow_i32(ssa_seen, nc, cap)
                            wcnt = grow_i32(wcnt, nc, cap)
                            wpos = grow_i32(wpos, nc, cap)
                            wstmt = grow_i32(wstmt, nc, cap)
                            fpos = grow_i32(fpos, nc, cap)
                            bad = grow_i32(bad, nc, cap)
                        ci = ((nc := nc + 1) - 1)
                        nm[ci if ci >= 0 else _neg(nm, ci)] = id
                        hnext[ci if ci >= 0 else _neg(hnext, ci)] = hhead[hb]
                        hhead[hb] = ci
                        nn_seen[ci if ci >= 0 else _neg(nn_seen, ci)] = 1
                        cok[ci if ci >= 0 else _neg(cok, ci)] = ok_init
                        ssa_seen[ci if ci >= 0 else _neg(ssa_seen, ci)] = 0
                        wcnt[ci if ci >= 0 else _neg(wcnt, ci)] = 0
                        wpos[ci if ci >= 0 else _neg(wpos, ci)] = -1
                        wstmt[ci if ci >= 0 else _neg(wstmt, ci)] = -1
                        fpos[ci if ci >= 0 else _neg(fpos, ci)] = -1
                        bad[ci if ci >= 0 else _neg(bad, ci)] = 0
                    elif 0 if nn_seen[ci if ci >= 0 else _neg(nn_seen, ci)] else 1:
                        nn_seen[ci if ci >= 0 else _neg(nn_seen, ci)] = 1
                        cok[ci if ci >= 0 else _neg(cok, ci)] = ok_init
                    else:
                        if 0 if ok_init else 1:
                            cok[ci if ci >= 0 else _neg(cok, ci)] = 0
                else:
                    if 1 if ci >= 0 and nn_seen[ci if ci >= 0 else _neg(nn_seen, ci)] else 0:
                        cok[ci if ci >= 0 else _neg(cok, ci)] = 0
                if nt == 61:
                    in_int_decl = 0
            elif 1 if (1 if ci >= 0 and nn_seen[ci if ci >= 0 else _neg(nn_seen, ci)] else 0) and cok[ci if ci >= 0 else _neg(cok, ci)] else 0:
                if prev_t == 29:
                    cok[ci if ci >= 0 else _neg(cok, ci)] = 0
                elif nt == 29:
                    cok[ci if ci >= 0 else _neg(cok, ci)] = 0
                elif nt == 28:
                    pass
                elif nt == 30:
                    if 0 if is_nonneg_atom_tok(k + 2, k_end) else 1:
                        cok[ci if ci >= 0 else _neg(cok, ci)] = 0
                elif nt == 61:
                    if 0 if is_nonneg_rhs_tok(k + 2, k_end, id) else 1:
                        cok[ci if ci >= 0 else _neg(cok, ci)] = 0
                elif 1 if (1 if nt >= 31 and nt <= 36 else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                    cok[ci if ci >= 0 else _neg(cok, ci)] = 0
            if 1 if (1 if (1 if (1 if in_ssa_decl and (0 if is_p else 1) else 0) and (0 if is_esc_name(id) else 1) else 0) and nt != 91 else 0) and nt != 40 else 0:
                if ci < 0:
                    if nc >= cap:
                        cap = cap * 2
                        nm = grow_i32(nm, nc, cap)
                        hnext = grow_i32(hnext, nc, cap)
                        nn_seen = grow_i32(nn_seen, nc, cap)
                        cok = grow_i32(cok, nc, cap)
                        ssa_seen = grow_i32(ssa_seen, nc, cap)
                        wcnt = grow_i32(wcnt, nc, cap)
                        wpos = grow_i32(wpos, nc, cap)
                        wstmt = grow_i32(wstmt, nc, cap)
                        fpos = grow_i32(fpos, nc, cap)
                        bad = grow_i32(bad, nc, cap)
                    ci = ((nc := nc + 1) - 1)
                    nm[ci if ci >= 0 else _neg(nm, ci)] = id
                    hnext[ci if ci >= 0 else _neg(hnext, ci)] = hhead[hb]
                    hhead[hb] = ci
                    nn_seen[ci if ci >= 0 else _neg(nn_seen, ci)] = 0
                    cok[ci if ci >= 0 else _neg(cok, ci)] = 0
                    ssa_seen[ci if ci >= 0 else _neg(ssa_seen, ci)] = 1
                    wcnt[ci if ci >= 0 else _neg(wcnt, ci)] = 0
                    wpos[ci if ci >= 0 else _neg(wpos, ci)] = -1
                    wstmt[ci if ci >= 0 else _neg(wstmt, ci)] = -1
                    fpos[ci if ci >= 0 else _neg(fpos, ci)] = -1
                    bad[ci if ci >= 0 else _neg(bad, ci)] = 0
                elif 0 if ssa_seen[ci if ci >= 0 else _neg(ssa_seen, ci)] else 1:
                    ssa_seen[ci if ci >= 0 else _neg(ssa_seen, ci)] = 1
                else:
                    bad[ci if ci >= 0 else _neg(bad, ci)] = 1
                if nt == 61:
                    _ainc(wcnt, ci, 1)
                    wpos[ci if ci >= 0 else _neg(wpos, ci)] = k
                    wstmt[ci if ci >= 0 else _neg(wstmt, ci)] = stmt_id
                    in_ssa_decl = 0
                    prev_t = 61
                    k += 2
                    continue
                if nt == 44:
                    prev_t = 44
                    k += 2
                    continue
                in_ssa_decl = 0
                prev_t = 3
                k += 1
                continue
            elif 1 if ci >= 0 and ssa_seen[ci if ci >= 0 else _neg(ssa_seen, ci)] else 0:
                if 1 if prev_t == 28 or prev_t == 29 else 0:
                    bad[ci if ci >= 0 else _neg(bad, ci)] = 1
                elif nt == 61:
                    _ainc(wcnt, ci, 1)
                    if wcnt[ci if ci >= 0 else _neg(wcnt, ci)] == 1:
                        wpos[ci if ci >= 0 else _neg(wpos, ci)] = k
                        wstmt[ci if ci >= 0 else _neg(wstmt, ci)] = stmt_id
                    else:
                        bad[ci if ci >= 0 else _neg(bad, ci)] = 1
                elif 1 if (1 if (1 if nt == 28 or nt == 29 else 0) or (1 if nt >= 30 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                    bad[ci if ci >= 0 else _neg(bad, ci)] = 1
                else:
                    if fpos[ci if ci >= 0 else _neg(fpos, ci)] < 0:
                        fpos[ci if ci >= 0 else _neg(fpos, ci)] = k
                    if 1 if (1 if wpos[ci if ci >= 0 else _neg(wpos, ci)] >= 0 and k > wpos[ci if ci >= 0 else _neg(wpos, ci)] else 0) and wstmt[ci if ci >= 0 else _neg(wstmt, ci)] == stmt_id else 0:
                        bad[ci if ci >= 0 else _neg(bad, ci)] = 1
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    i = 0
    while i < nc:
        if 1 if (1 if nn_seen[i] and cok[i] else 0) and (0 if is_esc_name(nm[i]) else 1) else 0:
            if n_nn_loc >= nn_loc_cap:
                nn_loc_cap = nn_loc_cap * 2
                nn_loc_name = grow_i32(nn_loc_name, n_nn_loc, nn_loc_cap)
            nn_loc_name[_i0 if (_i0 := ((n_nn_loc := n_nn_loc + 1) - 1)) >= 0 else _neg(nn_loc_name, _i0)] = nm[i]
        if 1 if (1 if (1 if ssa_seen[i] and (0 if bad[i] else 1) else 0) and wcnt[i] == 1 else 0) and (1 if fpos[i] < 0 or fpos[i] > wpos[i] else 0) else 0:
            if n_ssa_loc >= ssa_loc_cap:
                ssa_loc_cap = ssa_loc_cap * 2
                ssa_loc_name = grow_i32(ssa_loc_name, n_ssa_loc, ssa_loc_cap)
            ssa_loc_name[_i0 if (_i0 := ((n_ssa_loc := n_ssa_loc + 1) - 1)) >= 0 else _neg(ssa_loc_name, _i0)] = nm[i]
        i += 1
    i = 0
    while i < nc:
        hhead[id_bucket(nm[i]) & 255] = -1
        i += 1
    _free(nm, 3995)
    _free(hnext, 3995)
    _free(nn_seen, 3995)
    _free(cok, 3995)
    _free(ssa_seen, 3996)
    _free(wcnt, 3996)
    _free(wpos, 3996)
    _free(wstmt, 3996)
    _free(fpos, 3996)
    _free(bad, 3996)

def find_fn(name_off):
    i = fn_hhead[id_bucket(name_off)]
    r = -1
    while i >= 0:
        if fn_name[i if i >= 0 else _neg(fn_name, i)] == name_off:
            r = i
        i = fn_hnext[i if i >= 0 else _neg(fn_hnext, i)]
    return r

def reg_fn(name_off, ret_kind, ret_bt, def_kind, is_stat, dline):
    global fn_hnext, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, n_fn, fn_cap, err_count, fn_out_s, fn_out_e, fn_live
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
        fn_hnext = grow_i32(fn_hnext, n_fn, fn_cap)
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
        fn_has_rng = grow_i32(fn_has_rng, n_fn, fn_cap)
        fn_rlo = grow_i32(fn_rlo, n_fn, fn_cap)
        fn_rhi = grow_i32(fn_rhi, n_fn, fn_cap)
        fn_is_empty = grow_i32(fn_is_empty, n_fn, fn_cap)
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
    fh = id_bucket(name_off)
    fn_hnext[n_fn if n_fn >= 0 else _neg(fn_hnext, n_fn)] = fn_hhead[fh]
    fn_hhead[fh] = n_fn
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
    fn_has_rng[n_fn if n_fn >= 0 else _neg(fn_has_rng, n_fn)] = 0
    fn_rlo[n_fn if n_fn >= 0 else _neg(fn_rlo, n_fn)] = 0
    fn_rhi[n_fn if n_fn >= 0 else _neg(fn_rhi, n_fn)] = 0
    fn_is_empty[n_fn if n_fn >= 0 else _neg(fn_is_empty, n_fn)] = 0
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
    i = find_fn(name_off)
    if i >= 0:
        return fn_ret[i if i >= 0 else _neg(fn_ret, i)]
    return 0

def get_fn_ret_bt(name_off):
    i = find_fn(name_off)
    if i >= 0:
        return fn_ret_bt[i if i >= 0 else _neg(fn_ret_bt, i)]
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

def is_sym_parr(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return loc_parr[idx if idx >= 0 else _neg(loc_parr, idx)]
    idx = find_glb(name_off)
    if idx >= 0:
        return glb_parr[idx if idx >= 0 else _neg(glb_parr, idx)]
    return 0

def get_sym_dim(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return loc_dim[idx if idx >= 0 else _neg(loc_dim, idx)]
    idx = find_glb(name_off)
    if idx >= 0:
        return glb_dim[idx if idx >= 0 else _neg(glb_dim, idx)]
    return 0

def get_sym_pta(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return loc_pta[idx if idx >= 0 else _neg(loc_pta, idx)]
    idx = find_glb(name_off)
    if idx >= 0:
        return glb_pta[idx if idx >= 0 else _neg(glb_pta, idx)]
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, inl_sp, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_dim, sub_pta, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, n_eu_calls, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, cg_from, cg_to, n_cg, cg_cap
    if tok == 1:
        cur = epos
        if tok_num_str >= 0:
            epool(tok_num_str)
        else:
            e_int(tok_num)
        eend()
        ip = 0
        idim = 0
        ipta = 0
        ibt = tok_is_uns if tok_is_uns >= 1000 else 6 if tok_is_uns else 1
        isz = bt_size(ibt)
        iprec = 12 if (1 if tok_num_str < 0 and tok_num < 0 else 0) else 100
        inn = 1 if (1 if tok_num_str >= 0 or tok_num >= 0 else 0) else 0
        ic = 1 if (1 if tok_num_str < 0 or tok_num < 214748364 else 0) else 0
        icv = tok_num
        ihr = 0
        ilo = 0
        ihi = 0
        if 1 if ic and rng_safe(icv) else 0:
            ihr = 1
            ilo = icv
            ihi = icv
        next_tok()
        while tok == 91:
            next_tok()
            idx = parse_expr()
            idx = e_mat_cur(idx)
            idx_p = expr_is_ptr
            idx_dim = expr_dim
            idx_pta = expr_pta
            idx_nn = expr_nonneg
            idx_prec = expr_prec
            expect(93)
            base = cur
            base_p = ip
            base_prec = iprec
            bdim = idim
            bpta = ipta
            sub = idx
            ix_prec = idx_prec
            ix_nn = idx_nn
            if 1 if ip == 0 and idx_p != 0 else 0:
                base = idx
                base_p = idx_p
                base_prec = idx_prec
                bdim = idx_dim
                bpta = idx_pta
                sub = cur
                ix_prec = iprec
                ix_nn = inn
            if 1 if bdim > 0 and (1 if bpta != 0 or dim_next[bdim if bdim >= 0 else _neg(dim_next, bdim)] > 0 else 0) else 0:
                st = ptr_elem_stride(bdim, bpta)
                nxt = epos
                e_s6(95, 112, 97, 100, 100, 40)
                ecopy(base)
                ech(44)
                ech(32)
                e_mul_stride(sub, ix_prec, st)
                ech(41)
                eend()
                cur = nxt
                ip = base_p
                idim = bdim if bpta else dim_next[bdim if bdim >= 0 else _neg(dim_next, bdim)]
                ipta = 0
                ibt = 1
                isz = dim_total(idim) * bt_size(base_p)
                iprec = 100
                ic = 0
                icv = 0
                ihr = 0
                ilo = 0
                ihi = 0
                inn = 0
                continue
            if 1 if tok == 28 or tok == 29 else 0:
                is_inc = tok == 28
                next_tok()
                ebt = base_p if (1 if base_p != 0 and base_p != 7 else 0) else 1
                return e_mem_inc(base, sub, ebt, is_inc, 0)
            _L1_nxt = epos
            if 1 if (0 if opt_no_asan else 1) and (0 if ix_nn else 1) else 0:
                e_s4(95, 114, 100, 40)
                ecopy(base)
                ech(44)
                ech(32)
                ecopy(sub)
                ech(41)
            else:
                ecopy_p(base, base_prec, 100)
                ech(91)
                ecopy(sub)
                ech(93)
            eend()
            cur = _L1_nxt
            iprec = 100
            ibt = bt_promote(base_p) if (1 if base_p > 0 and base_p != 7 else 0) else 1
            isz = bt_size(base_p) if (1 if base_p > 0 and base_p != 7 else 0) else 4
            ic = 0
            icv = 0
            if 1 if (1 if base_p > 0 and base_p != 7 else 0) and bt_has_safe_rng(base_p) else 0:
                ihr = 1
                ilo = bt_rng_lo(base_p)
                ihi = bt_rng_hi(base_p)
            else:
                ihr = 0
                ilo = 0
                ihi = 0
            inn = 1 if (1 if (1 if base_p > 0 and base_p != 7 else 0) and bt_is_uns(base_p) else 0) else 0
            ip = 0
            idim = 0
            ipta = 0
        expr_is_ptr = ip
        expr_dim = idim
        expr_pta = ipta
        expr_bt = ibt
        expr_sz = isz
        expr_prec = iprec
        expr_nonneg = inn
        expr_is_const = ic
        expr_cval = icv
        expr_dirty = 0
        expr_dmul = 0
        expr_has_rng = ihr
        expr_lo = ilo
        expr_hi = ihi
        expr_is_var = 0
        return cur
    if tok == 2:
        _L2_cur = epos
        e_py_string()
        eend()
        _L3_ip = 2
        _L4_ibt = 2
        _L5_isz = str_len + 1
        _L6_iprec = 100
        _L7_inn = 0
        _L8_ihr = 0
        _L9_ilo = 0
        _L10_ihi = 0
        next_tok()
        while tok == 91:
            next_tok()
            _L11_idx = parse_expr()
            _L11_idx = e_mat_cur(_L11_idx)
            _L12_idx_nn = expr_nonneg
            expect(93)
            _L13_nxt = epos
            if 1 if (0 if opt_no_asan else 1) and (0 if _L12_idx_nn else 1) else 0:
                e_s4(95, 114, 100, 40)
                ecopy(_L2_cur)
                ech(44)
                ech(32)
                ecopy(_L11_idx)
                ech(41)
            else:
                ecopy_p(_L2_cur, _L6_iprec, 100)
                ech(91)
                ecopy(_L11_idx)
                ech(93)
            eend()
            _L2_cur = _L13_nxt
            _L6_iprec = 100
            _L4_ibt = bt_promote(_L3_ip) if _L3_ip > 0 else 1
            _L5_isz = bt_size(_L3_ip) if _L3_ip > 0 else 4
            if 1 if _L3_ip > 0 and bt_has_safe_rng(_L3_ip) else 0:
                _L8_ihr = 1
                _L9_ilo = bt_rng_lo(_L3_ip)
                _L10_ihi = bt_rng_hi(_L3_ip)
            else:
                _L8_ihr = 0
                _L9_ilo = 0
                _L10_ihi = 0
            _L7_inn = 1 if (1 if _L3_ip > 0 and bt_is_uns(_L3_ip) else 0) else 0
            _L3_ip = 0
        expr_is_ptr = _L3_ip
        expr_dim = 0
        expr_pta = 0
        expr_bt = _L4_ibt
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        expr_has_rng = _L8_ihr
        expr_lo = _L9_ilo
        expr_hi = _L10_ihi
        expr_sz = _L5_isz
        expr_prec = _L6_iprec
        expr_nonneg = _L7_inn
        expr_is_var = 0
        return _L2_cur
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
                    _L14_is_inc = tok == 28
                    next_tok()
                    return e_mem_inc(p_e, -1, p_bt, _L14_is_inc, 0)
            tok_restore(sp_t)
            epos = sp_e
        _L15_cur = parse_expr()
        _L16_ip = expr_is_ptr
        _L17_idim = expr_dim
        _L18_ipta = expr_pta
        _L19_ibt = expr_bt
        _L20_ic = expr_is_const
        _L21_icv = expr_cval
        _L22_ihr = expr_has_rng
        _L23_ilo = expr_lo
        _L24_ihi = expr_hi
        idir = expr_dirty
        idm = expr_dmul
        _L25_isz = expr_sz
        _L26_iprec = expr_prec
        _L27_inn = expr_nonneg
        ivar = expr_is_var
        expect(41)
        while tok == 91:
            next_tok()
            _L28_idx = parse_expr()
            _L28_idx = e_mat_cur(_L28_idx)
            _L29_idx_p = expr_is_ptr
            _L30_idx_dim = expr_dim
            _L31_idx_pta = expr_pta
            _L32_idx_nn = expr_nonneg
            _L33_idx_prec = expr_prec
            expect(93)
            _L34_base = _L15_cur
            _L35_base_p = _L16_ip
            _L36_base_prec = _L26_iprec
            _L37_bdim = _L17_idim
            _L38_bpta = _L18_ipta
            _L39_sub = _L28_idx
            _L40_ix_prec = _L33_idx_prec
            _L41_ix_nn = _L32_idx_nn
            if 1 if _L16_ip == 0 and _L29_idx_p != 0 else 0:
                _L34_base = _L28_idx
                _L35_base_p = _L29_idx_p
                _L36_base_prec = _L33_idx_prec
                _L37_bdim = _L30_idx_dim
                _L38_bpta = _L31_idx_pta
                _L39_sub = _L15_cur
                _L40_ix_prec = _L26_iprec
                _L41_ix_nn = _L27_inn
            if 1 if _L37_bdim > 0 and (1 if _L38_bpta != 0 or dim_next[_L37_bdim if _L37_bdim >= 0 else _neg(dim_next, _L37_bdim)] > 0 else 0) else 0:
                _L42_st = ptr_elem_stride(_L37_bdim, _L38_bpta)
                _L43_nxt = epos
                e_s6(95, 112, 97, 100, 100, 40)
                ecopy(_L34_base)
                ech(44)
                ech(32)
                e_mul_stride(_L39_sub, _L40_ix_prec, _L42_st)
                ech(41)
                eend()
                _L15_cur = _L43_nxt
                _L16_ip = _L35_base_p
                _L17_idim = _L37_bdim if _L38_bpta else dim_next[_L37_bdim if _L37_bdim >= 0 else _neg(dim_next, _L37_bdim)]
                _L18_ipta = 0
                _L19_ibt = 1
                _L25_isz = dim_total(_L17_idim) * bt_size(_L35_base_p)
                _L26_iprec = 100
                _L20_ic = 0
                idir = 0
                idm = 0
                _L22_ihr = 0
                _L23_ilo = 0
                _L24_ihi = 0
                _L27_inn = 0
                ivar = 0
                continue
            if 1 if tok == 28 or tok == 29 else 0:
                _L44_is_inc = tok == 28
                next_tok()
                _L45_ebt = _L35_base_p if (1 if _L35_base_p != 0 and _L35_base_p != 7 else 0) else 1
                return e_mem_inc(_L34_base, _L39_sub, _L45_ebt, _L44_is_inc, 0)
            _L46_nxt = epos
            if 1 if (0 if opt_no_asan else 1) and (0 if _L41_ix_nn else 1) else 0:
                e_s4(95, 114, 100, 40)
                ecopy(_L34_base)
                ech(44)
                ech(32)
                ecopy(_L39_sub)
                ech(41)
            else:
                ecopy_p(_L34_base, _L36_base_prec, 100)
                ech(91)
                ecopy(_L39_sub)
                ech(93)
            eend()
            _L15_cur = _L46_nxt
            _L26_iprec = 100
            _L25_isz = bt_size(_L35_base_p) if (1 if _L35_base_p > 0 and _L35_base_p != 7 else 0) else 4
            _L19_ibt = bt_promote(_L35_base_p) if (1 if _L35_base_p > 0 and _L35_base_p != 7 else 0) else 1
            _L20_ic = 0
            idir = 0
            idm = 0
            if 1 if (1 if _L35_base_p > 0 and _L35_base_p != 7 else 0) and bt_has_safe_rng(_L35_base_p) else 0:
                _L22_ihr = 1
                _L23_ilo = bt_rng_lo(_L35_base_p)
                _L24_ihi = bt_rng_hi(_L35_base_p)
            else:
                _L22_ihr = 0
                _L23_ilo = 0
                _L24_ihi = 0
            _L27_inn = 1 if (1 if (1 if _L35_base_p > 0 and _L35_base_p != 7 else 0) and bt_is_uns(_L35_base_p) else 0) else 0
            ivar = 0
            _L16_ip = 0
            _L17_idim = 0
            _L18_ipta = 0
        expr_is_ptr = _L16_ip
        expr_dim = _L17_idim
        expr_pta = _L18_ipta
        expr_bt = _L19_ibt
        expr_is_const = _L20_ic
        expr_cval = _L21_icv
        expr_has_rng = _L22_ihr
        expr_lo = _L23_ilo
        expr_hi = _L24_ihi
        expr_dirty = idir
        expr_dmul = idm
        expr_sz = _L25_isz
        expr_prec = _L26_iprec
        expr_nonneg = _L27_inn
        expr_is_var = ivar
        return _L15_cur
    if tok == 3:
        name = tok_id
        next_tok()
        if tok == 40:
            call_line = src_line
            prev_calls = n_eu_calls
            next_tok()
            abase = ca_sp
            if ca_sp + 32 > ca_cap:
                ca_cap = ca_cap * 2
                ca_e = grow_i32(ca_e, ca_sp, ca_cap)
                ca_prec = grow_i32(ca_prec, ca_sp, ca_cap)
                ca_bt = grow_i32(ca_bt, ca_sp, ca_cap)
                ca_ptr = grow_i32(ca_ptr, ca_sp, ca_cap)
                ca_c = grow_i32(ca_c, ca_sp, ca_cap)
                ca_cv = grow_i32(ca_cv, ca_sp, ca_cap)
                ca_hr = grow_i32(ca_hr, ca_sp, ca_cap)
                ca_rlo = grow_i32(ca_rlo, ca_sp, ca_cap)
                ca_rhi = grow_i32(ca_rhi, ca_sp, ca_cap)
                ca_nn = grow_i32(ca_nn, ca_sp, ca_cap)
                ca_var = grow_i32(ca_var, ca_sp, ca_cap)
            ca_sp = abase + 32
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
                            ca_e[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_e, _i0)] = ps
                            ca_prec[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_prec, _i0)] = 100
                            ca_bt[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_bt, _i0)] = 2
                            ca_ptr[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_ptr, _i0)] = 2
                            ca_c[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_c, _i0)] = 0
                            ca_cv[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_cv, _i0)] = 0
                            ca_hr[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_hr, _i0)] = 0
                            ca_rlo[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_rlo, _i0)] = 0
                            ca_rhi[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_rhi, _i0)] = 0
                            ca_nn[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_nn, _i0)] = 0
                            ca_var[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_var, _i0)] = 0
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
                    ae_arg = parse_assign()
                    ae_arg = e_mat_cur(ae_arg)
                    ca_e[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_e, _i0)] = ae_arg
                    ca_prec[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_prec, _i0)] = expr_prec
                    ca_bt[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_bt, _i0)] = expr_bt
                    ca_ptr[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_ptr, _i0)] = expr_is_ptr
                    ca_c[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_c, _i0)] = expr_is_const
                    ca_cv[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_cv, _i0)] = expr_cval
                    ca_hr[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_hr, _i0)] = expr_has_rng
                    ca_rlo[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_rlo, _i0)] = expr_lo
                    ca_rhi[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_rhi, _i0)] = expr_hi
                    ca_nn[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_nn, _i0)] = expr_nonneg
                    ca_var[_i0 if (_i0 := abase + nargs) >= 0 else _neg(ca_var, _i0)] = expr_is_var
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
                ecopy_p(ca_e[_i0 if (_i0 := abase + 0) >= 0 else _neg(ca_e, _i0)], ca_prec[_i0 if (_i0 := abase + 0) >= 0 else _neg(ca_prec, _i0)], 8)
                e_s6(32, 38, 32, 52, 50, 57)
                e_s6(52, 57, 54, 55, 50, 57)
                e_s6(53, 41, 46, 98, 105, 116)
                e_s6(95, 108, 101, 110, 103, 116)
                e_s4(104, 40, 41, 0)
                eend()
                ca_sp = abase
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                expr_bt = 1
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 1
                expr_lo = 0
                expr_hi = 32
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
                bind_names = _cast(_malloc(32 * 4, 4545), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 4546), _I32)
                nbind = 0
                k = 0
                while k < nargs:
                    pn = inl_pname[_i0 if (_i0 := pbase + k) >= 0 else _neg(inl_pname, _i0)]
                    pp = inl_pptr[_i0 if (_i0 := pbase + k) >= 0 else _neg(inl_pptr, _i0)]
                    pb = inl_pbt[_i0 if (_i0 := pbase + k) >= 0 else _neg(inl_pbt, _i0)]
                    pdim_k = inl_pdim[_i0 if (_i0 := pbase + k) >= 0 else _neg(inl_pdim, _i0)]
                    ppta_k = inl_ppta[_i0 if (_i0 := pbase + k) >= 0 else _neg(inl_ppta, _i0)]
                    uses = 0
                    ti = ipos
                    while ti < iend:
                        if 1 if inl_tok[ti if ti >= 0 else _neg(inl_tok, ti)] == 3 and pool_eq(inl_id[ti if ti >= 0 else _neg(inl_id, ti)], pn) else 0:
                            uses += 1
                        ti += 1
                    need_pconv = 1 if (1 if (1 if (1 if (1 if pp == 0 and pb != 1 else 0) and pb != 7 else 0) and needs_conv(ca_bt[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_bt, _i0)], pb) else 0) and (0 if (1 if ca_hr[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_hr, _i0)] and rng_fits_bt(ca_rlo[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_rlo, _i0)], ca_rhi[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_rhi, _i0)], pb) else 0) else 1) else 0) else 0
                    ae = ca_e[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_e, _i0)]
                    aprec = ca_prec[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_prec, _i0)]
                    if need_pconv:
                        we = epos
                        e_wrap_bt(ae, aprec, pb)
                        eend()
                        ae = we
                        aprec = expr_prec
                    body_br = 0
                    body_impure = 0
                    ti = ipos
                    while ti < iend:
                        bt_t = inl_tok[ti if ti >= 0 else _neg(inl_tok, ti)]
                        if 1 if (1 if bt_t == 63 or bt_t == 24 else 0) or bt_t == 25 else 0:
                            body_br = 1
                        if 1 if (1 if (1 if (1 if (1 if bt_t == 61 or bt_t == 40 else 0) or bt_t == 28 else 0) or bt_t == 29 else 0) or (1 if bt_t >= 30 and bt_t <= 35 else 0) else 0) or (1 if bt_t >= 141 and bt_t <= 143 else 0) else 0:
                            body_impure = 1
                        ti += 1
                    can_direct = 0
                    if 1 if (1 if ca_c[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_c, _i0)] and (0 if need_pconv else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if ca_var[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_var, _i0)] and (0 if need_pconv else 1) else 0) and (0 if body_impure else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if (0 if need_pconv else 1) and uses == 1 else 0) and nargs == 1 else 0) and (1 if ca_var[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_var, _i0)] or (0 if body_br else 1) else 0) else 0:
                        can_direct = 1
                    if sub_len >= sub_cap:
                        sub_cap = sub_cap * 2
                        sub_name = grow_i32(sub_name, sub_len, sub_cap)
                        sub_ebuf = grow_i32(sub_ebuf, sub_len, sub_cap)
                        sub_first = grow_i32(sub_first, sub_len, sub_cap)
                        sub_prec = grow_i32(sub_prec, sub_len, sub_cap)
                        sub_bt = grow_i32(sub_bt, sub_len, sub_cap)
                        sub_ptr = grow_i32(sub_ptr, sub_len, sub_cap)
                        sub_dim = grow_i32(sub_dim, sub_len, sub_cap)
                        sub_pta = grow_i32(sub_pta, sub_len, sub_cap)
                        sub_nn = grow_i32(sub_nn, sub_len, sub_cap)
                        sub_c = grow_i32(sub_c, sub_len, sub_cap)
                        sub_cv = grow_i32(sub_cv, sub_len, sub_cap)
                        sub_hr = grow_i32(sub_hr, sub_len, sub_cap)
                        sub_rlo = grow_i32(sub_rlo, sub_len, sub_cap)
                        sub_rhi = grow_i32(sub_rhi, sub_len, sub_cap)
                    sub_name[sub_len if sub_len >= 0 else _neg(sub_name, sub_len)] = pn
                    sub_first[sub_len if sub_len >= 0 else _neg(sub_first, sub_len)] = -1
                    if can_direct:
                        sub_ebuf[sub_len if sub_len >= 0 else _neg(sub_ebuf, sub_len)] = ae
                        sub_prec[sub_len if sub_len >= 0 else _neg(sub_prec, sub_len)] = aprec
                        sub_c[sub_len if sub_len >= 0 else _neg(sub_c, sub_len)] = ca_c[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_c, _i0)]
                        sub_cv[sub_len if sub_len >= 0 else _neg(sub_cv, sub_len)] = ca_cv[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_cv, _i0)]
                    elif 1 if (1 if (0 if body_br else 1) and nargs == 1 else 0) and uses >= 1 else 0:
                        tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        fe = epos
                        ech(40)
                        ecopy(tname)
                        e_s4(32, 58, 61, 32)
                        ecopy(ae)
                        ech(41)
                        eend()
                        sub_first[sub_len if sub_len >= 0 else _neg(sub_first, sub_len)] = fe
                        sub_ebuf[sub_len if sub_len >= 0 else _neg(sub_ebuf, sub_len)] = tname
                        sub_prec[sub_len if sub_len >= 0 else _neg(sub_prec, sub_len)] = 100
                        sub_c[sub_len if sub_len >= 0 else _neg(sub_c, sub_len)] = 0
                        sub_cv[sub_len if sub_len >= 0 else _neg(sub_cv, sub_len)] = 0
                    else:
                        _L47_tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        bind_names[nbind] = _L47_tname
                        bind_exprs[nbind] = ae
                        nbind += 1
                        sub_ebuf[sub_len if sub_len >= 0 else _neg(sub_ebuf, sub_len)] = _L47_tname
                        sub_prec[sub_len if sub_len >= 0 else _neg(sub_prec, sub_len)] = 100
                        sub_c[sub_len if sub_len >= 0 else _neg(sub_c, sub_len)] = 0
                        sub_cv[sub_len if sub_len >= 0 else _neg(sub_cv, sub_len)] = 0
                    sub_bt[sub_len if sub_len >= 0 else _neg(sub_bt, sub_len)] = 1 if pp else pb
                    sub_ptr[sub_len if sub_len >= 0 else _neg(sub_ptr, sub_len)] = pp
                    sub_dim[sub_len if sub_len >= 0 else _neg(sub_dim, sub_len)] = pdim_k
                    sub_pta[sub_len if sub_len >= 0 else _neg(sub_pta, sub_len)] = ppta_k
                    sub_nn[sub_len if sub_len >= 0 else _neg(sub_nn, sub_len)] = 1 if (1 if pp == 0 and (1 if bt_is_uns(pb) or (1 if (0 if need_pconv else 1) and ca_nn[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_nn, _i0)] else 0) else 0) else 0) else 0
                    if 1 if (1 if pp == 0 and (0 if need_pconv else 1) else 0) and ca_hr[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_hr, _i0)] else 0:
                        sub_hr[sub_len if sub_len >= 0 else _neg(sub_hr, sub_len)] = 1
                        sub_rlo[sub_len if sub_len >= 0 else _neg(sub_rlo, sub_len)] = ca_rlo[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_rlo, _i0)]
                        sub_rhi[sub_len if sub_len >= 0 else _neg(sub_rhi, sub_len)] = ca_rhi[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_rhi, _i0)]
                    elif 1 if pp == 0 and bt_has_safe_rng(pb) else 0:
                        sub_hr[sub_len if sub_len >= 0 else _neg(sub_hr, sub_len)] = 1
                        sub_rlo[sub_len if sub_len >= 0 else _neg(sub_rlo, sub_len)] = bt_rng_lo(pb)
                        sub_rhi[sub_len if sub_len >= 0 else _neg(sub_rhi, sub_len)] = bt_rng_hi(pb)
                    else:
                        sub_hr[sub_len if sub_len >= 0 else _neg(sub_hr, sub_len)] = 0
                        sub_rlo[sub_len if sub_len >= 0 else _neg(sub_rlo, sub_len)] = 0
                        sub_rhi[sub_len if sub_len >= 0 else _neg(sub_rhi, sub_len)] = 0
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
                body_hr = expr_has_rng
                body_lo = expr_lo
                body_hi = expr_hi
                body_dir = expr_dirty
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
                if 1 if rptr == 0 and rbt != 7 else 0:
                    new_be = e_conv_to(body_e, body_prec, body_bt, body_dir, body_hr, body_lo, body_hi, rbt)
                    if new_be != body_e:
                        body_e = new_be
                        body_prec = expr_prec
                        body_c = 0
                        if bt_has_safe_rng(rbt):
                            body_hr = 1
                            body_lo = bt_rng_lo(rbt)
                            body_hi = bt_rng_hi(rbt)
                        else:
                            body_hr = 0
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
                _free(bind_names, 4702)
                _free(bind_exprs, 4702)
                ca_sp = abase
                expr_is_ptr = rptr
                expr_dim = 0
                expr_pta = 0
                expr_bt = rbt
                expr_sz = 8 if rptr else bt_size(rbt)
                expr_prec = res_prec
                expr_has_rng = body_hr if rptr == 0 else 0
                expr_lo = body_lo
                expr_hi = body_hi
                expr_dirty = 0
                expr_dmul = 0
                expr_nonneg = 1 if (1 if rptr == 0 and (1 if (1 if bt_is_uns(rbt) or body_nn else 0) or (1 if body_hr and body_lo >= 0 else 0) else 0) else 0) else 0
                expr_is_const = body_c if nbind == 0 else 0
                expr_cval = body_cv
                expr_is_var = 0
                return res_e
            _L48_s = epos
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
                ecopy(ca_e[_i0 if (_i0 := abase + i) >= 0 else _neg(ca_e, _i0)])
                i += 1
            if 1 if is_mem_fn(name) and (0 if opt_no_asan else 1) else 0:
                if nargs > 0:
                    ech(44)
                    ech(32)
                e_int(src_line)
            ech(41)
            eend()
            ca_sp = abase
            expr_is_ptr = get_fn_ret(name)
            expr_dim = 0
            expr_pta = 0
            expr_bt = 1 if expr_is_ptr else get_fn_ret_bt(name)
            expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
            expr_prec = 100
            expr_dirty = 0
            expr_dmul = 0
            rfi = find_fn(name)
            if 1 if (1 if (0 if expr_is_ptr else 1) and rfi >= 0 else 0) and fn_has_rng[rfi if rfi >= 0 else _neg(fn_has_rng, rfi)] else 0:
                expr_has_rng = 1
                expr_lo = fn_rlo[rfi if rfi >= 0 else _neg(fn_rlo, rfi)]
                expr_hi = fn_rhi[rfi if rfi >= 0 else _neg(fn_rhi, rfi)]
            elif 0 if expr_is_ptr else 1:
                set_expr_bt_rng(expr_bt)
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
            expr_nonneg = 1 if (1 if (0 if expr_is_ptr else 1) and (1 if bt_is_uns(expr_bt) or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) else 0) else 0
            expr_is_const = 0
            expr_is_var = 0
            return _L48_s
        if 1 if tok == 28 or tok == 29 else 0:
            _L49_is_inc = tok == 28
            eu_note_mod(name)
            next_tok()
            vpk = is_sym_ptr(name)
            vdim = get_sym_dim(name)
            vpta = get_sym_pta(name)
            vbt = get_sym_bt(name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            do_t = 1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) else 0
            _L50_s = epos
            if is_loc_esc(name):
                na = epos
                e_py_ident(name)
                eend()
                return e_mem_inc(na, -1, vbt, _L49_is_inc, 0)
            elif vpk != 0:
                vst = ptr_elem_stride(vdim, vpta)
                pid_n = ((inl_uid := inl_uid + 1) - 1)
                ech(40)
                ech(40)
                ech(95)
                ech(105)
                e_int(pid_n)
                e_s4(32, 58, 61, 32)
                e_py_ident(name)
                e_s4(41, 44, 32, 40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                e_s6(95, 112, 97, 100, 100, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                if 0 if _L49_is_inc else 1:
                    ech(45)
                e_int(vst)
                ech(41)
                e_s6(41, 41, 91, 48, 93, 0)
            elif vu:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                ech(40)
                e_py_ident(name)
                if _L49_is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                e_s4(41, 32, 38, 32)
                e_mask(vn)
                ech(41)
                if _L49_is_inc:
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
                if _L49_is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                if vn != 32:
                    ech(44)
                    ech(32)
                    e_int(vn)
                ech(41)
                ech(41)
                if _L49_is_inc:
                    e_s6(32, 45, 32, 49, 41, 0)
                else:
                    e_s6(32, 43, 32, 49, 41, 0)
            else:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                e_py_ident(name)
                if _L49_is_inc:
                    e_s6(32, 43, 32, 49, 41, 32)
                else:
                    e_s6(32, 45, 32, 49, 41, 32)
                if _L49_is_inc:
                    e_s4(45, 32, 49, 41)
                else:
                    e_s4(43, 32, 49, 41)
            eend()
            expr_is_ptr = vpk
            expr_dim = vdim
            expr_pta = vpta
            expr_bt = 1 if vpk else vbt
            expr_sz = 8 if vpk else bt_size(vbt)
            expr_prec = 8 if vu else 100
            expr_nonneg = vu
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            if vpk == 0:
                set_expr_bt_rng(vbt)
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
            expr_is_var = 0
            return _L50_s
        if tok == 91:
            apk = is_sym_ptr(name)
            aparr = is_sym_parr(name)
            adim = get_sym_dim(name)
            apta = get_sym_pta(name)
            was_md = 1 if adim > 0 else 0
            _L51_cur = -1
            if inl_sp > 0:
                sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
                snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
                si = 0
                while si < snp:
                    if sub_name[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_name, _i0)] == name:
                        sk = sb + si
                        apk = sub_ptr[sk if sk >= 0 else _neg(sub_ptr, sk)]
                        aparr = 0
                        adim = sub_dim[sk if sk >= 0 else _neg(sub_dim, sk)]
                        apta = sub_pta[sk if sk >= 0 else _neg(sub_pta, sk)]
                        was_md = 1 if adim > 0 else 0
                        if sub_first[sk if sk >= 0 else _neg(sub_first, sk)] >= 0:
                            _L51_cur = sub_first[sk if sk >= 0 else _neg(sub_first, sk)]
                            sub_first[sk if sk >= 0 else _neg(sub_first, sk)] = -1
                        else:
                            _L51_cur = sub_ebuf[sk if sk >= 0 else _neg(sub_ebuf, sk)]
                        break
                    si += 1
            if _L51_cur < 0:
                _L51_cur = epos
                if is_loc_esc(name):
                    e_py_ident(name)
                    ech(91)
                    ech(48)
                    ech(93)
                else:
                    e_py_ident(name)
                eend()
            depth = 0
            while tok == 91:
                next_tok()
                _L52_idx = parse_expr()
                _L52_idx = e_mat_cur(_L52_idx)
                _L53_idx_p = expr_is_ptr
                _L54_idx_dim = expr_dim
                _L55_idx_pta = expr_pta
                _L56_idx_nn = expr_nonneg
                idx_var = expr_is_var
                _L57_idx_prec = expr_prec
                expect(93)
                depth += 1
                _L58_base = _L51_cur
                _L59_sub = _L52_idx
                _L60_ix_prec = _L57_idx_prec
                _L61_ix_nn = _L56_idx_nn
                sub_var = idx_var
                _L62_base_prec = 100
                if 1 if (1 if depth == 1 and apk == 0 else 0) and _L53_idx_p != 0 else 0:
                    _L58_base = _L52_idx
                    _L62_base_prec = _L57_idx_prec
                    _L59_sub = _L51_cur
                    _L60_ix_prec = 100
                    _L61_ix_nn = 0
                    sub_var = 0 if is_loc_esc(name) else 1
                    apk = _L53_idx_p
                    adim = _L54_idx_dim
                    apta = _L55_idx_pta
                    if adim > 0:
                        was_md = 1
                if 1 if adim > 0 and (1 if apta != 0 or dim_next[adim if adim >= 0 else _neg(dim_next, adim)] > 0 else 0) else 0:
                    _L63_st = ptr_elem_stride(adim, apta)
                    _L64_nxt = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(_L58_base)
                    ech(44)
                    ech(32)
                    e_mul_stride(_L59_sub, _L60_ix_prec, _L63_st)
                    ech(41)
                    eend()
                    _L51_cur = _L64_nxt
                    adim = adim if apta else dim_next[adim if adim >= 0 else _neg(dim_next, adim)]
                    apta = 0
                    continue
                if 1 if tok == 28 or tok == 29 else 0:
                    _L65_is_inc = tok == 28
                    next_tok()
                    _L66_ebt = apk if (1 if (1 if (1 if depth == 1 or was_md else 0) and apk != 0 else 0) and apk != 7 else 0) else 1
                    return e_mem_inc(_L58_base, _L59_sub, _L66_ebt, _L65_is_inc, 0)
                _L67_nxt = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if _L61_ix_nn else 1) else 0:
                    if 1 if (1 if depth == 1 and (0 if opt_no_inline else 1) else 0) and _L62_base_prec == 100 else 0:
                        ecopy(_L58_base)
                        ech(91)
                        if sub_var:
                            ecopy(_L59_sub)
                            e_s6(32, 105, 102, 32, 0, 0)
                            ecopy(_L59_sub)
                            e_s6(32, 62, 61, 32, 48, 32)
                            e_s6(101, 108, 115, 101, 32, 95)
                            e_s4(110, 101, 103, 40)
                            ecopy(_L58_base)
                            ech(44)
                            ech(32)
                            ecopy(_L59_sub)
                            ech(41)
                        else:
                            e_s6(95, 105, 48, 32, 105, 102)
                            e_s6(32, 40, 95, 105, 48, 32)
                            e_s4(58, 61, 32, 0)
                            ecopy(_L59_sub)
                            e_s6(41, 32, 62, 61, 32, 48)
                            e_s6(32, 101, 108, 115, 101, 32)
                            e_s6(95, 110, 101, 103, 40, 0)
                            ecopy(_L58_base)
                            e_s6(44, 32, 95, 105, 48, 41)
                        ech(93)
                    else:
                        e_s4(95, 114, 100, 40)
                        ecopy(_L58_base)
                        ech(44)
                        ech(32)
                        ecopy(_L59_sub)
                        ech(41)
                else:
                    ecopy_p(_L58_base, _L62_base_prec, 100)
                    ech(91)
                    ecopy(_L59_sub)
                    ech(93)
                eend()
                _L51_cur = _L67_nxt
                adim = 0
                apta = 0
            if adim > 0:
                expr_is_ptr = apk
                expr_dim = adim
                expr_pta = apta
                expr_bt = 1
                expr_sz = 8 if apta else dim_total(adim) * bt_size(apk)
                expr_prec = 100
                expr_nonneg = 0
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_is_var = 0
                return _L51_cur
            if 1 if depth == 1 and aparr != 0 else 0:
                expr_is_ptr = aparr
                expr_dim = 0
                expr_pta = 0
                expr_bt = 1
                expr_sz = 8
                expr_prec = 100
                expr_nonneg = 0
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_is_var = 0
                return _L51_cur
            expr_is_ptr = 0
            expr_dim = 0
            expr_pta = 0
            if 1 if (1 if depth == 2 and aparr != 0 else 0) and aparr != 7 else 0:
                expr_bt = aparr
            else:
                expr_bt = apk if (1 if (1 if (1 if depth == 1 or was_md else 0) and apk != 0 else 0) and apk != 7 else 0) else 1
            expr_sz = bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            set_expr_bt_rng(expr_bt)
            expr_is_var = 0
            return _L51_cur
        if inl_sp > 0:
            _L68_sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
            _L69_snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
            _L70_si = 0
            while _L70_si < _L69_snp:
                if sub_name[_i0 if (_i0 := _L68_sb + _L70_si) >= 0 else _neg(sub_name, _i0)] == name:
                    _L71_k = _L68_sb + _L70_si
                    expr_is_ptr = sub_ptr[_L71_k if _L71_k >= 0 else _neg(sub_ptr, _L71_k)]
                    expr_dim = sub_dim[_L71_k if _L71_k >= 0 else _neg(sub_dim, _L71_k)]
                    expr_pta = sub_pta[_L71_k if _L71_k >= 0 else _neg(sub_pta, _L71_k)]
                    expr_bt = sub_bt[_L71_k if _L71_k >= 0 else _neg(sub_bt, _L71_k)]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = sub_prec[_L71_k if _L71_k >= 0 else _neg(sub_prec, _L71_k)]
                    expr_nonneg = sub_nn[_L71_k if _L71_k >= 0 else _neg(sub_nn, _L71_k)]
                    expr_is_const = sub_c[_L71_k if _L71_k >= 0 else _neg(sub_c, _L71_k)]
                    expr_cval = sub_cv[_L71_k if _L71_k >= 0 else _neg(sub_cv, _L71_k)]
                    expr_has_rng = sub_hr[_L71_k if _L71_k >= 0 else _neg(sub_hr, _L71_k)]
                    expr_lo = sub_rlo[_L71_k if _L71_k >= 0 else _neg(sub_rlo, _L71_k)]
                    expr_hi = sub_rhi[_L71_k if _L71_k >= 0 else _neg(sub_rhi, _L71_k)]
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_is_var = 0
                    if sub_first[_L71_k if _L71_k >= 0 else _neg(sub_first, _L71_k)] >= 0:
                        _L72_fe = sub_first[_L71_k if _L71_k >= 0 else _neg(sub_first, _L71_k)]
                        sub_first[_L71_k if _L71_k >= 0 else _neg(sub_first, _L71_k)] = -1
                        return _L72_fe
                    return sub_ebuf[_L71_k if _L71_k >= 0 else _neg(sub_ebuf, _L71_k)]
                _L70_si += 1
        eu_note_read(name)
        _L73_s = epos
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
        sdim = get_sym_dim(name)
        spta = get_sym_pta(name)
        expr_is_ptr = spk
        expr_dim = sdim
        expr_pta = spta
        expr_bt = sbt if spk == 0 else 1
        if sarr > 0:
            expr_sz = sarr * (8 if is_sym_parr(name) else bt_size(sbt))
        elif spk > 0:
            expr_sz = 8
        else:
            expr_sz = bt_size(sbt)
        expr_prec = 100
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        v_v_li = find_loc(name) if inl_sp == 0 else -1
        if 1 if (1 if spk == 0 and v_v_li >= 0 else 0) and loc_has_rng[v_v_li if v_v_li >= 0 else _neg(loc_has_rng, v_v_li)] else 0:
            expr_has_rng = 1
            expr_lo = loc_rlo[v_v_li if v_v_li >= 0 else _neg(loc_rlo, v_v_li)]
            expr_hi = loc_rhi[v_v_li if v_v_li >= 0 else _neg(loc_rhi, v_v_li)]
        elif spk == 0:
            set_expr_bt_rng(sbt)
        else:
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
        expr_is_var = 1 if (1 if (0 if lesc else 1) and spk == 0 else 0) else 0
        expr_nonneg = 1 if (1 if spk == 0 and (1 if (1 if bt_is_uns(sbt) or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) or (1 if (1 if (0 if lesc else 1) and v_v_li >= 0 else 0) and is_nn_loc(name) else 0) else 0) else 0) else 0
        return _L73_s
    err_loc()
    _fprintf(stderr, "unexpected ")
    err_tok_name(tok)
    _fprintf(stderr, " in expression\n")
    _exit(1)
    return 0

def parse_unary():
    global src_pos, src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, err_count, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, in_sizeof
    if tok == 134:
        next_tok()
        sz = 4
        if tok == 40:
            saved_ft = cur_tok_pos()
            sv_sp = src_pos
            sv_sl = src_line
            sv_tk = tok
            sv_tn = tok_num
            sv_ti = tok_id
            sv_tu = tok_is_uns
            sv_tns = tok_num_str
            next_tok()
            if is_type_start():
                bt = parse_base_type()
                tdim = last_td_dim
                tpta = last_td_pta
                is_p = 1 if (1 if last_td_ptr != 0 and (1 if tdim == 0 or tpta != 0 else 0) else 0) else 0
                while tok == 42:
                    is_p = 1
                    next_tok()
                    if tok == 137:
                        next_tok()
                if tok == 40:
                    next_tok()
                    while tok == 42:
                        is_p = 1
                        tpta = 1
                        next_tok()
                        if tok == 137:
                            next_tok()
                    expect(41)
                mult = 1
                while tok == 91:
                    next_tok()
                    if tok != 93:
                        mult = mult * pc_bor()
                    expect(93)
                expect(41)
                if 1 if is_p or tpta else 0:
                    sz = 8
                elif tdim > 0:
                    sz = dim_total(tdim) * mult * bt_size(bt)
                else:
                    sz = bt_size(bt) * mult
            else:
                if 1 if inl_sp > 0 or ft_mode else 0:
                    tok_restore(saved_ft)
                else:
                    src_pos = sv_sp
                    src_line = sv_sl
                    tok = sv_tk
                    tok_num = sv_tn
                    tok_id = sv_ti
                    tok_is_uns = sv_tu
                    tok_num_str = sv_tns
                saved_epos = epos
                in_sizeof += 1
                parse_unary()
                sz = expr_sz
                in_sizeof -= 1
                epos = saved_epos
        else:
            _L1_saved_epos = epos
            in_sizeof += 1
            parse_unary()
            sz = expr_sz
            in_sizeof -= 1
            epos = _L1_saved_epos
        s = epos
        e_int(sz)
        eend()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = 1
        expr_is_const = 1
        expr_cval = sz
        expr_has_rng = 1
        expr_lo = sz
        expr_hi = sz
        expr_dirty = 0
        expr_dmul = 0
        expr_sz = 4
        expr_prec = 100
        expr_nonneg = 1
        expr_is_var = 0
        return s
    if tok == 40:
        _L2_saved_ft = cur_tok_pos()
        next_tok()
        if is_type_start():
            _L3_bt = parse_base_type()
            _L4_is_p = 1 if last_td_ptr != 0 else 0
            while tok == 42:
                _L4_is_p = 1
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
            ahr = expr_has_rng
            alo = expr_lo
            ahi = expr_hi
            adir = expr_dirty
            if _L4_is_p:
                a = e_mat(a, aprec, abt, adir)
                aprec = expr_prec
                _L5_s = epos
                if 1 if _L3_bt != 0 and _L3_bt != 7 else 0:
                    e_s6(95, 99, 97, 115, 116, 40)
                    ecopy(a)
                    ech(44)
                    ech(32)
                    e_fmt_tok(_L3_bt)
                    ech(41)
                    expr_prec = 100
                else:
                    ecopy(a)
                    expr_prec = aprec
                eend()
                expr_is_ptr = _L3_bt
                expr_dim = 0
                expr_pta = 0
                expr_bt = 1
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_sz = 8
                expr_nonneg = 0
                return _L5_s
            if _L3_bt != 7:
                if adir:
                    bn_ = bt_bits(_L3_bt)
                    abn_ = bt_bits(abt)
                    if bn_ > abn_:
                        a = e_mat(a, aprec, abt, 1)
                        aprec = expr_prec
                        adir = 0
                        if bt_has_safe_rng(abt):
                            ahr = 1
                            alo = bt_rng_lo(abt)
                            ahi = bt_rng_hi(abt)
                        else:
                            ahr = 0
                skip_w = 0
                if 0 if adir else 1:
                    if 1 if _L3_bt != 1 and (0 if needs_conv(abt, _L3_bt) else 1) else 0:
                        skip_w = 1
                    elif 1 if ahr and rng_fits_bt(alo, ahi, _L3_bt) else 0:
                        skip_w = 1
                _L6_s = epos
                if skip_w:
                    ecopy(a)
                    expr_prec = aprec
                else:
                    e_wrap_bt(a, aprec, _L3_bt)
                eend()
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                expr_bt = _L3_bt
                expr_sz = bt_size(_L3_bt)
                expr_dirty = 0
                expr_dmul = 0
                if 1 if skip_w and ahr else 0:
                    expr_has_rng = 1
                    expr_lo = alo
                    expr_hi = ahi
                else:
                    set_expr_bt_rng(_L3_bt)
                expr_nonneg = 1 if (1 if bt_is_uns(_L3_bt) or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) else 0
                expr_is_const = 1 if (1 if skip_w and ac else 0) else 0
                expr_cval = acv
                expr_is_var = 0
                return _L6_s
            else:
                a = e_mat(a, aprec, abt, adir)
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                expr_bt = 1
                expr_sz = 4
                expr_nonneg = ann
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_is_var = 0
                return a
        if 1 if ft_mode or inl_sp > 0 else 0:
            tok_restore(_L2_saved_ft)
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
                apk = is_sym_ptr(name)
                if apk == 0:
                    apk = get_sym_bt(name)
                adim = get_sym_dim(name)
                apta = get_sym_pta(name)
                _L7_cur = epos
                if is_loc_esc(name):
                    e_py_ident(name)
                    ech(91)
                    ech(48)
                    ech(93)
                else:
                    e_py_ident(name)
                eend()
                while tok == 91:
                    next_tok()
                    idx = parse_expr()
                    idx = e_mat_cur(idx)
                    idx_prec = expr_prec
                    expect(93)
                    st = ptr_elem_stride(adim, apta)
                    nxt = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(_L7_cur)
                    ech(44)
                    ech(32)
                    e_mul_stride(idx, idx_prec, st)
                    ech(41)
                    eend()
                    _L7_cur = nxt
                    if adim > 0:
                        if apta != 0:
                            apta = 0
                        else:
                            adim = dim_next[adim if adim >= 0 else _neg(dim_next, adim)]
                expr_is_ptr = apk
                expr_dim = adim
                expr_pta = 1 if adim > 0 else 0
                expr_bt = 1
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_sz = 8
                expr_prec = 100
                expr_nonneg = 0
                expr_is_var = 0
                return _L7_cur
            if find_loc(name) < 0:
                g_i = find_glb(name)
                if 1 if (1 if (1 if g_i >= 0 and glb_ptr[g_i if g_i >= 0 else _neg(glb_ptr, g_i)] == 0 else 0) and glb_arr[g_i if g_i >= 0 else _neg(glb_arr, g_i)] == 0 else 0) and (0 if glb_esc[g_i if g_i >= 0 else _neg(glb_esc, g_i)] else 1) else 0:
                    err_loc()
                    _fprintf(stderr, "address of global scalar '")
                    err_str(name)
                    _fprintf(stderr, "' is not supported\n")
                    err_count += 1
                elif 1 if g_i < 0 and find_ext(name) >= 0 else 0:
                    e_i = find_ext(name)
                    if ext_ptr[e_i if e_i >= 0 else _neg(ext_ptr, e_i)] == 0:
                        err_loc()
                        _fprintf(stderr, "address of global scalar '")
                        err_str(name)
                        _fprintf(stderr, "' is not supported\n")
                        err_count += 1
            _L8_s = epos
            e_py_ident(name)
            eend()
            expr_is_ptr = get_sym_bt(name)
            _L9_adim = get_sym_dim(name)
            _L10_apta = get_sym_pta(name)
            if 1 if _L9_adim > 0 and _L10_apta == 0 else 0:
                expr_dim = _L9_adim
                expr_pta = 1
            else:
                expr_dim = 0
                expr_pta = 0
            expr_bt = 1
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
            expr_sz = 8
            expr_prec = 100
            return _L8_s
        if tok == 42:
            next_tok()
            _L11_a = parse_unary()
            expr_sz = 8
            expr_bt = 1
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
            return _L11_a
        err_loc()
        _fprintf(stderr, "unsupported operand to unary '&'\n")
        _exit(1)
    if tok == 45:
        next_tok()
        _L12_a = parse_unary()
        _L13_abt = bt_promote(expr_bt)
        au = bt_is_uns(_L13_abt)
        an = bt_bits(_L13_abt)
        _L14_aprec = expr_prec
        _L15_ac = expr_is_const
        _L16_acv = expr_cval
        _L17_ahr = expr_has_rng
        _L18_alo = expr_lo
        _L19_ahi = expr_hi
        adm = expr_dmul
        _L20_s = epos
        if au:
            ech(45)
            ecopy_p(_L12_a, _L14_aprec, 13)
            expr_prec = 13
            expr_dirty = 1
            expr_dmul = adm
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
        elif opt_trap:
            if an == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
                ech(45)
                ecopy_p(_L12_a, _L14_aprec, 13)
                ech(41)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
                ech(45)
                ecopy_p(_L12_a, _L14_aprec, 13)
                ech(44)
                ech(32)
                e_int(an)
                ech(41)
            expr_prec = 100
            expr_dirty = 0
            expr_dmul = 0
            if 1 if _L17_ahr and _L18_alo > -1073741824 else 0:
                expr_has_rng = 1
                expr_lo = -_L19_ahi
                expr_hi = -_L18_alo
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
        else:
            ech(45)
            ecopy_p(_L12_a, _L14_aprec, 13)
            expr_prec = 13
            expr_dirty = 0
            expr_dmul = 0
            if 1 if _L17_ahr and _L18_alo > -1073741824 else 0:
                expr_has_rng = 1
                expr_lo = -_L19_ahi
                expr_hi = -_L18_alo
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
        eend()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = _L13_abt
        expr_sz = bt_size(_L13_abt)
        expr_nonneg = 1 if (1 if au or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) else 0
        expr_is_const = 1 if (1 if (0 if au else 1) and _L15_ac else 0) else 0
        expr_cval = -_L16_acv
        expr_is_var = 0
        return _L20_s
    if tok == 43:
        next_tok()
        _L21_a = parse_unary()
        expr_bt = bt_promote(expr_bt)
        expr_sz = bt_size(expr_bt)
        return _L21_a
    if tok == 33:
        next_tok()
        _L22_a = parse_unary()
        _L22_a = e_mat_cur(_L22_a)
        _L23_aprec = expr_prec
        _L24_s = epos
        e_s6(48, 32, 105, 102, 32, 0)
        ecopy_p(_L22_a, _L23_aprec, 2)
        e_s6(32, 101, 108, 115, 101, 32)
        ech(49)
        eend()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = 1
        expr_sz = 4
        expr_prec = 1
        expr_nonneg = 1
        expr_is_const = 0
        expr_has_rng = 1
        expr_lo = 0
        expr_hi = 1
        expr_dirty = 0
        expr_dmul = 0
        expr_is_var = 0
        return _L24_s
    if tok == 126:
        next_tok()
        _L25_a = parse_unary()
        _L26_abt = bt_promote(expr_bt)
        _L27_au = bt_is_uns(_L26_abt)
        _L28_aprec = expr_prec
        _L29_adm = expr_dmul
        _L30_s = epos
        ech(126)
        ecopy_p(_L25_a, _L28_aprec, 13)
        expr_prec = 13
        eend()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = _L26_abt
        expr_sz = bt_size(_L26_abt)
        expr_nonneg = _L27_au
        expr_is_const = 0
        expr_dirty = 1 if _L27_au else 0
        expr_dmul = _L29_adm if _L27_au else 0
        expr_has_rng = 0
        expr_lo = 0
        expr_hi = 0
        expr_is_var = 0
        return _L30_s
    if tok == 42:
        next_tok()
        _L31_a = parse_unary()
        _L31_a = e_mat_cur(_L31_a)
        ap = expr_is_ptr
        _L32_adim = expr_dim
        _L33_apta = expr_pta
        _L34_aprec = expr_prec
        if 1 if _L32_adim > 0 and (1 if _L33_apta != 0 or dim_next[_L32_adim if _L32_adim >= 0 else _neg(dim_next, _L32_adim)] > 0 else 0) else 0:
            ndim = _L32_adim if _L33_apta else dim_next[_L32_adim if _L32_adim >= 0 else _neg(dim_next, _L32_adim)]
            expr_is_ptr = ap
            expr_dim = ndim
            expr_pta = 0
            expr_bt = 1
            expr_sz = dim_total(ndim) * bt_size(ap)
            expr_prec = _L34_aprec
            expr_nonneg = 0
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
            expr_is_var = 0
            return _L31_a
        _L35_s = epos
        ecopy_p(_L31_a, _L34_aprec, 100)
        ech(91)
        ech(48)
        ech(93)
        eend()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = ap if (1 if ap != 0 and ap != 7 else 0) else 1
        expr_sz = bt_size(expr_bt)
        expr_prec = 100
        expr_nonneg = bt_is_uns(expr_bt)
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        set_expr_bt_rng(expr_bt)
        expr_is_var = 0
        return _L35_s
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
                _L36_p_e = parse_unary()
                _L37_p_bt = expr_is_ptr
                expect(41)
                return e_mem_inc(_L36_p_e, -1, _L37_p_bt, is_inc, 1)
            if tok == 3:
                aname = tok_id
                next_tok()
                if tok == 91:
                    next_tok()
                    _L38_idx = parse_expr()
                    expect(93)
                    expect(41)
                    _L39_cur = epos
                    e_py_ident(aname)
                    eend()
                    return e_mem_inc(_L39_cur, _L38_idx, is_sym_ptr(aname), is_inc, 1)
            err_loc()
            _fprintf(stderr, "invalid lvalue for prefix ++/--\n")
            _exit(1)
        _L40_name = tok_id
        eu_note_mod(_L40_name)
        next_tok()
        if tok == 91:
            _L41_apk = is_sym_ptr(_L40_name)
            _L42_adim = get_sym_dim(_L40_name)
            _L43_apta = get_sym_pta(_L40_name)
            _L44_cur = epos
            e_py_ident(_L40_name)
            eend()
            while 1:
                next_tok()
                _L45_idx = parse_expr()
                _L45_idx = e_mat_cur(_L45_idx)
                _L46_idx_prec = expr_prec
                expect(93)
                if 1 if (1 if tok == 91 and _L42_adim > 0 else 0) and (1 if _L43_apta != 0 or dim_next[_L42_adim if _L42_adim >= 0 else _neg(dim_next, _L42_adim)] > 0 else 0) else 0:
                    _L47_st = ptr_elem_stride(_L42_adim, _L43_apta)
                    _L48_nxt = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(_L44_cur)
                    ech(44)
                    ech(32)
                    e_mul_stride(_L45_idx, _L46_idx_prec, _L47_st)
                    ech(41)
                    eend()
                    _L44_cur = _L48_nxt
                    _L42_adim = _L42_adim if _L43_apta else dim_next[_L42_adim if _L42_adim >= 0 else _neg(dim_next, _L42_adim)]
                    _L43_apta = 0
                    continue
                return e_mem_inc(_L44_cur, _L45_idx, _L41_apk, is_inc, 1)
        vpk = is_sym_ptr(_L40_name)
        vdim = get_sym_dim(_L40_name)
        vpta = get_sym_pta(_L40_name)
        vbt = get_sym_bt(_L40_name)
        vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
        vn = bt_bits(vbt)
        _L49_s = epos
        if is_loc_esc(_L40_name):
            na = epos
            e_py_ident(_L40_name)
            eend()
            return e_mem_inc(na, -1, vbt, is_inc, 1)
        elif vpk != 0:
            vst = ptr_elem_stride(vdim, vpta)
            ech(40)
            e_py_ident(_L40_name)
            e_s4(32, 58, 61, 32)
            e_s6(95, 112, 97, 100, 100, 40)
            e_py_ident(_L40_name)
            ech(44)
            ech(32)
            if 0 if is_inc else 1:
                ech(45)
            e_int(vst)
            ech(41)
            ech(41)
        elif vu:
            ech(40)
            e_py_ident(_L40_name)
            e_s4(32, 58, 61, 32)
            ech(40)
            e_py_ident(_L40_name)
            if is_inc:
                e_s4(32, 43, 32, 49)
            else:
                e_s4(32, 45, 32, 49)
            e_s4(41, 32, 38, 32)
            e_mask(vn)
            ech(41)
        elif 1 if opt_trap and vpk == 0 else 0:
            ech(40)
            e_py_ident(_L40_name)
            e_s4(32, 58, 61, 32)
            if vn == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
            e_py_ident(_L40_name)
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
            e_py_ident(_L40_name)
            e_s4(32, 58, 61, 32)
            e_py_ident(_L40_name)
            if is_inc:
                e_s4(32, 43, 32, 49)
            else:
                e_s4(32, 45, 32, 49)
            ech(41)
        eend()
        expr_is_ptr = vpk
        expr_dim = vdim
        expr_pta = vpta
        expr_bt = 1 if vpk else vbt
        expr_sz = 8 if vpk else bt_size(vbt)
        expr_prec = 100
        expr_nonneg = vu
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        if vpk == 0:
            set_expr_bt_rng(vbt)
        else:
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
        expr_is_var = 0
        return _L49_s
    return parse_primary()

def prep_bin_op(e, prec, bt, dir, res_bt):
    global expr_prec
    is_u = bt_is_uns(res_bt)
    rn_ = bt_bits(res_bt)
    bn_ = bt_bits(bt)
    if 1 if dir and (1 if (0 if is_u else 1) or rn_ > bn_ else 0) else 0:
        e = e_mat(e, prec, bt, 1)
        prec = expr_prec
        dir = 0
    if 1 if is_u and (0 if bt_is_uns(bt) else 1) else 0:
        s = epos
        e_wrap_bt(e, prec, res_bt)
        eend()
        return s
    expr_prec = prec
    return e

def parse_mul():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_unary()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while 1 if (1 if tok == 42 or tok == 47 else 0) or tok == 37 else 0:
        ldim = 0
        lpta = 0
        op = tok
        next_tok()
        b = parse_unary()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        rc = expr_is_const
        rcv = expr_cval
        rhr = expr_has_rng
        rlo = expr_lo
        rhi = expr_hi
        rdir = expr_dirty
        rdm = expr_dmul
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        rn = bt_bits(res_bt)
        if op == 42:
            lbn_ = bt_bits(lbt)
            rbn_ = bt_bits(rbt)
            if 1 if ldir and (1 if (1 if (0 if is_u else 1) or rn > lbn_ else 0) or ldm else 0) else 0:
                a = e_mat(a, lprec, lbt, 1)
                lprec = expr_prec
                ldir = 0
                ldm = 0
                if bt_has_safe_rng(lbt):
                    lhr = 1
                    llo = bt_rng_lo(lbt)
                    lhi = bt_rng_hi(lbt)
                else:
                    lhr = 0
            if 1 if rdir and (1 if (1 if (0 if is_u else 1) or rn > rbn_ else 0) or rdm else 0) else 0:
                b = e_mat(b, rprec, rbt, 1)
                rprec = expr_prec
                rdir = 0
                rdm = 0
                if bt_has_safe_rng(rbt):
                    rhr = 1
                    rlo = bt_rng_lo(rbt)
                    rhi = bt_rng_hi(rbt)
                else:
                    rhr = 0
        else:
            if ldir:
                a = e_mat(a, lprec, lbt, 1)
                lprec = expr_prec
                ldir = 0
                ldm = 0
                if bt_has_safe_rng(lbt):
                    lhr = 1
                    llo = bt_rng_lo(lbt)
                    lhi = bt_rng_hi(lbt)
                else:
                    lhr = 0
            if rdir:
                b = e_mat(b, rprec, rbt, 1)
                rprec = expr_prec
                rdir = 0
                rdm = 0
                if bt_has_safe_rng(rbt):
                    rhr = 1
                    rlo = bt_rng_lo(rbt)
                    rhi = bt_rng_hi(rbt)
                else:
                    rhr = 0
        nhr = 0
        nlo = 0
        nhi = 0
        if op == 42:
            if 1 if (1 if (1 if (1 if (0 if ldir else 1) and (0 if rdir else 1) else 0) and lhr else 0) and rhr else 0) and rng_mul_ok(llo, lhi, rlo, rhi) else 0:
                p1 = llo * rlo
                p2 = llo * rhi
                p3 = lhi * rlo
                p4 = lhi * rhi
                nlo = p1
                if p2 < nlo:
                    nlo = p2
                if p3 < nlo:
                    nlo = p3
                if p4 < nlo:
                    nlo = p4
                nhi = p1
                if p2 > nhi:
                    nhi = p2
                if p3 > nhi:
                    nhi = p3
                if p4 > nhi:
                    nhi = p4
                if 1 if rng_safe(nlo) and rng_safe(nhi) else 0:
                    nhr = 1
        elif op == 47:
            if 1 if (1 if lhr and rc else 0) and rcv > 0 else 0:
                nlo = _cdiv(llo, rcv)
                nhi = _cdiv(lhi, rcv)
                nhr = 1
            elif 1 if is_u and bt_has_safe_rng(res_bt) else 0:
                nhr = 1
                nlo = 0
                nhi = bt_rng_hi(res_bt)
        else:
            if 1 if (1 if rc and rcv > 0 else 0) and rng_safe(rcv) else 0:
                nhr = 1
                nlo = 0 if (1 if (1 if is_u or lnn else 0) or (1 if lhr and llo >= 0 else 0) else 0) else -(rcv - 1)
                nhi = rcv - 1
            elif 1 if is_u and bt_has_safe_rng(res_bt) else 0:
                nhr = 1
                nlo = 0
                nhi = bt_rng_hi(res_bt)
        s = epos
        ndir = 0
        ndm = 0
        if op == 42:
            if is_u:
                ecopy_p(a, lprec, 11)
                e_s4(32, 42, 32, 0)
                ecopy_p(b, rprec, 12)
                lprec = 11
                if 1 if nhr and rng_fits_bt(nlo, nhi, res_bt) else 0:
                    ndir = 0
                    ndm = 0
                else:
                    ndir = 1
                    ndm = 1
                    nhr = 0
            elif 1 if opt_trap and (0 if (1 if nhr and rng_fits_bt(nlo, nhi, res_bt) else 0) else 1) else 0:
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
        lhr = nhr
        llo = nlo
        lhi = nhi
        ldir = ndir
        ldm = ndm
        lnn = 1 if (1 if (1 if is_u or (1 if lnn and rnn else 0) else 0) or (1 if lhr and llo >= 0 else 0) else 0) else 0
        lc = 0
        lcv = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    return a

def parse_add():
    global inl_uid, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_mul()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while 1 if tok == 43 or tok == 45 else 0:
        op = tok
        next_tok()
        b = parse_mul()
        rp = expr_is_ptr
        rdim = expr_dim
        rpta = expr_pta
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        rhr = expr_has_rng
        rlo = expr_lo
        rhi = expr_hi
        rdir = expr_dirty
        rdm = expr_dmul
        if 1 if lp and (0 if rp else 1) else 0:
            if rdir:
                b = e_mat(b, rprec, rbt, 1)
                rprec = expr_prec
                rdir = 0
            st = ptr_elem_stride(ldim, lpta)
            s = epos
            e_s6(95, 112, 97, 100, 100, 40)
            ecopy(a)
            ech(44)
            ech(32)
            if op == 45:
                if st > 1:
                    ech(45)
                    ech(40)
                    e_mul_stride(b, rprec, st)
                    ech(41)
                else:
                    ech(45)
                    ecopy_p(b, rprec, 13)
            else:
                e_mul_stride(b, rprec, st)
            ech(41)
            eend()
            a = s
            if 1 if ldim > 0 and lpta == 0 else 0:
                ldim = dim_next[ldim if ldim >= 0 else _neg(dim_next, ldim)]
                lpta = 1 if ldim > 0 else 0
            lbt = 1
            lsz = 8
            lprec = 100
            lnn = 0
            lc = 0
            lcv = 0
            lhr = 0
            llo = 0
            lhi = 0
            ldir = 0
            ldm = 0
        elif 1 if (1 if (0 if lp else 1) and rp else 0) and op == 43 else 0:
            if ldir:
                a = e_mat(a, lprec, lbt, 1)
                lprec = expr_prec
                ldir = 0
            _L1_st = ptr_elem_stride(rdim, rpta)
            _L2_s = epos
            e_s6(95, 112, 97, 100, 100, 40)
            ecopy(b)
            ech(44)
            ech(32)
            e_mul_stride(a, lprec, _L1_st)
            ech(41)
            eend()
            a = _L2_s
            lp = rp
            if 1 if rdim > 0 and rpta == 0 else 0:
                ldim = dim_next[rdim if rdim >= 0 else _neg(dim_next, rdim)]
                lpta = 1 if ldim > 0 else 0
            else:
                ldim = rdim
                lpta = rpta
            lbt = 1
            lsz = 8
            lprec = 100
            lnn = 0
            lc = 0
            lcv = 0
            lhr = 0
            llo = 0
            lhi = 0
            ldir = 0
            ldm = 0
        elif 1 if (1 if lp and rp else 0) and op == 45 else 0:
            _L3_st = ptr_elem_stride(ldim, lpta)
            _L4_s = epos
            id1 = ((inl_uid := inl_uid + 1) - 1)
            id2 = ((inl_uid := inl_uid + 1) - 1)
            ech(40)
            ech(40)
            ech(95)
            ech(105)
            e_int(id1)
            e_s4(32, 58, 61, 32)
            ecopy(a)
            e_s4(41, 44, 32, 40)
            ech(95)
            ech(105)
            e_int(id2)
            e_s4(32, 58, 61, 32)
            ecopy(b)
            e_s4(41, 44, 32, 40)
            ech(40)
            ech(95)
            ech(105)
            e_int(id1)
            e_s6(46, 111, 32, 105, 102, 32)
            e_s6(95, 105, 115, 105, 110, 115)
            e_s6(116, 97, 110, 99, 101, 40)
            ech(95)
            ech(105)
            e_int(id1)
            e_s6(44, 32, 95, 80, 116, 114)
            e_s6(41, 32, 101, 108, 115, 101)
            e_s4(32, 48, 41, 32)
            e_s4(45, 32, 40, 95)
            ech(105)
            e_int(id2)
            e_s6(46, 111, 32, 105, 102, 32)
            e_s6(95, 105, 115, 105, 110, 115)
            e_s6(116, 97, 110, 99, 101, 40)
            ech(95)
            ech(105)
            e_int(id2)
            e_s6(44, 32, 95, 80, 116, 114)
            e_s6(41, 32, 101, 108, 115, 101)
            e_s4(32, 48, 41, 41)
            if _L3_st > 1:
                e_s4(32, 47, 47, 32)
                e_int(_L3_st)
            e_s4(41, 91, 50, 93)
            eend()
            a = _L4_s
            lp = 0
            ldim = 0
            lpta = 0
            lbt = 1
            lsz = 4
            lprec = 100
            lnn = 0
            lc = 0
            lcv = 0
            lhr = 0
            llo = 0
            lhi = 0
            ldir = 0
            ldm = 0
        else:
            res_bt = bt_uac(lbt, rbt)
            is_u = bt_is_uns(res_bt)
            rn = bt_bits(res_bt)
            lbn_ = bt_bits(lbt)
            rbn_ = bt_bits(rbt)
            if 1 if ldir and (1 if (0 if is_u else 1) or rn > lbn_ else 0) else 0:
                a = e_mat(a, lprec, lbt, 1)
                lprec = expr_prec
                ldir = 0
                ldm = 0
                if bt_has_safe_rng(lbt):
                    lhr = 1
                    llo = bt_rng_lo(lbt)
                    lhi = bt_rng_hi(lbt)
                else:
                    lhr = 0
            if 1 if rdir and (1 if (0 if is_u else 1) or rn > rbn_ else 0) else 0:
                b = e_mat(b, rprec, rbt, 1)
                rprec = expr_prec
                rdir = 0
                rdm = 0
                if bt_has_safe_rng(rbt):
                    rhr = 1
                    rlo = bt_rng_lo(rbt)
                    rhi = bt_rng_hi(rbt)
                else:
                    rhr = 0
            nhr = 0
            nlo = 0
            nhi = 0
            if 1 if (1 if (1 if (0 if ldir else 1) and (0 if rdir else 1) else 0) and lhr else 0) and rhr else 0:
                if 1 if (1 if op == 43 and safe_add_ok(llo, rlo) else 0) and safe_add_ok(lhi, rhi) else 0:
                    nlo = llo + rlo
                    nhi = lhi + rhi
                    nhr = 1
                elif 1 if (1 if op == 45 and safe_sub_ok(llo, rhi) else 0) and safe_sub_ok(lhi, rlo) else 0:
                    nlo = llo - rhi
                    nhi = lhi - rlo
                    nhr = 1
            _L5_s = epos
            ndir = 0
            ndm = 0
            if is_u:
                ecopy_p(a, lprec, 10)
                ech(32)
                ech(op)
                ech(32)
                ecopy_p(b, rprec, 11)
                lprec = 10
                if 1 if nhr and rng_fits_bt(nlo, nhi, res_bt) else 0:
                    ndir = 0
                    ndm = 0
                else:
                    ndir = 1
                    ndm = 1 if (1 if ldm or rdm else 0) else 0
                    nhr = 0
            elif 1 if opt_trap and (0 if (1 if nhr and rng_fits_bt(nlo, nhi, res_bt) else 0) else 1) else 0:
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
            a = _L5_s
            lp = 0
            ldim = 0
            lpta = 0
            lbt = res_bt
            lsz = bt_size(res_bt)
            lhr = nhr
            llo = nlo
            lhi = nhi
            ldir = ndir
            ldm = ndm
            lnn = 1 if (1 if (1 if is_u or (1 if (1 if op == 43 and lnn else 0) and rnn else 0) else 0) or (1 if lhr and llo >= 0 else 0) else 0) else 0
            lc = 0
            lcv = 0
            expr_is_var = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    return a

def parse_shift():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_add()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while 1 if tok == 26 or tok == 27 else 0:
        ldim = 0
        lpta = 0
        op = tok
        next_tok()
        b = parse_add()
        b = e_mat_cur(b)
        rprec = expr_prec
        rc = expr_is_const
        rcv = expr_cval
        res_bt = bt_promote(lbt)
        is_u = bt_is_uns(res_bt)
        rn = bt_bits(res_bt)
        lbn_ = bt_bits(lbt)
        if 1 if ldir and (1 if (1 if (1 if op == 27 or opt_trap else 0) or (0 if is_u else 1) else 0) or rn > lbn_ else 0) else 0:
            a = e_mat(a, lprec, lbt, 1)
            lprec = expr_prec
            ldir = 0
            ldm = 0
            if bt_has_safe_rng(lbt):
                lhr = 1
                llo = bt_rng_lo(lbt)
                lhi = bt_rng_hi(lbt)
            else:
                lhr = 0
        nhr = 0
        nlo = 0
        nhi = 0
        if 1 if (1 if (1 if (1 if (0 if ldir else 1) and lhr else 0) and rc else 0) and rcv >= 0 else 0) and rcv < 30 else 0:
            if op == 26:
                if 1 if llo >= 0 and lhi <= 1073741823 >> rcv else 0:
                    nlo = llo << rcv
                    nhi = lhi << rcv
                    nhr = 1
            else:
                nlo = c_asr(llo, rcv)
                nhi = c_asr(lhi, rcv)
                nhr = 1
        s = epos
        ndir = 0
        ndm = 0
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
            if 1 if (1 if is_u and (0 if nhr else 1) else 0) and bt_has_safe_rng(res_bt) else 0:
                nhr = 1
                nlo = 0
                nhi = bt_rng_hi(res_bt)
        else:
            ecopy_p(a, lprec, 9)
            if op == 26:
                e_s4(32, 60, 60, 32)
            else:
                e_s4(32, 62, 62, 32)
            ecopy_p(b, rprec, 10)
            lprec = 9
            if 1 if op == 26 and is_u else 0:
                if 1 if nhr and rng_fits_bt(nlo, nhi, res_bt) else 0:
                    ndir = 0
                    ndm = 0
                else:
                    ndir = 1
                    ndm = ldm
                    nhr = 0
            elif 1 if (1 if (1 if op == 27 and is_u else 0) and (0 if nhr else 1) else 0) and bt_has_safe_rng(res_bt) else 0:
                nhr = 1
                nlo = 0
                nhi = bt_rng_hi(res_bt)
        eend()
        a = s
        lp = 0
        lbt = res_bt
        lsz = bt_size(res_bt)
        lhr = nhr
        llo = nlo
        lhi = nhi
        ldir = ndir
        ldm = ndm
        lnn = 1 if (1 if (1 if is_u or (1 if op == 27 and lnn else 0) else 0) or (1 if lhr and llo >= 0 else 0) else 0) else 0
        lc = 0
        lcv = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    return a

def parse_rel():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_shift()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while 1 if (1 if (1 if tok == 60 or tok == 62 else 0) or tok == 22 else 0) or tok == 23 else 0:
        ldim = 0
        lpta = 0
        op = tok
        next_tok()
        b = parse_shift()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        rdir = expr_dirty
        if ldir:
            a = e_mat(a, lprec, lbt, 1)
            lprec = expr_prec
            ldir = 0
            ldm = 0
        if rdir:
            b = e_mat(b, rprec, rbt, 1)
            rprec = expr_prec
            rdir = 0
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
            _L1_saved_p = expr_prec
            e_wrap_bt(b, rprec, res_bt)
            expr_prec = _L1_saved_p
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
        lhr = 1
        llo = 0
        lhi = 1
        ldir = 0
        ldm = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    if lprec == 5:
        expr_nonneg = 1
        expr_is_var = 0
    return a

def parse_eq():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_rel()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while 1 if tok == 20 or tok == 21 else 0:
        ldim = 0
        lpta = 0
        op = tok
        next_tok()
        b = parse_rel()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        rdir = expr_dirty
        if ldir:
            a = e_mat(a, lprec, lbt, 1)
            lprec = expr_prec
            ldir = 0
            ldm = 0
        if rdir:
            b = e_mat(b, rprec, rbt, 1)
            rprec = expr_prec
            rdir = 0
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
            _L1_saved_p = expr_prec
            e_wrap_bt(b, rprec, res_bt)
            expr_prec = _L1_saved_p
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
        lhr = 1
        llo = 0
        lhi = 1
        ldir = 0
        ldm = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    if lprec == 5:
        expr_nonneg = 1
        expr_is_var = 0
    return a

def parse_bitand():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_eq()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while tok == 38:
        ldim = 0
        lpta = 0
        next_tok()
        b = parse_eq()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        rc = expr_is_const
        rcv = expr_cval
        rhr = expr_has_rng
        rlo = expr_lo
        rhi = expr_hi
        rdir = expr_dirty
        rdm = expr_dmul
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        rc_clears = 1 if (1 if (1 if (1 if rc and rcv >= 0 else 0) and rng_safe(rcv) else 0) and (1 if (0 if is_u else 1) or rng_fits_bt(0, rcv, res_bt) else 0) else 0) else 0
        lc_clears = 1 if (1 if (1 if (1 if lc and lcv >= 0 else 0) and rng_safe(lcv) else 0) and (1 if (0 if is_u else 1) or rng_fits_bt(0, lcv, res_bt) else 0) else 0) else 0
        rn_ = bt_bits(res_bt)
        lbn_ = bt_bits(lbt)
        rbn_ = bt_bits(rbt)
        if 1 if ldir and (1 if (0 if is_u else 1) or (1 if rn_ > lbn_ and (0 if (1 if rc_clears and rng_fits_bt(0, rcv, lbt) else 0) else 1) else 0) else 0) else 0:
            a = e_mat(a, lprec, lbt, 1)
            lprec = expr_prec
            ldir = 0
            ldm = 0
        if 1 if rdir and (1 if (0 if is_u else 1) or (1 if rn_ > rbn_ and (0 if (1 if lc_clears and rng_fits_bt(0, lcv, rbt) else 0) else 1) else 0) else 0) else 0:
            b = e_mat(b, rprec, rbt, 1)
            rprec = expr_prec
            rdir = 0
            rdm = 0
        s = epos
        if 1 if (1 if is_u and (0 if bt_is_uns(lbt) else 1) else 0) and (0 if rc_clears else 1) else 0:
            e_wrap_bt(a, lprec, res_bt)
        else:
            ecopy_p(a, lprec, 8)
        e_s4(32, 38, 32, 0)
        if 1 if (1 if is_u and (0 if bt_is_uns(rbt) else 1) else 0) and (0 if lc_clears else 1) else 0:
            e_wrap_bt(b, rprec, res_bt)
        else:
            ecopy_p(b, rprec, 9)
        eend()
        nhr = 0
        nlo = 0
        nhi = 0
        ndir = 0
        ndm = 0
        if rc_clears:
            nhr = 1
            nlo = 0
            nhi = rcv
            ndir = 0
            ndm = 0
        elif lc_clears:
            nhr = 1
            nlo = 0
            nhi = lcv
            ndir = 0
            ndm = 0
        else:
            ndir = 1 if (1 if is_u and (1 if ldir or rdir else 0) else 0) else 0
            ndm = (1 if (1 if ldm or rdm else 0) else 0) if ndir else 0
            if 0 if ndir else 1:
                if 1 if (1 if (1 if lhr and llo >= 0 else 0) and rhr else 0) and rlo >= 0 else 0:
                    nhr = 1
                    nlo = 0
                    nhi = lhi if lhi < rhi else rhi
                elif 1 if lhr and llo >= 0 else 0:
                    nhr = 1
                    nlo = 0
                    nhi = lhi
                elif 1 if rhr and rlo >= 0 else 0:
                    nhr = 1
                    nlo = 0
                    nhi = rhi
                elif 1 if is_u and bt_has_safe_rng(res_bt) else 0:
                    nhr = 1
                    nlo = 0
                    nhi = bt_rng_hi(res_bt)
        a = s
        lp = 0
        lbt = res_bt
        lsz = bt_size(res_bt)
        lprec = 8
        lhr = nhr
        llo = nlo
        lhi = nhi
        ldir = ndir
        ldm = ndm
        lnn = 1 if (1 if (1 if (1 if is_u or lnn else 0) or rnn else 0) or (1 if lhr and llo >= 0 else 0) else 0) else 0
        lc = 0
        lcv = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    return a

def parse_bitxor():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitand()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while tok == 94:
        ldim = 0
        lpta = 0
        next_tok()
        b = parse_bitand()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        rhr = expr_has_rng
        rlo = expr_lo
        rhi = expr_hi
        rdir = expr_dirty
        rdm = expr_dmul
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        rn_ = bt_bits(res_bt)
        lbn_ = bt_bits(lbt)
        rbn_ = bt_bits(rbt)
        if 1 if ldir and (1 if (0 if is_u else 1) or rn_ > lbn_ else 0) else 0:
            a = e_mat(a, lprec, lbt, 1)
            lprec = expr_prec
            ldir = 0
            ldm = 0
        if 1 if rdir and (1 if (0 if is_u else 1) or rn_ > rbn_ else 0) else 0:
            b = e_mat(b, rprec, rbt, 1)
            rprec = expr_prec
            rdir = 0
            rdm = 0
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
        ndir = 1 if (1 if is_u and (1 if ldir or rdir else 0) else 0) else 0
        ndm = (1 if (1 if ldm or rdm else 0) else 0) if ndir else 0
        nhr = 0
        nlo = 0
        nhi = 0
        if 0 if ndir else 1:
            if 1 if (1 if (1 if lhr and llo >= 0 else 0) and rhr else 0) and rlo >= 0 else 0:
                mx = lhi if lhi > rhi else rhi
                nhr = 1
                nlo = 0
                nhi = rng_bitor_hi(mx)
            elif 1 if is_u and bt_has_safe_rng(res_bt) else 0:
                nhr = 1
                nlo = 0
                nhi = bt_rng_hi(res_bt)
        a = s
        lp = 0
        lbt = res_bt
        lsz = bt_size(res_bt)
        lprec = 7
        lhr = nhr
        llo = nlo
        lhi = nhi
        ldir = ndir
        ldm = ndm
        lnn = 1 if (1 if (1 if is_u or (1 if lnn and rnn else 0) else 0) or (1 if lhr and llo >= 0 else 0) else 0) else 0
        lc = 0
        lcv = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    return a

def parse_bitor():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitxor()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while tok == 124:
        ldim = 0
        lpta = 0
        next_tok()
        b = parse_bitxor()
        rbt = expr_bt
        rprec = expr_prec
        rnn = expr_nonneg
        rhr = expr_has_rng
        rlo = expr_lo
        rhi = expr_hi
        rdir = expr_dirty
        rdm = expr_dmul
        res_bt = bt_uac(lbt, rbt)
        is_u = bt_is_uns(res_bt)
        rn_ = bt_bits(res_bt)
        lbn_ = bt_bits(lbt)
        rbn_ = bt_bits(rbt)
        if 1 if ldir and (1 if (0 if is_u else 1) or rn_ > lbn_ else 0) else 0:
            a = e_mat(a, lprec, lbt, 1)
            lprec = expr_prec
            ldir = 0
            ldm = 0
        if 1 if rdir and (1 if (0 if is_u else 1) or rn_ > rbn_ else 0) else 0:
            b = e_mat(b, rprec, rbt, 1)
            rprec = expr_prec
            rdir = 0
            rdm = 0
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
        ndir = 1 if (1 if is_u and (1 if ldir or rdir else 0) else 0) else 0
        ndm = (1 if (1 if ldm or rdm else 0) else 0) if ndir else 0
        nhr = 0
        nlo = 0
        nhi = 0
        if 0 if ndir else 1:
            if 1 if (1 if (1 if lhr and llo >= 0 else 0) and rhr else 0) and rlo >= 0 else 0:
                mx = lhi if lhi > rhi else rhi
                nhr = 1
                nlo = 0
                nhi = rng_bitor_hi(mx)
            elif 1 if is_u and bt_has_safe_rng(res_bt) else 0:
                nhr = 1
                nlo = 0
                nhi = bt_rng_hi(res_bt)
        a = s
        lp = 0
        lbt = res_bt
        lsz = bt_size(res_bt)
        lprec = 6
        lhr = nhr
        llo = nlo
        lhi = nhi
        ldir = ndir
        ldm = ndm
        lnn = 1 if (1 if (1 if is_u or (1 if lnn and rnn else 0) else 0) or (1 if lhr and llo >= 0 else 0) else 0) else 0
        lc = 0
        lcv = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    return a

def parse_and():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitor()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while tok == 24:
        ldim = 0
        lpta = 0
        if ldir:
            a = e_mat(a, lprec, lbt, 1)
            lprec = expr_prec
            ldir = 0
            ldm = 0
        next_tok()
        eu_reset()
        b = parse_bitor()
        b = e_mat_cur(b)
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
        lhr = 1
        llo = 0
        lhi = 1
        ldir = 0
        ldm = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    return a

def parse_or():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_and()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    lprec = expr_prec
    lnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    while tok == 25:
        ldim = 0
        lpta = 0
        if ldir:
            a = e_mat(a, lprec, lbt, 1)
            lprec = expr_prec
            ldir = 0
            ldm = 0
        next_tok()
        eu_reset()
        b = parse_and()
        b = e_mat_cur(b)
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
        lhr = 1
        llo = 0
        lhi = 1
        ldir = 0
        ldm = 0
        expr_is_var = 0
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = lprec
    expr_nonneg = lnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    return a

def parse_ternary():
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    c = parse_or()
    lp = expr_is_ptr
    ldim = expr_dim
    lpta = expr_pta
    lbt = expr_bt
    lsz = expr_sz
    cprec = expr_prec
    cnn = expr_nonneg
    lc = expr_is_const
    lcv = expr_cval
    lhr = expr_has_rng
    llo = expr_lo
    lhi = expr_hi
    ldir = expr_dirty
    ldm = expr_dmul
    if tok == 63:
        if ldir:
            c = e_mat(c, cprec, lbt, 1)
            cprec = expr_prec
            ldir = 0
            ldm = 0
        next_tok()
        eu_reset()
        tv = parse_expr()
        tv = e_mat_cur(tv)
        tp = expr_is_ptr
        tdim = expr_dim
        tpta = expr_pta
        tbt = expr_bt
        tprec = expr_prec
        tnn = expr_nonneg
        thr = expr_has_rng
        tlo = expr_lo
        thi = expr_hi
        expect(58)
        eu_reset()
        fv = parse_ternary()
        fv = e_mat_cur(fv)
        fbt = expr_bt
        fprec = expr_prec
        fnn = expr_nonneg
        fhr = expr_has_rng
        flo = expr_lo
        fhi = expr_hi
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
        expr_dim = tdim
        expr_pta = tpta
        expr_bt = res_bt
        expr_sz = 8 if tp else bt_size(res_bt)
        expr_prec = 1
        expr_dirty = 0
        expr_dmul = 0
        if 1 if (1 if (1 if (0 if tp else 1) and thr else 0) and fhr else 0) and (0 if (1 if is_u and (1 if (0 if bt_is_uns(tbt) else 1) or (0 if bt_is_uns(fbt) else 1) else 0) else 0) else 1) else 0:
            expr_has_rng = 1
            expr_lo = tlo if tlo < flo else flo
            expr_hi = thi if thi > fhi else fhi
        elif 1 if (1 if (0 if tp else 1) and is_u else 0) and bt_has_safe_rng(res_bt) else 0:
            set_expr_bt_rng(res_bt)
        else:
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
        expr_nonneg = 1 if (1 if (1 if is_u or (1 if tnn and fnn else 0) else 0) or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) else 0
        expr_is_const = 0
        expr_is_var = 0
        return s
    expr_is_ptr = lp
    expr_dim = ldim
    expr_pta = lpta
    expr_bt = lbt
    expr_sz = lsz
    expr_prec = cprec
    expr_nonneg = cnn
    expr_is_const = lc
    expr_cval = lcv
    expr_has_rng = lhr
    expr_lo = llo
    expr_hi = lhi
    expr_dirty = ldir
    expr_dmul = ldm
    return c

def parse_assign():
    global epos, n_eu_mod, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    if 1 if tok == 42 and (1 if ft_mode or inl_sp > 0 else 0) else 0:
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
            rhr = expr_has_rng
            rlo = expr_lo
            rhi = expr_hi
            rdir = expr_dirty
            if op != 61:
                rhs = e_mat(rhs, rprec, rbt, rdir)
                rprec = expr_prec
                return e_mem_aug(lhs, lhs_var, -1, 1, 1, lptr_bt, op, rhs, rbt, rprec)
            cv_rhs = e_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, lptr_bt)
            s = epos
            e_s6(95, 97, 115, 101, 116, 40)
            ecopy(lhs)
            e_s4(44, 32, 48, 44)
            ech(32)
            ecopy(cv_rhs)
            ech(41)
            eend()
            expr_is_ptr = 0
            expr_dim = 0
            expr_pta = 0
            expr_bt = lptr_bt if (1 if lptr_bt != 0 and lptr_bt != 7 else 0) else 1
            expr_sz = bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            set_expr_bt_rng(expr_bt)
            expr_is_var = 0
            return s
        tok_restore(saved_ft)
        epos = saved_epos
    if 1 if tok == 1 and (1 if ft_mode or inl_sp > 0 else 0) else 0:
        _L1_saved_ft = cur_tok_pos()
        _L2_saved_epos = epos
        n_e = epos
        if tok_num_str >= 0:
            epool(tok_num_str)
        else:
            e_int(tok_num)
        eend()
        n_nn = 1 if (1 if tok_num_str >= 0 or tok_num >= 0 else 0) else 0
        next_tok()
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
                base = parse_expr()
                base = e_mat_cur(base)
                bpk = expr_is_ptr
                expect(93)
                _L3_op = tok
                next_tok()
                _L4_rhs = parse_assign()
                _L5_rbt = expr_bt
                _L6_rprec = expr_prec
                _L7_rhr = expr_has_rng
                _L8_rlo = expr_lo
                _L9_rhi = expr_hi
                _L10_rdir = expr_dirty
                if _L3_op != 61:
                    _L4_rhs = e_mat(_L4_rhs, _L6_rprec, _L5_rbt, _L10_rdir)
                    _L6_rprec = expr_prec
                    return e_mem_aug(base, 0, n_e, 1, n_nn, bpk, _L3_op, _L4_rhs, _L5_rbt, _L6_rprec)
                _L11_cv_rhs = e_conv_to(_L4_rhs, _L6_rprec, _L5_rbt, _L10_rdir, _L7_rhr, _L8_rlo, _L9_rhi, bpk)
                _L12_s = epos
                e_s6(95, 97, 115, 101, 116, 40)
                ecopy(base)
                ech(44)
                ech(32)
                ecopy(n_e)
                ech(44)
                ech(32)
                ecopy(_L11_cv_rhs)
                ech(41)
                eend()
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                expr_bt = bpk if (1 if bpk != 0 and bpk != 7 else 0) else 1
                expr_sz = bt_size(expr_bt)
                expr_prec = 100
                expr_nonneg = bt_is_uns(expr_bt)
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                set_expr_bt_rng(expr_bt)
                expr_is_var = 0
                return _L12_s
        tok_restore(_L1_saved_ft)
        epos = _L2_saved_epos
    if 1 if tok == 40 and (1 if ft_mode or inl_sp > 0 else 0) else 0:
        _L13_saved_ft = cur_tok_pos()
        _L14_saved_epos = epos
        pd = 1
        _L15_p = cur_tok_pos()
        _L16_pend = cur_tok_end()
        while 1 if _L15_p < _L16_pend and pd > 0 else 0:
            if tok_at(_L15_p) == 40:
                pd += 1
            elif tok_at(_L15_p) == 41:
                pd -= 1
            _L15_p += 1
        if 1 if _L15_p < _L16_pend and tok_at(_L15_p) == 91 else 0:
            n_br = 0
            while 1 if _L15_p < _L16_pend and tok_at(_L15_p) == 91 else 0:
                bd = 1
                _L15_p += 1
                while 1 if _L15_p < _L16_pend and bd > 0 else 0:
                    if tok_at(_L15_p) == 91:
                        bd += 1
                    elif tok_at(_L15_p) == 93:
                        bd -= 1
                    _L15_p += 1
                n_br += 1
            if 1 if _L15_p < _L16_pend and is_assign_op(tok_at(_L15_p)) else 0:
                next_tok()
                _L17_lhs = parse_expr()
                _L17_lhs = e_mat_cur(_L17_lhs)
                lp = expr_is_ptr
                ldim = expr_dim
                lpta = expr_pta
                lnn = expr_nonneg
                expect(41)
                cur = _L17_lhs
                _L18_bpk = lp
                bdim = ldim
                bpta = lpta
                sub_e = 0
                ix_nn = 0
                bi = 0
                while bi < n_br:
                    expect(91)
                    idx = parse_expr()
                    idx = e_mat_cur(idx)
                    idx_p = expr_is_ptr
                    idx_dim = expr_dim
                    idx_pta = expr_pta
                    idx_nn = expr_nonneg
                    idx_prec = expr_prec
                    expect(93)
                    if 1 if (1 if bi == 0 and _L18_bpk == 0 else 0) and idx_p != 0 else 0:
                        tmp_c = cur
                        cur = idx
                        _L18_bpk = idx_p
                        bdim = idx_dim
                        bpta = idx_pta
                        idx = tmp_c
                        idx_nn = lnn
                        idx_prec = 100
                    if bi < n_br - 1:
                        st = ptr_elem_stride(bdim, bpta)
                        nxt = epos
                        e_s6(95, 112, 97, 100, 100, 40)
                        ecopy(cur)
                        ech(44)
                        ech(32)
                        e_mul_stride(idx, idx_prec, st)
                        ech(41)
                        eend()
                        cur = nxt
                        if bdim > 0:
                            bdim = bdim if bpta else dim_next[bdim if bdim >= 0 else _neg(dim_next, bdim)]
                            bpta = 0
                    else:
                        sub_e = idx
                        ix_nn = idx_nn
                    bi += 1
                _L19_op = tok
                next_tok()
                _L20_rhs = parse_assign()
                _L21_rbt = expr_bt
                _L22_rprec = expr_prec
                _L23_rhr = expr_has_rng
                _L24_rlo = expr_lo
                _L25_rhi = expr_hi
                _L26_rdir = expr_dirty
                if _L19_op != 61:
                    _L20_rhs = e_mat(_L20_rhs, _L22_rprec, _L21_rbt, _L26_rdir)
                    _L22_rprec = expr_prec
                    return e_mem_aug(cur, 0, sub_e, 0, ix_nn, _L18_bpk, _L19_op, _L20_rhs, _L21_rbt, _L22_rprec)
                _L27_cv_rhs = e_conv_to(_L20_rhs, _L22_rprec, _L21_rbt, _L26_rdir, _L23_rhr, _L24_rlo, _L25_rhi, _L18_bpk)
                _L28_s = epos
                e_s6(95, 97, 115, 101, 116, 40)
                ecopy(cur)
                ech(44)
                ech(32)
                ecopy(sub_e)
                ech(44)
                ech(32)
                ecopy(_L27_cv_rhs)
                ech(41)
                eend()
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                expr_bt = _L18_bpk if (1 if _L18_bpk != 0 and _L18_bpk != 7 else 0) else 1
                expr_sz = bt_size(expr_bt)
                expr_prec = 100
                expr_nonneg = bt_is_uns(expr_bt)
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                set_expr_bt_rng(expr_bt)
                expr_is_var = 0
                return _L28_s
        tok_restore(_L13_saved_ft)
        epos = _L14_saved_epos
    if 1 if tok == 3 and (1 if ft_mode or inl_sp > 0 else 0) else 0:
        _L29_saved_ft = cur_tok_pos()
        name = tok_id
        next_tok()
        if is_assign_op(tok):
            _L30_op = tok
            next_tok()
            _L31_rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            if 1 if n_eu_mod < 120 and (0 if eu_has(eu_mod, n_eu_mod, name) else 1) else 0:
                eu_mod[_i0 if (_i0 := ((n_eu_mod := n_eu_mod + 1) - 1)) >= 0 else _neg(eu_mod, _i0)] = name
            _L32_rbt = expr_bt
            _L33_rprec = expr_prec
            _L34_rhr = expr_has_rng
            _L35_rlo = expr_lo
            _L36_rhi = expr_hi
            _L37_rdir = expr_dirty
            if _L30_op != 61:
                _L31_rhs = e_mat(_L31_rhs, _L33_rprec, _L32_rbt, _L37_rdir)
                _L33_rprec = expr_prec
                _L37_rdir = 0
            lpk = is_sym_ptr(name)
            _L38_ldim = get_sym_dim(name)
            _L39_lpta = get_sym_pta(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            lesc = is_loc_esc(name)
            do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            _L40_s = epos
            if lesc:
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                e_s4(44, 32, 48, 44)
                ech(32)
                if _L30_op == 61:
                    cv_e = e_conv_to(_L31_rhs, _L33_rprec, _L32_rbt, _L37_rdir, _L34_rhr, _L35_rlo, _L36_rhi, lbt) if lpk == 0 else e_mat(_L31_rhs, _L33_rprec, _L32_rbt, _L37_rdir)
                    ecopy(cv_e)
                elif _L30_op == 30:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 43, 32)
                    ecopy_p(_L31_rhs, _L33_rprec, 11)
                    if do_t:
                        ech(41)
                elif _L30_op == 31:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 45, 32)
                    ecopy_p(_L31_rhs, _L33_rprec, 11)
                    if do_t:
                        ech(41)
                elif _L30_op == 32:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 42, 32)
                    ecopy_p(_L31_rhs, _L33_rprec, 12)
                    if do_t:
                        ech(41)
                elif _L30_op == 33:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_s6(95, 99, 100, 105, 118, 40)
                    e_py_ident(name)
                    e_s4(91, 48, 93, 44)
                    ech(32)
                    ecopy(_L31_rhs)
                    ech(41)
                    if do_t:
                        ech(41)
                elif _L30_op == 34:
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    e_s4(91, 48, 93, 44)
                    ech(32)
                    ecopy(_L31_rhs)
                    ech(41)
                elif _L30_op == 35:
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 44)
                        ech(32)
                        ecopy(_L31_rhs)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(60, 60, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 10)
                elif _L30_op == 36:
                    if do_t:
                        e_s6(95, 115, 104, 114, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 44)
                        ech(32)
                        ecopy(_L31_rhs)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(62, 62, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 10)
                elif _L30_op == 141:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 38, 32)
                    ecopy_p(_L31_rhs, _L33_rprec, 8)
                elif _L30_op == 142:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 124, 32)
                    ecopy_p(_L31_rhs, _L33_rprec, 6)
                else:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 94, 32)
                    ecopy_p(_L31_rhs, _L33_rprec, 7)
                ech(41)
            else:
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                if _L30_op == 61:
                    if 1 if (1 if lpk != 0 and lpk != 7 else 0) and expr_is_ptr != lpk else 0:
                        e_s6(95, 99, 97, 115, 116, 40)
                        ecopy(_L31_rhs)
                        ech(44)
                        ech(32)
                        e_fmt_tok(lpk)
                        ech(41)
                    elif lpk == 0:
                        _L41_cv_e = e_conv_to(_L31_rhs, _L33_rprec, _L32_rbt, _L37_rdir, _L34_rhr, _L35_rlo, _L36_rhi, lbt)
                        ecopy(_L41_cv_e)
                    else:
                        _L42_cv_e = e_mat(_L31_rhs, _L33_rprec, _L32_rbt, _L37_rdir)
                        ecopy(_L42_cv_e)
                elif _L30_op == 30:
                    if lpk != 0:
                        lst = ptr_elem_stride(_L38_ldim, _L39_lpta)
                        e_s6(95, 112, 97, 100, 100, 40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        e_mul_stride(_L31_rhs, _L33_rprec, lst)
                        ech(41)
                    else:
                        if do_t:
                            e_s6(95, 99, 104, 107, 51, 50)
                            ech(40)
                        e_py_ident(name)
                        e_s4(32, 43, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 11)
                        if do_t:
                            ech(41)
                elif _L30_op == 31:
                    if lpk != 0:
                        _L43_lst = ptr_elem_stride(_L38_ldim, _L39_lpta)
                        e_s6(95, 112, 97, 100, 100, 40)
                        e_py_ident(name)
                        e_s4(44, 32, 45, 40)
                        e_mul_stride(_L31_rhs, _L33_rprec, _L43_lst)
                        ech(41)
                        ech(41)
                    else:
                        if do_t:
                            e_s6(95, 99, 104, 107, 51, 50)
                            ech(40)
                        e_py_ident(name)
                        e_s4(32, 45, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 11)
                        if do_t:
                            ech(41)
                elif _L30_op == 32:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(_L31_rhs, _L33_rprec, 12)
                    if do_t:
                        ech(41)
                elif _L30_op == 33:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_s6(95, 99, 100, 105, 118, 40)
                    e_py_ident(name)
                    ech(44)
                    ech(32)
                    ecopy(_L31_rhs)
                    ech(41)
                    if do_t:
                        ech(41)
                elif _L30_op == 34:
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    ech(44)
                    ech(32)
                    ecopy(_L31_rhs)
                    ech(41)
                elif _L30_op == 35:
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(_L31_rhs)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(32, 60, 60, 32)
                        ecopy_p(_L31_rhs, _L33_rprec, 10)
                elif _L30_op == 36:
                    if 1 if lu and opt_trap else 0:
                        e_s6(95, 115, 104, 114, 117, 40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(_L31_rhs)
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
                        ecopy(_L31_rhs)
                        if ln != 32:
                            ech(44)
                            ech(32)
                            e_int(ln)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(32, 62, 62, 32)
                        ecopy_p(_L31_rhs, _L33_rprec, 10)
                elif _L30_op == 141:
                    e_py_ident(name)
                    e_s4(32, 38, 32, 0)
                    ecopy_p(_L31_rhs, _L33_rprec, 8)
                elif _L30_op == 142:
                    if lu:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 6)
                        e_s4(41, 32, 38, 32)
                        e_mask(ln)
                    else:
                        e_py_ident(name)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 6)
                else:
                    if lu:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 7)
                        e_s4(41, 32, 38, 32)
                        e_mask(ln)
                    else:
                        e_py_ident(name)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 7)
                ech(41)
            eend()
            expr_is_ptr = lpk
            expr_dim = _L38_ldim
            expr_pta = _L39_lpta
            expr_bt = 1 if lpk else lbt
            expr_sz = 8 if lpk else bt_size(lbt)
            expr_prec = 100
            expr_nonneg = lu
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            if lpk == 0:
                set_expr_bt_rng(lbt)
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
            expr_is_var = 0
            return _L40_s
        if tok == 91:
            _L44_p = cur_tok_pos()
            _L45_pend = cur_tok_end()
            _L46_n_br = 0
            while 1:
                _L47_depth = 1
                while 1 if _L44_p < _L45_pend and _L47_depth > 0 else 0:
                    if tok_at(_L44_p) == 91:
                        _L47_depth += 1
                    elif tok_at(_L44_p) == 93:
                        _L47_depth -= 1
                    _L44_p += 1
                _L46_n_br += 1
                if 1 if _L44_p < _L45_pend and tok_at(_L44_p) == 91 else 0:
                    _L44_p += 1
                    continue
                break
            if 1 if _L44_p < _L45_pend and is_assign_op(tok_at(_L44_p)) else 0:
                apk = is_sym_ptr(name)
                aparr = is_sym_parr(name)
                adim = get_sym_dim(name)
                apta = get_sym_pta(name)
                arr_e = epos
                if is_loc_esc(name):
                    e_py_ident(name)
                    ech(91)
                    ech(48)
                    ech(93)
                else:
                    e_py_ident(name)
                eend()
                base_e = arr_e
                base_var = 0 if is_loc_esc(name) else 1
                _L48_sub_e = 0
                sub_var = 0
                _L49_ix_nn = 0
                _L50_bi = 0
                while _L50_bi < _L46_n_br:
                    expect(91)
                    _L51_idx = parse_expr()
                    _L51_idx = e_mat_cur(_L51_idx)
                    _L52_idx_p = expr_is_ptr
                    _L53_idx_dim = expr_dim
                    _L54_idx_pta = expr_pta
                    _L55_idx_nn = expr_nonneg
                    _L56_idx_prec = expr_prec
                    idx_var = 1 if (1 if expr_is_var or expr_is_const else 0) else 0
                    expect(93)
                    if 1 if (1 if _L50_bi == 0 and apk == 0 else 0) and _L52_idx_p != 0 else 0:
                        tmp_e = base_e
                        base_e = _L51_idx
                        base_var = 0
                        _L51_idx = tmp_e
                        idx_var = 0 if is_loc_esc(name) else 1
                        _L55_idx_nn = 0
                        _L56_idx_prec = 100
                        apk = _L52_idx_p
                        aparr = 0
                        adim = _L53_idx_dim
                        apta = _L54_idx_pta
                    if _L50_bi < _L46_n_br - 1:
                        if 1 if adim > 0 and (1 if apta != 0 or dim_next[adim if adim >= 0 else _neg(dim_next, adim)] > 0 else 0) else 0:
                            _L57_st = ptr_elem_stride(adim, apta)
                            _L58_nxt = epos
                            e_s6(95, 112, 97, 100, 100, 40)
                            ecopy(base_e)
                            ech(44)
                            ech(32)
                            e_mul_stride(_L51_idx, _L56_idx_prec, _L57_st)
                            ech(41)
                            eend()
                            base_e = _L58_nxt
                            base_var = 0
                            adim = adim if apta else dim_next[adim if adim >= 0 else _neg(dim_next, adim)]
                            apta = 0
                        else:
                            _L59_nxt = epos
                            if 1 if (0 if opt_no_asan else 1) and (0 if _L55_idx_nn else 1) else 0:
                                e_s4(95, 114, 100, 40)
                                ecopy(base_e)
                                ech(44)
                                ech(32)
                                ecopy(_L51_idx)
                                ech(41)
                            else:
                                ecopy(base_e)
                                ech(91)
                                ecopy(_L51_idx)
                                ech(93)
                            eend()
                            base_e = _L59_nxt
                            base_var = 0
                            if aparr != 0:
                                apk = aparr
                                aparr = 0
                    else:
                        _L48_sub_e = _L51_idx
                        sub_var = idx_var
                        _L49_ix_nn = _L55_idx_nn
                    _L50_bi += 1
                _L60_op = tok
                next_tok()
                _L61_rhs = parse_assign()
                _L62_rbt = expr_bt
                _L63_rprec = expr_prec
                _L64_rhr = expr_has_rng
                _L65_rlo = expr_lo
                _L66_rhi = expr_hi
                _L67_rdir = expr_dirty
                rp = expr_is_ptr
                if _L60_op != 61:
                    _L61_rhs = e_mat(_L61_rhs, _L63_rprec, _L62_rbt, _L67_rdir)
                    _L63_rprec = expr_prec
                    return e_mem_aug(base_e, base_var, _L48_sub_e, sub_var, _L49_ix_nn, apk, _L60_op, _L61_rhs, _L62_rbt, _L63_rprec)
                _L68_cv_rhs = _L61_rhs
                if aparr != 0:
                    _L68_cv_rhs = e_mat(_L61_rhs, _L63_rprec, _L62_rbt, _L67_rdir)
                else:
                    _L68_cv_rhs = e_conv_to(_L61_rhs, _L63_rprec, _L62_rbt, _L67_rdir, _L64_rhr, _L65_rlo, _L66_rhi, apk)
                _L69_s = epos
                e_s6(95, 97, 115, 101, 116, 40)
                ecopy(base_e)
                ech(44)
                ech(32)
                ecopy(_L48_sub_e)
                ech(44)
                ech(32)
                if 1 if (1 if (1 if aparr != 0 and aparr != 7 else 0) and rp != 0 else 0) and rp != aparr else 0:
                    e_s6(95, 99, 97, 115, 116, 40)
                    ecopy(_L68_cv_rhs)
                    ech(44)
                    ech(32)
                    e_fmt_tok(aparr)
                    ech(41)
                else:
                    ecopy(_L68_cv_rhs)
                ech(41)
                eend()
                if aparr != 0:
                    expr_is_ptr = aparr
                    expr_dim = 0
                    expr_pta = 0
                    expr_bt = 1
                    expr_sz = 8
                    expr_prec = 100
                    expr_nonneg = 0
                    expr_is_const = 0
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_has_rng = 0
                    expr_lo = 0
                    expr_hi = 0
                    expr_is_var = 0
                    return _L69_s
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                expr_bt = apk if (1 if apk != 0 and apk != 7 else 0) else 1
                expr_sz = bt_size(expr_bt)
                expr_prec = 100
                expr_nonneg = bt_is_uns(expr_bt)
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                set_expr_bt_rng(expr_bt)
                expr_is_var = 0
                return _L69_s
        tok_restore(_L29_saved_ft)
    return parse_ternary()

def parse_expr():
    global expr_is_const, expr_dirty, expr_dmul, expr_prec, expr_is_var
    a = parse_assign()
    if tok != 44:
        return a
    a = e_mat_cur(a)
    cap = 16
    ce = _cast(_malloc(cap * 4, 7050), _I32)
    n = 0
    ce[_i0 if (_i0 := ((n := n + 1) - 1)) >= 0 else _neg(ce, _i0)] = a
    while tok == 44:
        next_tok()
        eu_reset()
        b = parse_assign()
        b = e_mat_cur(b)
        if n >= cap:
            cap = cap * 2
            ce = grow_i32(ce, n, cap)
        ce[_i0 if (_i0 := ((n := n + 1) - 1)) >= 0 else _neg(ce, _i0)] = b
    s = epos
    ech(40)
    i = 0
    while i < n:
        if i > 0:
            ech(44)
            ech(32)
        ecopy(ce[i])
        i += 1
    e_s6(41, 91, 45, 49, 93, 0)
    eend()
    _free(ce, 7071)
    expr_prec = 100
    expr_is_const = 0
    expr_dirty = 0
    expr_dmul = 0
    expr_is_var = 0
    return s

def emit_expr_stmt_body():
    global epos, stmt_elided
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
            rhr = expr_has_rng
            rlo = expr_lo
            rhi = expr_hi
            rdir = expr_dirty
            if lprec < 100:
                o_ch(40)
                print_ebuf(lhs)
                o_ch(41)
            else:
                print_ebuf(lhs)
            o_str(_str(b"[0] = "))
            o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, lptr_bt)
            return
        ft_restore(saved_ft)
        epos = saved_epos
    if tok == 1:
        _L1_saved_ft = ft_pos
        _L2_saved_epos = epos
        n_e = epos
        if tok_num_str >= 0:
            epool(tok_num_str)
        else:
            e_int(tok_num)
        eend()
        n_nn = 1 if (1 if tok_num_str >= 0 or tok_num >= 0 else 0) else 0
        next_tok()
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
                base = parse_expr()
                base = e_mat_cur(base)
                bpk = expr_is_ptr
                bprec = expr_prec
                expect(93)
                expect(61)
                _L3_rhs = parse_assign()
                _L4_rbt = expr_bt
                _L5_rprec = expr_prec
                _L6_rhr = expr_has_rng
                _L7_rlo = expr_lo
                _L8_rhi = expr_hi
                _L9_rdir = expr_dirty
                if 1 if (0 if opt_no_asan else 1) and (0 if n_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_ebuf(base)
                    o_str(_str(b", "))
                    print_ebuf(n_e)
                    o_str(_str(b", "))
                    o_conv_to(_L3_rhs, _L5_rprec, _L4_rbt, _L9_rdir, _L6_rhr, _L7_rlo, _L8_rhi, bpk)
                    o_ch(41)
                    return
                if bprec < 100:
                    o_ch(40)
                    print_ebuf(base)
                    o_ch(41)
                else:
                    print_ebuf(base)
                o_ch(91)
                print_ebuf(n_e)
                o_str(_str(b"] = "))
                o_conv_to(_L3_rhs, _L5_rprec, _L4_rbt, _L9_rdir, _L6_rhr, _L7_rlo, _L8_rhi, bpk)
                return
        ft_restore(_L1_saved_ft)
        epos = _L2_saved_epos
    if tok == 3:
        _L10_saved_ft = ft_pos
        name = tok_id
        next_tok()
        if 1 if opt_compact and tok == 40 else 0:
            is_emp_call = 0
            if pool_eq_lit(name, 102, 114, 101, 101, 0, 0, 0, 0):
                is_emp_call = 1
            else:
                efi = find_fn(name)
                if 1 if (1 if efi >= 0 and fn_def[efi if efi >= 0 else _neg(fn_def, efi)] == 1 else 0) and fn_is_empty[efi if efi >= 0 else _neg(fn_is_empty, efi)] else 0:
                    is_emp_call = 1
            if is_emp_call:
                p_scan = ft_pos
                pd = 1
                while 1 if p_scan < n_ft and pd > 0 else 0:
                    if ft_tok[p_scan if p_scan >= 0 else _neg(ft_tok, p_scan)] == 40:
                        pd += 1
                    elif ft_tok[p_scan if p_scan >= 0 else _neg(ft_tok, p_scan)] == 41:
                        pd -= 1
                    p_scan += 1
                if 1 if p_scan < n_ft and (1 if (1 if ft_tok[p_scan if p_scan >= 0 else _neg(ft_tok, p_scan)] == 59 or ft_tok[p_scan if p_scan >= 0 else _neg(ft_tok, p_scan)] == 41 else 0) or ft_tok[p_scan if p_scan >= 0 else _neg(ft_tok, p_scan)] == 44 else 0) else 0:
                    next_tok()
                    emitted_any = 0
                    if tok != 41:
                        while 1:
                            a_s = ft_pos - 1
                            a_e = parse_assign()
                            a_end = ft_pos - 1
                            has_se = 0
                            qi = a_s
                            while qi < a_end:
                                qt = ft_tok[qi if qi >= 0 else _neg(ft_tok, qi)]
                                if 1 if (1 if (1 if (1 if qt == 61 or qt == 28 else 0) or qt == 29 else 0) or (1 if qt >= 30 and qt <= 36 else 0) else 0) or (1 if qt >= 141 and qt <= 143 else 0) else 0:
                                    has_se = 1
                                    break
                                if 1 if (1 if qt == 3 and qi + 1 < a_end else 0) and ft_tok[_i0 if (_i0 := qi + 1) >= 0 else _neg(ft_tok, _i0)] == 40 else 0:
                                    has_se = 1
                                    break
                                qi += 1
                            if has_se:
                                if emitted_any:
                                    o_str(_str(b"; "))
                                a_e = e_mat_cur(a_e)
                                print_ebuf(a_e)
                                emitted_any = 1
                            if tok == 44:
                                next_tok()
                                continue
                            break
                    expect(41)
                    if 0 if emitted_any else 1:
                        stmt_elided = 1
                    return
        if 1 if tok == 28 or tok == 29 else 0:
            is_inc = tok == 28
            next_tok()
            if 1 if (1 if tok == 59 or tok == 41 else 0) or tok == 44 else 0:
                lesc = is_loc_esc(name)
                vpk = is_sym_ptr(name)
                vdim = get_sym_dim(name)
                vpta = get_sym_pta(name)
                vbt = get_sym_bt(name)
                vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
                vn = bt_bits(vbt)
                do_t = 1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) else 0
                print_py_ident(name)
                if lesc:
                    o_str(_str(b"[0]"))
                if vpk != 0:
                    vst = ptr_elem_stride(vdim, vpta)
                    o_str(_str(b" = _padd("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    if 0 if is_inc else 1:
                        o_ch(45)
                    o_int(vst)
                    o_ch(41)
                elif vu:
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
            _L11_rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            _L12_rbt = expr_bt
            _L13_rprec = expr_prec
            _L14_rhr = expr_has_rng
            _L15_rlo = expr_lo
            _L16_rhi = expr_hi
            _L17_rdir = expr_dirty
            if op != 61:
                _L11_rhs = e_mat(_L11_rhs, _L13_rprec, _L12_rbt, _L17_rdir)
                _L13_rprec = expr_prec
                _L17_rdir = 0
            _L18_lesc = is_loc_esc(name)
            print_py_ident(name)
            if _L18_lesc:
                o_str(_str(b"[0]"))
            lpk = is_sym_ptr(name)
            ldim = get_sym_dim(name)
            lpta = get_sym_pta(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            _L19_do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            snr = 1 if (1 if (1 if (0 if lu else 1) and lpk == 0 else 0) and needs_conv(bt_uac(lbt, _L12_rbt), lbt) else 0) else 0
            if op == 61:
                if 1 if (1 if lpk != 0 and lpk != 7 else 0) and expr_is_ptr != lpk else 0:
                    o_str(_str(b" = _cast("))
                    print_ebuf(_L11_rhs)
                    o_str(_str(b", "))
                    print_fmt_tok(lpk)
                    o_ch(41)
                elif lpk == 0:
                    o_str(_str(b" = "))
                    o_conv_to(_L11_rhs, _L13_rprec, _L12_rbt, _L17_rdir, _L14_rhr, _L15_rlo, _L16_rhi, lbt)
                    s_li = find_loc(name)
                    if 1 if (1 if s_li >= 0 and (0 if _L18_lesc else 1) else 0) and is_ssa_loc(name) else 0:
                        if 1 if (1 if _L14_rhr and (0 if _L17_rdir else 1) else 0) and (1 if (0 if needs_conv(_L12_rbt, lbt) else 1) or rng_fits_bt(_L15_rlo, _L16_rhi, lbt) else 0) else 0:
                            loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                            loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = _L15_rlo if _L15_rlo < 0 else 0
                            loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = _L16_rhi if _L16_rhi > 0 else 0
                        elif bt_has_safe_rng(lbt):
                            loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                            loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = bt_rng_lo(lbt)
                            loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = bt_rng_hi(lbt)
                        else:
                            loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 0
                else:
                    o_str(_str(b" = "))
                    print_ebuf(_L11_rhs)
            elif op == 30:
                if lpk != 0:
                    lst = ptr_elem_stride(ldim, lpta)
                    o_str(_str(b" = _padd("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    o_mul_stride(_L11_rhs, _L13_rprec, lst)
                    o_ch(41)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    if _L13_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    if _L13_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L19_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    print_ebuf(_L11_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" += "))
                    print_ebuf(_L11_rhs)
            elif op == 31:
                if lpk != 0:
                    _L20_lst = ptr_elem_stride(ldim, lpta)
                    o_str(_str(b" = _padd("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", -("))
                    o_mul_stride(_L11_rhs, _L13_rprec, _L20_lst)
                    o_str(_str(b"))"))
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    if _L13_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    if _L13_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L19_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    print_ebuf(_L11_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" -= "))
                    print_ebuf(_L11_rhs)
            elif op == 32:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    if _L13_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    if _L13_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L19_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    print_ebuf(_L11_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" *= "))
                    print_ebuf(_L11_rhs)
            elif op == 33:
                if _L19_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32(_cdiv("))
                    else:
                        o_str(_str(b" = _chks(_cdiv("))
                else:
                    o_str(_str(b" = _cdiv("))
                print_py_ident(name)
                if _L18_lesc:
                    o_str(_str(b"[0]"))
                o_str(_str(b", "))
                print_ebuf(_L11_rhs)
                o_ch(41)
                if _L19_do_t:
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
            elif op == 34:
                o_str(_str(b" = _cmod("))
                print_py_ident(name)
                if _L18_lesc:
                    o_str(_str(b"[0]"))
                o_str(_str(b", "))
                print_ebuf(_L11_rhs)
                o_ch(41)
            elif op == 35:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shlu("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L11_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" << "))
                    if _L13_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif _L19_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shl32("))
                    else:
                        o_str(_str(b" = _shls("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L11_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" <<= "))
                    print_ebuf(_L11_rhs)
            elif op == 36:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shru("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L11_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif _L19_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shr32("))
                    else:
                        o_str(_str(b" = _shrs("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L11_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" >>= "))
                    print_ebuf(_L11_rhs)
            elif op == 141:
                o_str(_str(b" &= "))
                print_ebuf(_L11_rhs)
            elif op == 142:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" | "))
                    if _L13_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" | "))
                    if _L13_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" |= "))
                    print_ebuf(_L11_rhs)
            else:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" ^ "))
                    if _L13_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" ^ "))
                    if _L13_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L11_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L11_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" ^= "))
                    print_ebuf(_L11_rhs)
            return
        if tok == 91:
            _L21_p = ft_pos
            n_br = 0
            while 1:
                _L22_depth = 1
                while 1 if _L21_p < n_ft and _L22_depth > 0 else 0:
                    if ft_tok[_L21_p if _L21_p >= 0 else _neg(ft_tok, _L21_p)] == 91:
                        _L22_depth += 1
                    elif ft_tok[_L21_p if _L21_p >= 0 else _neg(ft_tok, _L21_p)] == 93:
                        _L22_depth -= 1
                    _L21_p += 1
                n_br += 1
                if 1 if _L21_p < n_ft and ft_tok[_L21_p if _L21_p >= 0 else _neg(ft_tok, _L21_p)] == 91 else 0:
                    _L21_p += 1
                    continue
                break
            if 1 if (1 if _L21_p < n_ft and ft_tok[_L21_p if _L21_p >= 0 else _neg(ft_tok, _L21_p)] == 61 else 0) and n_br > 1 else 0:
                apk = is_sym_ptr(name)
                aparr = is_sym_parr(name)
                adim = get_sym_dim(name)
                apta = get_sym_pta(name)
                cur = epos
                if is_loc_esc(name):
                    e_py_ident(name)
                    ech(91)
                    ech(48)
                    ech(93)
                else:
                    e_py_ident(name)
                eend()
                sub = 0
                _L23_sub_nn = 0
                bi = 0
                while bi < n_br:
                    expect(91)
                    idx = parse_expr()
                    idx = e_mat_cur(idx)
                    idx_nn = expr_nonneg
                    idx_prec = expr_prec
                    expect(93)
                    if bi < n_br - 1:
                        if 1 if adim > 0 and (1 if apta != 0 or dim_next[adim if adim >= 0 else _neg(dim_next, adim)] > 0 else 0) else 0:
                            st = ptr_elem_stride(adim, apta)
                            nxt = epos
                            e_s6(95, 112, 97, 100, 100, 40)
                            ecopy(cur)
                            ech(44)
                            ech(32)
                            e_mul_stride(idx, idx_prec, st)
                            ech(41)
                            eend()
                            cur = nxt
                            adim = adim if apta else dim_next[adim if adim >= 0 else _neg(dim_next, adim)]
                            apta = 0
                        else:
                            _L24_nxt = epos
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
                            cur = _L24_nxt
                            if aparr != 0:
                                apk = aparr
                                aparr = 0
                    else:
                        sub = idx
                        _L23_sub_nn = idx_nn
                    bi += 1
                expect(61)
                _L25_rhs = parse_assign()
                _L26_rbt = expr_bt
                _L27_rprec = expr_prec
                _L28_rhr = expr_has_rng
                _L29_rlo = expr_lo
                _L30_rhi = expr_hi
                _L31_rdir = expr_dirty
                if 1 if (0 if opt_no_asan else 1) and (0 if _L23_sub_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_ebuf(cur)
                    o_str(_str(b", "))
                    print_ebuf(sub)
                    o_str(_str(b", "))
                    o_conv_to(_L25_rhs, _L27_rprec, _L26_rbt, _L31_rdir, _L28_rhr, _L29_rlo, _L30_rhi, apk)
                    o_ch(41)
                    return
                print_ebuf(cur)
                o_ch(91)
                print_ebuf(sub)
                o_str(_str(b"] = "))
                o_conv_to(_L25_rhs, _L27_rprec, _L26_rbt, _L31_rdir, _L28_rhr, _L29_rlo, _L30_rhi, apk)
                return
            if 1 if (1 if _L21_p < n_ft and ft_tok[_L21_p if _L21_p >= 0 else _neg(ft_tok, _L21_p)] == 61 else 0) and n_br == 1 else 0:
                next_tok()
                _L32_idx = parse_expr()
                _L32_idx = e_mat_cur(_L32_idx)
                idx_p = expr_is_ptr
                _L33_idx_nn = expr_nonneg
                idx_var = expr_is_var
                _L34_idx_prec = expr_prec
                expect(93)
                expect(61)
                _L35_rhs = parse_assign()
                _L36_rbt = expr_bt
                _L37_rprec = expr_prec
                _L38_rhr = expr_has_rng
                _L39_rlo = expr_lo
                _L40_rhi = expr_hi
                _L41_rdir = expr_dirty
                rp = expr_is_ptr
                _L42_apk = is_sym_ptr(name)
                _L43_aparr = is_sym_parr(name)
                if 1 if _L42_apk == 0 and idx_p != 0 else 0:
                    _L44_n_e = epos
                    if is_loc_esc(name):
                        e_py_ident(name)
                        ech(91)
                        ech(48)
                        ech(93)
                    else:
                        e_py_ident(name)
                    eend()
                    if 0 if opt_no_asan else 1:
                        o_str(_str(b"_wr("))
                        print_ebuf(_L32_idx)
                        o_str(_str(b", "))
                        print_ebuf(_L44_n_e)
                        o_str(_str(b", "))
                        o_conv_to(_L35_rhs, _L37_rprec, _L36_rbt, _L41_rdir, _L38_rhr, _L39_rlo, _L40_rhi, idx_p)
                        o_ch(41)
                        return
                    if _L34_idx_prec < 100:
                        o_ch(40)
                        print_ebuf(_L32_idx)
                        o_ch(41)
                    else:
                        print_ebuf(_L32_idx)
                    o_ch(91)
                    print_ebuf(_L44_n_e)
                    o_str(_str(b"] = "))
                    o_conv_to(_L35_rhs, _L37_rprec, _L36_rbt, _L41_rdir, _L38_rhr, _L39_rlo, _L40_rhi, idx_p)
                    return
                if 1 if (1 if opt_no_inline and (0 if opt_no_asan else 1) else 0) and (0 if _L33_idx_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L32_idx)
                    o_str(_str(b", "))
                    if _L43_aparr != 0:
                        _L35_rhs = e_mat(_L35_rhs, _L37_rprec, _L36_rbt, _L41_rdir)
                        if 1 if (1 if _L43_aparr != 7 and rp != 0 else 0) and rp != _L43_aparr else 0:
                            o_str(_str(b"_cast("))
                            print_ebuf(_L35_rhs)
                            o_str(_str(b", "))
                            print_fmt_tok(_L43_aparr)
                            o_ch(41)
                        else:
                            print_ebuf(_L35_rhs)
                    else:
                        o_conv_to(_L35_rhs, _L37_rprec, _L36_rbt, _L41_rdir, _L38_rhr, _L39_rlo, _L40_rhi, _L42_apk)
                    o_ch(41)
                    return
                print_py_ident(name)
                o_ch(91)
                if 1 if (0 if opt_no_asan else 1) and (0 if _L33_idx_nn else 1) else 0:
                    if idx_var:
                        print_ebuf(_L32_idx)
                        o_str(_str(b" if "))
                        print_ebuf(_L32_idx)
                        o_str(_str(b" >= 0 else _neg("))
                        print_py_ident(name)
                        o_str(_str(b", "))
                        print_ebuf(_L32_idx)
                        o_ch(41)
                    else:
                        o_str(_str(b"_i0 if (_i0 := "))
                        print_ebuf(_L32_idx)
                        o_str(_str(b") >= 0 else _neg("))
                        print_py_ident(name)
                        o_str(_str(b", _i0)"))
                else:
                    print_ebuf(_L32_idx)
                o_str(_str(b"] = "))
                if _L43_aparr != 0:
                    _L35_rhs = e_mat(_L35_rhs, _L37_rprec, _L36_rbt, _L41_rdir)
                    if 1 if (1 if _L43_aparr != 7 and rp != 0 else 0) and rp != _L43_aparr else 0:
                        o_str(_str(b"_cast("))
                        print_ebuf(_L35_rhs)
                        o_str(_str(b", "))
                        print_fmt_tok(_L43_aparr)
                        o_ch(41)
                    else:
                        print_ebuf(_L35_rhs)
                else:
                    o_conv_to(_L35_rhs, _L37_rprec, _L36_rbt, _L41_rdir, _L38_rhr, _L39_rlo, _L40_rhi, _L42_apk)
                return
        ft_restore(_L10_saved_ft)
    e = parse_assign()
    e = e_mat_cur(e)
    print_ebuf(e)

def emit_expr_stmt_list(st_line, need_pass_if_empty):
    global epos, stmt_elided, out_len
    emitted_any = 0
    while 1:
        saved_ol = out_len
        stmt_elided = 0
        rec_line(st_line)
        emit_indent()
        emit_expr_stmt_body()
        if stmt_elided:
            out_len = saved_ol
        else:
            nl()
            emitted_any = 1
        stmt_elided = 0
        epos = 0
        if tok == 44:
            next_tok()
            eu_reset()
            continue
        break
    if 0 if emitted_any else 1:
        if need_pass_if_empty:
            emit_indent()
            o_str(_str(b"pass"))
            nl()
        else:
            stmt_elided = 1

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

def parse_init_flat(bt, parr_pk, dims, ndims, lvl):
    stride = 1
    di = lvl + 1
    while di < ndims:
        stride = stride * dims[di if di >= 0 else _neg(dims, di)]
        di += 1
    cur_len = dims[lvl if lvl >= 0 else _neg(dims, lvl)]
    expect(123)
    start_n = iv_len
    max_n = start_n + cur_len * stride if cur_len > 0 else 1000000000
    while 1 if tok != 125 and tok != 0 else 0:
        if tok == 123:
            if lvl + 1 < ndims:
                parse_init_flat(bt, parr_pk, dims, ndims, lvl + 1)
            else:
                next_tok()
                if tok != 125:
                    ae = parse_assign()
                    if parr_pk != 0:
                        ae = e_mat_cur(ae)
                    else:
                        ae = e_conv_to(ae, expr_prec, expr_bt, expr_dirty, expr_has_rng, expr_lo, expr_hi, bt)
                    iv_push(ae)
                expect(125)
        elif 1 if (1 if (1 if (1 if tok == 2 and parr_pk == 0 else 0) and lvl + 1 < ndims else 0) and dims[_i0 if (_i0 := ndims - 1) >= 0 else _neg(dims, _i0)] > 0 else 0) and bt_bits(bt) == 8 else 0:
            row_n = dims[_i0 if (_i0 := ndims - 1) >= 0 else _neg(dims, _i0)]
            si = 0
            while 1 if si < str_len and si < row_n else 0:
                cv = str_buf[si] & 255
                if 1 if (0 if bt_is_uns(bt) else 1) and cv >= 128 else 0:
                    cv = cv - 256
                ce = epos
                e_int(cv)
                eend()
                iv_push(ce)
                si += 1
            while si < row_n:
                iv_push(-1)
                si += 1
            next_tok()
        else:
            _L1_ae = parse_assign()
            if parr_pk != 0:
                _L1_ae = e_mat_cur(_L1_ae)
            else:
                _L1_ae = e_conv_to(_L1_ae, expr_prec, expr_bt, expr_dirty, expr_has_rng, expr_lo, expr_hi, bt)
            iv_push(_L1_ae)
        if tok == 44:
            next_tok()
            if tok == 125:
                break
            continue
        break
    expect(125)
    if cur_len > 0:
        while iv_len < max_n:
            iv_push(-1)

def parse_typedef_decl():
    _stk = []
    try:
        next_tok()
        bt = parse_base_type()
        base_ptr = last_td_ptr
        while 1:
            pk = base_ptr
            is_pta = 0
            while tok == 42:
                pk = bt
                next_tok()
                if tok == 137:
                    next_tok()
            name = 0
            if tok == 40:
                next_tok()
                while tok == 42:
                    pk = bt
                    is_pta = 1
                    next_tok()
                    if tok == 137:
                        next_tok()
                if tok != 3:
                    expect(3)
                name = tok_id
                next_tok()
                expect(41)
            else:
                if tok != 3:
                    expect(3)
                name = tok_id
                next_tok()
            dims = _arr(16, _I32); _stk.append(dims)
            ndims = 0
            while tok == 91:
                next_tok()
                dv = 0
                if tok != 93:
                    dv = pc_bor()
                expect(93)
                if ndims < 16:
                    dims[_i0 if (_i0 := ((ndims := ndims + 1) - 1)) >= 0 else _neg(dims, _i0)] = dv
                pk = bt
            add_td(name, bt, pk)
            if ndims > 0:
                td_dim[_i0 if (_i0 := n_td - 1) >= 0 else _neg(td_dim, _i0)] = dim_build(dims, 0, ndims)
                td_pta[_i0 if (_i0 := n_td - 1) >= 0 else _neg(td_pta, _i0)] = is_pta
            if tok == 44:
                next_tok()
                continue
            break
        expect(59)
    finally:
        for _v in _stk: _v.release()

def skip_proto_params():
    expect(40)
    pd = 1
    while 1 if tok != 0 and pd > 0 else 0:
        if tok == 40:
            pd += 1
        elif tok == 41:
            pd -= 1
        next_tok()

def parse_local_decl():
    global epos, iv_len, stmt_elided, err_count
    _stk = []
    try:
        decl_line = src_line
        bt = parse_base_type()
        is_stat = last_decl_stat
        base_ptr = last_td_ptr
        base_dim = last_td_dim
        base_pta = last_td_pta
        emitted_any = 0
        while 1:
            pk = base_ptr
            is_pta = base_pta
            while tok == 42:
                pk = bt
                next_tok()
                if tok == 137:
                    next_tok()
            name = 0
            if tok == 40:
                next_tok()
                while tok == 42:
                    pk = bt
                    is_pta = 1
                    next_tok()
                    if tok == 137:
                        next_tok()
                if tok != 3:
                    expect(3)
                name = tok_id
                next_tok()
                expect(41)
            else:
                if tok != 3:
                    expect(3)
                name = tok_id
                next_tok()
            if tok == 40:
                skip_proto_params()
                reg_fn(name, pk, bt, 0, is_stat, decl_line)
                epos = 0
                if tok == 44:
                    next_tok()
                    continue
                break
            dims = _arr(16, _I32); _stk.append(dims)
            ndims = 0
            unsized_arr = 0
            while tok == 91:
                next_tok()
                dv = 0
                if tok == 93:
                    if ndims == 0:
                        unsized_arr = 1
                else:
                    dv = pc_bor()
                expect(93)
                if ndims < 16:
                    dims[_i0 if (_i0 := ((ndims := ndims + 1) - 1)) >= 0 else _neg(dims, _i0)] = dv
            arr_n = 0
            parr_pk = 0
            sym_dim = base_dim
            sym_pta = is_pta
            if 1 if is_pta and ndims > 0 else 0:
                sym_dim = dim_build(dims, 0, ndims)
                sym_pta = 1
                pk = bt
                arr_n = 0
                unsized_arr = 0
            elif ndims == 1:
                arr_n = dims[0]
                if pk != 0:
                    parr_pk = pk
                pk = bt
            elif ndims >= 2:
                if pk != 0:
                    parr_pk = pk
                pk = bt
                if 0 if unsized_arr else 1:
                    sym_dim = dim_build(dims, 0, ndims)
                    arr_n = dim_total(sym_dim)
            elif 1 if base_dim > 0 and (0 if base_pta else 1) else 0:
                arr_n = dim_total(base_dim)
                pk = bt
            check_unsigned_scalar(name, bt, pk, 1 if arr_n or unsized_arr else 0)
            is_esc = 1 if (1 if (1 if pk == 0 and arr_n == 0 else 0) and is_esc_name(name) else 0) else 0
            add_loc(name, pk, bt, arr_n, is_esc)
            loc_parr[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_parr, _i0)] = parr_pk
            loc_dim[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_dim, _i0)] = sym_dim
            loc_pta[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_pta, _i0)] = sym_pta
            emitted_any = 1
            if is_stat:
                py_off = make_static_ident(name)
                loc_py[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_py, _i0)] = py_off
                rec_line(decl_line)
                emit_indent()
                o_str(_str(b"global "))
                print_pool(py_off)
                nl()
                sl_pool(py_off)
                if 1 if arr_n > 0 or unsized_arr else 0:
                    if tok == 61:
                        next_tok()
                        if 1 if tok == 2 and parr_pk == 0 else 0:
                            nlen = str_len + 1
                            if 1 if unsized_arr or arr_n < nlen else 0:
                                arr_n = nlen
                            sl_str(_str(b" = _arr("))
                            sl_int(arr_n)
                            sl_str(_str(b", "))
                            sl_fmt_tok(bt)
                            sl_str(_str(b")\n"))
                            si = 0
                            while si < str_len:
                                sl_pool(py_off)
                                sl_ch(91)
                                sl_int(si)
                                sl_str(_str(b"] = "))
                                cv = str_buf[si] & 255
                                if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and cv >= 128 else 0:
                                    cv = cv - 256
                                sl_int(cv)
                                sl_ch(10)
                                si += 1
                            next_tok()
                        elif tok == 123:
                            iv_len = 0
                            parse_init_flat(bt, parr_pk, dims, ndims if ndims > 0 else 1, 0)
                            if unsized_arr:
                                if ndims >= 2:
                                    ist = 1
                                    di = 1
                                    while di < ndims:
                                        ist = ist * dims[di]
                                        di += 1
                                    dims[0] = _cdiv(iv_len + ist - 1, ist)
                                    if dims[0] <= 0:
                                        dims[0] = 1
                                    sym_dim = dim_build(dims, 0, ndims)
                                    arr_n = dim_total(sym_dim)
                                    loc_dim[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_dim, _i0)] = sym_dim
                                else:
                                    arr_n = iv_len if iv_len > 0 else 1
                                loc_arr[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_arr, _i0)] = arr_n
                            if parr_pk != 0:
                                sl_str(_str(b" = [0] * "))
                                sl_int(arr_n)
                                sl_ch(10)
                            else:
                                sl_str(_str(b" = _arr("))
                                sl_int(arr_n)
                                sl_str(_str(b", "))
                                sl_fmt_tok(bt)
                                sl_str(_str(b")\n"))
                            _L1_si = 0
                            while 1 if _L1_si < iv_len and _L1_si < arr_n else 0:
                                if iv_buf[_L1_si] >= 0:
                                    sl_pool(py_off)
                                    sl_ch(91)
                                    sl_int(_L1_si)
                                    sl_str(_str(b"] = "))
                                    sl_ebuf(iv_buf[_L1_si])
                                    sl_ch(10)
                                _L1_si += 1
                    else:
                        if arr_n <= 0:
                            arr_n = 1
                        if parr_pk != 0:
                            sl_str(_str(b" = [0] * "))
                            sl_int(arr_n)
                            sl_ch(10)
                        else:
                            sl_str(_str(b" = _arr("))
                            sl_int(arr_n)
                            sl_str(_str(b", "))
                            sl_fmt_tok(bt)
                            sl_str(_str(b")\n"))
                else:
                    init_e = -1
                    init_is_cast_ptr = 0
                    if tok == 61:
                        next_tok()
                        init_start_ft = ft_pos - 1
                        eu_reset()
                        init = parse_assign()
                        init_end_ft = ft_pos - 1
                        ibt = expr_bt
                        iprec = expr_prec
                        ihr = expr_has_rng
                        ilo = expr_lo
                        ihi = expr_hi
                        idir = expr_dirty
                        has_ident = 0
                        if 0 if expr_is_const else 1:
                            qi = init_start_ft
                            while qi < init_end_ft:
                                if ft_tok[qi if qi >= 0 else _neg(ft_tok, qi)] == 3:
                                    has_ident = 1
                                    break
                                qi += 1
                        if has_ident:
                            err_str(cur_file)
                            _fprintf(stderr, ":%d: error: initializer element for static local '", decl_line)
                            err_str(name)
                            _fprintf(stderr, "' is not constant\n")
                            err_count += 1
                        if 1 if (1 if pk != 0 and pk != 7 else 0) and expr_is_ptr != pk else 0:
                            init_is_cast_ptr = 1
                            init_e = init
                        elif pk == 0:
                            init_e = e_conv_to(init, iprec, ibt, idir, ihr, ilo, ihi, bt)
                        else:
                            init_e = init
                    if is_esc:
                        sl_str(_str(b" = _slot("))
                        sl_fmt_tok(bt)
                        sl_str(_str(b", "))
                        if init_e >= 0:
                            sl_ebuf(init_e)
                        else:
                            sl_ch(48)
                        sl_str(_str(b")\n"))
                    elif init_e >= 0:
                        if init_is_cast_ptr:
                            sl_str(_str(b" = _cast("))
                            sl_ebuf(init_e)
                            sl_str(_str(b", "))
                            sl_fmt_tok(pk)
                            sl_str(_str(b")\n"))
                        else:
                            sl_str(_str(b" = "))
                            sl_ebuf(init_e)
                            sl_ch(10)
                    else:
                        sl_str(_str(b" = 0\n"))
                epos = 0
                if tok == 44:
                    next_tok()
                    continue
                break
            rec_line(decl_line)
            emit_indent()
            print_py_ident(name)
            if 1 if arr_n > 0 or unsized_arr else 0:
                if tok == 61:
                    next_tok()
                    if 1 if tok == 2 and parr_pk == 0 else 0:
                        _L2_nlen = str_len + 1
                        if 1 if unsized_arr or arr_n < _L2_nlen else 0:
                            arr_n = _L2_nlen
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
                        _L3_si = 0
                        while _L3_si < str_len:
                            emit_indent()
                            print_py_ident(name)
                            o_ch(91)
                            o_int(_L3_si)
                            o_str(_str(b"] = "))
                            _L4_cv = str_buf[_L3_si] & 255
                            if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and _L4_cv >= 128 else 0:
                                _L4_cv = _L4_cv - 256
                            o_int(_L4_cv)
                            nl()
                            _L3_si += 1
                        next_tok()
                    elif tok == 123:
                        iv_len = 0
                        parse_init_flat(bt, parr_pk, dims, ndims if ndims > 0 else 1, 0)
                        if unsized_arr:
                            if ndims >= 2:
                                _L5_ist = 1
                                _L6_di = 1
                                while _L6_di < ndims:
                                    _L5_ist = _L5_ist * dims[_L6_di]
                                    _L6_di += 1
                                dims[0] = _cdiv(iv_len + _L5_ist - 1, _L5_ist)
                                if dims[0] <= 0:
                                    dims[0] = 1
                                sym_dim = dim_build(dims, 0, ndims)
                                arr_n = dim_total(sym_dim)
                                loc_dim[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_dim, _i0)] = sym_dim
                            else:
                                arr_n = iv_len if iv_len > 0 else 1
                            loc_arr[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_arr, _i0)] = arr_n
                        if parr_pk != 0:
                            o_str(_str(b" = [0] * "))
                            o_int(arr_n)
                            if 0 if opt_no_asan else 1:
                                o_str(_str(b"; _pstk.append("))
                                print_py_ident(name)
                                o_ch(41)
                        else:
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
                        _L7_si = 0
                        while 1 if _L7_si < iv_len and _L7_si < arr_n else 0:
                            if iv_buf[_L7_si] >= 0:
                                emit_indent()
                                print_py_ident(name)
                                o_ch(91)
                                o_int(_L7_si)
                                o_str(_str(b"] = "))
                                print_ebuf(iv_buf[_L7_si])
                                nl()
                            _L7_si += 1
                else:
                    if arr_n <= 0:
                        arr_n = 1
                    if parr_pk != 0:
                        o_str(_str(b" = [0] * "))
                        o_int(arr_n)
                        if 0 if opt_no_asan else 1:
                            o_str(_str(b"; _pstk.append("))
                            print_py_ident(name)
                            o_ch(41)
                    else:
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
                    _L8_init = parse_assign()
                    _L9_ibt = expr_bt
                    _L10_iprec = expr_prec
                    _L11_ihr = expr_has_rng
                    _L12_ilo = expr_lo
                    _L13_ihi = expr_hi
                    _L14_idir = expr_dirty
                    o_str(_str(b" = _slot("))
                    print_fmt_tok(bt)
                    o_str(_str(b", "))
                    o_conv_to(_L8_init, _L10_iprec, _L9_ibt, _L14_idir, _L11_ihr, _L12_ilo, _L13_ihi, bt)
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
                _L15_init = parse_assign()
                _L16_ibt = expr_bt
                _L17_iprec = expr_prec
                _L18_ihr = expr_has_rng
                _L19_ilo = expr_lo
                _L20_ihi = expr_hi
                _L21_idir = expr_dirty
                if 1 if (1 if pk != 0 and pk != 7 else 0) and expr_is_ptr != pk else 0:
                    o_str(_str(b" = _cast("))
                    print_ebuf(_L15_init)
                    o_str(_str(b", "))
                    print_fmt_tok(pk)
                    o_ch(41)
                    nl()
                elif pk == 0:
                    o_str(_str(b" = "))
                    o_conv_to(_L15_init, _L17_iprec, _L16_ibt, _L21_idir, _L18_ihr, _L19_ilo, _L20_ihi, bt)
                    nl()
                    s_li = n_loc - 1
                    if is_ssa_loc(name):
                        if 1 if (1 if _L18_ihr and (0 if _L21_idir else 1) else 0) and (1 if (0 if needs_conv(_L16_ibt, bt) else 1) or rng_fits_bt(_L19_ilo, _L20_ihi, bt) else 0) else 0:
                            loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                            loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = _L19_ilo
                            loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = _L20_ihi
                        elif bt_has_safe_rng(bt):
                            loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                            loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = bt_rng_lo(bt)
                            loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = bt_rng_hi(bt)
                        else:
                            loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 0
                else:
                    o_str(_str(b" = "))
                    print_ebuf(_L15_init)
                    nl()
            else:
                o_str(_str(b" = 0"))
                nl()
            epos = 0
            if tok == 44:
                next_tok()
                continue
            break
        if 0 if emitted_any else 1:
            stmt_elided = 1
        expect(59)
    finally:
        for _v in _stk: _v.release()

def parse_block():
    global n_loc, block_depth, n_td, stmt_elided
    expect(123)
    block_depth += 1
    saved_loc = n_loc
    saved_td = n_td
    count = 0
    while 1 if tok != 125 and tok != 0 else 0:
        if tok == 59:
            next_tok()
            continue
        stmt_elided = 0
        if tok == 141:
            parse_typedef_decl()
            stmt_elided = 1
        elif is_type_start():
            parse_local_decl()
        else:
            parse_stmt()
        if 0 if stmt_elided else 1:
            count += 1
    if count == 0:
        emit_indent()
        o_str(_str(b"pass"))
        nl()
    expect(125)
    n_loc = saved_loc
    n_td = saved_td
    block_depth -= 1

def loop_body_has_continue():
    if 1 if (1 if (1 if (1 if (1 if tok == 18 or tok == 12 else 0) or tok == 14 else 0) or tok == 15 else 0) or tok == 19 else 0) or tok == 144 else 0:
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
    if 1 if (1 if (1 if (1 if first_tok == 12 or first_tok == 14 else 0) or first_tok == 15 else 0) or first_tok == 19 else 0) or first_tok == 144 else 0:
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
            _L1_id_s = ft_id[p if p >= 0 else _neg(ft_id, p)]
            if 1 if pool_eq(_L1_id_s, v1) or (1 if v2 >= 0 and pool_eq(_L1_id_s, v2) else 0) else 0:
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
        if 1 if (1 if (1 if (1 if t >= 12 and t <= 19 else 0) or t == 144 else 0) or t == 145 else 0) or t == 146 else 0:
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

def skip_paren_group():
    if tok != 40:
        return
    next_tok()
    pd = 1
    while 1 if tok != 0 and pd > 0 else 0:
        if tok == 40:
            pd += 1
        elif tok == 41:
            pd -= 1
        next_tok()

def skip_stmt_tokens():
    if tok == 123:
        next_tok()
        bd = 1
        while 1 if tok != 0 and bd > 0 else 0:
            if tok == 123:
                bd += 1
            elif tok == 125:
                bd -= 1
            next_tok()
        return
    if tok == 59:
        next_tok()
        return
    if tok == 12:
        next_tok()
        skip_paren_group()
        skip_stmt_tokens()
        if tok == 13:
            next_tok()
            skip_stmt_tokens()
        return
    if 1 if (1 if tok == 14 or tok == 15 else 0) or tok == 144 else 0:
        next_tok()
        skip_paren_group()
        skip_stmt_tokens()
        return
    if tok == 19:
        next_tok()
        skip_stmt_tokens()
        if tok == 14:
            next_tok()
            skip_paren_group()
        if tok == 59:
            next_tok()
        return
    while 1 if (1 if tok != 0 and tok != 59 else 0) and tok != 125 else 0:
        next_tok()
    if tok == 59:
        next_tok()

def parse_stmt_or_block():
    global stmt_elided
    if tok == 123:
        parse_block()
    elif tok == 59:
        next_tok()
        emit_indent()
        o_str(_str(b"pass"))
        nl()
    else:
        stmt_elided = 0
        parse_stmt()
        if stmt_elided:
            emit_indent()
            o_str(_str(b"pass"))
            nl()
            stmt_elided = 0

def parse_stmt():
    global epos, n_loc, block_depth, n_td, stmt_elided, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, sw_sp, sw_inner_loop, sw_uid, loop_depth, outer_loop_start, indent, for_id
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
        cond = e_mat_cur(cond)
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
                c2 = e_mat_cur(c2)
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
        _L1_cond = parse_expr()
        _L1_cond = e_mat_cur(_L1_cond)
        expect(41)
        rec_line(st_line)
        emit_indent()
        o_str(_str(b"while "))
        print_ebuf(_L1_cond)
        o_ch(58)
        nl()
        epos = 0
        saved_ols = outer_loop_start
        if loop_depth == 0:
            outer_loop_start = ft_pos
        loop_depth += 1
        sw_inner_loop += 1
        indent += 1
        parse_stmt_or_block()
        indent -= 1
        sw_inner_loop -= 1
        loop_depth -= 1
        outer_loop_start = saved_ols
        return
    if tok == 15:
        for_start_pos = ft_pos
        next_tok()
        expect(40)
        saved_loc = n_loc
        saved_td = n_td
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
                _L2_saved_ols = outer_loop_start
                if loop_depth == 0:
                    outer_loop_start = ft_pos
                loop_depth += 1
                sw_inner_loop += 1
                indent += 1
                parse_stmt_or_block()
                indent -= 1
                sw_inner_loop -= 1
                loop_depth -= 1
                outer_loop_start = _L2_saved_ols
                n_loc = saved_loc
                n_td = saved_td
                return
            ft_restore(sp_ft)
        if is_type_start():
            parse_local_decl()
        elif tok != 59:
            emit_expr_stmt_list(src_line, 0)
            stmt_elided = 0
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
            cond_off = e_mat_cur(cond_off)
        expect(59)
        clen = 0
        if has_cond:
            while ebuf[_i0 if (_i0 := cond_off + clen) >= 0 else _neg(ebuf, _i0)] != 0:
                clen += 1
        cond_save = _cast(_malloc((clen + 1) * 4, 8487), _I32)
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
            eu_reset()
            emit_expr_stmt_list(step_line, 1)
            stmt_elided = 0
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
            sw_inner_loop += 1
            parse_stmt_or_block()
            sw_inner_loop -= 1
            loop_depth -= 1
            outer_loop_start = saved_ols1
            indent -= 1
        elif has_step:
            rec_line(cond_line)
            emit_indent()
            if has_cond:
                o_str(_str(b"while "))
                _L3_k = 0
                while _L3_k < clen:
                    o_ch(cond_save[_L3_k])
                    _L3_k += 1
                o_ch(58)
                nl()
            else:
                o_str(_str(b"while True:"))
                nl()
            saved_ols2 = outer_loop_start
            if loop_depth == 0:
                outer_loop_start = ft_pos
            loop_depth += 1
            sw_inner_loop += 1
            indent += 1
            parse_stmt_or_block()
            sw_inner_loop -= 1
            loop_depth -= 1
            outer_loop_start = saved_ols2
            _L4_after_ft = ft_pos
            ft_restore(step_ft)
            eu_reset()
            emit_expr_stmt_list(step_line, 0)
            stmt_elided = 0
            ft_restore(_L4_after_ft)
            indent -= 1
        else:
            rec_line(cond_line)
            emit_indent()
            if has_cond:
                o_str(_str(b"while "))
                _L5_k = 0
                while _L5_k < clen:
                    o_ch(cond_save[_L5_k])
                    _L5_k += 1
                o_ch(58)
                nl()
            else:
                o_str(_str(b"while True:"))
                nl()
            saved_ols3 = outer_loop_start
            if loop_depth == 0:
                outer_loop_start = ft_pos
            loop_depth += 1
            sw_inner_loop += 1
            indent += 1
            parse_stmt_or_block()
            indent -= 1
            sw_inner_loop -= 1
            loop_depth -= 1
            outer_loop_start = saved_ols3
        _free(cond_save, 8600)
        n_loc = saved_loc
        n_td = saved_td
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
            vhr = expr_has_rng
            vlo = expr_lo
            vhi = expr_hi
            vdir = expr_dirty
            expect(59)
            o_str(_str(b"return "))
            if 1 if cur_fn_ret_ptr == 0 and cur_fn_ret_bt != 7 else 0:
                o_conv_to(v, vprec, vbt, vdir, vhr, vlo, vhi, cur_fn_ret_bt)
                r_ok = 0
                r_l = 0
                r_h = 0
                if 1 if (1 if vhr and (0 if vdir else 1) else 0) and (1 if (0 if needs_conv(vbt, cur_fn_ret_bt) else 1) or rng_fits_bt(vlo, vhi, cur_fn_ret_bt) else 0) else 0:
                    r_ok = 1
                    r_l = vlo
                    r_h = vhi
                elif bt_has_safe_rng(cur_fn_ret_bt):
                    r_ok = 1
                    r_l = bt_rng_lo(cur_fn_ret_bt)
                    r_h = bt_rng_hi(cur_fn_ret_bt)
                if r_ok:
                    if 0 if cur_fn_ret_seen else 1:
                        cur_fn_rlo = r_l
                        cur_fn_rhi = r_h
                        cur_fn_ret_seen = 1
                    else:
                        if r_l < cur_fn_rlo:
                            cur_fn_rlo = r_l
                        if r_h > cur_fn_rhi:
                            cur_fn_rhi = r_h
                else:
                    cur_fn_ret_ok = 0
            else:
                v = e_mat(v, vprec, vbt, vdir)
                print_ebuf(v)
                cur_fn_ret_ok = 0
            nl()
        epos = 0
        return
    if tok == 19:
        next_tok()
        body_ft = ft_pos
        skip_stmt_tokens()
        expect(14)
        expect(40)
        eu_reset()
        _L6_cond = parse_expr()
        _L6_cond = e_mat_cur(_L6_cond)
        expect(41)
        expect(59)
        _L7_after_ft = ft_pos
        for_id += 1
        _L8_fid = for_id
        rec_line(st_line)
        emit_indent()
        o_str(_str(b"_f"))
        o_int(_L8_fid)
        o_str(_str(b" = True"))
        nl()
        emit_indent()
        o_str(_str(b"while _f"))
        o_int(_L8_fid)
        o_str(_str(b" or ("))
        print_ebuf(_L6_cond)
        o_str(_str(b"):"))
        nl()
        epos = 0
        indent += 1
        emit_indent()
        o_str(_str(b"_f"))
        o_int(_L8_fid)
        o_str(_str(b" = False"))
        nl()
        _L9_saved_ols = outer_loop_start
        if loop_depth == 0:
            outer_loop_start = body_ft
        loop_depth += 1
        sw_inner_loop += 1
        ft_restore(body_ft)
        parse_stmt_or_block()
        sw_inner_loop -= 1
        loop_depth -= 1
        outer_loop_start = _L9_saved_ols
        indent -= 1
        ft_restore(_L7_after_ft)
        return
    if 1 if tok == 145 or tok == 146 else 0:
        err_loc()
        _fprintf(stderr, "error: 'case'/'default' label inside nested statement is not supported\n")
        _exit(1)
    if tok == 144:
        next_tok()
        expect(40)
        sw_e = parse_expr()
        sw_e = e_mat_cur(sw_e)
        expect(41)
        expect(123)
        sw_uid += 1
        sid = sw_uid
        rec_line(st_line)
        emit_indent()
        o_str(_str(b"_sw"))
        o_int(sid)
        o_str(_str(b" = "))
        print_ebuf(sw_e)
        nl()
        epos = 0
        if tok == 125:
            next_tok()
            return
        body_start_ft = ft_pos
        cval_cap = 64
        cvals = _cast(_malloc(cval_cap * 4, 8712), _I32)
        ncvals = 0
        has_sw_cont = 0
        bdepth = 0
        while 1 if tok != 0 and (0 if (1 if bdepth == 0 and tok == 125 else 0) else 1) else 0:
            if 1 if bdepth == 0 and tok == 145 else 0:
                next_tok()
                cv = pc_bor()
                expect(58)
                if ncvals >= cval_cap:
                    cval_cap = cval_cap * 2
                    cvals = grow_i32(cvals, ncvals, cval_cap)
                cvals[_i0 if (_i0 := ((ncvals := ncvals + 1) - 1)) >= 0 else _neg(cvals, _i0)] = cv
                continue
            if 1 if bdepth == 0 and tok == 146 else 0:
                next_tok()
                expect(58)
                continue
            if 1 if bdepth > 0 and (1 if tok == 145 or tok == 146 else 0) else 0:
                err_loc()
                _fprintf(stderr, "error: 'case'/'default' label inside nested statement is not supported\n")
                _exit(1)
            if tok == 144:
                ns_start = ft_pos
                skip_stmt_tokens()
                ns_end = ft_pos
                ft_restore(ns_start)
                next_tok()
                skip_paren_group()
                while 1 if ft_pos < ns_end and tok != 0 else 0:
                    if 1 if (1 if tok == 14 or tok == 15 else 0) or tok == 19 else 0:
                        skip_stmt_tokens()
                        continue
                    if 1 if tok == 18 and loop_depth > 0 else 0:
                        has_sw_cont = 1
                    next_tok()
                ft_restore(ns_end)
                continue
            if 1 if (1 if tok == 14 or tok == 15 else 0) or tok == 19 else 0:
                lp_start = ft_pos
                skip_stmt_tokens()
                lp_end = ft_pos
                ft_restore(lp_start)
                while 1 if ft_pos < lp_end and tok != 0 else 0:
                    if tok == 144:
                        skip_stmt_tokens()
                        continue
                    if 1 if tok == 145 or tok == 146 else 0:
                        err_loc()
                        _fprintf(stderr, "error: 'case'/'default' label inside nested statement is not supported\n")
                        _exit(1)
                    next_tok()
                ft_restore(lp_end)
                continue
            if tok == 123:
                bdepth += 1
                next_tok()
                continue
            if tok == 125:
                if bdepth > 0:
                    bdepth -= 1
                next_tok()
                continue
            if 1 if tok == 18 and loop_depth > 0 else 0:
                has_sw_cont = 1
            next_tok()
        ft_restore(body_start_ft)
        block_depth += 1
        _L10_saved_loc = n_loc
        _L11_saved_td = n_td
        saved_inner = sw_inner_loop
        sw_inner_loop = 0
        if sw_sp >= 64:
            err_loc()
            _fprintf(stderr, "error: switch nesting too deep\n")
            _exit(1)
        sw_st[sw_sp if sw_sp >= 0 else _neg(sw_st, sw_sp)] = sid
        sw_has_c[sw_sp if sw_sp >= 0 else _neg(sw_has_c, sw_sp)] = has_sw_cont
        sw_sp += 1
        while 1 if (1 if (1 if tok != 0 and tok != 125 else 0) and tok != 145 else 0) and tok != 146 else 0:
            if tok == 59:
                next_tok()
                continue
            if tok == 141:
                parse_typedef_decl()
                continue
            if is_type_start():
                parse_local_decl()
                continue
            skip_stmt_tokens()
        if tok != 125:
            emit_indent()
            o_str(_str(b"_sm"))
            o_int(sid)
            o_str(_str(b" = 0"))
            nl()
            if has_sw_cont:
                emit_indent()
                o_str(_str(b"_sc"))
                o_int(sid)
                o_str(_str(b" = False"))
                nl()
            emit_indent()
            o_str(_str(b"while True:"))
            nl()
            indent += 1
            sec_idx = 0
            while 1 if tok != 0 and tok != 125 else 0:
                g_cap = 32
                g_vals = _cast(_malloc(g_cap * 4, 8807), _I32)
                g_n = 0
                g_has_def = 0
                lbl_line = src_line
                while 1 if tok == 145 or tok == 146 else 0:
                    if tok == 145:
                        next_tok()
                        _L12_cv = pc_bor()
                        expect(58)
                        if g_n >= g_cap:
                            g_cap = g_cap * 2
                            g_vals = grow_i32(g_vals, g_n, g_cap)
                        g_vals[_i0 if (_i0 := ((g_n := g_n + 1) - 1)) >= 0 else _neg(g_vals, _i0)] = _L12_cv
                    else:
                        next_tok()
                        expect(58)
                        g_has_def = 1
                rec_line(lbl_line)
                emit_indent()
                if g_has_def:
                    n_other = 0
                    oi = 0
                    while oi < ncvals:
                        in_grp = 0
                        gi = 0
                        while gi < g_n:
                            if g_vals[gi] == cvals[oi]:
                                in_grp = 1
                                break
                            gi += 1
                        if 0 if in_grp else 1:
                            n_other += 1
                        oi += 1
                    if n_other == 0:
                        o_str(_str(b"if True:"))
                    else:
                        o_str(_str(b"if "))
                        if sec_idx > 0:
                            o_str(_str(b"_sm"))
                            o_int(sid)
                            o_str(_str(b" or "))
                        o_str(_str(b"_sw"))
                        o_int(sid)
                        if n_other == 1:
                            o_str(_str(b" != "))
                            oi = 0
                            while oi < ncvals:
                                _L13_in_grp = 0
                                _L14_gi = 0
                                while _L14_gi < g_n:
                                    if g_vals[_L14_gi] == cvals[oi]:
                                        _L13_in_grp = 1
                                        break
                                    _L14_gi += 1
                                if 0 if _L13_in_grp else 1:
                                    o_int(cvals[oi])
                                    break
                                oi += 1
                            o_ch(58)
                        else:
                            o_str(_str(b" not in ("))
                            first_o = 1
                            oi = 0
                            while oi < ncvals:
                                _L15_in_grp = 0
                                _L16_gi = 0
                                while _L16_gi < g_n:
                                    if g_vals[_L16_gi] == cvals[oi]:
                                        _L15_in_grp = 1
                                        break
                                    _L16_gi += 1
                                if 0 if _L15_in_grp else 1:
                                    if 0 if first_o else 1:
                                        o_str(_str(b", "))
                                    o_int(cvals[oi])
                                    first_o = 0
                                oi += 1
                            o_str(_str(b"):"))
                else:
                    o_str(_str(b"if "))
                    if sec_idx > 0:
                        o_str(_str(b"_sm"))
                        o_int(sid)
                        o_str(_str(b" or "))
                    o_str(_str(b"_sw"))
                    o_int(sid)
                    if g_n == 1:
                        o_str(_str(b" == "))
                        o_int(g_vals[0])
                        o_ch(58)
                    else:
                        o_str(_str(b" in ("))
                        _L17_gi = 0
                        while _L17_gi < g_n:
                            if _L17_gi > 0:
                                o_str(_str(b", "))
                            o_int(g_vals[_L17_gi])
                            _L17_gi += 1
                        o_str(_str(b"):"))
                nl()
                _free(g_vals, 8890)
                indent += 1
                emit_indent()
                o_str(_str(b"_sm"))
                o_int(sid)
                o_str(_str(b" = 1"))
                nl()
                while 1 if (1 if (1 if tok != 0 and tok != 125 else 0) and tok != 145 else 0) and tok != 146 else 0:
                    if tok == 59:
                        next_tok()
                        continue
                    stmt_elided = 0
                    if tok == 141:
                        parse_typedef_decl()
                        stmt_elided = 1
                    elif is_type_start():
                        parse_local_decl()
                    else:
                        parse_stmt()
                indent -= 1
                sec_idx += 1
            emit_indent()
            o_str(_str(b"break"))
            nl()
            indent -= 1
            if has_sw_cont:
                emit_indent()
                o_str(_str(b"if _sc"))
                o_int(sid)
                o_str(_str(b": "))
                if 1 if sw_sp >= 2 and saved_inner == 0 else 0:
                    o_str(_str(b"_sc"))
                    o_int(sw_st[_i0 if (_i0 := sw_sp - 2) >= 0 else _neg(sw_st, _i0)])
                    o_str(_str(b" = True; break"))
                else:
                    o_str(_str(b"continue"))
                nl()
        expect(125)
        _free(cvals, 8919)
        sw_sp -= 1
        sw_inner_loop = saved_inner
        n_loc = _L10_saved_loc
        n_td = _L11_saved_td
        block_depth -= 1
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
        if 1 if sw_sp > 0 and sw_inner_loop == 0 else 0:
            o_str(_str(b"_sc"))
            o_int(sw_st[_i0 if (_i0 := sw_sp - 1) >= 0 else _neg(sw_st, _i0)])
            o_str(_str(b" = True; break"))
            nl()
        else:
            o_str(_str(b"continue"))
            nl()
        return
    emit_expr_stmt_list(st_line, 0)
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
        if 1 if (1 if (0 if shadowed else 1) and glb_written[i] else 0) and (0 if glb_esc[i] else 1) else 0:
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, n_seen_loc, loc_uid, block_depth, sl_len, glb_name, glb_hnext, glb_ptr, glb_bt, glb_arr, glb_parr, glb_dim, glb_pta, glb_file, glb_line, glb_stat, glb_written, glb_esc, n_glb, glb_cap, n_td, iv_len, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_pdim, inl_ppta, inl_plen, inl_pcap, n_esc, n_nn_loc, fn_has_stack, fn_has_parr, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_ret_bt, cur_fn_ret_ptr, cur_fn_idx
    _stk = []
    try:
        while tok != 0:
            if tok == 59:
                next_tok()
                continue
            if tok == 141:
                parse_typedef_decl()
                continue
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
            bt = 1
            base_ptr = 0
            if is_type_start():
                bt = parse_base_type()
                base_ptr = last_td_ptr
            elif 1 if tok == 3 or tok == 42 else 0:
                bt = 1
                base_ptr = 0
            else:
                err_loc()
                _fprintf(stderr, "expected type at top level, got ")
                err_tok_name(tok)
                _fprintf(stderr, "\n")
                _exit(1)
            is_ptr = base_ptr
            top_pta = last_td_pta
            top_td_dim = last_td_dim
            while tok == 42:
                is_ptr = bt
                next_tok()
                if tok == 137:
                    next_tok()
            name = 0
            if tok == 40:
                next_tok()
                while tok == 42:
                    is_ptr = bt
                    top_pta = 1
                    next_tok()
                    if tok == 137:
                        next_tok()
                if tok != 3:
                    expect(3)
                name = tok_id
                next_tok()
                expect(41)
            else:
                if tok != 3:
                    expect(3)
                name = tok_id
                next_tok()
            if tok == 40:
                next_tok()
                pnames = _cast(_malloc(32 * 4, 9033), _I32)
                pptr = _cast(_malloc(32 * 4, 9034), _I32)
                pbt_arr = _cast(_malloc(32 * 4, 9035), _I32)
                pdim = _cast(_malloc(32 * 4, 9036), _I32)
                ppta = _cast(_malloc(32 * 4, 9037), _I32)
                nparams = 0
                if tok != 41:
                    while 1:
                        pbt = 1
                        pp = 0
                        p_is_pta = 0
                        p_td_dim = 0
                        if is_type_start():
                            pbt = parse_base_type()
                            pp = last_td_ptr
                            p_td_dim = last_td_dim
                            p_is_pta = last_td_pta
                        while tok == 42:
                            pp = pbt
                            next_tok()
                            if tok == 137:
                                next_tok()
                        pid = -1
                        if tok == 40:
                            next_tok()
                            while tok == 42:
                                pp = pbt
                                p_is_pta = 1
                                next_tok()
                                if tok == 137:
                                    next_tok()
                            if tok == 3:
                                pid = tok_id
                                next_tok()
                            expect(41)
                        elif tok == 3:
                            pid = tok_id
                            next_tok()
                        d_arr = _arr(16, _I32); _stk.append(d_arr)
                        nd = 0
                        while tok == 91:
                            next_tok()
                            dv = 0
                            if tok != 93:
                                dv = pc_bor()
                            expect(93)
                            if nd < 16:
                                d_arr[_i0 if (_i0 := ((nd := nd + 1) - 1)) >= 0 else _neg(d_arr, _i0)] = dv
                            pp = pbt
                        if pid >= 0:
                            d_id = p_td_dim
                            d_pta = p_is_pta
                            if 1 if p_is_pta and nd > 0 else 0:
                                d_id = dim_build(d_arr, 0, nd)
                                d_pta = 1
                            elif nd >= 2:
                                d_id = dim_build(d_arr, 1, nd)
                                d_pta = 1
                            check_unsigned_scalar(pid, pbt, pp, 0)
                            if nparams >= 32:
                                err_loc()
                                _fprintf(stderr, "too many function parameters (limit 32)\n")
                                _exit(1)
                            pnames[nparams] = pid
                            pptr[nparams] = pp
                            pbt_arr[nparams] = pbt
                            pdim[nparams] = d_id
                            ppta[nparams] = d_pta
                            nparams += 1
                        if tok == 44:
                            next_tok()
                            continue
                        break
                expect(41)
                while is_type_start():
                    kbt = parse_base_type()
                    kbptr = last_td_ptr
                    kbdim = last_td_dim
                    kbpta = last_td_pta
                    while 1:
                        kpp = kbptr
                        k_is_pta = kbpta
                        while tok == 42:
                            kpp = kbt
                            next_tok()
                            if tok == 137:
                                next_tok()
                        knm = 0
                        if tok == 40:
                            next_tok()
                            while tok == 42:
                                kpp = kbt
                                k_is_pta = 1
                                next_tok()
                                if tok == 137:
                                    next_tok()
                            if tok != 3:
                                expect(3)
                            knm = tok_id
                            next_tok()
                            expect(41)
                        else:
                            if tok != 3:
                                expect(3)
                            knm = tok_id
                            next_tok()
                        kd_arr = _arr(16, _I32); _stk.append(kd_arr)
                        knd = 0
                        while tok == 91:
                            next_tok()
                            _L1_dv = 0
                            if tok != 93:
                                _L1_dv = pc_bor()
                            expect(93)
                            if knd < 16:
                                kd_arr[_i0 if (_i0 := ((knd := knd + 1) - 1)) >= 0 else _neg(kd_arr, _i0)] = _L1_dv
                            kpp = kbt
                        kd_id = kbdim
                        kd_pta = k_is_pta
                        if 1 if k_is_pta and knd > 0 else 0:
                            kd_id = dim_build(kd_arr, 0, knd)
                            kd_pta = 1
                        elif knd >= 2:
                            kd_id = dim_build(kd_arr, 1, knd)
                            kd_pta = 1
                        check_unsigned_scalar(knm, kbt, kpp, 0)
                        pi = 0
                        while pi < nparams:
                            if pnames[pi] == knm:
                                pptr[pi] = kpp
                                pbt_arr[pi] = kbt
                                pdim[pi] = kd_id
                                ppta[pi] = kd_pta
                                break
                            pi += 1
                        if tok == 44:
                            next_tok()
                            continue
                        break
                    expect(59)
                if 1 if tok == 59 or tok == 44 else 0:
                    more_decls = 1 if tok == 44 else 0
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
                    _free(pnames, 9180)
                    _free(pptr, 9181)
                    _free(pbt_arr, 9182)
                    _free(pdim, 9183)
                    _free(ppta, 9184)
                    if 0 if more_decls else 1:
                        continue
                    while 1:
                        m_ptr = base_ptr
                        while tok == 42:
                            m_ptr = bt
                            next_tok()
                            if tok == 137:
                                next_tok()
                        if tok != 3:
                            expect(3)
                        m_name = tok_id
                        next_tok()
                        if tok == 40:
                            skip_proto_params()
                            if 1 if in_hdr_mod >= 0 and (1 if self_mod < 0 or (0 if pool_eq(in_hdr_mod, self_mod) else 1) else 0) else 0:
                                reg_fn(m_name, m_ptr, bt, 2, 0, decl_line)
                                ensure_mod_import(in_hdr_mod)
                                print_py_ident(m_name)
                                o_str(_str(b" = _link("))
                                print_pool(in_hdr_mod)
                                o_str(_str(b", '"))
                                print_py_ident(m_name)
                                o_str(_str(b"', '"))
                                print_pool(cur_file)
                                o_str(_str(b"', "))
                                o_int(decl_line)
                                o_ch(41)
                                nl()
                            else:
                                reg_fn(m_name, m_ptr, bt, 0, is_stat, decl_line)
                        else:
                            m_arr = 0
                            m_uns = 0
                            m_parr = 0
                            if tok == 91:
                                next_tok()
                                if tok == 93:
                                    m_uns = 1
                                else:
                                    m_arr = pc_bor()
                                expect(93)
                                if m_ptr != 0:
                                    m_parr = m_ptr
                                m_ptr = bt
                            if 1 if m_uns and m_arr <= 0 else 0:
                                m_arr = 1
                            if 1 if (0 if is_ext else 1) and find_glb(m_name) < 0 else 0:
                                if n_glb >= glb_cap:
                                    glb_cap = glb_cap * 2
                                    glb_name = grow_i32(glb_name, n_glb, glb_cap)
                                    glb_hnext = grow_i32(glb_hnext, n_glb, glb_cap)
                                    glb_ptr = grow_i32(glb_ptr, n_glb, glb_cap)
                                    glb_bt = grow_i32(glb_bt, n_glb, glb_cap)
                                    glb_arr = grow_i32(glb_arr, n_glb, glb_cap)
                                    glb_parr = grow_i32(glb_parr, n_glb, glb_cap)
                                    glb_dim = grow_i32(glb_dim, n_glb, glb_cap)
                                    glb_pta = grow_i32(glb_pta, n_glb, glb_cap)
                                    glb_file = grow_i32(glb_file, n_glb, glb_cap)
                                    glb_line = grow_i32(glb_line, n_glb, glb_cap)
                                    glb_stat = grow_i32(glb_stat, n_glb, glb_cap)
                                    glb_written = grow_i32(glb_written, n_glb, glb_cap)
                                    glb_esc = grow_i32(glb_esc, n_glb, glb_cap)
                                glb_name[n_glb if n_glb >= 0 else _neg(glb_name, n_glb)] = m_name
                                gh = id_bucket(m_name)
                                glb_hnext[n_glb if n_glb >= 0 else _neg(glb_hnext, n_glb)] = glb_hhead[gh if gh >= 0 else _neg(glb_hhead, gh)]
                                glb_hhead[gh if gh >= 0 else _neg(glb_hhead, gh)] = n_glb
                                glb_ptr[n_glb if n_glb >= 0 else _neg(glb_ptr, n_glb)] = m_ptr
                                glb_bt[n_glb if n_glb >= 0 else _neg(glb_bt, n_glb)] = bt
                                glb_arr[n_glb if n_glb >= 0 else _neg(glb_arr, n_glb)] = m_arr
                                glb_parr[n_glb if n_glb >= 0 else _neg(glb_parr, n_glb)] = m_parr
                                glb_dim[n_glb if n_glb >= 0 else _neg(glb_dim, n_glb)] = 0
                                glb_pta[n_glb if n_glb >= 0 else _neg(glb_pta, n_glb)] = 0
                                glb_file[n_glb if n_glb >= 0 else _neg(glb_file, n_glb)] = cur_file
                                glb_line[n_glb if n_glb >= 0 else _neg(glb_line, n_glb)] = decl_line
                                glb_stat[n_glb if n_glb >= 0 else _neg(glb_stat, n_glb)] = is_stat
                                m_gesc = 1 if (1 if (1 if (1 if m_arr == 0 and m_ptr == 0 else 0) and bt != 7 else 0) and is_gesc_name(m_name) else 0) else 0
                                glb_esc[n_glb if n_glb >= 0 else _neg(glb_esc, n_glb)] = m_gesc
                                n_glb += 1
                                print_py_ident(m_name)
                                if m_arr > 0:
                                    if m_parr != 0:
                                        o_str(_str(b" = [0] * "))
                                        o_int(m_arr)
                                        nl()
                                    else:
                                        o_str(_str(b" = _arr("))
                                        o_int(m_arr)
                                        o_str(_str(b", "))
                                        print_fmt_tok(bt)
                                        o_ch(41)
                                        nl()
                                elif m_gesc:
                                    o_str(_str(b" = _slot("))
                                    print_fmt_tok(bt)
                                    o_str(_str(b", 0)"))
                                    nl()
                                else:
                                    o_str(_str(b" = 0"))
                                    nl()
                        if tok == 44:
                            next_tok()
                            continue
                        break
                    expect(59)
                    continue
                this_fi = reg_fn(name, is_ptr, bt, 1, is_stat, decl_line)
                cur_fn_ret_bt = bt
                cur_fn_ret_ptr = is_ptr
                cur_fn_idx = this_fi
                if opt_compact:
                    fn_out_s[this_fi if this_fi >= 0 else _neg(fn_out_s, this_fi)] = out_len
                if pool_eq_lit(name, 109, 97, 105, 110, 0, 0, 0, 0):
                    main_nparams = nparams
                saved_fn_td = n_td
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
                    is_emp = 1
                    ei = 1
                    while ei < fn_end_pos:
                        if ft_tok[ei] != 59:
                            is_emp = 0
                            break
                        ei += 1
                    fn_is_empty[this_fi if this_fi >= 0 else _neg(fn_is_empty, this_fi)] = is_emp
                    pti = 0
                    while pti < nparams:
                        if find_td(pnames[pti]) >= 0:
                            add_td(pnames[pti], -1, 0)
                        pti += 1
                    scan_fn_body()
                    n_td = saved_fn_td
                    scan_fn_nonneg_ssa(pnames, nparams)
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
                            if 1 if (1 if ft_tok[ti] == 59 or ft_tok[ti] == 2 else 0) or ft_tok[ti] == 136 else 0:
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
                            _L2_pi = 0
                            while _L2_pi < nparams:
                                if inl_plen >= inl_pcap:
                                    inl_pcap = inl_pcap * 2
                                    inl_pname = grow_i32(inl_pname, inl_plen, inl_pcap)
                                    inl_pptr = grow_i32(inl_pptr, inl_plen, inl_pcap)
                                    inl_pbt = grow_i32(inl_pbt, inl_plen, inl_pcap)
                                    inl_pdim = grow_i32(inl_pdim, inl_plen, inl_pcap)
                                    inl_ppta = grow_i32(inl_ppta, inl_plen, inl_pcap)
                                inl_pname[inl_plen if inl_plen >= 0 else _neg(inl_pname, inl_plen)] = pnames[_L2_pi]
                                inl_pptr[inl_plen if inl_plen >= 0 else _neg(inl_pptr, inl_plen)] = pptr[_L2_pi]
                                inl_pbt[inl_plen if inl_plen >= 0 else _neg(inl_pbt, inl_plen)] = pbt_arr[_L2_pi]
                                inl_pdim[inl_plen if inl_plen >= 0 else _neg(inl_pdim, inl_plen)] = pdim[_L2_pi]
                                inl_ppta[inl_plen if inl_plen >= 0 else _neg(inl_ppta, inl_plen)] = ppta[_L2_pi]
                                inl_plen += 1
                                _L2_pi += 1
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
                    fn_has_parr = 0
                has_stk = fn_has_stack
                has_parr = fn_has_parr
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
                    loc_dim[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_dim, _i0)] = pdim[i]
                    loc_pta[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_pta, _i0)] = ppta[i]
                    i += 1
                o_str(_str(b"):"))
                nl()
                indent = 1
                emit_globals_decl(pnames, nparams)
                use_stk = 1 if (1 if (1 if has_stk or has_parr else 0) and (0 if opt_no_asan else 1) else 0) else 0
                if use_stk:
                    if has_stk:
                        emit_indent()
                        o_str(_str(b"_stk = []"))
                        nl()
                    if has_parr:
                        emit_indent()
                        o_str(_str(b"_pstk = []"))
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
                _free(pnames, 9437)
                _free(pptr, 9438)
                _free(pbt_arr, 9439)
                _free(pdim, 9440)
                _free(ppta, 9441)
                cur_fn_ret_seen = 0
                cur_fn_ret_ok = 1
                cur_fn_rlo = 0
                cur_fn_rhi = 0
                parse_block()
                n_td = saved_fn_td
                if 1 if (1 if is_ptr == 0 and cur_fn_ret_seen else 0) and cur_fn_ret_ok else 0:
                    fn_has_rng[this_fi if this_fi >= 0 else _neg(fn_has_rng, this_fi)] = 1
                    fn_rlo[this_fi if this_fi >= 0 else _neg(fn_rlo, this_fi)] = cur_fn_rlo
                    fn_rhi[this_fi if this_fi >= 0 else _neg(fn_rhi, this_fi)] = cur_fn_rhi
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
                    if has_stk:
                        emit_indent()
                        o_str(_str(b"for _v in _stk: _v.release()"))
                        nl()
                    if has_parr:
                        emit_indent()
                        o_str(_str(b"for _v in _pstk: _v.clear()"))
                        nl()
                    indent -= 1
                indent = 0
                nl()
                if sl_len > 0:
                    si = 0
                    while si < sl_len:
                        o_ch(sl_buf[si])
                        si += 1
                    nl()
                    sl_len = 0
                if opt_compact:
                    fn_out_e[this_fi if this_fi >= 0 else _neg(fn_out_e, this_fi)] = out_len
                cur_fn_idx = -1
            else:
                g_first = 1
                while 1:
                    g_is_pta = top_pta if g_first else 0
                    g_td_dim = top_td_dim if g_first else 0
                    if 0 if g_first else 1:
                        is_ptr = base_ptr
                        while tok == 42:
                            is_ptr = bt
                            next_tok()
                            if tok == 137:
                                next_tok()
                        if tok == 40:
                            next_tok()
                            while tok == 42:
                                is_ptr = bt
                                g_is_pta = 1
                                next_tok()
                                if tok == 137:
                                    next_tok()
                            if tok != 3:
                                expect(3)
                            name = tok_id
                            next_tok()
                            expect(41)
                        else:
                            if tok != 3:
                                expect(3)
                            name = tok_id
                            next_tok()
                    g_first = 0
                    if tok == 40:
                        skip_proto_params()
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
                        if tok == 44:
                            next_tok()
                            continue
                        break
                    gdims = _arr(16, _I32); _stk.append(gdims)
                    gndims = 0
                    unsized_arr = 0
                    while tok == 91:
                        next_tok()
                        _L3_dv = 0
                        if tok == 93:
                            if gndims == 0:
                                unsized_arr = 1
                        else:
                            _L3_dv = pc_bor()
                        expect(93)
                        if gndims < 16:
                            gdims[_i0 if (_i0 := ((gndims := gndims + 1) - 1)) >= 0 else _neg(gdims, _i0)] = _L3_dv
                    arr_n = 0
                    parr_pk = 0
                    sym_dim = g_td_dim
                    sym_pta = g_is_pta
                    if 1 if g_is_pta and gndims > 0 else 0:
                        sym_dim = dim_build(gdims, 0, gndims)
                        sym_pta = 1
                        is_ptr = bt
                        arr_n = 0
                        unsized_arr = 0
                    elif gndims == 1:
                        arr_n = gdims[0]
                        if is_ptr != 0:
                            parr_pk = is_ptr
                        is_ptr = bt
                    elif gndims >= 2:
                        if is_ptr != 0:
                            parr_pk = is_ptr
                        is_ptr = bt
                        if 0 if unsized_arr else 1:
                            sym_dim = dim_build(gdims, 0, gndims)
                            arr_n = dim_total(sym_dim)
                    elif 1 if g_td_dim > 0 and (0 if g_is_pta else 1) else 0:
                        arr_n = dim_total(g_td_dim)
                        is_ptr = bt
                    check_unsigned_scalar(name, bt, is_ptr, 1 if arr_n or unsized_arr else 0)
                    has_init = 0
                    init_e = 0
                    init_prec = 100
                    init_bt = 1
                    init_hr = 0
                    init_lo = 0
                    init_hi = 0
                    init_dir = 0
                    g_has_iv = 0
                    g_str_init = 0
                    if tok == 61:
                        next_tok()
                        has_init = 1
                        epos = 0
                        if 1 if (1 if arr_n > 0 or unsized_arr else 0) and tok == 123 else 0:
                            iv_len = 0
                            parse_init_flat(bt, parr_pk, gdims, gndims if gndims > 0 else 1, 0)
                            g_has_iv = 1
                            if unsized_arr:
                                if gndims >= 2:
                                    ist = 1
                                    di = 1
                                    while di < gndims:
                                        ist = ist * gdims[di]
                                        di += 1
                                    gdims[0] = _cdiv(iv_len + ist - 1, ist)
                                    if gdims[0] <= 0:
                                        gdims[0] = 1
                                    sym_dim = dim_build(gdims, 0, gndims)
                                    arr_n = dim_total(sym_dim)
                                else:
                                    arr_n = iv_len if iv_len > 0 else 1
                        elif 1 if (1 if (1 if arr_n > 0 or unsized_arr else 0) and tok == 2 else 0) and parr_pk == 0 else 0:
                            g_str_init = 1
                            nlen = str_len + 1
                            if 1 if unsized_arr or arr_n < nlen else 0:
                                arr_n = nlen
                            next_tok()
                        else:
                            init_e = parse_assign()
                            init_prec = expr_prec
                            init_bt = expr_bt
                            init_hr = expr_has_rng
                            init_lo = expr_lo
                            init_hi = expr_hi
                            init_dir = expr_dirty
                    if 1 if unsized_arr and arr_n <= 0 else 0:
                        arr_n = 1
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
                                glb_hnext = grow_i32(glb_hnext, n_glb, glb_cap)
                                glb_ptr = grow_i32(glb_ptr, n_glb, glb_cap)
                                glb_bt = grow_i32(glb_bt, n_glb, glb_cap)
                                glb_arr = grow_i32(glb_arr, n_glb, glb_cap)
                                glb_parr = grow_i32(glb_parr, n_glb, glb_cap)
                                glb_dim = grow_i32(glb_dim, n_glb, glb_cap)
                                glb_pta = grow_i32(glb_pta, n_glb, glb_cap)
                                glb_file = grow_i32(glb_file, n_glb, glb_cap)
                                glb_line = grow_i32(glb_line, n_glb, glb_cap)
                                glb_stat = grow_i32(glb_stat, n_glb, glb_cap)
                                glb_written = grow_i32(glb_written, n_glb, glb_cap)
                                glb_esc = grow_i32(glb_esc, n_glb, glb_cap)
                            glb_name[n_glb if n_glb >= 0 else _neg(glb_name, n_glb)] = name
                            _L4_gh = id_bucket(name)
                            glb_hnext[n_glb if n_glb >= 0 else _neg(glb_hnext, n_glb)] = glb_hhead[_L4_gh if _L4_gh >= 0 else _neg(glb_hhead, _L4_gh)]
                            glb_hhead[_L4_gh if _L4_gh >= 0 else _neg(glb_hhead, _L4_gh)] = n_glb
                            glb_ptr[n_glb if n_glb >= 0 else _neg(glb_ptr, n_glb)] = is_ptr
                            glb_bt[n_glb if n_glb >= 0 else _neg(glb_bt, n_glb)] = bt
                            glb_arr[n_glb if n_glb >= 0 else _neg(glb_arr, n_glb)] = arr_n
                            glb_parr[n_glb if n_glb >= 0 else _neg(glb_parr, n_glb)] = parr_pk
                            glb_dim[n_glb if n_glb >= 0 else _neg(glb_dim, n_glb)] = sym_dim
                            glb_pta[n_glb if n_glb >= 0 else _neg(glb_pta, n_glb)] = sym_pta
                            glb_file[n_glb if n_glb >= 0 else _neg(glb_file, n_glb)] = cur_file
                            glb_line[n_glb if n_glb >= 0 else _neg(glb_line, n_glb)] = decl_line
                            glb_stat[n_glb if n_glb >= 0 else _neg(glb_stat, n_glb)] = is_stat
                            is_gesc = 1 if (1 if (1 if (1 if arr_n == 0 and is_ptr == 0 else 0) and bt != 7 else 0) and is_gesc_name(name) else 0) else 0
                            glb_esc[n_glb if n_glb >= 0 else _neg(glb_esc, n_glb)] = is_gesc
                            n_glb += 1
                            print_py_ident(name)
                            if arr_n > 0:
                                if parr_pk != 0:
                                    o_str(_str(b" = [0] * "))
                                    o_int(arr_n)
                                    nl()
                                else:
                                    o_str(_str(b" = _arr("))
                                    o_int(arr_n)
                                    o_str(_str(b", "))
                                    print_fmt_tok(bt)
                                    o_ch(41)
                                    nl()
                                if g_str_init:
                                    _L5_si = 0
                                    while _L5_si < str_len:
                                        print_py_ident(name)
                                        o_ch(91)
                                        o_int(_L5_si)
                                        o_str(_str(b"] = "))
                                        cv = str_buf[_L5_si] & 255
                                        if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and cv >= 128 else 0:
                                            cv = cv - 256
                                        o_int(cv)
                                        nl()
                                        _L5_si += 1
                                elif g_has_iv:
                                    _L6_si = 0
                                    while 1 if _L6_si < iv_len and _L6_si < arr_n else 0:
                                        if iv_buf[_L6_si] >= 0:
                                            print_py_ident(name)
                                            o_ch(91)
                                            o_int(_L6_si)
                                            o_str(_str(b"] = "))
                                            print_ebuf(iv_buf[_L6_si])
                                            nl()
                                        _L6_si += 1
                            elif is_gesc:
                                o_str(_str(b" = _slot("))
                                print_fmt_tok(bt)
                                o_str(_str(b", "))
                                if 0 if has_init else 1:
                                    o_ch(48)
                                else:
                                    o_conv_to(init_e, init_prec, init_bt, init_dir, init_hr, init_lo, init_hi, bt)
                                o_ch(41)
                                nl()
                            else:
                                o_str(_str(b" = "))
                                if 0 if has_init else 1:
                                    o_ch(48)
                                elif 1 if is_ptr == 0 and bt != 7 else 0:
                                    o_conv_to(init_e, init_prec, init_bt, init_dir, init_hr, init_lo, init_hi, bt)
                                else:
                                    init_e = e_mat(init_e, init_prec, init_bt, init_dir)
                                    print_ebuf(init_e)
                                nl()
                    if tok == 44:
                        next_tok()
                        continue
                    break
                expect(59)
    finally:
        for _v in _stk: _v.release()

def emit_runtime():
    _printf("#!/usr/bin/env python3\n")
    _printf("import bisect as _bisect, os as _os, sys as _sys\n")
    _printf("_len,_int,_str_t,_bytes,_bytearray,_mv = len,int,str,bytes,bytearray,memoryview\n")
    _printf("_isinstance,_hasattr,_getattr,_id,_list,_sum = isinstance,hasattr,getattr,id,list,sum\n")
    _printf("_chr,_format,_open,_reversed,_frozenset = chr,format,open,reversed,frozenset\n")
    _printf("_BaseException,_SystemExit,_KeyboardInterrupt = BaseException,SystemExit,KeyboardInterrupt\n")
    _printf("_IndexError,_OverflowError,_RuntimeError,_OSError = IndexError,OverflowError,RuntimeError,OSError\n")
    _printf("_ZeroDivisionError,_ValueError,_BrokenPipeError,_Exception = ZeroDivisionError,ValueError,BrokenPipeError,Exception\n")
    _printf("_sys.setrecursionlimit(20000)\n")
    _printf("_I32 = 'i' if _mv(_bytearray(4)).cast('i').itemsize == 4 else 'l'\n")
    _printf("_U32 = 'I' if _mv(_bytearray(4)).cast('I').itemsize == 4 else 'L'\n")
    _printf("_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, _I32: 4, _U32: 4, 'q': 8, 'Q': 8}\n")
    _printf("stdout = 1\n")
    _printf("stderr = 2\n\n")
    _printf("_IN = b''\n")
    _printf("_INLEN = 0\n")
    _printf("_IPOS = 0\n")
    _printf("_OUT = _bytearray()\n")
    _printf("_LINEBUF = -1\n")
    _printf("_ARGV = [_mv(_bytearray(_os.fsencode(a) + b'\\x00')).cast('b') for a in _sys.argv]\n\n")
    _printf("def _str(b):\n")
    _printf("    return _mv(b + b'\\x00').cast('b')\n\n")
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
        _printf("            raise _IndexError('[ASan] negative out-of-bounds pointer read')\n")
        _printf("        return self.b[idx]\n")
        _printf("    def __setitem__(self, i, v):\n")
        _printf("        idx = self.o + i\n")
        _printf("        if idx < 0:\n")
        _printf("            raise _IndexError('[ASan] negative out-of-bounds pointer write')\n")
        _printf("        self.b[idx] = v\n\n")
        _printf("def _neg(p, i):\n")
        _printf("    if _isinstance(p, _Ptr):\n")
        _printf("        return i\n")
        _printf("    raise _IndexError('[ASan] negative out-of-bounds memory access')\n\n")
        _printf("def _rd(p, i):\n")
        _printf("    if i < 0 and not _isinstance(p, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer read')\n")
        _printf("    return p[i]\n\n")
    else:
        _printf("    def __getitem__(self, i):\n")
        _printf("        return self.b[self.o + i]\n")
        _printf("    def __setitem__(self, i, v):\n")
        _printf("        self.b[self.o + i] = v\n\n")
    _printf("def _padd(p, k):\n")
    _printf("    if _isinstance(p, _Ptr):\n")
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
        _printf("    ent = _LIVE.get(_id(mv.obj))\n")
        _printf("    if ent is not None:\n")
        _printf("        ent[1].append(nmv)\n")
    _printf("    return nmv\n\n")
    _printf("def _cast(p, fmt):\n")
    _printf("    if _isinstance(p, _Ptr):\n")
    _printf("        mv = p.b\n")
    _printf("        bo = p.o * mv.itemsize\n")
    _printf("        nmv = _mv_cast(mv, fmt)\n")
    _printf("        return _Ptr(nmv, bo // nmv.itemsize)\n")
    _printf("    if _isinstance(p, _mv):\n")
    _printf("        return _mv_cast(p, fmt)\n")
    _printf("    return p\n\n")
    _printf("def _u32(v):\n")
    _printf("    return v & 4294967295\n\n")
    _printf("def _i32(v):\n")
    _printf("    return ((v & 4294967295) ^ 2147483648) - 2147483648\n\n")
    _printf("def _chk32(v):\n")
    _printf("    if v < -2147483648 or v > 2147483647:\n")
    _printf("        raise _OverflowError('signed integer overflow')\n")
    _printf("    return v\n\n")
    _printf("def _shl32(a, b):\n")
    _printf("    if b < 0 or b >= 32:\n")
    _printf("        raise _OverflowError('shift exponent out of range')\n")
    _printf("    if a < 0:\n")
    _printf("        raise _OverflowError('left shift of negative value')\n")
    _printf("    v = a << b\n")
    _printf("    if v < -2147483648 or v > 2147483647:\n")
    _printf("        raise _OverflowError('signed integer overflow')\n")
    _printf("    return v\n\n")
    _printf("def _shr32(a, b):\n")
    _printf("    if b < 0 or b >= 32:\n")
    _printf("        raise _OverflowError('shift exponent out of range')\n")
    _printf("    return a >> b\n\n")
    _printf("def _chks(x, n):\n")
    _printf("    m = 1 << (n - 1)\n")
    _printf("    if x < -m or x >= m:\n")
    _printf("        raise _OverflowError('signed integer overflow')\n")
    _printf("    return x\n\n")
    _printf("def _shls(a, b, n):\n")
    _printf("    if b < 0 or b >= n:\n")
    _printf("        raise _OverflowError('shift exponent out of range')\n")
    _printf("    if a < 0:\n")
    _printf("        raise _OverflowError('left shift of negative value')\n")
    _printf("    r = a << b\n")
    _printf("    if r >= (1 << (n - 1)):\n")
    _printf("        raise _OverflowError('signed integer overflow')\n")
    _printf("    return r\n\n")
    _printf("def _shrs(a, b, n):\n")
    _printf("    if b < 0 or b >= n:\n")
    _printf("        raise _OverflowError('shift exponent out of range')\n")
    _printf("    return a >> b\n\n")
    _printf("def _shlu(a, b, n):\n")
    _printf("    if b < 0 or b >= n:\n")
    _printf("        raise _OverflowError('shift exponent out of range')\n")
    _printf("    return (a << b) & ((1 << n) - 1)\n\n")
    _printf("def _shru(a, b, n):\n")
    _printf("    if b < 0 or b >= n:\n")
    _printf("        raise _OverflowError('shift exponent out of range')\n")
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
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer write')\n")
    _printf("    a[i] = v\n")
    _printf("    return v\n\n")
    _printf("def _wr(a, i, v):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer write')\n")
    _printf("    a[i] = v\n\n")
    _printf("def _wu(v, m):\n")
    _printf("    return v & m\n\n")
    _printf("def _ws(v, m, sb):\n")
    _printf("    return ((v & m) ^ sb) - sb\n\n")
    _printf("def _ainc(a, i, d):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = old + d\n")
    _printf("    return old\n\n")
    _printf("def _ainc_u(a, i, d, m):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = (old + d) & m\n")
    _printf("    return old\n\n")
    _printf("def _ainc_s(a, i, d, m, sb):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = ((old + d) & m ^ sb) - sb\n")
    _printf("    return old\n\n")
    _printf("def _ainc_t(a, i, d, n):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    old = a[i]\n")
    _printf("    a[i] = _chks(old + d, n)\n")
    _printf("    return old\n\n")
    _printf("def _apre(a, i, d):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    nv = a[i] + d\n")
    _printf("    a[i] = nv\n")
    _printf("    return nv\n\n")
    _printf("def _apre_u(a, i, d, m):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    nv = (a[i] + d) & m\n")
    _printf("    a[i] = nv\n")
    _printf("    return nv\n\n")
    _printf("def _apre_s(a, i, d, m, sb):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    nv = ((a[i] + d) & m ^ sb) - sb\n")
    _printf("    a[i] = nv\n")
    _printf("    return nv\n\n")
    _printf("def _apre_t(a, i, d, n):\n")
    if 0 if opt_no_asan else 1:
        _printf("    if i < 0 and not _isinstance(a, _Ptr):\n")
        _printf("        raise _IndexError('[ASan] negative out-of-bounds pointer access')\n")
    _printf("    nv = _chks(a[i] + d, n)\n")
    _printf("    a[i] = nv\n")
    _printf("    return nv\n\n")
    _printf("def _arr(n, fmt):\n")
    _printf("    return _mv(_bytearray(n * _FMTSZ[fmt])).cast(fmt)\n\n")
    _printf("def _slot(fmt, v=0):\n")
    _printf("    mv = _arr(1, fmt)\n")
    _printf("    mv[0] = v\n")
    _printf("    return mv\n\n")
    if 0 if opt_no_asan else 1:
        _printf("def _malloc(n, _ln=0):\n")
        _printf("    sz = (n + 3) & ~3 if n > 0 else 0\n")
        _printf("    buf = _bytearray(sz)\n")
        _printf("    mv = _mv(buf).cast(_I32)\n")
        _printf("    _LIVE[_id(buf)] = [buf, [mv], n if n > 0 else 0, _ln]\n")
        _printf("    return mv\n\n")
        _printf("def _calloc(n, sz, _ln=0):\n")
        _printf("    return _malloc(n * sz, _ln)\n\n")
        _printf("def _free(p, _ln=0):\n")
        _printf("    if p == 0 or p is None:\n")
        _printf("        return\n")
        _printf("    if _isinstance(p, _Ptr):\n")
        _printf("        if p.o != 0:\n")
        _printf("            raise _RuntimeError(f'[ASan] invalid free of interior pointer (offset {p.o}) at C line {_ln}')\n")
        _printf("        mv = p.b\n")
        _printf("    elif _isinstance(p, _mv):\n")
        _printf("        mv = p\n")
        _printf("    else:\n")
        _printf("        raise _RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')\n")
        _printf("    try:\n")
        _printf("        bid = _id(mv.obj)\n")
        _printf("    except _ValueError:\n")
        _printf("        raise _RuntimeError(f'[ASan] double free detected at C line {_ln}')\n")
        _printf("    ent = _LIVE.pop(bid, None)\n")
        _printf("    if ent is None:\n")
        _printf("        raise _RuntimeError(f'[ASan] double or invalid free detected at C line {_ln}')\n")
        _printf("    for v in ent[1]:\n")
        _printf("        v.release()\n\n")
        _printf("def _check_leaks():\n")
        _printf("    if not _LIVE or _os.environ.get('OTCC_LSAN') == '0':\n")
        _printf("        return\n")
        _printf("    items = _list(_LIVE.values())\n")
        _printf("    tot = _sum(e[2] for e in items)\n")
        _printf("    parts = [f'line {e[3]} ({e[2]} B)' for e in items[:16]]\n")
        _printf("    if _len(items) > 16:\n")
        _printf("        parts.append(f'... +{_len(items) - 16} more')\n")
        _printf("    _sys.stderr.write(f'[ASan/LSan] leaked {_len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\\n')\n\n")
    else:
        _printf("def _malloc(n, _ln=0):\n")
        _printf("    return _mv(_bytearray((n + 3) & ~3 if n > 0 else 0)).cast(_I32)\n\n")
        _printf("def _calloc(n, sz, _ln=0):\n")
        _printf("    return _malloc(n * sz)\n\n")
        _printf("def _free(p, _ln=0):\n")
        _printf("    pass\n\n")
    _printf("def _bview(p):\n")
    _printf("    if _isinstance(p, _Ptr):\n")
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
    _printf("        db[do:do + n] = _bytes(sb[so:so + n])\n")
    _printf("        if dr: db.release()\n")
    _printf("        if sr: sb.release()\n")
    _printf("    return dst\n\n")
    _printf("def _memset(dst, c, n):\n")
    _printf("    if n > 0:\n")
    _printf("        db, do, dr = _bview(dst)\n")
    _printf("        db[do:do + n] = _bytes([c & 255]) * n\n")
    _printf("        if dr: db.release()\n")
    _printf("    return dst\n\n")
    _printf("def _getchar():\n")
    _printf("    global _IN, _INLEN, _IPOS\n")
    _printf("    if _IPOS >= _INLEN:\n")
    _printf("        if _LINEBUF == 1 and _OUT:\n")
    _printf("            _flush_out()\n")
    _printf("        b = _sys.stdin.buffer\n")
    _printf("        _IN = b.read1(65536) if _hasattr(b, 'read1') else b.read(65536)\n")
    _printf("        _INLEN = _len(_IN)\n")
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
    _printf("    bs = _bytearray()\n")
    _printf("    i = 0\n")
    _printf("    while p[i] != 0:\n")
    _printf("        bs.append(p[i] & 255)\n")
    _printf("        i += 1\n")
    _printf("    try:\n")
    _printf("        return _open(_bytes(bs), 'rb')\n")
    _printf("    except _OSError:\n")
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
    _printf("            _sys.stdout.buffer.write(_OUT)\n")
    _printf("            _sys.stdout.buffer.flush()\n")
    _printf("        except _BrokenPipeError:\n")
    _printf("            del _OUT[:]\n")
    _printf("            try:\n")
    _printf("                fd = _sys.stdout.fileno()\n")
    _printf("                dn = _os.open(_os.devnull, _os.O_WRONLY)\n")
    _printf("                _os.dup2(dn, fd)\n")
    _printf("                _os.close(dn)\n")
    _printf("            except _Exception:\n")
    _printf("                pass\n")
    _printf("            _sys.exit(141)\n")
    _printf("        del _OUT[:]\n\n")
    _printf("def _putchar(c):\n")
    _printf("    b = c & 255\n")
    _printf("    _OUT.append(b)\n")
    _printf("    if (_LINEBUF == 1 and b == 10) or _len(_OUT) >= 65536:\n")
    _printf("        _flush_out()\n")
    _printf("    return b\n\n")
    _printf("def _cstr(x):\n")
    _printf("    if _isinstance(x, _str_t):\n")
    _printf("        return x\n")
    _printf("    bs = _bytearray()\n")
    _printf("    i = 0\n")
    _printf("    while x[i] != 0:\n")
    _printf("        bs.append(x[i] & 255)\n")
    _printf("        i += 1\n")
    _printf("    return bs.decode('latin1')\n\n")
    _printf("def _fmt_c(fmt, args):\n")
    _printf("    if not _isinstance(fmt, _str_t):\n")
    _printf("        fmt = _cstr(fmt)\n")
    _printf("    ai = 0\n")
    _printf("    i = 0\n")
    _printf("    n = _len(fmt)\n")
    _printf("    out = []\n")
    _printf("    while i < n:\n")
    _printf("        if fmt[i] == '%%' and i + 1 < n:\n")
    _printf("            c = fmt[i + 1]\n")
    _printf("            if c == '%%':\n")
    _printf("                out.append('%%')\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 'd' or c == 'i':\n")
    _printf("                out.append(_str_t(_int(args[ai])))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 'u':\n")
    _printf("                out.append(_str_t(_int(args[ai]) & 4294967295))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 'x':\n")
    _printf("                out.append(_format(_int(args[ai]) & 4294967295, 'x'))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 's':\n")
    _printf("                out.append(_cstr(args[ai]))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            if c == 'c':\n")
    _printf("                out.append(_chr(_int(args[ai]) & 255))\n")
    _printf("                ai += 1\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("        out.append(fmt[i])\n")
    _printf("        i += 1\n")
    _printf("    return ''.join(out).encode('latin1')\n\n")
    _printf("def _printf(fmt, *args):\n")
    _printf("    data = _fmt_c(fmt, args)\n")
    _printf("    _OUT.extend(data)\n")
    _printf("    if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= 65536:\n")
    _printf("        _flush_out()\n")
    _printf("    return _len(data)\n\n")
    _printf("def _fprintf(stream, fmt, *args):\n")
    _printf("    data = _fmt_c(fmt, args)\n")
    _printf("    if stream == 2:\n")
    _printf("        _sys.stderr.buffer.write(data)\n")
    _printf("        _sys.stderr.buffer.flush()\n")
    _printf("    else:\n")
    _printf("        _OUT.extend(data)\n")
    _printf("        if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= 65536:\n")
    _printf("            _flush_out()\n")
    _printf("    return _len(data)\n\n")
    _printf("def _exit(code):\n")
    _printf("    _flush_out()\n")
    if 0 if opt_no_asan else 1:
        _printf("    if _int(code) == 0:\n")
        _printf("        _check_leaks()\n")
    _printf("    _sys.exit(_int(code))\n\n")
    _printf("def _link(mod, name, cfile, cline):\n")
    _printf("    ex = _getattr(mod, '_EXPORTS', None)\n")
    _printf("    if (ex is not None and name not in ex) or not _hasattr(mod, name):\n")
    _printf("        _sys.stderr.write(f\"{cfile}:{cline}: link error: undefined reference to '{name}'\\n\")\n")
    _printf("        _sys.exit(1)\n")
    _printf("    return _getattr(mod, name)\n\n")
    _printf("def _run_main(fn, nparams):\n")
    _printf("    global _LINEBUF\n")
    _printf("    if _LINEBUF < 0:\n")
    _printf("        _LINEBUF = 1 if (_hasattr(_sys.stdout, 'isatty') and _sys.stdout.isatty()) else 0\n")
    _printf("    try:\n")
    _printf("        rc = fn(_len(_ARGV), _ARGV) if nparams == 2 else fn()\n")
    _printf("    except _BaseException as e:\n")
    _printf("        if _isinstance(e, _SystemExit):\n")
    _printf("            raise\n")
    _printf("        if _isinstance(e, _KeyboardInterrupt):\n")
    _printf("            if _LINEBUF == 1:\n")
    _printf("                _flush_out()\n")
    _printf("            _sys.exit(130)\n")
    _printf("        tb = e.__traceback__\n")
    _printf("        frames = []\n")
    _printf("        while tb is not None:\n")
    _printf("            frames.append((tb.tb_frame, tb.tb_lineno))\n")
    _printf("            tb = tb.tb_next\n")
    _printf("        cfile = '<unknown>'\n")
    _printf("        cline = 0\n")
    _printf("        cfunc = '<module>'\n")
    _printf("        for fr, ln in _reversed(frames):\n")
    _printf("            g = fr.f_globals\n")
    _printf("            if '_CFILE' in g and '_LMAP' in g and '_LBASE' in g and ln > g['_LBASE']:\n")
    _printf("                cfile = g['_CFILE']\n")
    _printf("                cfunc = fr.f_code.co_name\n")
    _printf("                lmap = g['_LMAP']\n")
    _printf("                rel = ln - g['_LBASE']\n")
    _printf("                if lmap:\n")
    _printf("                    idx = _bisect.bisect_right(lmap, (rel, 1000000000)) - 1\n")
    _printf("                    if idx >= 0:\n")
    _printf("                        cline = lmap[idx][1]\n")
    _printf("                break\n")
    _printf("        if _isinstance(e, _IndexError):\n")
    _printf("            msg = _str_t(e) if '[ASan]' in _str_t(e) else f'out-of-bounds memory access ({e})'\n")
    _printf("        elif _isinstance(e, _ValueError):\n")
    _printf("            if 'released' in _str_t(e).lower():\n")
    _printf("                msg = f'use-after-free ({e})'\n")
    _printf("            else:\n")
    _printf("                msg = f'value out of range for typed memory ({e})'\n")
    _printf("        elif _isinstance(e, _ZeroDivisionError):\n")
    _printf("            msg = 'integer division by zero'\n")
    _printf("        elif _isinstance(e, _OverflowError):\n")
    _printf("            msg = _str_t(e)\n")
    _printf("        else:\n")
    _printf("            msg = _str_t(e)\n")
    _printf("        _sys.stderr.write(f'{cfile}:{cline}: in {cfunc}(): runtime error: {msg}\\n')\n")
    _printf("        _sys.exit(1)\n")
    _printf("    _flush_out()\n")
    _printf("    if _isinstance(rc, _int) and rc != 0:\n")
    _printf("        _sys.exit(rc)\n")
    if 0 if opt_no_asan else 1:
        _printf("    _check_leaks()\n\n")
        _printf("__all__ = ['_bisect','_os','_sys','_len','_int','_isinstance','_hasattr','_frozenset','_RuntimeError','_KeyboardInterrupt','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_LIVE','_Ptr','_neg','_rd','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wr','_wu','_ws','_aset','_ainc','_ainc_u','_ainc_s','_ainc_t','_apre','_apre_u','_apre_s','_apre_t','_arr','_slot','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_sys','_len','_int','_isinstance','_hasattr','_frozenset','_RuntimeError','_KeyboardInterrupt','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGV','_ASAN','_Ptr','_padd','_mv_cast','_cast','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wr','_wu','_ws','_aset','_ainc','_ainc_u','_ainc_s','_ainc_t','_apre','_apre_u','_apre_s','_apre_t','_arr','_slot','_malloc','_calloc','_free','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

def build_dead_to():
    global dead_to, dead_ready
    if dead_ready:
        _free(dead_to, 10273)
    dead_to = _cast(_malloc((out_len + 1) * 4, 10274), _I32)
    p = 0
    while p <= out_len:
        dead_to[p if p >= 0 else _neg(dead_to, p)] = -1
        p += 1
    i = n_fn - 1
    while i >= 0:
        if 1 if fn_out_s[i if i >= 0 else _neg(fn_out_s, i)] >= 0 and (0 if fn_live[i if i >= 0 else _neg(fn_live, i)] else 1) else 0:
            p = fn_out_s[i if i >= 0 else _neg(fn_out_s, i)]
            while 1 if p < fn_out_e[i if i >= 0 else _neg(fn_out_e, i)] and p < out_len else 0:
                dead_to[p if p >= 0 else _neg(dead_to, p)] = fn_out_e[i if i >= 0 else _neg(fn_out_e, i)]
                p += 1
        i -= 1
    dead_ready = 1

def is_pos_dead(pos):
    if 0 if dead_ready else 1:
        build_dead_to()
    if 1 if pos < 0 or pos > out_len else 0:
        return -1
    return dead_to[pos if pos >= 0 else _neg(dead_to, pos)]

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
    global dead_ready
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
    if dead_ready:
        _free(dead_to, 10355)
        dead_ready = 0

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
    if obuf_has_live(_str(b"_Ptr")):
        u_ptr = 1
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
        _printf("import os as _os,sys as _sys\n")
    else:
        _printf("import sys as _sys\n")
    _printf("_len,_int,_str_t,_bytes,_bytearray,_mv,_isinstance,_hasattr,_chr,_format,_open,_frozenset,_OSError,_BrokenPipeError,_KeyboardInterrupt,_Exception=len,int,str,bytes,bytearray,memoryview,isinstance,hasattr,chr,format,open,frozenset,OSError,BrokenPipeError,KeyboardInterrupt,Exception\n")
    _printf("_sys.setrecursionlimit(20000)\n")
    if u_i32f:
        _printf("_I32='i' if _mv(_bytearray(4)).cast('i').itemsize==4 else 'l'\n")
        _printf("_U32='I' if _mv(_bytearray(4)).cast('I').itemsize==4 else 'L'\n")
    if u_fmtsz:
        _printf("_FMTSZ={'b':1,'B':1,'h':2,'H':2,_I32:4,_U32:4,'q':8,'Q':8}\n")
    if u_stdout:
        _printf("stdout=1\n")
    if u_stderr:
        _printf("stderr=2\n")
    if u_getchar:
        _printf("_IN=b''\n_INLEN=0\n_IPOS=0\n")
    if u_out:
        _printf("_OUT=_bytearray()\n_LINEBUF=-1\n")
    if u_argv:
        _printf("_ARGV=[_mv(_bytearray(_os.fsencode(a)+b'\\x00')).cast('b') for a in _sys.argv]\n")
    if u_str:
        _printf("def _str(b):return _mv(b+b'\\x00').cast('b')\n")
    if u_i8:
        _printf("def _i8(v):return((v&255)^128)-128\n")
    if u_ptr:
        _printf("class _Ptr:\n __slots__=('b','o')\n def __init__(s,b,o):s.b=b;s.o=o\n def __getitem__(s,i):return s.b[s.o+i]\n def __setitem__(s,i,v):s.b[s.o+i]=v\n")
        _printf("def _padd(p,k):return _Ptr(p.b,p.o+k) if _isinstance(p,_Ptr) else _Ptr(p,k)\n")
    if u_mv_cast:
        _printf("def _mv_cast(m,f):\n if m.format==f:return m\n if m.format=='B' or f=='B':return m.cast(f)\n t=m.cast('B');r=t.cast(f);t.release();return r\n")
    if u_cast:
        _printf("def _cast(p,f):\n if _isinstance(p,_Ptr):m=p.b;n=_mv_cast(m,f);return _Ptr(n,p.o*m.itemsize//n.itemsize)\n return _mv_cast(p,f) if _isinstance(p,_mv) else p\n")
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
        _printf("def _arr(n,f):return _mv(_bytearray(n*_FMTSZ[f])).cast(f)\n")
    if u_slot:
        _printf("def _slot(f,v=0):m=_arr(1,f);m[0]=v;return m\n")
    if u_malloc:
        _printf("def _malloc(n):return _mv(_bytearray((n+3)&~3 if n>0 else 0)).cast(_I32)\n")
    if u_calloc:
        _printf("def _calloc(n,s):return _malloc(n*s)\n")
    if u_free:
        _printf("def _free(p):pass\n")
    if u_bview:
        _printf("def _bview(p):\n if _isinstance(p,_Ptr):m=p.b;o=p.o*m.itemsize;return(m,o,0) if m.format=='B' else(m.cast('B'),o,1)\n return(p,0,0) if p.format=='B' else(p.cast('B'),0,1)\n")
    if u_memcpy:
        _printf("def _memcpy(d,s,n):\n if n>0:\n  db,do,dr=_bview(d);sb,so,sr=_bview(s);db[do:do+n]=sb[so:so+n]\n  if dr:db.release()\n  if sr:sb.release()\n return d\n")
    if u_memmove:
        _printf("def _memmove(d,s,n):\n if n>0:\n  db,do,dr=_bview(d);sb,so,sr=_bview(s);db[do:do+n]=_bytes(sb[so:so+n])\n  if dr:db.release()\n  if sr:sb.release()\n return d\n")
    if u_memset:
        _printf("def _memset(d,c,n):\n if n>0:\n  db,do,dr=_bview(d);db[do:do+n]=_bytes([c&255])*n\n  if dr:db.release()\n return d\n")
    if u_out:
        _printf("def _flush_out():\n if _OUT:\n  try:_sys.stdout.buffer.write(_OUT);_sys.stdout.buffer.flush()\n  except _BrokenPipeError:\n   del _OUT[:]\n   try:fd=_sys.stdout.fileno();dn=_os.open(_os.devnull,_os.O_WRONLY);_os.dup2(dn,fd);_os.close(dn)\n   except _Exception:pass\n   _sys.exit(141)\n  del _OUT[:]\n")
    if u_getchar:
        _printf("def _getchar():\n global _IN,_INLEN,_IPOS\n if _IPOS>=_INLEN:\n")
        if u_out:
            _printf("  if _LINEBUF==1 and _OUT:_flush_out()\n")
        _printf("  b=_sys.stdin.buffer;_IN=b.read1(65536) if _hasattr(b,'read1') else b.read(65536);_INLEN=_len(_IN);_IPOS=0\n  if _INLEN==0:return -1\n c=_IN[_IPOS];_IPOS+=1;return c\n")
    if u_atoi:
        _printf("def _atoi(p):\n i=0\n while p[i] in(32,9,10,13):i+=1\n s=1\n if p[i]==45:s=-1;i+=1\n elif p[i]==43:i+=1\n v=0\n while 48<=p[i]<=57:v=v*10+p[i]-48;i+=1\n return s*v\n")
    if u_fopen:
        _printf("def ___fopen_r(p):\n b=_bytearray();i=0\n while p[i]:b.append(p[i]&255);i+=1\n try:return _open(_bytes(b),'rb')\n except _OSError:return 0\n")
    if u_fgetc:
        _printf("def ___fgetc(f):b=f.read(1);return b[0] if b else -1\n")
    if u_fclose:
        _printf("def ___fclose(f):f.close()\n")
    if u_putchar:
        _printf("def _putchar(c):\n b=c&255;_OUT.append(b)\n if(_LINEBUF==1 and b==10)or _len(_OUT)>=65536:_flush_out()\n return b\n")
    if u_cstr:
        _printf("def _cstr(x):\n if _isinstance(x,_str_t):return x\n b=_bytearray();i=0\n while x[i]:b.append(x[i]&255);i+=1\n return b.decode('latin1')\n")
    if u_fmt_c:
        _printf("def _fmt_c(f,a):\n if not _isinstance(f,_str_t):f=_cstr(f)\n ai=0;i=0;n=_len(f);o=[]\n while i<n:\n  if f[i]=='%%' and i+1<n:\n   c=f[i+1]\n   if c=='%%':o.append('%%');i+=2;continue\n   if c in('d','i'):o.append(_str_t(_int(a[ai])));ai+=1;i+=2;continue\n   if c=='u':o.append(_str_t(_int(a[ai])&4294967295));ai+=1;i+=2;continue\n   if c=='x':o.append(_format(_int(a[ai])&4294967295,'x'));ai+=1;i+=2;continue\n   if c=='s':o.append(_cstr(a[ai]));ai+=1;i+=2;continue\n   if c=='c':o.append(_chr(_int(a[ai])&255));ai+=1;i+=2;continue\n  o.append(f[i]);i+=1\n return''.join(o).encode('latin1')\n")
    if u_printf:
        _printf("def _printf(f,*a):\n d=_fmt_c(f,a);_OUT.extend(d)\n if(_LINEBUF==1 and 10 in d)or _len(_OUT)>=65536:_flush_out()\n return _len(d)\n")
    if u_fprintf:
        _printf("def _fprintf(s,f,*a):\n d=_fmt_c(f,a)\n if s==2:_sys.stderr.buffer.write(d);_sys.stderr.buffer.flush()\n else:\n  _OUT.extend(d)\n  if(_LINEBUF==1 and 10 in d)or _len(_OUT)>=65536:_flush_out()\n return _len(d)\n")
    if u_exit:
        _printf("def _exit(c):_flush_out();_sys.exit(_int(c))\n")
    return u_out

def main(argc, argv):
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_parr, loc_dim, loc_pta, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, stat_loc_uid, last_decl_stat, block_depth, sl_buf, sl_len, sl_cap, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_len, id_tok, id_mac, ch_cls, scan_hhead, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_parr, glb_dim, glb_pta, glb_file, glb_line, glb_stat, glb_written, glb_esc, gesc_name, n_gesc, gesc_cap, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, td_name, td_bt, td_ptr, td_dim, td_pta, n_td, td_cap, last_td_ptr, last_td_dim, last_td_pta, dim_len, dim_stride, dim_next, n_dim, dim_cap, iv_buf, iv_len, iv_cap, stmt_elided, fn_cap, opt_no_inline, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_pdim, inl_ppta, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_dim, sub_pta, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, sw_st, sw_has_c, sw_sp, sw_inner_loop, sw_uid, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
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
    src = _cast(_malloc(src_cap * 4, 10523), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 10525), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 10527), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 10529), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 10531), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 10532), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 10533), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 10534), _I32)
    loc_parr = _cast(_malloc(loc_cap * 4, 10535), _I32)
    loc_dim = _cast(_malloc(loc_cap * 4, 10536), _I32)
    loc_pta = _cast(_malloc(loc_cap * 4, 10537), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 10538), _I32)
    loc_py = _cast(_malloc(loc_cap * 4, 10539), _I32)
    loc_has_rng = _cast(_malloc(loc_cap * 4, 10540), _I32)
    loc_rlo = _cast(_malloc(loc_cap * 4, 10541), _I32)
    loc_rhi = _cast(_malloc(loc_cap * 4, 10542), _I32)
    ssa_loc_cap = 128
    ssa_loc_name = _cast(_malloc(ssa_loc_cap * 4, 10544), _I32)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _cast(_malloc(seen_loc_cap * 4, 10547), _I32)
    n_seen_loc = 0
    loc_uid = 0
    stat_loc_uid = 0
    last_decl_stat = 0
    block_depth = 0
    sl_cap = 1024
    sl_len = 0
    sl_buf = _cast(_malloc(sl_cap, 10554), 'B')
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 10556), _I32)
    glb_hnext = _cast(_malloc(glb_cap * 4, 10557), _I32)
    glb_hhead = _cast(_malloc(4096 * 4, 10558), _I32)
    fn_hhead = _cast(_malloc(4096 * 4, 10559), _I32)
    id_hhead = _cast(_malloc(4096 * 4, 10560), _I32)
    hi = 0
    while hi < 4096:
        glb_hhead[hi] = -1
        fn_hhead[hi] = -1
        id_hhead[hi] = -1
        hi += 1
    id_cap = 1024
    n_id = 0
    id_hnext = _cast(_malloc(id_cap * 4, 10563), _I32)
    id_off = _cast(_malloc(id_cap * 4, 10564), _I32)
    id_len = _cast(_malloc(id_cap * 4, 10565), _I32)
    id_tok = _cast(_malloc(id_cap * 4, 10566), _I32)
    id_mac = _cast(_malloc(id_cap * 4, 10567), _I32)
    ca_cap = 512
    ca_sp = 0
    ca_e = _cast(_malloc(ca_cap * 4, 10569), _I32)
    ca_prec = _cast(_malloc(ca_cap * 4, 10569), _I32)
    ca_bt = _cast(_malloc(ca_cap * 4, 10569), _I32)
    ca_ptr = _cast(_malloc(ca_cap * 4, 10569), _I32)
    ca_c = _cast(_malloc(ca_cap * 4, 10570), _I32)
    ca_cv = _cast(_malloc(ca_cap * 4, 10570), _I32)
    ca_hr = _cast(_malloc(ca_cap * 4, 10570), _I32)
    ca_rlo = _cast(_malloc(ca_cap * 4, 10571), _I32)
    ca_rhi = _cast(_malloc(ca_cap * 4, 10571), _I32)
    ca_nn = _cast(_malloc(ca_cap * 4, 10571), _I32)
    ca_var = _cast(_malloc(ca_cap * 4, 10571), _I32)
    scan_hhead = _cast(_malloc(256 * 4, 10572), _I32)
    _L1_hi = 0
    while _L1_hi < 256:
        scan_hhead[_L1_hi] = -1
        _L1_hi += 1
    ch_cls = _cast(_malloc(256 * 4, 10574), _I32)
    ci = 0
    while ci < 256:
        if 1 if (1 if (1 if ci == 32 or ci == 9 else 0) or ci == 10 else 0) or ci == 13 else 0:
            ch_cls[ci] = 1
        elif 1 if ci >= 48 and ci <= 57 else 0:
            ch_cls[ci] = 2
        elif 1 if (1 if (1 if ci >= 97 and ci <= 122 else 0) or (1 if ci >= 65 and ci <= 90 else 0) else 0) or ci == 95 else 0:
            ch_cls[ci] = 3
        else:
            ch_cls[ci] = 0
        ci += 1
    glb_ptr = _cast(_malloc(glb_cap * 4, 10585), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 10586), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 10587), _I32)
    glb_parr = _cast(_malloc(glb_cap * 4, 10588), _I32)
    glb_dim = _cast(_malloc(glb_cap * 4, 10589), _I32)
    glb_pta = _cast(_malloc(glb_cap * 4, 10590), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 10591), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 10592), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 10593), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 10594), _I32)
    glb_esc = _cast(_malloc(glb_cap * 4, 10595), _I32)
    gesc_cap = 64
    n_gesc = 0
    gesc_name = _cast(_malloc(gesc_cap * 4, 10597), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 10599), _I32)
    fn_hnext = _cast(_malloc(fn_cap * 4, 10600), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 10601), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 10602), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 10603), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 10604), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 10605), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 10606), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 10607), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 10608), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 10609), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 10610), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 10611), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 10612), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 10613), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 10614), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 10615), _I32)
    fn_has_rng = _cast(_malloc(fn_cap * 4, 10616), _I32)
    fn_rlo = _cast(_malloc(fn_cap * 4, 10617), _I32)
    fn_rhi = _cast(_malloc(fn_cap * 4, 10618), _I32)
    fn_is_empty = _cast(_malloc(fn_cap * 4, 10619), _I32)
    td_cap = 128
    n_td = 0
    td_name = _cast(_malloc(td_cap * 4, 10621), _I32)
    td_bt = _cast(_malloc(td_cap * 4, 10622), _I32)
    td_ptr = _cast(_malloc(td_cap * 4, 10623), _I32)
    td_dim = _cast(_malloc(td_cap * 4, 10624), _I32)
    td_pta = _cast(_malloc(td_cap * 4, 10625), _I32)
    last_td_ptr = 0
    last_td_dim = 0
    last_td_pta = 0
    dim_cap = 256
    dim_len = _cast(_malloc(dim_cap * 4, 10630), _I32)
    dim_stride = _cast(_malloc(dim_cap * 4, 10631), _I32)
    dim_next = _cast(_malloc(dim_cap * 4, 10632), _I32)
    dim_len[0] = 0
    dim_stride[0] = 1
    dim_next[0] = 0
    n_dim = 1
    iv_cap = 256
    iv_len = 0
    iv_buf = _cast(_malloc(iv_cap * 4, 10636), _I32)
    stmt_elided = 0
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 10641), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 10642), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 10643), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 10644), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 10645), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 10646), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 10649), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 10650), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 10651), _I32)
    inl_pdim = _cast(_malloc(inl_pcap * 4, 10652), _I32)
    inl_ppta = _cast(_malloc(inl_pcap * 4, 10653), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 10656), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 10657), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 10658), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 10659), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 10662), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 10663), _I32)
    sub_first = _cast(_malloc(sub_cap * 4, 10664), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 10665), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 10666), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 10667), _I32)
    sub_dim = _cast(_malloc(sub_cap * 4, 10668), _I32)
    sub_pta = _cast(_malloc(sub_cap * 4, 10669), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 10670), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 10671), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 10672), _I32)
    sub_hr = _cast(_malloc(sub_cap * 4, 10673), _I32)
    sub_rlo = _cast(_malloc(sub_cap * 4, 10674), _I32)
    sub_rhi = _cast(_malloc(sub_cap * 4, 10675), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 10677), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 10680), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 10683), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 10684), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 10685), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 10686), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 10687), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 10689), _I32)
    pp_taken = _cast(_malloc(64 * 4, 10690), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 10694), _I32)
    in_pos = _cast(_malloc(32 * 4, 10695), _I32)
    in_end = _cast(_malloc(32 * 4, 10696), _I32)
    in_mac = _cast(_malloc(32 * 4, 10697), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 10701), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 10702), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 10703), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 10704), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 10705), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 10706), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 10708), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 10716), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 10717), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 10718), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 10719), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 10721), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 10724), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 10725), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 10727), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 10729), _I32)
    eu_mod = _cast(_malloc(128 * 4, 10730), _I32)
    eu_read = _cast(_malloc(128 * 4, 10731), _I32)
    sw_st = _cast(_malloc(64 * 4, 10732), _I32)
    sw_has_c = _cast(_malloc(64 * 4, 10733), _I32)
    sw_sp = 0
    sw_inner_loop = 0
    sw_uid = 0
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"905"))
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
                    _L2_ns = pool_len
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
                    def_mac_text(_L2_ns, bs, bl)
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", argv[ai])
                return 1
        else:
            arg_file_idx = ai
        ai += 1
    if arg_mod_idx >= 0:
        self_mod = pool_len
        _L3_k = 0
        while _rd(argv[arg_mod_idx if arg_mod_idx >= 0 else _neg(argv, arg_mod_idx)], _L3_k) != 0:
            pool_push(_rd(argv[arg_mod_idx if arg_mod_idx >= 0 else _neg(argv, arg_mod_idx)], ((_L3_k := _L3_k + 1) - 1)))
        pool_push(0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        _L4_k = 0
        while _rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], _L4_k) != 0:
            pool_push(_rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], ((_L4_k := _L4_k + 1) - 1)))
        pool_push(0)
    elif arg_file_idx >= 0:
        _L5_k = 0
        while _rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], _L5_k) != 0:
            pool_push(_rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], ((_L5_k := _L5_k + 1) - 1)))
        pool_push(0)
    elif self_mod >= 0:
        _L6_k = self_mod
        while pool[_L6_k if _L6_k >= 0 else _neg(pool, _L6_k)] != 0:
            pool_push(pool[_i0 if (_i0 := ((_L6_k := _L6_k + 1) - 1)) >= 0 else _neg(pool, _i0)])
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
            _L7_ch = ___fgetc(fp)
            if _L7_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = _L7_ch
        ___fclose(fp)
    else:
        while 1:
            _L8_ch = _getchar()
            if _L8_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = _L8_ch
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
        out_buf = _cast(_malloc(out_cap, 10930), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 10931), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 10932), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 10933), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 10935), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 10936), _I32)
        _L9_ci = 0
        while _L9_ci < fn_cap:
            fn_out_s[_L9_ci] = -1
            fn_out_e[_L9_ci] = -1
            fn_live[_L9_ci] = 0
            _L9_ci += 1
    else:
        if out_mode == 0:
            emit_runtime()
        else:
            _printf("#!/usr/bin/env python3\n")
            _printf("import sys as _sys\n")
            _printf("from otcc_rt import *\n")
            _printf("if _ASAN != %d:\n", 0 if opt_no_asan else 1)
            _printf("    raise _RuntimeError('otcc_rt.py ASan mode mismatch; rebuild otcc_rt.py with matching --no-asan')\n\n")
        _printf("_CFILE = '")
        print_pool(cur_file)
        _printf("'\n")
        _printf("_LBASE = _sys._getframe().f_lineno\n")
    out_line = 0
    n_lmap = 0
    prescan_addr_of()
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
    if 1 if (1 if out_mode == 0 or out_mode == 2 else 0) and err_count == 0 else 0:
        has_main = 0
        fi = 0
        while fi < n_fn:
            if 1 if fn_def[fi] == 1 and pool_eq_lit(fn_name[fi], 109, 97, 105, 110, 0, 0, 0, 0) else 0:
                has_main = 1
                break
            fi += 1
        if 0 if has_main else 1:
            err_str(cur_file)
            _fprintf(stderr, ": error: undefined reference to 'main'\n")
            err_count += 1
    if err_count == 0:
        if opt_compact:
            compute_fn_live()
            c_uout = 0
            if out_mode == 0:
                c_uout = emit_compact_runtime()
            else:
                _printf("#!/usr/bin/env python3\nimport sys as _sys\nfrom otcc_rt import *\n")
                c_uout = 1
            dump_live_obuf()
            if out_mode == 1:
                saved_c = opt_compact
                opt_compact = 0
                _printf("_EXPORTS=_frozenset([")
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
                            _printf(" _LINEBUF=1 if _hasattr(_sys.stdout,'isatty') and _sys.stdout.isatty() else 0\n")
                    _printf(" try:\n")
                    if main_nparams == 2:
                        _printf("  _r=main(_len(_ARGV),_ARGV)\n")
                    else:
                        _printf("  _r=main()\n")
                    if c_uout:
                        _printf(" except _KeyboardInterrupt:\n  if _LINEBUF==1:_flush_out()\n  _sys.exit(130)\n _flush_out()\n")
                    else:
                        _printf(" except _KeyboardInterrupt:_sys.exit(130)\n")
                    _printf(" if _isinstance(_r,_int) and _r:_sys.exit(_r)\n")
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
                _printf("_EXPORTS = _frozenset([")
                _L10_first_ex = 1
                fi = 0
                while fi < n_fn:
                    if 1 if fn_def[fi] == 1 and (0 if fn_stat[fi] else 1) else 0:
                        if 0 if _L10_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(fn_name[fi])
                        _putchar(39)
                        _L10_first_ex = 0
                    fi += 1
                _L11_gi = 0
                while _L11_gi < n_glb:
                    if 0 if glb_stat[_L11_gi] else 1:
                        if 0 if _L10_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(glb_name[_L11_gi])
                        _putchar(39)
                        _L10_first_ex = 0
                    _L11_gi += 1
                _printf("])\n")
            if out_mode != 1:
                _printf("if __name__ == '__main__':\n")
                if opt_linebuf:
                    _printf("    _linebuf_on()\n")
                _printf("    _run_main(main, %d)\n", main_nparams)
    if dead_ready:
        _free(dead_to, 11085)
        dead_ready = 0
    if opt_compact:
        _free(out_buf, 11086)
        _free(fn_out_s, 11086)
        _free(fn_out_e, 11086)
        _free(fn_live, 11086)
        _free(cg_from, 11086)
        _free(cg_to, 11086)
    _free(src, 11087)
    _free(pool, 11087)
    _free(ebuf, 11087)
    _free(str_buf, 11087)
    _free(loc_name, 11088)
    _free(loc_ptr, 11088)
    _free(loc_bt, 11088)
    _free(loc_arr, 11088)
    _free(loc_parr, 11088)
    _free(loc_dim, 11088)
    _free(loc_pta, 11088)
    _free(loc_esc, 11088)
    _free(loc_py, 11088)
    _free(loc_has_rng, 11089)
    _free(loc_rlo, 11089)
    _free(loc_rhi, 11089)
    _free(ssa_loc_name, 11089)
    _free(seen_loc, 11089)
    _free(glb_name, 11090)
    _free(glb_hnext, 11090)
    _free(glb_hhead, 11090)
    _free(fn_hhead, 11090)
    _free(id_hhead, 11091)
    _free(id_hnext, 11091)
    _free(id_off, 11091)
    _free(id_len, 11091)
    _free(id_tok, 11091)
    _free(id_mac, 11091)
    _free(ch_cls, 11091)
    _free(scan_hhead, 11091)
    _free(ca_e, 11092)
    _free(ca_prec, 11092)
    _free(ca_bt, 11092)
    _free(ca_ptr, 11092)
    _free(ca_c, 11092)
    _free(ca_cv, 11092)
    _free(ca_hr, 11092)
    _free(ca_rlo, 11092)
    _free(ca_rhi, 11092)
    _free(ca_nn, 11092)
    _free(ca_var, 11092)
    _free(sl_buf, 11093)
    _free(glb_ptr, 11093)
    _free(glb_bt, 11093)
    _free(glb_arr, 11093)
    _free(glb_parr, 11093)
    _free(glb_dim, 11093)
    _free(glb_pta, 11093)
    _free(glb_file, 11093)
    _free(glb_line, 11093)
    _free(glb_stat, 11093)
    _free(glb_written, 11093)
    _free(glb_esc, 11093)
    _free(gesc_name, 11093)
    _free(sw_st, 11094)
    _free(sw_has_c, 11094)
    _free(fn_name, 11095)
    _free(fn_hnext, 11095)
    _free(fn_ret, 11095)
    _free(fn_ret_bt, 11095)
    _free(fn_def, 11095)
    _free(fn_file, 11095)
    _free(fn_line, 11095)
    _free(fn_stat, 11095)
    _free(fn_called, 11096)
    _free(fn_cfile, 11096)
    _free(fn_cline, 11096)
    _free(fn_is_inl, 11097)
    _free(fn_inl_pos, 11097)
    _free(fn_inl_end, 11097)
    _free(fn_inl_np, 11097)
    _free(fn_inl_pbase, 11097)
    _free(fn_inl_busy, 11097)
    _free(fn_has_rng, 11098)
    _free(fn_rlo, 11098)
    _free(fn_rhi, 11098)
    _free(fn_is_empty, 11098)
    _free(td_name, 11099)
    _free(td_bt, 11099)
    _free(td_ptr, 11099)
    _free(td_dim, 11099)
    _free(td_pta, 11099)
    _free(dim_len, 11100)
    _free(dim_stride, 11100)
    _free(dim_next, 11100)
    _free(iv_buf, 11100)
    _free(inl_tok, 11101)
    _free(inl_num, 11101)
    _free(inl_id, 11101)
    _free(inl_uns, 11101)
    _free(inl_nstr, 11101)
    _free(inl_line, 11101)
    _free(inl_pname, 11102)
    _free(inl_pptr, 11102)
    _free(inl_pbt, 11102)
    _free(inl_pdim, 11102)
    _free(inl_ppta, 11102)
    _free(inl_pos_st, 11103)
    _free(inl_end_st, 11103)
    _free(inl_sbase_st, 11103)
    _free(inl_np_st, 11103)
    _free(sub_name, 11104)
    _free(sub_ebuf, 11104)
    _free(sub_first, 11104)
    _free(sub_prec, 11104)
    _free(sub_bt, 11104)
    _free(sub_ptr, 11104)
    _free(sub_dim, 11104)
    _free(sub_pta, 11104)
    _free(sub_nn, 11104)
    _free(sub_c, 11104)
    _free(sub_cv, 11104)
    _free(sub_hr, 11104)
    _free(sub_rlo, 11104)
    _free(sub_rhi, 11104)
    _free(esc_name, 11105)
    _free(nn_loc_name, 11105)
    _free(mac_name, 11106)
    _free(mac_body, 11106)
    _free(mac_blen, 11106)
    _free(mac_def, 11106)
    _free(mac_busy, 11106)
    _free(pp_active, 11107)
    _free(pp_taken, 11107)
    _free(in_is_pool, 11108)
    _free(in_pos, 11108)
    _free(in_end, 11108)
    _free(in_mac, 11108)
    _free(ft_tok, 11109)
    _free(ft_num, 11109)
    _free(ft_id, 11109)
    _free(ft_uns, 11109)
    _free(ft_nstr, 11109)
    _free(ft_line, 11109)
    _free(ft_sbuf, 11109)
    _free(ext_name, 11110)
    _free(ext_mod, 11110)
    _free(ext_ptr, 11110)
    _free(ext_bt, 11110)
    _free(imp_mod, 11110)
    _free(lmap_py, 11111)
    _free(lmap_c, 11111)
    _free(inc_dirs, 11111)
    _free(eu_calls, 11111)
    _free(eu_mod, 11111)
    _free(eu_read, 11111)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(296,369),(297,370),(298,371),(299,372),(300,374),(301,375),(303,376),(304,377),(306,380),(307,381),(308,382),(309,383),(310,385),(311,386),(313,387),(314,388),(316,391),(318,392),(319,393),(320,394),(321,396),(323,399),(325,400),(326,401),(327,402),(328,404),(330,407),(332,408),(333,409),(334,410),(335,412),(337,416),(338,417),(340,418),(341,419),(342,420),(344,421),(346,422),(347,424),(349,427),(350,428),(352,431),(353,432),(355,433),(357,434),(359,435),(361,436),(363,437),(365,438),(367,439),(369,440),(371,441),(373,442),(375,443),(377,444),(379,445),(381,446),(383,447),(385,448),(387,449),(389,452),(390,453),(391,454),(392,455),(394,456),(396,457),(398,458),(399,460),(400,461),(402,462),(404,463),(405,465),(406,466),(408,467),(410,468),(412,469),(414,470),(415,472),(416,473),(418,474),(420,475),(421,477),(422,478),(424,479),(426,480),(428,481),(430,482),(432,483),(433,485),(437,486),(441,487),(445,488),(449,489),(453,490),(457,491),(461,492),(465,493),(469,494),(471,497),(473,498),(474,499),(475,500),(476,501),(477,502),(478,503),(479,505),(480,507),(481,508),(482,509),(483,510),(484,511),(485,512),(486,513),(487,515),(488,516),(489,517),(490,518),(491,519),(492,520),(493,521),(494,522),(496,525),(498,526),(499,527),(500,528),(501,529),(502,530),(503,532),(504,533),(505,534),(506,535),(508,536),(509,538),(510,539),(511,540),(512,541),(513,542),(514,543),(515,544),(516,546),(517,547),(518,548),(519,549),(520,550),(521,551),(522,552),(523,553),(525,556),(527,557),(528,558),(529,559),(530,561),(531,562),(533,565),(534,566),(536,569),(538,570),(539,571),(540,572),(543,573),(544,574),(546,578),(548,579),(549,580),(550,581),(553,582),(554,583),(556,587),(557,588),(558,589),(559,590),(560,591),(565,592),(570,593),(571,595),(572,597),(574,598),(576,601),(577,602),(578,603),(581,606),(582,607),(583,608),(585,609),(587,610),(590,613),(591,614),(592,615),(594,616),(596,617),(598,618),(600,619),(603,622),(605,623),(606,624),(607,625),(608,626),(609,628),(610,629),(612,631),(614,635),(615,636),(616,637),(617,638),(618,639),(620,643),(621,644),(622,645),(623,646),(626,647),(627,649),(629,650),(631,653),(632,654),(633,655),(634,656),(635,657),(637,661),(638,662),(639,663),(640,664),(641,665),(643,669),(644,670),(645,673),(647,674),(649,675),(651,676),(653,677),(655,678),(657,679),(659,680),(661,681),(663,682),(665,683),(667,684),(669,685),(671,686),(673,687),(675,688),(677,689),(679,690),(681,691),(683,692),(685,693),(687,700),(688,701),(689,702),(690,703),(692,704),(693,706),(695,709),(697,710),(698,711),(701,713),(702,714),(704,718),(706,719),(707,720),(708,721),(709,722),(710,723),(711,725),(712,726),(713,727),(715,731),(716,732),(717,733),(718,734),(719,735),(721,739),(722,740),(723,741),(725,744),(727,745),(728,746),(729,747),(730,748),(732,750),(734,754),(736,755),(737,756),(738,757),(740,760),(741,761),(742,762),(743,763),(745,764),(746,766),(748,769),(750,770),(752,771),(753,772),(754,773),(755,774),(756,775),(757,777),(758,778),(760,782),(762,783),(764,784),(765,785),(766,786),(767,787),(768,788),(769,790),(770,791),(772,795),(773,796),(775,797),(777,798),(779,799),(783,800),(785,801),(787,802),(789,803),(791,804),(793,805),(795,806),(797,807),(799,808),(801,809),(803,810),(805,811),(807,812),(809,813),(811,814),(813,815),(815,816),(817,817),(819,818),(821,819),(823,820),(825,821),(827,822),(829,823),(832,824),(834,827),(836,828),(838,829),(839,830),(840,831),(841,832),(842,833),(843,834),(844,836),(845,837),(846,838),(847,839),(848,840),(850,843),(852,844),(853,845),(854,846),(856,847),(857,849),(858,850),(859,851),(860,852),(861,854),(862,855),(863,856),(864,857),(865,858),(867,861),(868,862),(869,863),(870,864),(871,865),(872,866),(873,867),(874,869),(876,872),(877,873),(878,874),(879,875),(880,876),(881,877),(882,878),(883,879),(885,880),(886,882),(887,883),(888,884),(889,885),(890,886),(891,889),(892,890),(893,892),(894,893),(895,894),(896,895),(897,897),(898,898),(899,900),(900,901),(901,902),(902,903),(903,904),(904,907),(906,910),(907,911),(908,912),(909,913),(910,914),(911,915),(912,917),(914,918),(915,919),(916,921),(917,922),(918,923),(919,924),(920,925),(921,928),(923,929),(925,932),(926,933),(927,934),(928,935),(929,936),(930,937),(932,941),(933,942),(934,943),(935,944),(936,945),(938,947),(940,951),(941,952),(942,953),(943,954),(944,955),(946,956),(947,958),(949,961),(950,962),(951,963),(952,964),(953,965),(954,966),(957,967),(960,968),(963,969),(966,970),(969,971),(970,972),(971,973),(972,974),(974,975),(975,976),(977,978),(978,980),(979,982),(981,985),(982,986),(983,987),(984,988),(986,992),(987,993),(989,994),(991,995),(993,996),(995,999),(996,1000),(998,1001),(1000,1004),(1001,1005),(1003,1006),(1005,1007),(1007,1008),(1009,1011),(1010,1012),(1012,1013),(1014,1014),(1016,1017),(1017,1018),(1019,1021),(1021,1022),(1022,1023),(1023,1024),(1025,1025),(1027,1026),(1029,1027),(1031,1028),(1032,1029),(1033,1030),(1034,1031),(1035,1032),(1036,1034),(1037,1036),(1039,1040),(1040,1041),(1041,1042),(1042,1043),(1044,1044),(1045,1046),(1047,1049),(1048,1050),(1049,1051),(1051,1052),(1053,1055),(1055,1056),(1056,1057),(1057,1058),(1058,1059),(1059,1060),(1060,1061),(1061,1063),(1062,1064),(1063,1065),(1064,1066),(1065,1067),(1066,1068),(1067,1069),(1068,1071),(1069,1072),(1070,1073),(1071,1074),(1072,1075),(1073,1076),(1074,1077),(1075,1078),(1077,1081),(1078,1082),(1079,1083),(1080,1084),(1083,1085),(1084,1086),(1085,1087),(1086,1088),(1089,1089),(1090,1090),(1092,1093),(1093,1094),(1094,1095),(1097,1098),(1099,1099),(1102,1102),(1104,1103),(1106,1104),(1107,1105),(1108,1106),(1110,1110),(1112,1111),(1113,1112),(1114,1113),(1115,1114),(1116,1116),(1117,1117),(1119,1120),(1121,1121),(1123,1122),(1124,1123),(1125,1124),(1126,1125),(1127,1126),(1129,1130),(1131,1131),(1132,1132),(1133,1133),(1134,1134),(1135,1135),(1136,1137),(1137,1138),(1138,1139),(1139,1140),(1140,1142),(1141,1143),(1142,1144),(1143,1145),(1144,1147),(1145,1148),(1146,1149),(1147,1150),(1149,1151),(1150,1153),(1151,1154),(1153,1156),(1154,1157),(1155,1158),(1156,1160),(1157,1162),(1159,1166),(1160,1167),(1162,1168),(1163,1169),(1165,1170),(1167,1171),(1169,1176),(1171,1177),(1172,1178),(1174,1179),(1175,1180),(1176,1181),(1177,1183),(1178,1184),(1179,1185),(1180,1186),(1181,1187),(1183,1188),(1184,1189),(1185,1190),(1186,1191),(1187,1193),(1188,1194),(1189,1196),(1190,1197),(1191,1198),(1192,1199),(1193,1200),(1194,1202),(1195,1203),(1196,1204),(1197,1205),(1198,1206),(1199,1207),(1200,1209),(1202,1211),(1203,1212),(1204,1214),(1205,1215),(1206,1216),(1207,1218),(1208,1219),(1210,1220),(1211,1221),(1212,1223),(1213,1224),(1214,1225),(1215,1226),(1216,1227),(1217,1228),(1218,1229),(1219,1230),(1220,1231),(1221,1232),(1222,1234),(1223,1235),(1224,1236),(1225,1237),(1226,1239),(1228,1240),(1229,1241),(1230,1242),(1231,1243),(1232,1244),(1233,1245),(1234,1247),(1235,1248),(1236,1249),(1237,1251),(1240,1253),(1241,1254),(1242,1255),(1243,1256),(1244,1259),(1245,1260),(1246,1261),(1247,1262),(1250,1263),(1251,1264),(1252,1266),(1253,1267),(1254,1268),(1255,1270),(1256,1271),(1257,1272),(1258,1274),(1259,1275),(1260,1277),(1261,1278),(1262,1279),(1263,1280),(1264,1281),(1265,1282),(1266,1283),(1267,1284),(1268,1285),(1269,1286),(1270,1287),(1271,1289),(1272,1290),(1273,1291),(1274,1293),(1275,1294),(1276,1295),(1277,1296),(1278,1297),(1279,1298),(1280,1299),(1281,1300),(1282,1302),(1283,1304),(1284,1305),(1285,1307),(1286,1308),(1287,1309),(1288,1311),(1289,1312),(1291,1315),(1293,1316),(1294,1317),(1296,1318),(1297,1319),(1298,1320),(1299,1322),(1300,1323),(1301,1324),(1302,1325),(1303,1326),(1305,1327),(1306,1329),(1309,1330),(1312,1331),(1317,1332),(1319,1335),(1321,1336),(1322,1337),(1323,1338),(1324,1339),(1325,1340),(1327,1341),(1328,1342),(1329,1343),(1330,1344),(1331,1345),(1332,1346),(1334,1347),(1335,1348),(1336,1349),(1339,1350),(1341,1352),(1342,1353),(1343,1354),(1344,1355),(1345,1357),(1346,1358),(1347,1359),(1348,1360),(1349,1361),(1351,1363),(1352,1366),(1354,1368),(1355,1371),(1356,1372),(1358,1375),(1360,1376),(1361,1377),(1362,1378),(1363,1379),(1364,1380),(1366,1381),(1367,1382),(1368,1383),(1369,1384),(1370,1385),(1371,1386),(1373,1387),(1374,1388),(1375,1389),(1377,1391),(1378,1393),(1380,1395),(1381,1398),(1382,1399),(1384,1402),(1386,1403),(1387,1404),(1388,1405),(1389,1406),(1390,1407),(1392,1408),(1393,1409),(1394,1410),(1395,1411),(1396,1412),(1397,1413),(1399,1414),(1402,1415),(1403,1416),(1404,1417),(1405,1418),(1406,1419),(1408,1420),(1411,1421),(1413,1423),(1414,1426),(1415,1427),(1417,1430),(1419,1431),(1420,1432),(1421,1433),(1422,1434),(1423,1435),(1425,1436),(1426,1437),(1427,1438),(1428,1439),(1431,1440),(1434,1441),(1437,1442),(1441,1443),(1442,1444),(1443,1445),(1444,1446),(1445,1447),(1447,1448),(1449,1449),(1452,1450),(1454,1452),(1456,1453),(1458,1454),(1461,1455),(1462,1457),(1463,1459),(1464,1460),(1466,1463),(1468,1464),(1469,1465),(1470,1466),(1471,1467),(1472,1468),(1474,1469),(1475,1470),(1476,1471),(1477,1472),(1478,1473),(1479,1474),(1480,1475),(1481,1476),(1482,1477),(1483,1478),(1484,1479),(1485,1480),(1487,1482),(1488,1485),(1489,1486),(1491,1489),(1493,1490),(1494,1491),(1495,1492),(1496,1493),(1497,1494),(1499,1495),(1500,1496),(1501,1497),(1502,1498),(1503,1499),(1504,1500),(1505,1501),(1507,1503),(1508,1506),(1509,1507),(1511,1510),(1513,1511),(1514,1512),(1515,1513),(1516,1514),(1517,1515),(1519,1516),(1520,1517),(1521,1518),(1522,1519),(1523,1520),(1525,1522),(1526,1525),(1527,1526),(1529,1529),(1531,1530),(1532,1531),(1533,1532),(1534,1533),(1535,1534),(1537,1535),(1538,1536),(1539,1537),(1540,1538),(1541,1539),(1542,1540),(1543,1541),(1545,1543),(1546,1546),(1547,1547),(1549,1550),(1551,1551),(1552,1552),(1553,1553),(1554,1554),(1555,1555),(1557,1556),(1558,1557),(1559,1558),(1560,1559),(1561,1560),(1562,1561),(1564,1562),(1565,1563),(1566,1564),(1567,1565),(1569,1567),(1570,1570),(1571,1571),(1573,1574),(1575,1575),(1576,1576),(1577,1577),(1578,1578),(1579,1579),(1581,1580),(1582,1581),(1583,1582),(1584,1583),(1585,1584),(1586,1585),(1588,1586),(1589,1587),(1590,1588),(1591,1589),(1593,1591),(1594,1594),(1595,1595),(1597,1598),(1599,1599),(1600,1600),(1601,1601),(1603,1602),(1604,1603),(1605,1604),(1606,1605),(1607,1606),(1609,1607),(1610,1608),(1611,1609),(1612,1610),(1614,1611),(1615,1612),(1616,1613),(1617,1614),(1618,1616),(1619,1617),(1621,1618),(1622,1619),(1623,1620),(1624,1621),(1625,1622),(1626,1624),(1627,1625),(1629,1628),(1631,1629),(1632,1630),(1633,1631),(1634,1633),(1636,1636),(1638,1637),(1639,1638),(1640,1639),(1641,1640),(1642,1641),(1643,1642),(1644,1643),(1645,1644),(1646,1645),(1647,1646),(1648,1647),(1649,1648),(1650,1649),(1651,1650),(1652,1651),(1653,1652),(1654,1653),(1655,1656),(1656,1658),(1657,1659),(1658,1660),(1659,1661),(1660,1662),(1661,1663),(1663,1664),(1664,1665),(1665,1667),(1666,1668),(1667,1669),(1668,1670),(1669,1671),(1672,1672),(1673,1673),(1674,1674),(1676,1675),(1677,1676),(1678,1678),(1679,1679),(1680,1680),(1681,1681),(1682,1682),(1683,1683),(1685,1684),(1686,1685),(1687,1688),(1688,1689),(1689,1690),(1691,1691),(1692,1692),(1693,1694),(1694,1696),(1695,1697),(1696,1698),(1697,1699),(1698,1700),(1700,1701),(1701,1702),(1702,1703),(1704,1705),(1705,1706),(1708,1708),(1709,1710),(1710,1711),(1712,1715),(1714,1716),(1715,1717),(1716,1718),(1717,1719),(1718,1720),(1719,1721),(1720,1722),(1721,1723),(1722,1724),(1723,1725),(1726,1727),(1727,1728),(1730,1730),(1731,1731),(1732,1732),(1733,1733),(1735,1734),(1736,1736),(1737,1737),(1738,1738),(1741,1739),(1743,1741),(1744,1742),(1745,1744),(1746,1746),(1747,1747),(1748,1748),(1751,1749),(1753,1750),(1754,1751),(1755,1752),(1758,1753),(1759,1754),(1760,1755),(1763,1756),(1764,1757),(1765,1758),(1766,1761),(1767,1763),(1770,1764),(1771,1765),(1772,1767),(1773,1768),(1774,1769),(1775,1770),(1776,1771),(1777,1773),(1781,1774),(1785,1775),(1786,1776),(1787,1777),(1788,1778),(1789,1779),(1790,1780),(1791,1781),(1792,1782),(1793,1783),(1794,1784),(1795,1788),(1799,1789),(1800,1790),(1801,1791),(1802,1792),(1804,1795),(1806,1796),(1807,1797),(1808,1798),(1809,1799),(1810,1800),(1811,1801),(1812,1802),(1813,1803),(1814,1804),(1815,1805),(1816,1806),(1817,1807),(1818,1809),(1819,1810),(1820,1811),(1821,1812),(1822,1813),(1823,1814),(1824,1815),(1825,1816),(1826,1817),(1827,1818),(1828,1819),(1829,1821),(1830,1822),(1831,1823),(1832,1824),(1833,1825),(1834,1826),(1836,1827),(1837,1828),(1838,1829),(1839,1830),(1840,1831),(1841,1833),(1842,1834),(1843,1835),(1844,1836),(1845,1837),(1846,1838),(1847,1839),(1848,1840),(1849,1841),(1850,1842),(1853,1844),(1854,1847),(1855,1848),(1856,1849),(1857,1850),(1858,1851),(1859,1853),(1860,1854),(1862,1855),(1863,1856),(1864,1857),(1865,1858),(1866,1859),(1867,1860),(1868,1861),(1870,1863),(1871,1864),(1872,1865),(1873,1866),(1874,1867),(1875,1868),(1876,1869),(1878,1871),(1879,1872),(1880,1873),(1881,1874),(1882,1875),(1883,1876),(1884,1877),(1885,1878),(1888,1880),(1889,1881),(1892,1883),(1893,1884),(1894,1885),(1895,1886),(1897,1887),(1898,1889),(1902,1890),(1904,1891),(1905,1893),(1906,1894),(1907,1895),(1909,1896),(1910,1897),(1911,1898),(1912,1899),(1913,1900),(1914,1901),(1915,1902),(1916,1905),(1917,1907),(1918,1908),(1919,1910),(1921,1911),(1922,1912),(1923,1913),(1925,1917),(1926,1918),(1927,1919),(1928,1920),(1929,1921),(1930,1923),(1931,1924),(1932,1925),(1933,1926),(1934,1927),(1935,1928),(1936,1929),(1937,1930),(1938,1931),(1939,1932),(1940,1933),(1941,1935),(1942,1936),(1943,1937),(1945,1938),(1946,1941),(1947,1942),(1948,1943),(1949,1944),(1951,1945),(1952,1947),(1953,1948),(1954,1949),(1955,1950),(1956,1951),(1957,1953),(1958,1955),(1959,1956),(1960,1957),(1961,1958),(1962,1959),(1963,1961),(1964,1964),(1965,1965),(1966,1966),(1967,1967),(1968,1968),(1969,1969),(1971,1970),(1972,1972),(1973,1973),(1974,1974),(1975,1975),(1978,1976),(1979,1977),(1981,1978),(1982,1979),(1983,1981),(1984,1982),(1985,1984),(1986,1985),(1987,1986),(1988,1987),(1989,1988),(1991,1989),(1993,1990),(1994,1991),(1996,1992),(1997,1993),(1998,1994),(1999,1996),(2000,1997),(2001,1998),(2002,1999),(2003,2000),(2004,2001),(2005,2002),(2006,2003),(2007,2005),(2008,2006),(2009,2007),(2010,2008),(2011,2009),(2012,2010),(2014,2011),(2015,2012),(2016,2013),(2017,2015),(2018,2016),(2019,2018),(2020,2019),(2024,2020),(2027,2021),(2029,2022),(2031,2023),(2035,2024),(2037,2025),(2038,2026),(2039,2027),(2040,2028),(2044,2029),(2047,2030),(2049,2031),(2051,2032),(2052,2033),(2053,2037),(2055,2040),(2056,2041),(2058,2042),(2060,2043),(2062,2044),(2064,2047),(2065,2048),(2067,2049),(2069,2050),(2071,2051),(2073,2052),(2075,2055),(2077,2056),(2078,2057),(2083,2058),(2084,2060),(2085,2061),(2086,2062),(2087,2063),(2088,2064),(2089,2065),(2090,2066),(2091,2067),(2092,2069),(2093,2070),(2096,2071),(2097,2072),(2098,2073),(2099,2074),(2101,2076),(2102,2077),(2103,2078),(2104,2079),(2106,2083),(2108,2084),(2109,2085),(2110,2086),(2111,2087),(2112,2088),(2113,2089),(2115,2092),(2117,2093),(2118,2094),(2121,2095),(2127,2098),(2128,2099),(2130,2100),(2132,2103),(2133,2104),(2135,2105),(2137,2108),(2138,2109),(2140,2110),(2142,2113),(2143,2114),(2144,2115),(2145,2116),(2147,2118),(2149,2122),(2150,2123),(2152,2126),(2154,2127),(2155,2128),(2156,2129),(2157,2130),(2158,2131),(2160,2133),(2161,2135),(2162,2137),(2163,2138),(2164,2139),(2165,2140),(2166,2141),(2167,2142),(2168,2143),(2169,2144),(2170,2145),(2171,2146),(2172,2147),(2173,2149),(2175,2151),(2176,2153),(2177,2155),(2178,2156),(2179,2157),(2180,2158),(2181,2159),(2183,2160),(2185,2161),(2186,2163),(2187,2164),(2188,2165),(2189,2166),(2190,2167),(2191,2168),(2192,2169),(2193,2170),(2194,2171),(2195,2173),(2196,2174),(2197,2176),(2198,2177),(2199,2178),(2200,2180),(2201,2181),(2202,2182),(2203,2184),(2204,2185),(2206,2186),(2207,2188),(2208,2189),(2209,2190),(2210,2191),(2212,2192),(2213,2194),(2215,2195),(2216,2197),(2217,2200),(2218,2203),(2219,2204),(2220,2205),(2221,2206),(2222,2207),(2223,2208),(2224,2209),(2225,2210),(2226,2211),(2227,2212),(2229,2213),(2230,2215),(2231,2216),(2232,2217),(2233,2218),(2234,2219),(2235,2220),(2236,2221),(2238,2222),(2240,2225),(2241,2226),(2242,2227),(2244,2228),(2245,2229),(2247,2230),(2248,2233),(2249,2234),(2250,2235),(2251,2236),(2252,2237),(2253,2238),(2254,2239),(2257,2240),(2260,2241),(2261,2242),(2264,2243),(2265,2245),(2266,2246),(2267,2247),(2268,2248),(2269,2250),(2270,2251),(2271,2252),(2272,2253),(2273,2254),(2274,2255),(2277,2256),(2281,2257),(2284,2258),(2286,2259),(2288,2261),(2289,2263),(2290,2264),(2291,2268),(2292,2269),(2293,2270),(2294,2271),(2295,2272),(2296,2273),(2298,2275),(2299,2276),(2300,2278),(2302,2279),(2304,2280),(2305,2281),(2306,2282),(2307,2283),(2308,2284),(2309,2288),(2310,2289),(2311,2290),(2312,2291),(2313,2292),(2314,2293),(2315,2294),(2316,2295),(2318,2297),(2319,2298),(2320,2300),(2321,2302),(2323,2303),(2324,2304),(2325,2308),(2326,2309),(2327,2310),(2328,2311),(2329,2312),(2330,2313),(2332,2314),(2335,2315),(2336,2316),(2337,2317),(2338,2319),(2339,2320),(2340,2321),(2341,2322),(2342,2323),(2343,2324),(2344,2325),(2345,2326),(2346,2327),(2347,2328),(2350,2329),(2353,2331),(2355,2332),(2356,2333),(2357,2334),(2358,2337),(2361,2338),(2362,2339),(2363,2340),(2364,2343),(2365,2344),(2366,2345),(2367,2346),(2368,2347),(2369,2348),(2370,2349),(2371,2350),(2372,2352),(2373,2353),(2374,2354),(2375,2355),(2376,2356),(2377,2357),(2378,2358),(2379,2359),(2380,2360),(2381,2361),(2382,2362),(2383,2365),(2384,2366),(2385,2367),(2386,2371),(2387,2372),(2389,2373),(2393,2374),(2397,2375),(2401,2376),(2405,2377),(2409,2378),(2413,2379),(2414,2380),(2416,2381),(2420,2382),(2424,2383),(2428,2384),(2432,2385),(2436,2386),(2440,2387),(2444,2388),(2448,2389),(2452,2390),(2456,2391),(2460,2392),(2464,2393),(2468,2394),(2472,2396),(2473,2397),(2474,2398),(2476,2402),(2477,2403),(2478,2404),(2479,2405),(2480,2406),(2481,2407),(2482,2408),(2483,2409),(2484,2410),(2485,2412),(2487,2418),(2488,2419),(2489,2420),(2490,2421),(2492,2422),(2493,2424),(2495,2427),(2497,2428),(2498,2429),(2499,2430),(2500,2431),(2501,2432),(2502,2433),(2503,2434),(2504,2436),(2505,2437),(2506,2438),(2507,2439),(2508,2440),(2509,2441),(2511,2444),(2513,2445),(2514,2446),(2515,2447),(2516,2448),(2517,2449),(2518,2451),(2519,2452),(2520,2453),(2521,2454),(2522,2455),(2524,2458),(2525,2459),(2527,2460),(2529,2463),(2530,2464),(2531,2465),(2532,2466),(2533,2467),(2534,2468),(2535,2470),(2537,2473),(2538,2474),(2540,2475),(2542,2476),(2544,2479),(2545,2480),(2546,2481),(2548,2483),(2549,2484),(2550,2485),(2552,2489),(2553,2490),(2554,2491),(2556,2493),(2561,2494),(2562,2495),(2563,2496),(2565,2500),(2567,2501),(2568,2502),(2569,2503),(2570,2505),(2572,2508),(2573,2509),(2575,2510),(2577,2511),(2579,2512),(2581,2515),(2582,2516),(2584,2517),(2586,2518),(2588,2521),(2589,2522),(2591,2525),(2592,2526),(2594,2527),(2596,2528),(2598,2531),(2599,2532),(2601,2533),(2603,2534),(2605,2535),(2607,2536),(2609,2537),(2611,2540),(2612,2541),(2613,2542),(2615,2543),(2617,2544),(2619,2545),(2621,2546),(2623,2549),(2624,2550),(2626,2554),(2627,2555),(2629,2556),(2631,2560),(2632,2561),(2633,2562),(2634,2563),(2636,2564),(2637,2565),(2638,2566),(2639,2567),(2640,2568),(2641,2569),(2642,2570),(2644,2571),(2646,2572),(2647,2574),(2648,2575),(2649,2576),(2650,2577),(2651,2578),(2652,2579),(2653,2580),(2655,2581),(2657,2583),(2659,2586),(2660,2587),(2662,2588),(2663,2589),(2664,2590),(2665,2591),(2666,2592),(2667,2593),(2669,2594),(2670,2596),(2672,2597),(2674,2598),(2676,2602),(2677,2603),(2679,2606),(2680,2607),(2682,2610),(2683,2611),(2685,2612),(2686,2613),(2688,2614),(2690,2617),(2691,2618),(2692,2619),(2693,2620),(2695,2621),(2697,2622),(2698,2624),(2700,2625),(2702,2628),(2703,2629),(2705,2630),(2706,2631),(2707,2632),(2709,2633),(2711,2634),(2712,2636),(2714,2637),(2715,2638),(2717,2641),(2718,2642),(2720,2643),(2722,2644),(2724,2647),(2725,2648),(2727,2649),(2729,2650),(2731,2653),(2732,2654),(2734,2655),(2736,2656),(2738,2659),(2739,2660),(2741,2661),(2743,2664),(2744,2665),(2745,2666),(2747,2667),(2749,2668),(2751,2671),(2753,2672),(2754,2673),(2755,2674),(2756,2675),(2758,2677),(2759,2678),(2760,2679),(2762,2683),(2763,2684),(2764,2685),(2765,2686),(2766,2687),(2767,2688),(2768,2689),(2769,2690),(2770,2692),(2772,2696),(2773,2697),(2774,2698),(2775,2699),(2776,2700),(2777,2701),(2778,2702),(2779,2703),(2780,2705),(2782,2709),(2783,2710),(2788,2711),(2791,2712),(2793,2713),(2794,2714),(2795,2715),(2797,2717),(2798,2718),(2799,2719),(2801,2723),(2802,2724),(2805,2725),(2808,2726),(2809,2727),(2810,2728),(2811,2729),(2813,2731),(2814,2732),(2815,2733),(2817,2737),(2818,2738),(2823,2739),(2826,2740),(2828,2741),(2829,2742),(2830,2743),(2832,2745),(2833,2746),(2834,2747),(2836,2751),(2837,2752),(2840,2753),(2843,2754),(2844,2755),(2845,2756),(2846,2757),(2848,2759),(2849,2760),(2850,2761),(2852,2766),(2854,2767),(2855,2768),(2856,2769),(2857,2770),(2861,2771),(2862,2772),(2863,2773),(2869,2774),(2871,2776),(2872,2777),(2873,2778),(2874,2779),(2876,2782),(2877,2783),(2881,2784),(2882,2785),(2883,2786),(2886,2787),(2887,2788),(2888,2789),(2893,2790),(2897,2791),(2899,2793),(2900,2794),(2901,2795),(2902,2796),(2903,2797),(2904,2798),(2905,2799),(2906,2800),(2907,2801),(2909,2806),(2910,2807),(2911,2808),(2912,2809),(2913,2810),(2916,2811),(2917,2812),(2923,2814),(2928,2815),(2929,2816),(2932,2819),(2933,2820),(2936,2821),(2937,2822),(2940,2823),(2941,2824),(2949,2826),(2950,2827),(2955,2828),(2956,2829),(2958,2830),(2960,2831),(2963,2837),(2965,2838),(2966,2839),(2967,2840),(2968,2842),(2969,2843),(2970,2844),(2971,2845),(2973,2848),(2975,2849),(2977,2850),(2978,2851),(2979,2852),(2980,2853),(2982,2854),(2984,2855),(2986,2859),(2988,2860),(2989,2861),(2990,2862),(2991,2864),(2992,2865),(2994,2866),(2995,2867),(2996,2868),(2997,2869),(2998,2870),(2999,2872),(3000,2873),(3001,2874),(3002,2875),(3007,2876),(3008,2878),(3009,2879),(3010,2880),(3011,2881),(3012,2882),(3013,2884),(3014,2885),(3016,2888),(3017,2889),(3018,2890),(3021,2891),(3022,2892),(3023,2894),(3024,2895),(3026,2896),(3027,2897),(3028,2898),(3029,2900),(3030,2901),(3031,2902),(3036,2903),(3037,2905),(3038,2906),(3040,2908),(3042,2913),(3044,2914),(3046,2915),(3047,2916),(3048,2917),(3049,2918),(3050,2919),(3053,2920),(3054,2921),(3056,2922),(3059,2923),(3063,2924),(3065,2925),(3070,2926),(3074,2927),(3075,2928),(3078,2929),(3079,2930),(3081,2931),(3084,2932),(3088,2933),(3090,2934),(3095,2935),(3099,2936),(3100,2937),(3103,2938),(3104,2939),(3106,2940),(3109,2941),(3113,2942),(3115,2943),(3120,2944),(3123,2945),(3128,2947),(3131,2948),(3132,2949),(3135,2950),(3139,2951),(3141,2952),(3146,2953),(3147,2955),(3148,2956),(3149,2957),(3151,2958),(3152,2959),(3153,2960),(3154,2961),(3155,2962),(3156,2963),(3158,2964),(3159,2965),(3160,2966),(3162,2971),(3164,2972),(3166,2973),(3167,2974),(3168,2975),(3169,2976),(3170,2978),(3171,2979),(3172,2980),(3173,2983),(3174,2984),(3175,2985),(3176,2986),(3179,2987),(3180,2989),(3181,2990),(3182,2991),(3183,2992),(3186,2993),(3187,2997),(3188,2998),(3189,2999),(3193,3000),(3194,3001),(3195,3002),(3202,3004),(3204,3005),(3207,3006),(3209,3007),(3215,3008),(3217,3011),(3221,3013),(3222,3016),(3223,3017),(3224,3018),(3225,3019),(3226,3020),(3230,3021),(3231,3022),(3234,3023),(3238,3024),(3241,3026),(3245,3028),(3246,3029),(3247,3030),(3251,3031),(3252,3032),(3255,3033),(3259,3034),(3262,3036),(3266,3038),(3267,3039),(3268,3040),(3272,3041),(3273,3042),(3276,3043),(3280,3044),(3283,3046),(3287,3048),(3288,3049),(3294,3050),(3300,3051),(3306,3052),(3307,3053),(3308,3054),(3314,3055),(3315,3056),(3316,3057),(3317,3058),(3326,3059),(3327,3060),(3328,3061),(3332,3062),(3333,3063),(3337,3064),(3341,3065),(3344,3067),(3348,3069),(3349,3070),(3350,3071),(3359,3072),(3360,3073),(3361,3074),(3365,3075),(3366,3076),(3370,3077),(3374,3078),(3377,3080),(3381,3082),(3382,3083),(3386,3084),(3387,3085),(3392,3087),(3396,3089),(3397,3092),(3398,3093),(3399,3094),(3401,3095),(3402,3096),(3404,3099),(3405,3100),(3406,3101),(3407,3102),(3408,3103),(3409,3106),(3410,3107),(3411,3108),(3413,3109),(3418,3110),(3421,3111),(3422,3113),(3423,3114),(3426,3115),(3430,3116),(3432,3117),(3433,3118),(3434,3119),(3435,3120),(3436,3122),(3437,3123),(3438,3124),(3440,3125),(3441,3126),(3442,3127),(3443,3128),(3444,3129),(3445,3130),(3447,3131),(3448,3132),(3449,3133),(3451,3136),(3453,3137),(3454,3138),(3455,3139),(3456,3140),(3457,3141),(3458,3142),(3459,3143),(3460,3144),(3461,3145),(3462,3146),(3463,3147),(3464,3148),(3465,3149),(3466,3150),(3467,3151),(3468,3152),(3469,3153),(3470,3154),(3471,3155),(3472,3156),(3473,3157),(3474,3159),(3477,3160),(3479,3161),(3481,3162),(3483,3163),(3486,3164),(3489,3165),(3492,3166),(3495,3167),(3496,3168),(3497,3169),(3498,3170),(3499,3171),(3500,3172),(3501,3173),(3502,3174),(3503,3176),(3504,3178),(3506,3179),(3507,3180),(3508,3181),(3509,3182),(3510,3184),(3511,3185),(3512,3186),(3513,3187),(3514,3188),(3515,3189),(3516,3190),(3517,3191),(3518,3192),(3519,3193),(3520,3194),(3521,3195),(3522,3196),(3523,3197),(3524,3198),(3525,3199),(3526,3201),(3527,3203),(3529,3204),(3531,3205),(3533,3206),(3535,3209),(3537,3210),(3538,3211),(3539,3212),(3540,3213),(3541,3214),(3542,3215),(3544,3219),(3545,3220),(3546,3221),(3547,3222),(3551,3223),(3555,3224),(3561,3225),(3565,3228),(3566,3229),(3567,3230),(3568,3231),(3570,3232),(3572,3233),(3575,3234),(3577,3238),(3578,3239),(3579,3240),(3580,3241),(3582,3242),(3583,3244),(3585,3247),(3586,3248),(3587,3249),(3588,3250),(3590,3251),(3591,3253),(3593,3256),(3594,3257),(3595,3258),(3596,3259),(3598,3260),(3599,3262),(3601,3265),(3603,3266),(3605,3267),(3606,3268),(3607,3269),(3608,3271),(3610,3274),(3614,3275),(3615,3276),(3616,3277),(3617,3278),(3618,3279),(3619,3280),(3620,3281),(3621,3282),(3624,3283),(3627,3284),(3628,3285),(3629,3286),(3630,3287),(3631,3288),(3632,3289),(3633,3291),(3634,3292),(3638,3295),(3642,3296),(3643,3297),(3644,3298),(3645,3299),(3646,3300),(3647,3301),(3648,3302),(3649,3303),(3652,3304),(3655,3305),(3656,3306),(3657,3307),(3658,3308),(3659,3309),(3660,3310),(3661,3312),(3662,3313),(3666,3316),(3668,3317),(3669,3318),(3670,3319),(3671,3321),(3673,3324),(3674,3325),(3675,3326),(3679,3329),(3682,3330),(3685,3331),(3688,3332),(3690,3333),(3693,3334),(3699,3337),(3700,3338),(3701,3339),(3705,3342),(3706,3343),(3707,3344),(3711,3347),(3712,3348),(3713,3349),(3714,3350),(3716,3351),(3718,3352),(3721,3353),(3723,3356),(3725,3357),(3726,3358),(3727,3359),(3728,3360),(3730,3361),(3732,3362),(3734,3363),(3736,3364),(3738,3366),(3739,3367),(3740,3368),(3741,3369),(3742,3370),(3743,3371),(3744,3372),(3745,3373),(3746,3374),(3747,3375),(3748,3376),(3749,3377),(3750,3378),(3751,3379),(3752,3380),(3753,3382),(3754,3383),(3755,3384),(3756,3385),(3757,3386),(3758,3387),(3759,3388),(3760,3389),(3761,3390),(3762,3391),(3763,3392),(3764,3393),(3765,3394),(3767,3396),(3768,3397),(3769,3398),(3770,3400),(3771,3401),(3774,3404),(3775,3405),(3777,3408),(3778,3409),(3779,3410),(3780,3411),(3782,3412),(3783,3414),(3785,3417),(3786,3418),(3787,3419),(3788,3420),(3790,3421),(3791,3423),(3793,3426),(3795,3427),(3796,3428),(3797,3429),(3798,3430),(3799,3431),(3800,3432),(3801,3433),(3803,3434),(3804,3436),(3805,3437),(3806,3438),(3808,3439),(3810,3440),(3811,3442),(3812,3443),(3813,3444),(3814,3445),(3815,3446),(3818,3447),(3819,3449),(3821,3450),(3822,3451),(3823,3453),(3824,3454),(3825,3455),(3826,3456),(3827,3457),(3828,3458),(3830,3459),(3831,3460),(3832,3461),(3833,3462),(3834,3463),(3835,3464),(3836,3465),(3837,3466),(3838,3467),(3839,3468),(3840,3470),(3841,3471),(3842,3472),(3844,3473),(3845,3474),(3846,3475),(3847,3476),(3848,3477),(3849,3478),(3850,3479),(3851,3481),(3853,3484),(3854,3486),(3855,3487),(3856,3488),(3857,3491),(3861,3492),(3862,3493),(3863,3494),(3864,3496),(3866,3497),(3868,3501),(3869,3502),(3870,3503),(3871,3504),(3873,3506),(3874,3507),(3876,3508),(3878,3511),(3879,3512),(3880,3513),(3881,3514),(3882,3515),(3884,3517),(3885,3518),(3887,3519),(3888,3520),(3890,3521),(3892,3524),(3893,3525),(3894,3526),(3896,3527),(3897,3528),(3899,3529),(3901,3532),(3903,3533),(3904,3534),(3905,3535),(3906,3536),(3907,3537),(3908,3538),(3909,3539),(3910,3540),(3911,3541),(3912,3542),(3913,3543),(3914,3544),(3915,3546),(3916,3547),(3917,3548),(3918,3549),(3919,3550),(3920,3551),(3921,3553),(3922,3554),(3923,3555),(3924,3556),(3925,3557),(3926,3558),(3927,3559),(3929,3562),(3930,3563),(3931,3564),(3932,3565),(3933,3567),(3934,3568),(3936,3569),(3937,3570),(3938,3571),(3940,3573),(3941,3575),(3943,3578),(3945,3579),(3946,3580),(3947,3581),(3948,3582),(3949,3583),(3952,3584),(3953,3585),(3954,3586),(3955,3587),(3956,3588),(3957,3589),(3958,3590),(3959,3591),(3960,3592),(3961,3593),(3962,3594),(3963,3595),(3964,3596),(3965,3597),(3966,3598),(3967,3599),(3968,3600),(3969,3601),(3970,3602),(3971,3603),(3972,3604),(3973,3605),(3974,3606),(3975,3608),(3976,3609),(3977,3610),(3978,3611),(3979,3612),(3980,3614),(3981,3615),(3983,3616),(3984,3617),(3985,3618),(3986,3620),(3987,3621),(3989,3622),(3990,3623),(3991,3624),(3992,3626),(3993,3627),(3996,3628),(3997,3629),(3998,3630),(3999,3632),(4000,3633),(4002,3634),(4003,3635),(4004,3636),(4005,3638),(4006,3639),(4007,3640),(4010,3641),(4011,3643),(4012,3644),(4013,3645),(4014,3647),(4015,3648),(4017,3649),(4020,3650),(4021,3651),(4022,3652),(4023,3653),(4025,3654),(4026,3655),(4028,3656),(4030,3657),(4031,3660),(4032,3662),(4033,3663),(4034,3664),(4035,3665),(4036,3666),(4037,3667),(4038,3668),(4039,3669),(4040,3670),(4041,3672),(4042,3673),(4043,3676),(4044,3677),(4045,3678),(4046,3680),(4047,3681),(4048,3682),(4049,3684),(4050,3685),(4051,3686),(4052,3687),(4053,3688),(4054,3689),(4055,3690),(4056,3691),(4057,3692),(4058,3693),(4059,3694),(4060,3696),(4061,3697),(4062,3698),(4063,3699),(4064,3700),(4065,3702),(4067,3705),(4068,3706),(4069,3707),(4070,3708),(4071,3709),(4072,3710),(4075,3711),(4076,3713),(4077,3714),(4078,3715),(4079,3716),(4080,3717),(4082,3719),(4084,3723),(4085,3724),(4086,3725),(4087,3727),(4088,3728),(4089,3730),(4091,3733),(4092,3734),(4093,3735),(4094,3736),(4096,3737),(4097,3739),(4099,3743),(4100,3744),(4101,3745),(4104,3746),(4106,3747),(4107,3748),(4108,3749),(4110,3750),(4112,3752),(4114,3753),(4116,3757),(4117,3758),(4119,3759),(4120,3760),(4121,3761),(4122,3764),(4124,3767),(4125,3768),(4126,3769),(4127,3770),(4129,3771),(4130,3773),(4132,3779),(4134,3780),(4135,3781),(4136,3782),(4137,3783),(4138,3784),(4139,3785),(4140,3786),(4141,3787),(4142,3788),(4143,3789),(4144,3790),(4145,3791),(4146,3792),(4147,3793),(4148,3794),(4149,3796),(4150,3797),(4151,3798),(4152,3799),(4153,3800),(4154,3801),(4155,3802),(4156,3803),(4157,3804),(4158,3805),(4159,3806),(4160,3807),(4161,3808),(4162,3809),(4163,3810),(4164,3811),(4165,3812),(4166,3814),(4167,3815),(4168,3816),(4169,3817),(4170,3818),(4171,3820),(4172,3821),(4173,3822),(4174,3823),(4175,3824),(4176,3826),(4177,3827),(4178,3828),(4179,3829),(4180,3830),(4181,3831),(4182,3832),(4183,3833),(4184,3834),(4185,3835),(4187,3836),(4189,3838),(4190,3839),(4192,3841),(4193,3842),(4194,3843),(4195,3844),(4197,3845),(4198,3846),(4200,3847),(4202,3848),(4203,3851),(4204,3853),(4205,3854),(4206,3855),(4207,3856),(4208,3857),(4209,3858),(4211,3859),(4212,3861),(4213,3862),(4214,3863),(4215,3864),(4220,3866),(4221,3869),(4222,3870),(4223,3871),(4224,3872),(4226,3873),(4227,3874),(4228,3875),(4229,3876),(4230,3877),(4231,3878),(4232,3879),(4233,3880),(4234,3881),(4235,3882),(4236,3883),(4237,3884),(4238,3885),(4239,3887),(4240,3888),(4241,3889),(4243,3890),(4245,3891),(4251,3892),(4252,3893),(4255,3895),(4258,3898),(4260,3900),(4262,3901),(4263,3902),(4265,3903),(4267,3904),(4269,3905),(4272,3906),(4275,3907),(4277,3911),(4278,3912),(4279,3913),(4280,3914),(4281,3915),(4282,3916),(4283,3917),(4284,3918),(4285,3919),(4286,3920),(4287,3921),(4288,3922),(4289,3923),(4290,3924),(4291,3926),(4292,3927),(4293,3928),(4295,3929),(4297,3930),(4303,3931),(4304,3932),(4306,3934),(4307,3936),(4308,3937),(4311,3938),(4312,3939),(4313,3940),(4314,3941),(4315,3943),(4316,3944),(4317,3945),(4318,3946),(4319,3948),(4320,3949),(4321,3950),(4322,3951),(4323,3952),(4324,3953),(4325,3954),(4326,3955),(4327,3956),(4328,3957),(4332,3958),(4333,3959),(4334,3960),(4336,3962),(4338,3963),(4340,3967),(4341,3968),(4342,3969),(4343,3971),(4344,3972),(4345,3975),(4346,3976),(4347,3977),(4348,3978),(4349,3979),(4350,3980),(4351,3982),(4352,3984),(4353,3985),(4354,3986),(4355,3987),(4356,3989),(4357,3991),(4358,3993),(4359,3994),(4362,3995),(4366,3996),(4373,3999),(4374,4000),(4375,4001),(4376,4002),(4377,4003),(4379,4004),(4380,4006),(4382,4009),(4384,4010),(4385,4011),(4386,4012),(4387,4013),(4388,4014),(4389,4015),(4390,4016),(4391,4017),(4392,4018),(4393,4019),(4394,4020),(4395,4021),(4396,4022),(4398,4024),(4399,4025),(4400,4026),(4401,4027),(4402,4029),(4403,4030),(4404,4032),(4405,4034),(4406,4035),(4407,4036),(4408,4037),(4409,4038),(4410,4039),(4411,4040),(4412,4041),(4413,4042),(4414,4043),(4415,4044),(4416,4045),(4417,4046),(4418,4047),(4419,4048),(4420,4049),(4421,4050),(4422,4051),(4423,4052),(4424,4053),(4425,4054),(4426,4055),(4427,4056),(4428,4057),(4429,4058),(4430,4059),(4431,4060),(4432,4061),(4433,4062),(4434,4063),(4439,4066),(4440,4067),(4443,4068),(4444,4069),(4445,4070),(4446,4071),(4447,4072),(4448,4073),(4449,4074),(4450,4075),(4451,4076),(4452,4077),(4453,4078),(4454,4079),(4455,4080),(4456,4081),(4457,4082),(4458,4083),(4459,4084),(4460,4085),(4461,4086),(4462,4087),(4463,4088),(4465,4091),(4466,4092),(4468,4093),(4470,4094),(4472,4095),(4474,4096),(4476,4097),(4478,4098),(4479,4099),(4481,4100),(4483,4103),(4484,4104),(4485,4105),(4487,4106),(4489,4109),(4490,4110),(4491,4111),(4492,4112),(4493,4113),(4495,4115),(4496,4116),(4498,4117),(4499,4118),(4501,4119),(4503,4122),(4504,4123),(4505,4124),(4506,4125),(4507,4126),(4509,4128),(4510,4129),(4512,4130),(4514,4133),(4515,4134),(4516,4135),(4517,4136),(4518,4137),(4520,4139),(4521,4140),(4523,4141),(4525,4144),(4526,4145),(4527,4146),(4528,4147),(4529,4148),(4531,4150),(4532,4151),(4534,4152),(4536,4155),(4537,4156),(4539,4157),(4541,4158),(4543,4159),(4545,4160),(4547,4161),(4549,4162),(4551,4163),(4553,4164),(4555,4165),(4557,4166),(4559,4167),(4561,4168),(4563,4169),(4565,4170),(4567,4171),(4569,4178),(4571,4179),(4572,4180),(4573,4181),(4576,4182),(4577,4183),(4578,4184),(4579,4185),(4581,4186),(4582,4187),(4583,4188),(4584,4189),(4585,4190),(4586,4191),(4587,4192),(4590,4193),(4594,4194),(4595,4195),(4596,4196),(4597,4197),(4598,4198),(4599,4199),(4600,4200),(4602,4201),(4603,4202),(4604,4203),(4605,4204),(4608,4205),(4610,4206),(4613,4207),(4614,4208),(4617,4209),(4619,4210),(4622,4212),(4623,4213),(4624,4214),(4625,4215),(4626,4216),(4629,4217),(4630,4218),(4631,4219),(4632,4220),(4633,4221),(4634,4222),(4635,4223),(4636,4224),(4637,4225),(4638,4226),(4645,4227),(4646,4229),(4647,4230),(4648,4231),(4649,4232),(4650,4233),(4651,4235),(4652,4236),(4653,4237),(4654,4238),(4660,4240),(4661,4241),(4664,4243),(4665,4244),(4666,4245),(4667,4246),(4668,4247),(4669,4248),(4671,4249),(4676,4250),(4679,4251),(4680,4252),(4683,4254),(4684,4255),(4686,4256),(4687,4257),(4688,4258),(4689,4259),(4690,4260),(4691,4261),(4692,4262),(4694,4263),(4697,4264),(4698,4265),(4699,4267),(4700,4268),(4701,4269),(4702,4270),(4703,4271),(4704,4272),(4705,4273),(4706,4274),(4707,4275),(4708,4276),(4711,4277),(4712,4278),(4713,4279),(4714,4280),(4715,4281),(4716,4282),(4717,4283),(4718,4284),(4719,4285),(4720,4286),(4721,4287),(4727,4289),(4728,4290),(4731,4292),(4732,4293),(4733,4294),(4734,4295),(4735,4296),(4736,4297),(4741,4298),(4744,4299),(4745,4300),(4746,4302),(4747,4303),(4749,4304),(4750,4305),(4753,4306),(4756,4307),(4757,4308),(4758,4309),(4759,4310),(4760,4311),(4761,4313),(4762,4314),(4763,4315),(4764,4316),(4765,4317),(4766,4318),(4767,4319),(4768,4320),(4769,4321),(4770,4322),(4771,4323),(4772,4324),(4773,4325),(4774,4326),(4775,4329),(4776,4330),(4777,4332),(4778,4333),(4779,4334),(4781,4335),(4782,4336),(4784,4337),(4787,4338),(4789,4339),(4790,4340),(4791,4341),(4792,4342),(4793,4343),(4794,4344),(4795,4345),(4796,4346),(4797,4347),(4798,4348),(4799,4349),(4801,4350),(4802,4351),(4803,4352),(4804,4353),(4807,4354),(4809,4355),(4812,4356),(4813,4357),(4816,4358),(4818,4359),(4821,4361),(4822,4362),(4823,4363),(4824,4364),(4825,4365),(4828,4366),(4829,4367),(4830,4368),(4831,4369),(4832,4370),(4833,4371),(4834,4372),(4835,4373),(4836,4374),(4837,4375),(4846,4376),(4847,4378),(4848,4379),(4849,4380),(4850,4381),(4851,4382),(4852,4384),(4853,4385),(4854,4386),(4855,4387),(4856,4388),(4858,4389),(4859,4390),(4861,4392),(4862,4393),(4863,4394),(4864,4395),(4865,4397),(4866,4398),(4867,4399),(4868,4400),(4869,4401),(4870,4402),(4873,4403),(4878,4404),(4881,4405),(4882,4406),(4883,4407),(4886,4409),(4887,4410),(4889,4411),(4890,4412),(4892,4413),(4895,4414),(4897,4415),(4898,4416),(4899,4417),(4900,4418),(4901,4419),(4902,4421),(4903,4422),(4904,4423),(4905,4426),(4906,4427),(4907,4428),(4908,4429),(4909,4430),(4910,4431),(4911,4432),(4912,4433),(4913,4434),(4914,4435),(4915,4436),(4916,4437),(4917,4438),(4918,4439),(4919,4440),(4920,4441),(4921,4442),(4922,4443),(4923,4445),(4924,4446),(4925,4447),(4926,4448),(4927,4449),(4928,4450),(4929,4451),(4930,4452),(4931,4453),(4932,4454),(4933,4455),(4934,4456),(4935,4457),(4936,4458),(4938,4459),(4940,4460),(4943,4461),(4945,4462),(4946,4463),(4947,4464),(4950,4465),(4951,4468),(4952,4469),(4953,4470),(4954,4471),(4955,4473),(4956,4474),(4957,4475),(4958,4476),(4959,4477),(4960,4478),(4961,4479),(4962,4480),(4963,4481),(4964,4482),(4965,4483),(4966,4484),(4967,4485),(4968,4486),(4969,4487),(4972,4488),(4973,4491),(4974,4492),(4975,4493),(4976,4494),(4977,4495),(4978,4496),(4979,4497),(4980,4499),(4981,4500),(4982,4501),(4983,4502),(4984,4503),(4985,4505),(4986,4506),(4987,4507),(4988,4509),(4989,4510),(4990,4511),(4991,4512),(4992,4513),(4993,4515),(4995,4517),(4996,4518),(4997,4519),(4998,4520),(4999,4521),(5000,4522),(5001,4523),(5002,4524),(5003,4525),(5004,4526),(5005,4527),(5006,4528),(5007,4529),(5009,4530),(5013,4531),(5016,4532),(5017,4533),(5018,4534),(5019,4535),(5020,4536),(5021,4539),(5022,4540),(5023,4541),(5024,4542),(5025,4543),(5026,4544),(5027,4545),(5028,4546),(5029,4547),(5030,4548),(5031,4549),(5032,4550),(5033,4551),(5034,4552),(5035,4553),(5036,4554),(5037,4555),(5038,4556),(5039,4557),(5040,4558),(5042,4559),(5043,4561),(5044,4562),(5045,4563),(5046,4564),(5047,4565),(5048,4566),(5049,4567),(5050,4568),(5051,4569),(5052,4571),(5053,4572),(5054,4573),(5055,4574),(5056,4575),(5057,4576),(5059,4577),(5061,4578),(5062,4580),(5063,4581),(5065,4582),(5067,4583),(5069,4585),(5070,4586),(5071,4587),(5072,4588),(5073,4589),(5074,4590),(5075,4591),(5076,4592),(5077,4593),(5078,4594),(5079,4595),(5080,4596),(5081,4597),(5082,4598),(5083,4599),(5084,4600),(5085,4602),(5086,4603),(5087,4604),(5088,4605),(5089,4606),(5090,4607),(5091,4608),(5092,4609),(5093,4610),(5094,4611),(5095,4612),(5096,4613),(5097,4614),(5098,4615),(5103,4616),(5104,4617),(5105,4618),(5106,4619),(5107,4620),(5108,4621),(5110,4623),(5111,4624),(5112,4625),(5113,4626),(5114,4627),(5115,4628),(5116,4629),(5117,4630),(5118,4631),(5119,4632),(5120,4633),(5121,4635),(5122,4636),(5123,4637),(5124,4638),(5125,4639),(5126,4640),(5127,4641),(5130,4642),(5131,4643),(5135,4645),(5138,4647),(5139,4648),(5140,4652),(5143,4653),(5146,4654),(5147,4655),(5148,4656),(5149,4657),(5150,4658),(5151,4659),(5152,4660),(5153,4661),(5154,4662),(5155,4663),(5156,4664),(5157,4665),(5158,4666),(5159,4667),(5162,4668),(5163,4669),(5164,4670),(5165,4671),(5166,4672),(5169,4673),(5172,4675),(5173,4676),(5174,4677),(5175,4678),(5176,4679),(5177,4680),(5178,4681),(5179,4682),(5180,4683),(5185,4684),(5186,4687),(5187,4688),(5188,4689),(5189,4690),(5190,4691),(5191,4692),(5192,4693),(5193,4694),(5198,4695),(5199,4697),(5200,4698),(5201,4699),(5202,4700),(5203,4702),(5205,4703),(5206,4704),(5207,4705),(5209,4706),(5210,4707),(5211,4708),(5212,4709),(5213,4710),(5215,4711),(5217,4712),(5218,4713),(5219,4714),(5220,4715),(5221,4716),(5222,4719),(5223,4720),(5224,4721),(5225,4722),(5226,4723),(5227,4724),(5228,4725),(5229,4726),(5230,4727),(5233,4729),(5234,4731),(5235,4732),(5236,4733),(5237,4734),(5240,4735),(5241,4736),(5242,4738),(5243,4739),(5246,4740),(5247,4742),(5248,4743),(5249,4744),(5250,4745),(5251,4746),(5253,4747),(5254,4748),(5255,4749),(5256,4750),(5258,4751),(5259,4752),(5260,4753),(5263,4754),(5264,4755),(5266,4757),(5269,4759),(5270,4760),(5271,4761),(5272,4762),(5273,4766),(5274,4767),(5275,4768),(5276,4769),(5277,4770),(5278,4771),(5279,4772),(5280,4773),(5281,4774),(5282,4775),(5283,4776),(5284,4777),(5285,4778),(5286,4779),(5289,4780),(5290,4781),(5291,4782),(5292,4783),(5293,4784),(5298,4785),(5300,4786),(5301,4787),(5303,4788),(5305,4789),(5307,4790),(5309,4791),(5311,4792),(5312,4793),(5313,4794),(5315,4795),(5316,4796),(5317,4797),(5319,4798),(5322,4799),(5323,4800),(5325,4801),(5326,4802),(5329,4803),(5330,4804),(5332,4805),(5333,4806),(5335,4807),(5336,4808),(5337,4809),(5341,4810),(5342,4811),(5343,4812),(5346,4813),(5347,4814),(5351,4815),(5353,4816),(5356,4817),(5358,4819),(5360,4820),(5361,4821),(5362,4822),(5363,4823),(5366,4824),(5367,4825),(5370,4826),(5371,4828),(5372,4829),(5373,4830),(5375,4831),(5376,4832),(5377,4833),(5378,4834),(5379,4835),(5380,4836),(5382,4837),(5388,4838),(5389,4839),(5390,4843),(5391,4844),(5392,4845),(5393,4846),(5394,4847),(5395,4848),(5396,4849),(5397,4850),(5398,4851),(5399,4852),(5400,4853),(5401,4854),(5402,4855),(5403,4856),(5404,4857),(5405,4858),(5406,4859),(5407,4860),(5408,4861),(5409,4862),(5413,4863),(5414,4864),(5415,4866),(5416,4869),(5417,4870),(5418,4871),(5419,4872),(5424,4874),(5425,4876),(5426,4878),(5427,4879),(5428,4880),(5429,4881),(5430,4882),(5431,4883),(5432,4884),(5434,4885),(5435,4886),(5436,4887),(5437,4888),(5438,4889),(5439,4890),(5440,4891),(5441,4892),(5442,4893),(5443,4894),(5444,4895),(5445,4896),(5446,4897),(5448,4898),(5452,4899),(5453,4900),(5455,4901),(5457,4903),(5458,4904),(5459,4905),(5460,4906),(5461,4907),(5464,4908),(5465,4909),(5466,4910),(5467,4911),(5468,4912),(5469,4913),(5470,4914),(5471,4917),(5472,4918),(5473,4919),(5474,4920),(5475,4921),(5476,4923),(5477,4924),(5478,4925),(5479,4926),(5480,4927),(5481,4928),(5482,4929),(5483,4930),(5484,4931),(5485,4932),(5486,4933),(5487,4934),(5488,4935),(5489,4936),(5491,4937),(5492,4938),(5494,4940),(5495,4941),(5496,4942),(5497,4943),(5498,4944),(5499,4945),(5500,4946),(5501,4947),(5502,4948),(5503,4950),(5505,4952),(5506,4953),(5507,4954),(5509,4955),(5510,4956),(5512,4959),(5513,4960),(5514,4961),(5515,4962),(5516,4964),(5517,4965),(5518,4966),(5520,4968),(5521,4969),(5522,4970),(5524,4971),(5525,4972),(5526,4973),(5527,4974),(5528,4975),(5529,4976),(5531,4977),(5534,4978),(5535,4979),(5536,4981),(5537,4982),(5538,4983),(5540,4984),(5541,4985),(5542,4986),(5543,4987),(5544,4988),(5545,4989),(5547,4990),(5550,4991),(5551,4992),(5552,4994),(5553,4995),(5555,4996),(5558,4997),(5559,4998),(5560,4999),(5561,5000),(5562,5001),(5563,5002),(5565,5003),(5566,5004),(5567,5005),(5568,5009),(5569,5010),(5570,5011),(5571,5012),(5572,5013),(5573,5014),(5574,5015),(5575,5016),(5576,5017),(5578,5018),(5579,5019),(5580,5020),(5581,5021),(5582,5022),(5583,5023),(5584,5024),(5587,5025),(5589,5026),(5590,5027),(5591,5028),(5592,5029),(5593,5030),(5594,5032),(5595,5034),(5596,5039),(5597,5040),(5598,5041),(5599,5042),(5600,5043),(5601,5044),(5605,5046),(5606,5048),(5607,5049),(5608,5050),(5609,5051),(5610,5052),(5611,5053),(5612,5054),(5613,5055),(5615,5056),(5616,5057),(5618,5058),(5621,5059),(5622,5060),(5623,5061),(5624,5062),(5626,5063),(5627,5064),(5628,5065),(5631,5066),(5632,5067),(5634,5069),(5637,5071),(5638,5072),(5639,5073),(5640,5076),(5641,5077),(5642,5078),(5643,5079),(5644,5080),(5645,5081),(5647,5084),(5649,5085),(5650,5086),(5651,5087),(5652,5088),(5653,5089),(5654,5090),(5657,5091),(5661,5092),(5662,5093),(5663,5094),(5664,5095),(5666,5096),(5667,5097),(5672,5098),(5673,5099),(5674,5100),(5680,5101),(5681,5103),(5682,5104),(5683,5105),(5684,5106),(5686,5107),(5687,5109),(5688,5110),(5690,5111),(5693,5112),(5695,5114),(5698,5115),(5705,5116),(5706,5117),(5707,5118),(5708,5119),(5709,5120),(5710,5121),(5712,5124),(5713,5125),(5714,5126),(5715,5127),(5716,5128),(5717,5129),(5718,5131),(5719,5132),(5720,5133),(5721,5134),(5722,5135),(5724,5136),(5725,5137),(5727,5138),(5730,5139),(5732,5140),(5733,5141),(5734,5142),(5735,5143),(5736,5144),(5737,5146),(5738,5147),(5739,5148),(5740,5149),(5741,5150),(5742,5151),(5743,5152),(5748,5153),(5749,5154),(5750,5155),(5751,5156),(5752,5157),(5753,5158),(5755,5159),(5758,5160),(5759,5161),(5760,5162),(5761,5163),(5762,5164),(5763,5165),(5764,5166),(5765,5167),(5766,5168),(5768,5169),(5769,5170),(5770,5171),(5772,5173),(5773,5174),(5774,5176),(5775,5177),(5776,5178),(5778,5179),(5779,5180),(5782,5181),(5785,5182),(5786,5183),(5787,5184),(5788,5186),(5789,5187),(5790,5188),(5792,5189),(5793,5190),(5794,5191),(5795,5192),(5796,5193),(5801,5194),(5802,5197),(5803,5198),(5804,5199),(5806,5200),(5808,5202),(5809,5203),(5810,5204),(5811,5205),(5813,5207),(5814,5209),(5815,5210),(5816,5211),(5818,5212),(5819,5213),(5820,5214),(5822,5215),(5823,5216),(5827,5218),(5828,5220),(5829,5221),(5830,5222),(5831,5223),(5832,5224),(5834,5226),(5835,5227),(5841,5228),(5844,5229),(5847,5230),(5848,5231),(5849,5234),(5850,5235),(5852,5237),(5853,5238),(5854,5239),(5855,5242),(5856,5243),(5857,5244),(5858,5245),(5859,5246),(5860,5247),(5861,5248),(5862,5249),(5864,5250),(5865,5251),(5866,5252),(5867,5253),(5873,5254),(5874,5255),(5875,5256),(5876,5257),(5877,5258),(5878,5259),(5879,5260),(5880,5261),(5881,5262),(5882,5263),(5883,5264),(5884,5265),(5887,5266),(5888,5267),(5889,5268),(5890,5269),(5891,5270),(5892,5271),(5895,5272),(5896,5275),(5897,5276),(5898,5277),(5899,5278),(5903,5279),(5906,5280),(5907,5281),(5908,5282),(5909,5283),(5910,5284),(5911,5286),(5912,5287),(5913,5288),(5914,5289),(5915,5290),(5916,5291),(5917,5292),(5918,5293),(5919,5294),(5920,5295),(5921,5296),(5922,5297),(5923,5298),(5924,5299),(5925,5300),(5926,5301),(5927,5305),(5928,5306),(5929,5307),(5930,5308),(5931,5310),(5932,5311),(5933,5312),(5937,5313),(5939,5315),(5943,5316),(5946,5317),(5947,5318),(5948,5319),(5949,5321),(5950,5322),(5951,5323),(5952,5324),(5953,5325),(5957,5326),(5960,5327),(5961,5329),(5962,5330),(5963,5331),(5964,5333),(5965,5334),(5966,5335),(5967,5336),(5968,5337),(5969,5338),(5970,5339),(5971,5340),(5973,5341),(5976,5342),(5977,5343),(5978,5344),(5979,5346),(5981,5347),(5982,5348),(5984,5349),(5987,5350),(5988,5351),(5995,5352),(6002,5353),(6003,5354),(6005,5355),(6010,5356),(6014,5358),(6015,5359),(6016,5360),(6017,5361),(6019,5362),(6024,5363),(6027,5365),(6028,5366),(6029,5367),(6031,5368),(6032,5369),(6033,5370),(6034,5371),(6035,5372),(6036,5373),(6037,5374),(6038,5376),(6039,5377),(6040,5378),(6041,5379),(6042,5380),(6043,5381),(6044,5383),(6045,5384),(6046,5385),(6047,5386),(6048,5387),(6049,5388),(6050,5389),(6051,5390),(6052,5391),(6053,5392),(6054,5393),(6055,5394),(6056,5395),(6058,5396),(6059,5397),(6060,5398),(6061,5399),(6062,5400),(6063,5401),(6066,5402),(6068,5403),(6069,5404),(6070,5406),(6071,5407),(6072,5408),(6073,5409),(6074,5410),(6075,5411),(6076,5412),(6077,5413),(6078,5414),(6079,5415),(6080,5416),(6081,5417),(6082,5418),(6083,5419),(6085,5420),(6086,5421),(6087,5422),(6088,5423),(6089,5424),(6090,5425),(6091,5426),(6094,5427),(6095,5428),(6096,5430),(6097,5431),(6098,5432),(6099,5433),(6100,5434),(6101,5435),(6102,5436),(6103,5437),(6104,5438),(6105,5439),(6106,5440),(6107,5441),(6108,5442),(6109,5443),(6110,5444),(6111,5445),(6112,5446),(6113,5447),(6114,5448),(6116,5449),(6119,5450),(6120,5451),(6121,5453),(6122,5454),(6123,5455),(6126,5456),(6127,5457),(6128,5458),(6130,5459),(6131,5460),(6132,5461),(6133,5462),(6134,5463),(6135,5464),(6137,5465),(6138,5466),(6139,5467),(6140,5469),(6141,5470),(6142,5471),(6143,5473),(6144,5474),(6145,5475),(6146,5476),(6147,5477),(6148,5479),(6149,5480),(6150,5481),(6151,5482),(6152,5483),(6153,5484),(6154,5485),(6155,5486),(6156,5489),(6157,5490),(6158,5491),(6159,5492),(6160,5493),(6161,5494),(6162,5495),(6163,5496),(6164,5497),(6167,5498),(6168,5501),(6171,5503),(6172,5504),(6173,5505),(6174,5507),(6175,5508),(6176,5509),(6177,5510),(6178,5511),(6181,5512),(6182,5513),(6183,5514),(6184,5515),(6185,5516),(6186,5517),(6187,5518),(6188,5519),(6189,5520),(6190,5521),(6191,5522),(6194,5523),(6195,5524),(6196,5525),(6197,5526),(6198,5527),(6199,5528),(6200,5529),(6201,5531),(6202,5534),(6203,5535),(6204,5536),(6205,5537),(6206,5538),(6207,5539),(6208,5540),(6209,5541),(6210,5542),(6213,5543),(6214,5544),(6215,5545),(6216,5546),(6217,5547),(6218,5548),(6219,5549),(6220,5550),(6221,5551),(6223,5552),(6225,5553),(6227,5554),(6228,5555),(6229,5556),(6230,5557),(6231,5558),(6232,5559),(6234,5560),(6237,5561),(6238,5562),(6240,5563),(6241,5564),(6242,5565),(6243,5566),(6244,5567),(6245,5568),(6249,5569),(6250,5570),(6251,5571),(6254,5572),(6255,5573),(6259,5574),(6262,5576),(6263,5577),(6264,5578),(6265,5579),(6266,5580),(6269,5581),(6270,5582),(6271,5584),(6272,5585),(6273,5586),(6275,5587),(6276,5588),(6277,5589),(6278,5590),(6279,5591),(6280,5592),(6282,5593),(6288,5594),(6289,5595),(6290,5597),(6292,5601),(6294,5602),(6295,5603),(6297,5604),(6298,5605),(6299,5606),(6300,5607),(6301,5609),(6302,5611),(6303,5612),(6304,5613),(6305,5614),(6306,5616),(6307,5617),(6309,5620),(6311,5621),(6312,5622),(6313,5623),(6315,5624),(6316,5625),(6317,5626),(6318,5627),(6319,5628),(6321,5629),(6324,5630),(6326,5631),(6327,5632),(6329,5633),(6330,5634),(6331,5635),(6332,5636),(6333,5637),(6334,5638),(6335,5639),(6337,5640),(6340,5641),(6342,5642),(6343,5643),(6344,5644),(6345,5647),(6346,5648),(6348,5649),(6349,5650),(6353,5651),(6359,5653),(6360,5654),(6364,5655),(6371,5658),(6372,5659),(6376,5660),(6382,5662),(6383,5663),(6387,5664),(6393,5669),(6396,5670),(6397,5671),(6398,5672),(6400,5673),(6402,5674),(6409,5675),(6416,5676),(6418,5678),(6419,5679),(6420,5680),(6423,5681),(6424,5682),(6428,5685),(6429,5686),(6430,5687),(6431,5688),(6432,5689),(6433,5690),(6436,5694),(6437,5695),(6439,5696),(6440,5697),(6441,5698),(6444,5699),(6445,5700),(6446,5701),(6449,5703),(6452,5705),(6453,5706),(6457,5707),(6458,5708),(6461,5709),(6465,5710),(6468,5712),(6471,5713),(6472,5715),(6473,5716),(6474,5717),(6478,5718),(6479,5720),(6480,5721),(6483,5722),(6484,5723),(6486,5724),(6489,5725),(6490,5726),(6491,5727),(6492,5728),(6496,5729),(6497,5731),(6499,5733),(6500,5734),(6503,5735),(6504,5736),(6506,5737),(6509,5738),(6510,5739),(6511,5740),(6512,5742),(6513,5743),(6514,5744),(6515,5745),(6516,5746),(6517,5747),(6520,5748),(6522,5749),(6523,5750),(6525,5751),(6526,5753),(6527,5754),(6529,5755),(6530,5756),(6531,5757),(6532,5758),(6533,5759),(6535,5760),(6538,5761),(6540,5762),(6542,5765),(6544,5766),(6545,5767),(6546,5768),(6548,5769),(6549,5770),(6550,5771),(6551,5772),(6552,5773),(6554,5774),(6557,5775),(6559,5776),(6560,5777),(6561,5778),(6562,5779),(6563,5780),(6564,5781),(6566,5782),(6567,5783),(6568,5784),(6569,5785),(6572,5786),(6574,5787),(6575,5788),(6579,5789),(6580,5790),(6581,5791),(6582,5792),(6583,5793),(6585,5794),(6586,5795),(6592,5796),(6595,5798),(6596,5800),(6597,5801),(6598,5802),(6599,5803),(6600,5804),(6601,5805),(6602,5807),(6603,5808),(6604,5809),(6605,5810),(6606,5811),(6608,5812),(6613,5813),(6614,5814),(6618,5815),(6619,5816),(6620,5817),(6621,5818),(6622,5819),(6624,5820),(6625,5821),(6626,5822),(6627,5823),(6628,5824),(6629,5825),(6630,5826),(6631,5827),(6633,5829),(6635,5831),(6636,5832),(6637,5833),(6638,5834),(6639,5835),(6641,5836),(6646,5837),(6647,5838),(6648,5839),(6649,5840),(6650,5841),(6651,5842),(6658,5843),(6664,5844),(6665,5845),(6670,5846),(6672,5847),(6676,5848),(6678,5849),(6682,5850),(6684,5851),(6688,5852),(6690,5853),(6693,5854),(6694,5855),(6695,5856),(6696,5857),(6699,5858),(6700,5859),(6701,5860),(6702,5861),(6703,5862),(6705,5863),(6711,5865),(6712,5866),(6713,5867),(6714,5868),(6716,5869),(6717,5870),(6721,5871),(6727,5873),(6728,5874),(6732,5875),(6738,5877),(6741,5878),(6742,5879),(6743,5880),(6746,5881),(6747,5882),(6750,5885),(6751,5886),(6753,5887),(6754,5888),(6759,5889),(6760,5890),(6761,5891),(6764,5893),(6767,5895),(6768,5896),(6772,5897),(6773,5898),(6778,5899),(6782,5900),(6785,5902),(6790,5903),(6791,5905),(6792,5906),(6793,5907),(6796,5908),(6797,5909),(6798,5910),(6801,5911),(6803,5912),(6804,5913),(6806,5914),(6807,5917),(6808,5918),(6810,5919),(6811,5920),(6812,5921),(6813,5922),(6814,5923),(6816,5924),(6819,5925),(6821,5926),(6823,5929),(6825,5930),(6826,5931),(6827,5932),(6829,5933),(6830,5934),(6831,5935),(6832,5936),(6833,5937),(6835,5938),(6838,5939),(6840,5940),(6841,5941),(6843,5942),(6844,5943),(6845,5944),(6846,5946),(6847,5947),(6848,5948),(6850,5949),(6851,5950),(6852,5951),(6853,5953),(6854,5954),(6855,5955),(6859,5956),(6865,5958),(6868,5959),(6869,5960),(6870,5961),(6871,5962),(6875,5965),(6878,5968),(6879,5969),(6881,5970),(6882,5971),(6883,5972),(6884,5973),(6887,5974),(6888,5975),(6895,5977),(6898,5978),(6899,5979),(6908,5982),(6911,5983),(6912,5984),(6920,5986),(6921,5987),(6926,5989),(6927,5990),(6930,5991),(6931,5992),(6932,5993),(6933,5994),(6934,5995),(6938,5996),(6941,5997),(6942,5998),(6945,6001),(6946,6002),(6947,6003),(6948,6004),(6949,6005),(6950,6006),(6953,6007),(6955,6008),(6956,6009),(6958,6010),(6959,6012),(6960,6013),(6962,6014),(6963,6015),(6964,6016),(6965,6017),(6966,6018),(6968,6019),(6971,6020),(6973,6021),(6975,6024),(6977,6025),(6978,6026),(6979,6027),(6981,6028),(6982,6029),(6983,6030),(6984,6031),(6985,6032),(6987,6033),(6990,6034),(6992,6035),(6993,6036),(6995,6037),(6996,6038),(6997,6039),(6998,6040),(6999,6041),(7000,6042),(7001,6043),(7002,6045),(7007,6046),(7011,6047),(7012,6048),(7013,6049),(7014,6050),(7015,6051),(7016,6052),(7017,6053),(7018,6054),(7019,6055),(7020,6058),(7021,6059),(7022,6060),(7023,6061),(7024,6062),(7026,6064),(7027,6066),(7029,6067),(7031,6068),(7034,6069),(7035,6070),(7036,6071),(7037,6072),(7038,6073),(7040,6075),(7041,6077),(7042,6078),(7043,6079),(7044,6080),(7045,6081),(7046,6082),(7047,6083),(7050,6084),(7055,6086),(7056,6087),(7058,6088),(7059,6089),(7060,6090),(7061,6091),(7062,6092),(7064,6093),(7067,6094),(7069,6095),(7072,6096),(7074,6099),(7076,6100),(7077,6101),(7078,6102),(7080,6103),(7081,6104),(7082,6105),(7083,6106),(7084,6107),(7086,6108),(7089,6109),(7091,6110),(7092,6111),(7094,6112),(7095,6113),(7096,6114),(7097,6115),(7098,6116),(7099,6117),(7100,6118),(7101,6119),(7106,6120),(7110,6121),(7111,6122),(7112,6123),(7113,6124),(7114,6125),(7115,6126),(7116,6127),(7117,6128),(7118,6129),(7119,6132),(7120,6133),(7121,6134),(7122,6135),(7123,6136),(7125,6138),(7126,6140),(7129,6141),(7130,6142),(7131,6143),(7132,6144),(7133,6145),(7135,6147),(7136,6149),(7137,6150),(7138,6151),(7139,6152),(7140,6153),(7141,6154),(7142,6155),(7145,6156),(7150,6158),(7151,6159),(7153,6160),(7154,6161),(7155,6162),(7156,6163),(7157,6164),(7159,6165),(7162,6166),(7164,6167),(7167,6168),(7169,6171),(7171,6172),(7172,6173),(7173,6174),(7175,6175),(7176,6176),(7177,6177),(7178,6178),(7179,6179),(7181,6180),(7184,6181),(7186,6182),(7187,6183),(7189,6184),(7190,6185),(7191,6186),(7192,6187),(7193,6188),(7194,6189),(7196,6190),(7199,6191),(7201,6192),(7202,6193),(7203,6195),(7204,6196),(7205,6197),(7208,6198),(7209,6199),(7213,6201),(7214,6202),(7218,6204),(7219,6205),(7222,6206),(7223,6207),(7224,6208),(7227,6209),(7228,6210),(7229,6211),(7232,6212),(7234,6213),(7235,6214),(7240,6215),(7241,6216),(7247,6218),(7248,6219),(7249,6220),(7250,6221),(7251,6222),(7254,6223),(7255,6224),(7258,6225),(7259,6226),(7262,6227),(7263,6228),(7266,6232),(7267,6233),(7268,6234),(7269,6235),(7270,6236),(7271,6237),(7274,6238),(7276,6239),(7277,6240),(7279,6241),(7280,6243),(7281,6244),(7283,6245),(7284,6246),(7285,6247),(7286,6248),(7287,6249),(7289,6250),(7292,6251),(7294,6252),(7296,6255),(7298,6256),(7299,6257),(7300,6258),(7302,6259),(7303,6260),(7304,6261),(7305,6262),(7306,6263),(7308,6264),(7311,6265),(7313,6266),(7314,6267),(7316,6268),(7317,6269),(7318,6270),(7319,6271),(7320,6272),(7321,6273),(7324,6274),(7326,6275),(7327,6276),(7328,6277),(7331,6278),(7332,6279),(7336,6281),(7337,6282),(7341,6284),(7342,6285),(7345,6286),(7346,6287),(7347,6288),(7350,6289),(7351,6290),(7352,6291),(7353,6292),(7354,6293),(7357,6294),(7358,6295),(7359,6296),(7360,6297),(7363,6298),(7364,6299),(7367,6302),(7368,6303),(7369,6304),(7370,6305),(7371,6306),(7372,6307),(7375,6308),(7377,6309),(7378,6310),(7380,6311),(7381,6313),(7382,6314),(7384,6315),(7385,6316),(7386,6317),(7387,6318),(7388,6319),(7390,6320),(7393,6321),(7395,6322),(7397,6325),(7399,6326),(7400,6327),(7401,6328),(7403,6329),(7404,6330),(7405,6331),(7406,6332),(7407,6333),(7409,6334),(7412,6335),(7414,6336),(7415,6337),(7417,6338),(7418,6339),(7419,6340),(7420,6341),(7421,6342),(7422,6343),(7425,6344),(7427,6345),(7428,6346),(7429,6347),(7432,6348),(7433,6349),(7437,6351),(7438,6352),(7442,6354),(7443,6355),(7446,6356),(7447,6357),(7448,6358),(7451,6359),(7452,6360),(7453,6361),(7454,6362),(7455,6363),(7458,6364),(7459,6365),(7460,6366),(7461,6367),(7464,6368),(7465,6369),(7468,6372),(7469,6373),(7470,6374),(7471,6375),(7472,6376),(7473,6377),(7476,6378),(7478,6379),(7479,6380),(7481,6381),(7482,6383),(7483,6384),(7485,6385),(7486,6386),(7487,6387),(7488,6388),(7489,6389),(7491,6390),(7494,6391),(7496,6392),(7498,6395),(7500,6396),(7501,6397),(7502,6398),(7504,6399),(7505,6400),(7506,6401),(7507,6402),(7508,6403),(7510,6404),(7513,6405),(7515,6406),(7516,6407),(7518,6408),(7523,6409),(7524,6410),(7525,6411),(7526,6412),(7527,6413),(7528,6414),(7529,6415),(7530,6416),(7531,6417),(7532,6418),(7533,6419),(7534,6420),(7535,6421),(7536,6422),(7537,6423),(7538,6424),(7539,6425),(7540,6426),(7541,6427),(7544,6428),(7549,6429),(7550,6431),(7551,6432),(7553,6433),(7554,6434),(7555,6435),(7556,6436),(7557,6437),(7559,6438),(7562,6439),(7564,6440),(7566,6443),(7568,6444),(7569,6445),(7570,6446),(7572,6447),(7573,6448),(7574,6449),(7575,6450),(7576,6451),(7578,6452),(7581,6453),(7583,6454),(7584,6455),(7586,6456),(7591,6457),(7592,6458),(7593,6459),(7594,6460),(7595,6461),(7596,6462),(7597,6463),(7598,6464),(7599,6465),(7600,6466),(7601,6467),(7602,6468),(7603,6469),(7604,6470),(7605,6471),(7606,6472),(7607,6473),(7608,6474),(7609,6475),(7612,6476),(7617,6477),(7618,6479),(7619,6480),(7621,6481),(7622,6482),(7623,6483),(7624,6484),(7625,6485),(7627,6486),(7630,6487),(7632,6488),(7634,6491),(7636,6492),(7637,6493),(7638,6494),(7640,6495),(7641,6496),(7642,6497),(7643,6498),(7644,6499),(7646,6500),(7649,6501),(7651,6502),(7652,6503),(7657,6504),(7658,6505),(7659,6506),(7660,6507),(7661,6508),(7662,6509),(7664,6510),(7665,6511),(7666,6512),(7667,6513),(7670,6514),(7671,6515),(7672,6516),(7673,6517),(7674,6518),(7675,6519),(7676,6520),(7677,6521),(7680,6522),(7681,6523),(7682,6524),(7683,6525),(7686,6526),(7687,6527),(7688,6528),(7689,6529),(7690,6530),(7693,6531),(7694,6532),(7695,6533),(7696,6534),(7698,6535),(7699,6536),(7700,6537),(7701,6538),(7703,6539),(7704,6540),(7705,6541),(7706,6542),(7707,6543),(7708,6544),(7710,6546),(7713,6548),(7714,6549),(7715,6550),(7716,6551),(7717,6553),(7718,6554),(7720,6555),(7721,6556),(7722,6557),(7723,6558),(7724,6559),(7726,6560),(7729,6561),(7731,6562),(7733,6565),(7735,6566),(7736,6567),(7737,6568),(7738,6569),(7739,6570),(7740,6571),(7741,6572),(7742,6573),(7743,6574),(7744,6575),(7745,6576),(7746,6577),(7748,6578),(7751,6579),(7752,6580),(7753,6581),(7755,6582),(7756,6584),(7757,6585),(7758,6586),(7759,6587),(7760,6588),(7761,6589),(7762,6590),(7763,6591),(7764,6592),(7765,6593),(7766,6594),(7768,6595),(7769,6596),(7770,6597),(7771,6598),(7772,6599),(7775,6600),(7776,6601),(7777,6602),(7778,6604),(7779,6605),(7780,6607),(7781,6608),(7782,6609),(7783,6610),(7784,6611),(7787,6612),(7788,6613),(7789,6614),(7790,6615),(7791,6616),(7792,6617),(7793,6618),(7794,6619),(7795,6620),(7796,6621),(7798,6622),(7800,6623),(7801,6625),(7802,6626),(7803,6627),(7804,6628),(7805,6629),(7806,6630),(7807,6631),(7808,6632),(7809,6633),(7810,6634),(7812,6635),(7815,6636),(7816,6637),(7817,6638),(7819,6639),(7820,6641),(7821,6642),(7822,6643),(7823,6644),(7831,6645),(7832,6646),(7833,6647),(7835,6648),(7836,6649),(7837,6650),(7838,6651),(7839,6652),(7842,6653),(7843,6654),(7844,6655),(7845,6658),(7846,6659),(7847,6661),(7848,6662),(7849,6663),(7850,6664),(7851,6665),(7852,6666),(7853,6667),(7854,6668),(7856,6669),(7858,6670),(7859,6672),(7860,6673),(7861,6674),(7862,6675),(7863,6676),(7864,6677),(7865,6678),(7867,6679),(7869,6680),(7870,6682),(7871,6684),(7872,6685),(7873,6686),(7874,6687),(7875,6688),(7879,6689),(7880,6690),(7884,6691),(7886,6692),(7887,6693),(7888,6694),(7889,6695),(7890,6696),(7891,6697),(7894,6698),(7896,6699),(7897,6700),(7898,6701),(7899,6702),(7903,6703),(7906,6705),(7907,6706),(7908,6707),(7909,6708),(7910,6709),(7913,6710),(7914,6711),(7915,6712),(7916,6713),(7917,6714),(7921,6716),(7923,6718),(7924,6720),(7925,6721),(7926,6722),(7927,6723),(7929,6724),(7932,6725),(7933,6726),(7934,6727),(7936,6728),(7937,6730),(7938,6731),(7939,6732),(7940,6733),(7948,6734),(7949,6735),(7950,6736),(7952,6737),(7953,6738),(7954,6739),(7955,6740),(7956,6741),(7959,6742),(7960,6743),(7961,6744),(7962,6747),(7963,6748),(7964,6750),(7965,6751),(7966,6752),(7967,6753),(7968,6756),(7969,6757),(7970,6758),(7971,6759),(7972,6760),(7973,6761),(7974,6762),(7975,6763),(7976,6764),(7977,6766),(7979,6767),(7980,6768),(7981,6769),(7984,6770),(7985,6771),(7989,6772),(7990,6773),(7991,6774),(7992,6775),(7993,6776),(7994,6777),(7995,6778),(7996,6779),(7997,6780),(7998,6781),(7999,6782),(8000,6783),(8001,6784),(8002,6785),(8003,6786),(8004,6787),(8005,6788),(8006,6789),(8007,6790),(8010,6791),(8013,6792),(8015,6793),(8016,6794),(8019,6795),(8022,6796),(8024,6797),(8025,6798),(8028,6799),(8031,6800),(8033,6801),(8034,6802),(8037,6803),(8043,6804),(8045,6805),(8046,6806),(8052,6807),(8053,6808),(8054,6809),(8056,6810),(8062,6812),(8066,6814),(8067,6815),(8068,6816),(8070,6817),(8076,6819),(8080,6821),(8081,6822),(8084,6823),(8085,6824),(8089,6826),(8092,6828),(8094,6830),(8095,6831),(8096,6832),(8097,6833),(8098,6834),(8099,6835),(8100,6836),(8101,6837),(8103,6838),(8104,6839),(8105,6840),(8106,6841),(8107,6842),(8109,6844),(8110,6845),(8111,6847),(8112,6848),(8113,6849),(8114,6850),(8121,6852),(8124,6853),(8127,6854),(8129,6856),(8130,6857),(8131,6858),(8132,6859),(8139,6861),(8142,6862),(8145,6863),(8147,6865),(8148,6866),(8151,6867),(8154,6868),(8156,6869),(8157,6870),(8160,6871),(8166,6872),(8168,6873),(8169,6874),(8175,6875),(8176,6876),(8177,6877),(8179,6878),(8185,6880),(8188,6882),(8189,6883),(8190,6884),(8199,6885),(8200,6886),(8204,6887),(8205,6888),(8209,6889),(8213,6890),(8215,6892),(8218,6894),(8219,6895),(8222,6896),(8223,6897),(8231,6898),(8235,6900),(8243,6901),(8246,6903),(8247,6905),(8248,6906),(8249,6907),(8251,6908),(8252,6909),(8253,6910),(8254,6911),(8255,6912),(8258,6913),(8264,6914),(8265,6915),(8266,6919),(8267,6920),(8268,6921),(8269,6922),(8270,6923),(8271,6924),(8272,6925),(8273,6926),(8275,6927),(8277,6928),(8278,6930),(8279,6931),(8282,6932),(8283,6934),(8284,6935),(8285,6936),(8286,6937),(8287,6938),(8288,6939),(8289,6940),(8295,6941),(8296,6942),(8297,6943),(8299,6944),(8302,6945),(8303,6946),(8304,6947),(8305,6948),(8306,6949),(8307,6950),(8310,6951),(8312,6952),(8313,6953),(8314,6954),(8315,6955),(8316,6956),(8318,6957),(8322,6958),(8326,6960),(8327,6961),(8328,6962),(8329,6963),(8330,6964),(8331,6965),(8334,6966),(8335,6967),(8336,6968),(8337,6969),(8339,6970),(8340,6971),(8342,6973),(8343,6974),(8344,6975),(8351,6977),(8355,6979),(8356,6980),(8358,6981),(8362,6984),(8365,6986),(8366,6988),(8367,6989),(8368,6990),(8369,6991),(8371,6992),(8374,6993),(8375,6994),(8376,6995),(8377,6996),(8379,6997),(8380,6999),(8381,7000),(8382,7001),(8384,7003),(8385,7005),(8386,7006),(8387,7007),(8388,7008),(8390,7009),(8391,7010),(8393,7011),(8394,7012),(8401,7014),(8402,7016),(8403,7017),(8404,7018),(8405,7019),(8406,7020),(8408,7021),(8411,7022),(8415,7023),(8419,7024),(8420,7026),(8421,7027),(8423,7028),(8424,7029),(8425,7030),(8426,7031),(8427,7032),(8430,7033),(8431,7034),(8432,7035),(8433,7040),(8434,7042),(8436,7045),(8438,7046),(8439,7047),(8441,7048),(8442,7049),(8443,7050),(8444,7051),(8445,7052),(8446,7053),(8447,7054),(8448,7055),(8449,7056),(8450,7057),(8451,7058),(8454,7059),(8455,7061),(8456,7062),(8457,7063),(8458,7064),(8459,7065),(8462,7066),(8463,7067),(8464,7069),(8465,7070),(8466,7071),(8467,7072),(8468,7073),(8469,7074),(8471,7075),(8472,7076),(8474,7080),(8476,7081),(8477,7082),(8478,7083),(8479,7084),(8480,7085),(8481,7086),(8482,7087),(8483,7088),(8484,7089),(8485,7090),(8486,7091),(8488,7092),(8491,7093),(8492,7094),(8497,7095),(8498,7096),(8499,7097),(8500,7098),(8501,7100),(8502,7101),(8503,7103),(8504,7104),(8505,7105),(8506,7106),(8507,7107),(8510,7108),(8511,7109),(8512,7110),(8513,7111),(8514,7112),(8515,7113),(8516,7114),(8517,7115),(8518,7116),(8520,7117),(8522,7118),(8523,7120),(8524,7121),(8525,7122),(8526,7123),(8527,7124),(8528,7125),(8529,7126),(8530,7127),(8531,7128),(8532,7129),(8534,7130),(8537,7131),(8538,7132),(8539,7133),(8544,7134),(8545,7135),(8546,7136),(8547,7138),(8552,7139),(8553,7140),(8556,7141),(8557,7142),(8558,7145),(8559,7146),(8560,7148),(8561,7149),(8562,7150),(8563,7151),(8564,7154),(8565,7155),(8566,7156),(8569,7158),(8570,7159),(8572,7161),(8573,7163),(8574,7164),(8575,7165),(8576,7166),(8578,7167),(8580,7168),(8581,7170),(8582,7171),(8583,7172),(8584,7173),(8585,7174),(8586,7175),(8587,7176),(8588,7177),(8589,7178),(8590,7179),(8591,7180),(8592,7181),(8593,7182),(8596,7183),(8599,7184),(8600,7186),(8601,7187),(8603,7188),(8604,7189),(8605,7190),(8606,7192),(8609,7193),(8610,7196),(8611,7197),(8613,7198),(8614,7204),(8615,7205),(8616,7206),(8617,7207),(8618,7208),(8619,7209),(8620,7210),(8621,7211),(8622,7212),(8623,7213),(8624,7214),(8625,7215),(8626,7216),(8627,7217),(8629,7218),(8630,7219),(8631,7220),(8632,7221),(8633,7222),(8635,7223),(8636,7224),(8638,7225),(8639,7226),(8640,7227),(8641,7228),(8642,7229),(8643,7230),(8645,7231),(8648,7232),(8649,7233),(8650,7234),(8651,7235),(8654,7236),(8655,7237),(8656,7238),(8658,7239),(8661,7240),(8662,7241),(8665,7242),(8667,7244),(8670,7245),(8671,7247),(8672,7252),(8673,7253),(8674,7254),(8675,7255),(8676,7256),(8677,7257),(8678,7258),(8679,7259),(8680,7260),(8681,7262),(8683,7263),(8686,7264),(8687,7265),(8691,7266),(8692,7267),(8693,7268),(8695,7269),(8696,7270),(8697,7271),(8698,7272),(8699,7273),(8700,7274),(8701,7275),(8702,7276),(8703,7277),(8704,7278),(8705,7279),(8710,7280),(8711,7281),(8712,7282),(8713,7284),(8714,7285),(8715,7286),(8716,7287),(8717,7288),(8718,7289),(8719,7290),(8720,7291),(8721,7292),(8722,7293),(8724,7295),(8726,7299),(8728,7302),(8729,7303),(8738,7304),(8752,7305),(8770,7306),(8785,7307),(8787,7309),(8788,7310),(8797,7311),(8811,7312),(8829,7313),(8844,7314),(8846,7316),(8847,7317),(8861,7318),(8879,7319),(8894,7320),(8896,7322),(8897,7323),(8904,7324),(8910,7325),(8915,7327),(8916,7328),(8923,7330),(8924,7331),(8934,7332),(8948,7333),(8963,7334),(8965,7336),(8966,7337),(8976,7338),(8991,7339),(8993,7341),(8994,7342),(8996,7344),(8997,7345),(9011,7346),(9030,7347),(9033,7350),(9047,7351),(9066,7352),(9068,7354),(9069,7358),(9070,7359),(9071,7360),(9072,7361),(9073,7362),(9074,7363),(9075,7364),(9077,7365),(9079,7366),(9080,7368),(9081,7369),(9084,7370),(9085,7372),(9086,7373),(9087,7374),(9088,7375),(9089,7376),(9090,7377),(9091,7378),(9097,7379),(9098,7380),(9099,7381),(9101,7382),(9102,7383),(9103,7384),(9104,7385),(9105,7386),(9106,7387),(9108,7388),(9109,7389),(9110,7390),(9111,7391),(9112,7392),(9113,7393),(9114,7394),(9117,7395),(9118,7396),(9119,7397),(9120,7398),(9121,7399),(9122,7400),(9124,7402),(9125,7403),(9126,7404),(9133,7406),(9137,7408),(9138,7409),(9139,7410),(9143,7413),(9145,7415),(9146,7417),(9147,7418),(9148,7419),(9150,7420),(9153,7421),(9154,7422),(9155,7423),(9160,7424),(9161,7425),(9162,7426),(9163,7428),(9167,7429),(9168,7430),(9169,7432),(9170,7433),(9171,7434),(9172,7435),(9173,7436),(9174,7437),(9175,7438),(9176,7439),(9177,7440),(9178,7441),(9179,7442),(9180,7443),(9182,7444),(9185,7445),(9186,7446),(9187,7447),(9188,7448),(9189,7449),(9190,7450),(9191,7451),(9197,7452),(9198,7453),(9199,7454),(9200,7455),(9205,7456),(9206,7457),(9207,7458),(9208,7460),(9213,7461),(9214,7462),(9217,7463),(9218,7464),(9219,7466),(9220,7467),(9221,7468),(9222,7469),(9223,7470),(9224,7471),(9225,7472),(9226,7473),(9227,7474),(9234,7475),(9236,7477),(9237,7479),(9238,7480),(9239,7482),(9240,7483),(9241,7484),(9242,7485),(9243,7486),(9244,7487),(9245,7488),(9246,7489),(9247,7490),(9248,7491),(9249,7492),(9250,7493),(9252,7495),(9253,7496),(9254,7497),(9255,7498),(9256,7499),(9258,7502),(9259,7504),(9260,7505),(9261,7506),(9262,7507),(9269,7508),(9271,7510),(9272,7512),(9273,7517),(9274,7520),(9275,7521),(9276,7522),(9278,7525),(9280,7526),(9281,7527),(9282,7528),(9283,7529),(9284,7530),(9285,7531),(9286,7532),(9287,7533),(9288,7534),(9290,7536),(9291,7537),(9292,7539),(9293,7540),(9294,7541),(9295,7542),(9296,7543),(9297,7544),(9298,7546),(9299,7548),(9300,7549),(9301,7550),(9302,7551),(9303,7552),(9305,7554),(9307,7562),(9308,7563),(9309,7564),(9310,7565),(9311,7566),(9312,7567),(9313,7569),(9315,7570),(9316,7571),(9317,7572),(9319,7575),(9320,7576),(9323,7577),(9326,7578),(9329,7579),(9332,7580),(9334,7583),(9335,7584),(9336,7585),(9337,7586),(9339,7587),(9340,7588),(9342,7589),(9344,7591),(9346,7594),(9347,7595),(9348,7596),(9349,7597),(9351,7598),(9352,7599),(9353,7601),(9355,7604),(9356,7605),(9357,7606),(9358,7607),(9360,7608),(9361,7609),(9362,7611),(9364,7614),(9365,7615),(9366,7616),(9367,7617),(9369,7618),(9370,7619),(9372,7620),(9375,7621),(9376,7623),(9378,7627),(9379,7628),(9380,7629),(9381,7630),(9384,7631),(9385,7632),(9386,7633),(9387,7634),(9388,7635),(9389,7636),(9390,7637),(9391,7638),(9393,7640),(9394,7641),(9395,7642),(9396,7643),(9399,7644),(9400,7645),(9401,7647),(9402,7649),(9403,7650),(9404,7651),(9405,7652),(9406,7653),(9407,7654),(9409,7655),(9412,7656),(9413,7657),(9414,7659),(9417,7660),(9419,7662),(9420,7663),(9423,7664),(9424,7665),(9425,7667),(9430,7668),(9431,7670),(9432,7671),(9433,7672),(9436,7676),(9439,7677),(9440,7678),(9441,7679),(9442,7680),(9443,7681),(9444,7682),(9445,7683),(9450,7684),(9451,7685),(9452,7686),(9453,7687),(9459,7688),(9461,7689),(9462,7690),(9463,7691),(9465,7693),(9467,7694),(9468,7695),(9469,7697),(9470,7698),(9471,7699),(9472,7700),(9473,7701),(9474,7702),(9476,7703),(9477,7704),(9479,7705),(9480,7707),(9481,7708),(9482,7709),(9483,7710),(9484,7712),(9487,7713),(9488,7715),(9492,7718),(9493,7719),(9494,7720),(9495,7721),(9496,7722),(9498,7723),(9500,7724),(9502,7728),(9506,7729),(9507,7730),(9508,7731),(9509,7732),(9510,7733),(9511,7734),(9512,7735),(9513,7736),(9514,7737),(9515,7738),(9516,7739),(9521,7740),(9522,7741),(9523,7742),(9524,7743),(9530,7744),(9532,7745),(9533,7746),(9534,7747),(9536,7749),(9538,7750),(9539,7751),(9540,7753),(9541,7754),(9542,7755),(9543,7756),(9544,7757),(9547,7758),(9548,7760),(9549,7761),(9550,7762),(9551,7763),(9552,7764),(9553,7765),(9554,7766),(9558,7767),(9559,7768),(9560,7769),(9562,7771),(9563,7772),(9564,7773),(9565,7774),(9566,7775),(9567,7776),(9568,7777),(9569,7778),(9570,7779),(9571,7780),(9572,7781),(9573,7782),(9574,7783),(9576,7784),(9577,7785),(9578,7786),(9580,7787),(9581,7788),(9582,7789),(9583,7790),(9584,7792),(9585,7793),(9586,7794),(9587,7796),(9588,7797),(9589,7798),(9590,7799),(9591,7800),(9592,7801),(9593,7802),(9594,7803),(9595,7804),(9596,7805),(9597,7806),(9598,7807),(9599,7808),(9600,7809),(9601,7810),(9602,7811),(9603,7812),(9604,7813),(9605,7814),(9606,7815),(9607,7816),(9608,7817),(9610,7818),(9615,7819),(9616,7820),(9617,7821),(9621,7822),(9622,7823),(9624,7824),(9626,7825),(9627,7827),(9628,7828),(9629,7829),(9630,7830),(9631,7831),(9632,7832),(9633,7833),(9635,7834),(9638,7835),(9639,7836),(9641,7837),(9642,7838),(9643,7839),(9645,7841),(9646,7843),(9647,7845),(9652,7846),(9657,7847),(9658,7848),(9659,7849),(9660,7850),(9664,7851),(9666,7853),(9668,7857),(9670,7858),(9675,7859),(9681,7862),(9682,7863),(9683,7864),(9684,7865),(9685,7866),(9686,7867),(9687,7868),(9688,7869),(9689,7870),(9691,7871),(9694,7872),(9695,7873),(9696,7874),(9697,7875),(9698,7876),(9699,7877),(9702,7878),(9703,7881),(9704,7882),(9705,7883),(9706,7884),(9707,7885),(9708,7886),(9709,7888),(9710,7889),(9711,7890),(9712,7891),(9713,7892),(9715,7894),(9716,7897),(9717,7898),(9720,7899),(9723,7900),(9724,7901),(9725,7902),(9726,7903),(9727,7904),(9730,7905),(9733,7907),(9737,7910),(9738,7913),(9739,7914),(9742,7915),(9743,7917),(9744,7918),(9745,7919),(9746,7920),(9747,7921),(9748,7922),(9749,7923),(9750,7924),(9751,7925),(9753,7926),(9757,7927),(9762,7928),(9763,7929),(9764,7930),(9765,7931),(9766,7932),(9771,7933),(9772,7934),(9774,7935),(9776,7936),(9777,7938),(9778,7939),(9779,7940),(9780,7941),(9781,7942),(9782,7943),(9783,7944),(9785,7945),(9788,7946),(9789,7947),(9791,7948),(9792,7949),(9793,7950),(9795,7952),(9796,7954),(9797,7956),(9798,7957),(9800,7958),(9805,7960),(9809,7961),(9814,7962),(9815,7964),(9816,7965),(9817,7966),(9818,7967),(9819,7968),(9824,7969),(9826,7971),(9828,7975),(9830,7976),(9831,7977),(9833,7978),(9834,7979),(9835,7980),(9836,7981),(9838,7984),(9841,7985),(9842,7986),(9843,7987),(9844,7988),(9845,7989),(9847,7991),(9848,7994),(9849,7996),(9850,7997),(9851,7998),(9852,7999),(9853,8000),(9855,8001),(9858,8002),(9859,8003),(9860,8004),(9861,8005),(9862,8006),(9863,8007),(9864,8008),(9865,8009),(9866,8010),(9868,8012),(9869,8014),(9871,8016),(9872,8017),(9873,8018),(9874,8019),(9875,8020),(9876,8021),(9878,8023),(9879,8025),(9880,8027),(9881,8028),(9882,8029),(9883,8030),(9884,8031),(9886,8032),(9889,8033),(9890,8034),(9891,8035),(9892,8036),(9893,8037),(9894,8038),(9895,8039),(9896,8040),(9897,8041),(9898,8042),(9899,8043),(9900,8044),(9901,8045),(9902,8046),(9903,8047),(9904,8048),(9907,8049),(9908,8050),(9912,8052),(9914,8056),(9915,8057),(9916,8058),(9918,8061),(9919,8062),(9920,8064),(9921,8065),(9924,8066),(9925,8068),(9927,8069),(9931,8072),(9933,8073),(9934,8074),(9935,8075),(9936,8076),(9937,8077),(9938,8078),(9939,8079),(9942,8080),(9943,8081),(9946,8082),(9949,8083),(9950,8084),(9952,8086),(9953,8087),(9954,8088),(9955,8089),(9956,8091),(9957,8092),(9958,8093),(9959,8094),(9961,8097),(9962,8098),(9964,8099),(9966,8100),(9967,8101),(9968,8102),(9969,8103),(9970,8104),(9972,8105),(9974,8106),(9976,8107),(9977,8109),(9979,8112),(9980,8113),(9981,8114),(9982,8115),(9983,8116),(9984,8117),(9986,8118),(9988,8119),(9989,8121),(9990,8123),(9992,8124),(9993,8125),(9994,8126),(9995,8127),(9996,8128),(9998,8129),(10000,8130),(10002,8131),(10004,8132),(10005,8134),(10007,8137),(10008,8138),(10009,8139),(10010,8140),(10011,8141),(10012,8142),(10013,8143),(10014,8144),(10015,8145),(10016,8146),(10018,8147),(10019,8148),(10020,8149),(10021,8151),(10022,8152),(10023,8153),(10024,8155),(10025,8156),(10026,8157),(10027,8158),(10029,8159),(10030,8160),(10031,8161),(10033,8164),(10034,8165),(10035,8166),(10036,8168),(10037,8169),(10038,8171),(10040,8174),(10041,8175),(10042,8176),(10043,8177),(10044,8178),(10045,8179),(10046,8180),(10047,8181),(10053,8182),(10059,8183),(10063,8184),(10064,8185),(10065,8186),(10066,8187),(10067,8188),(10068,8190),(10069,8191),(10070,8192),(10071,8194),(10072,8195),(10073,8196),(10074,8197),(10075,8198),(10076,8200),(10077,8201),(10078,8202),(10079,8203),(10080,8204),(10081,8205),(10082,8206),(10085,8207),(10088,8208),(10089,8210),(10091,8212),(10092,8214),(10095,8216),(10096,8218),(10098,8221),(10099,8222),(10101,8223),(10102,8224),(10103,8225),(10104,8226),(10106,8227),(10108,8228),(10110,8232),(10111,8233),(10112,8234),(10113,8235),(10114,8236),(10115,8237),(10117,8238),(10119,8239),(10120,8241),(10121,8243),(10124,8244),(10125,8245),(10128,8246),(10131,8247),(10132,8249),(10133,8250),(10136,8251),(10137,8253),(10138,8254),(10140,8255),(10143,8256),(10145,8257),(10146,8259),(10148,8260),(10151,8263),(10153,8264),(10154,8265),(10155,8266),(10156,8267),(10157,8268),(10158,8269),(10161,8271),(10162,8272),(10163,8273),(10164,8274),(10165,8275),(10167,8276),(10169,8281),(10171,8282),(10172,8283),(10173,8284),(10176,8285),(10179,8286),(10180,8288),(10181,8289),(10182,8290),(10183,8291),(10184,8292),(10185,8293),(10186,8294),(10187,8295),(10188,8296),(10189,8297),(10190,8298),(10192,8299),(10193,8300),(10194,8301),(10195,8302),(10196,8303),(10197,8304),(10198,8305),(10199,8306),(10200,8307),(10201,8308),(10202,8309),(10203,8310),(10204,8311),(10205,8312),(10206,8313),(10207,8314),(10208,8315),(10209,8316),(10210,8317),(10212,8318),(10213,8319),(10214,8320),(10215,8321),(10217,8323),(10218,8324),(10220,8325),(10221,8326),(10222,8327),(10223,8328),(10224,8331),(10225,8334),(10226,8335),(10227,8336),(10228,8337),(10229,8338),(10230,8339),(10231,8340),(10232,8341),(10233,8342),(10234,8343),(10235,8344),(10237,8345),(10238,8346),(10239,8347),(10241,8348),(10242,8349),(10243,8350),(10244,8351),(10245,8352),(10246,8353),(10247,8354),(10248,8355),(10249,8356),(10250,8359),(10251,8360),(10252,8361),(10253,8362),(10254,8363),(10255,8364),(10256,8367),(10257,8368),(10258,8369),(10259,8370),(10260,8371),(10263,8372),(10264,8373),(10265,8374),(10266,8375),(10267,8376),(10270,8378),(10272,8380),(10274,8381),(10275,8382),(10279,8383),(10282,8384),(10283,8385),(10286,8386),(10291,8387),(10292,8389),(10296,8390),(10300,8391),(10304,8392),(10307,8393),(10308,8394),(10311,8395),(10316,8396),(10317,8398),(10321,8399),(10322,8400),(10323,8401),(10324,8402),(10328,8403),(10329,8404),(10330,8405),(10332,8406),(10333,8407),(10334,8408),(10338,8409),(10339,8410),(10340,8411),(10344,8412),(10348,8413),(10353,8414),(10355,8415),(10356,8417),(10360,8418),(10361,8419),(10362,8420),(10364,8421),(10366,8422),(10367,8423),(10369,8424),(10371,8427),(10372,8428),(10374,8429),(10375,8430),(10376,8431),(10377,8432),(10378,8433),(10379,8434),(10380,8435),(10383,8436),(10385,8438),(10388,8439),(10389,8440),(10390,8441),(10393,8442),(10394,8444),(10396,8445),(10397,8446),(10399,8447),(10400,8448),(10401,8449),(10402,8450),(10403,8451),(10404,8452),(10405,8453),(10406,8454),(10407,8455),(10408,8456),(10409,8457),(10410,8459),(10411,8461),(10412,8462),(10413,8463),(10414,8464),(10415,8465),(10416,8466),(10418,8468),(10419,8471),(10420,8472),(10421,8473),(10422,8474),(10423,8475),(10424,8476),(10425,8477),(10426,8478),(10427,8480),(10428,8483),(10429,8484),(10430,8485),(10432,8487),(10433,8488),(10434,8489),(10435,8490),(10438,8491),(10439,8493),(10440,8496),(10441,8497),(10442,8498),(10443,8499),(10444,8500),(10445,8501),(10447,8502),(10449,8503),(10450,8505),(10451,8507),(10452,8508),(10453,8509),(10454,8510),(10455,8511),(10456,8512),(10460,8513),(10461,8514),(10463,8515),(10464,8516),(10465,8517),(10469,8518),(10470,8519),(10471,8520),(10475,8521),(10476,8522),(10477,8523),(10479,8524),(10480,8526),(10481,8527),(10482,8528),(10483,8529),(10484,8530),(10485,8531),(10486,8532),(10487,8533),(10488,8534),(10489,8535),(10490,8536),(10491,8537),(10492,8538),(10495,8539),(10497,8541),(10498,8542),(10500,8543),(10501,8544),(10502,8545),(10503,8546),(10504,8547),(10505,8548),(10506,8549),(10507,8550),(10508,8551),(10509,8552),(10510,8553),(10511,8554),(10512,8555),(10513,8556),(10516,8557),(10519,8559),(10521,8561),(10522,8562),(10524,8563),(10525,8564),(10526,8565),(10527,8566),(10528,8567),(10529,8568),(10530,8569),(10531,8571),(10532,8572),(10533,8573),(10534,8574),(10535,8575),(10536,8576),(10537,8577),(10539,8579),(10540,8580),(10541,8581),(10542,8582),(10543,8583),(10544,8584),(10547,8585),(10550,8587),(10552,8589),(10553,8590),(10555,8591),(10556,8592),(10557,8593),(10558,8594),(10559,8595),(10560,8596),(10561,8597),(10562,8598),(10563,8600),(10564,8601),(10565,8602),(10566,8603),(10567,8606),(10568,8607),(10569,8608),(10570,8609),(10571,8610),(10572,8611),(10573,8612),(10576,8614),(10577,8615),(10579,8616),(10582,8617),(10583,8618),(10584,8619),(10585,8620),(10586,8621),(10587,8623),(10590,8624),(10591,8625),(10594,8626),(10595,8627),(10598,8629),(10599,8630),(10604,8631),(10609,8633),(10611,8636),(10612,8637),(10613,8638),(10614,8640),(10615,8642),(10616,8643),(10617,8646),(10618,8647),(10619,8648),(10620,8649),(10621,8650),(10622,8651),(10623,8652),(10624,8653),(10625,8654),(10626,8655),(10627,8656),(10628,8657),(10629,8658),(10630,8659),(10631,8660),(10632,8661),(10633,8662),(10637,8663),(10638,8664),(10641,8665),(10642,8666),(10644,8667),(10645,8668),(10646,8669),(10647,8670),(10651,8671),(10652,8672),(10654,8673),(10655,8674),(10656,8675),(10657,8676),(10658,8677),(10659,8678),(10660,8679),(10661,8680),(10662,8681),(10663,8682),(10664,8685),(10665,8686),(10666,8687),(10667,8688),(10668,8691),(10669,8692),(10670,8693),(10671,8694),(10672,8695),(10673,8696),(10674,8697),(10675,8698),(10676,8699),(10677,8700),(10678,8701),(10679,8702),(10682,8703),(10684,8704),(10685,8705),(10686,8706),(10687,8707),(10688,8710),(10689,8711),(10690,8712),(10691,8713),(10692,8714),(10693,8715),(10694,8716),(10695,8717),(10696,8718),(10697,8719),(10698,8720),(10699,8721),(10702,8722),(10703,8723),(10704,8725),(10705,8726),(10706,8727),(10707,8728),(10708,8730),(10709,8731),(10710,8732),(10711,8733),(10712,8735),(10713,8736),(10714,8737),(10715,8738),(10716,8739),(10717,8740),(10718,8741),(10719,8742),(10720,8743),(10723,8744),(10725,8745),(10726,8747),(10727,8748),(10728,8750),(10729,8752),(10730,8753),(10731,8754),(10732,8755),(10733,8756),(10734,8757),(10737,8758),(10738,8759),(10739,8760),(10740,8761),(10741,8763),(10742,8765),(10743,8766),(10744,8768),(10748,8769),(10753,8770),(10755,8771),(10756,8773),(10757,8775),(10758,8776),(10759,8777),(10760,8778),(10761,8779),(10762,8780),(10766,8781),(10767,8782),(10768,8783),(10769,8786),(10770,8787),(10773,8788),(10776,8789),(10779,8791),(10780,8794),(10781,8795),(10782,8796),(10786,8797),(10787,8798),(10788,8799),(10792,8801),(10793,8802),(10795,8803),(10796,8804),(10797,8805),(10798,8806),(10799,8807),(10800,8808),(10801,8809),(10802,8810),(10803,8811),(10804,8812),(10805,8813),(10806,8814),(10807,8815),(10808,8816),(10811,8817),(10813,8819),(10814,8820),(10815,8821),(10816,8824),(10817,8825),(10818,8826),(10819,8828),(10820,8829),(10821,8830),(10822,8831),(10823,8832),(10824,8833),(10829,8834),(10831,8835),(10832,8837),(10833,8838),(10835,8840),(10836,8841),(10840,8842),(10842,8843),(10843,8844),(10844,8845),(10845,8846),(10846,8847),(10847,8848),(10848,8849),(10853,8850),(10856,8851),(10857,8853),(10859,8855),(10860,8856),(10861,8857),(10862,8858),(10863,8859),(10864,8860),(10865,8861),(10870,8862),(10871,8863),(10873,8864),(10874,8865),(10875,8867),(10876,8869),(10878,8873),(10879,8874),(10883,8875),(10885,8876),(10886,8877),(10890,8879),(10891,8880),(10892,8881),(10893,8882),(10895,8883),(10896,8884),(10897,8886),(10898,8889),(10899,8890),(10900,8891),(10901,8892),(10902,8893),(10906,8894),(10907,8895),(10910,8896),(10911,8897),(10914,8898),(10917,8899),(10918,8901),(10919,8902),(10920,8904),(10921,8905),(10923,8906),(10924,8907),(10925,8908),(10926,8909),(10929,8910),(10930,8911),(10934,8913),(10935,8915),(10936,8918),(10937,8919),(10938,8920),(10939,8921),(10940,8922),(10941,8923),(10942,8924),(10943,8925),(10944,8928),(10945,8929),(10946,8930),(10947,8931),(10948,8932),(10949,8933),(10951,8934),(10952,8937),(10953,8938),(10954,8939),(10955,8940),(10956,8941),(10957,8942),(10958,8943),(10963,8945),(10965,8947),(10966,8950),(10967,8951),(10969,8955),(10970,8956),(10971,8957),(10972,8958),(10973,8959),(10974,8960),(10975,8961),(10976,8962),(10978,8963),(10979,8965),(10980,8966),(10981,8967),(10982,8968),(10983,8969),(10985,8971),(10986,8973),(10987,8975),(10988,8977),(10991,8980),(10995,8981),(10996,8982),(10999,8983),(11000,8984),(11001,8985),(11002,8987),(11003,8988),(11004,8989),(11005,8990),(11006,8991),(11008,8992),(11010,8993),(11012,8994),(11013,8996),(11014,8997),(11015,8998),(11016,8999),(11017,9000),(11018,9001),(11019,9002),(11020,9004),(11021,9005),(11023,9007),(11024,9008),(11025,9009),(11026,9010),(11027,9011),(11028,9013),(11029,9014),(11030,9015),(11031,9016),(11036,9017),(11037,9018),(11038,9019),(11039,9020),(11045,9021),(11047,9022),(11048,9023),(11049,9024),(11051,9026),(11053,9027),(11054,9028),(11055,9031),(11056,9032),(11057,9033),(11058,9034),(11059,9035),(11060,9036),(11061,9037),(11062,9038),(11063,9039),(11064,9040),(11065,9041),(11066,9042),(11067,9043),(11068,9044),(11069,9045),(11070,9046),(11071,9047),(11072,9048),(11073,9049),(11074,9051),(11079,9052),(11080,9053),(11081,9054),(11082,9055),(11088,9056),(11091,9057),(11092,9058),(11093,9059),(11094,9060),(11095,9062),(11096,9063),(11097,9064),(11098,9065),(11099,9066),(11100,9067),(11102,9068),(11103,9069),(11105,9070),(11106,9072),(11107,9073),(11108,9074),(11109,9075),(11110,9076),(11111,9077),(11112,9078),(11113,9079),(11114,9080),(11115,9082),(11116,9083),(11117,9084),(11118,9085),(11119,9086),(11120,9088),(11121,9089),(11122,9090),(11123,9091),(11124,9092),(11125,9093),(11126,9095),(11129,9096),(11130,9099),(11131,9102),(11132,9103),(11133,9104),(11134,9105),(11135,9106),(11136,9107),(11137,9108),(11138,9109),(11139,9110),(11144,9111),(11145,9112),(11146,9113),(11147,9114),(11153,9115),(11155,9116),(11156,9117),(11157,9118),(11159,9120),(11161,9121),(11162,9122),(11163,9124),(11164,9125),(11165,9126),(11166,9127),(11167,9128),(11168,9129),(11170,9130),(11171,9131),(11173,9132),(11174,9134),(11175,9135),(11176,9136),(11177,9137),(11178,9138),(11179,9139),(11180,9140),(11181,9141),(11182,9143),(11183,9144),(11184,9145),(11185,9146),(11186,9147),(11187,9148),(11188,9149),(11189,9150),(11190,9151),(11191,9153),(11192,9155),(11195,9156),(11196,9158),(11197,9162),(11198,9163),(11199,9164),(11200,9165),(11201,9166),(11202,9167),(11203,9168),(11204,9169),(11205,9170),(11206,9171),(11207,9172),(11208,9173),(11209,9174),(11210,9175),(11213,9176),(11215,9178),(11216,9180),(11217,9181),(11218,9182),(11219,9183),(11220,9184),(11221,9185),(11223,9186),(11224,9187),(11225,9188),(11230,9189),(11232,9190),(11233,9191),(11234,9192),(11235,9193),(11236,9194),(11237,9195),(11238,9196),(11239,9197),(11240,9198),(11243,9199),(11246,9200),(11251,9202),(11253,9205),(11256,9206),(11257,9207),(11258,9208),(11261,9209),(11262,9210),(11263,9211),(11265,9212),(11266,9214),(11268,9215),(11269,9216),(11270,9217),(11271,9218),(11272,9219),(11273,9220),(11274,9221),(11275,9222),(11276,9223),(11277,9224),(11278,9225),(11279,9226),(11280,9227),(11281,9228),(11282,9229),(11283,9230),(11284,9232),(11285,9233),(11288,9234),(11292,9235),(11294,9236),(11297,9237),(11298,9238),(11299,9239),(11300,9240),(11301,9241),(11302,9242),(11307,9243),(11313,9244),(11314,9245),(11319,9247),(11321,9251),(11324,9252),(11325,9254),(11326,9255),(11327,9258),(11328,9259),(11329,9260),(11330,9261),(11331,9262),(11333,9263),(11335,9264),(11336,9265),(11337,9266),(11338,9267),(11339,9268),(11340,9269),(11341,9270),(11344,9271),(11347,9272),(11348,9273),(11349,9274),(11350,9275),(11353,9276),(11356,9278),(11357,9279),(11358,9280),(11359,9281),(11362,9282),(11363,9284),(11364,9286),(11365,9287),(11366,9288),(11368,9289),(11369,9291),(11370,9292),(11371,9293),(11372,9295),(11373,9296),(11374,9297),(11375,9298),(11380,9299),(11381,9300),(11382,9301),(11384,9302),(11385,9304),(11386,9305),(11387,9306),(11388,9307),(11389,9308),(11390,9309),(11391,9310),(11392,9311),(11393,9312),(11394,9313),(11395,9314),(11396,9315),(11397,9317),(11398,9318),(11399,9319),(11400,9320),(11401,9321),(11402,9322),(11403,9323),(11404,9324),(11405,9326),(11406,9327),(11407,9328),(11408,9329),(11409,9330),(11410,9331),(11411,9332),(11412,9333),(11413,9334),(11414,9335),(11415,9337),(11416,9338),(11417,9339),(11418,9340),(11419,9341),(11420,9342),(11421,9343),(11422,9345),(11423,9346),(11424,9347),(11425,9348),(11426,9349),(11427,9352),(11428,9353),(11429,9354),(11430,9355),(11432,9357),(11436,9359),(11437,9360),(11438,9361),(11439,9362),(11440,9363),(11441,9364),(11442,9365),(11443,9366),(11444,9367),(11446,9368),(11447,9369),(11448,9370),(11449,9371),(11450,9372),(11451,9373),(11452,9375),(11454,9376),(11455,9377),(11456,9378),(11457,9379),(11458,9380),(11462,9381),(11466,9382),(11467,9383),(11469,9384),(11470,9386),(11471,9387),(11472,9388),(11473,9389),(11474,9390),(11475,9391),(11476,9392),(11477,9393),(11478,9394),(11479,9395),(11480,9396),(11481,9397),(11482,9398),(11483,9399),(11484,9400),(11485,9401),(11487,9403),(11488,9404),(11489,9405),(11490,9406),(11491,9407),(11492,9408),(11493,9409),(11494,9410),(11495,9412),(11496,9414),(11497,9416),(11498,9417),(11499,9418),(11500,9419),(11501,9420),(11502,9421),(11503,9422),(11504,9423),(11505,9424),(11506,9425),(11507,9426),(11508,9427),(11509,9428),(11510,9429),(11513,9431),(11515,9434),(11516,9437),(11517,9438),(11518,9439),(11519,9440),(11520,9441),(11521,9442),(11525,9443),(11526,9444),(11527,9445),(11528,9446),(11529,9447),(11530,9448),(11531,9450),(11532,9451),(11533,9452),(11536,9453),(11539,9455),(11540,9456),(11541,9457),(11542,9458),(11544,9459),(11545,9460),(11549,9461),(11553,9462),(11554,9464),(11555,9465),(11556,9466),(11557,9467),(11558,9468),(11561,9469),(11562,9470),(11563,9472),(11565,9473),(11567,9476),(11568,9477),(11569,9478),(11570,9479),(11571,9480),(11572,9481),(11573,9482),(11578,9483),(11579,9484),(11580,9485),(11586,9486),(11588,9487),(11589,9488),(11590,9489),(11592,9491),(11594,9492),(11595,9493),(11596,9496),(11597,9497),(11598,9498),(11599,9499),(11600,9500),(11601,9501),(11602,9502),(11603,9503),(11606,9504),(11609,9505),(11614,9507),(11615,9509),(11618,9510),(11619,9512),(11620,9513),(11621,9514),(11622,9515),(11623,9516),(11624,9517),(11625,9518),(11629,9519),(11630,9520),(11631,9521),(11633,9523),(11634,9524),(11635,9525),(11636,9526),(11637,9527),(11638,9528),(11639,9529),(11640,9530),(11641,9531),(11642,9532),(11643,9533),(11644,9534),(11645,9535),(11647,9536),(11648,9537),(11649,9538),(11651,9539),(11652,9540),(11653,9541),(11654,9542),(11655,9544),(11656,9545),(11657,9546),(11658,9548),(11659,9549),(11660,9550),(11663,9551),(11667,9552),(11669,9553),(11670,9554),(11671,9555),(11672,9556),(11673,9557),(11674,9558),(11675,9559),(11676,9560),(11677,9561),(11678,9562),(11679,9563),(11681,9564),(11684,9565),(11685,9566),(11687,9567),(11688,9568),(11690,9570),(11691,9573),(11692,9574),(11693,9575),(11694,9576),(11696,9577),(11698,9579),(11699,9580),(11700,9581),(11701,9582),(11704,9583),(11705,9586),(11707,9587),(11708,9588),(11709,9589),(11710,9590),(11711,9591),(11712,9592),(11713,9593),(11714,9594),(11715,9595),(11718,9596),(11719,9597),(11720,9598),(11721,9599),(11722,9600),(11723,9601),(11724,9602),(11725,9603),(11726,9604),(11727,9605),(11728,9606),(11729,9607),(11731,9609),(11732,9610),(11733,9611),(11734,9612),(11735,9613),(11736,9614),(11737,9615),(11738,9616),(11739,9617),(11740,9618),(11741,9619),(11742,9620),(11743,9621),(11744,9622),(11745,9623),(11746,9625),(11747,9626),(11750,9627),(11751,9628),(11752,9629),(11753,9630),(11754,9631),(11755,9632),(11756,9633),(11757,9634),(11758,9635),(11759,9636),(11760,9637),(11761,9638),(11762,9639),(11763,9640),(11764,9641),(11765,9642),(11769,9644),(11772,9645),(11773,9646),(11775,9648),(11776,9649),(11777,9650),(11778,9651),(11782,9652),(11783,9653),(11785,9654),(11787,9655),(11788,9657),(11789,9658),(11790,9659),(11791,9660),(11792,9661),(11796,9662),(11798,9664),(11799,9667),(11800,9668),(11803,9669),(11804,9670),(11806,9672),(11807,9674),(11810,9676),(11811,9677),(11812,9678),(11813,9679),(11814,9680),(11816,9682),(11817,9683),(11818,9685),(11819,9689),(11822,9690),(11823,9692),(11827,9697),(11828,9698),(11829,9699),(11830,9700),(11831,9701),(11832,9702),(11833,9703),(11834,9704),(11835,9705),(11836,9706),(11837,9707),(11838,9708),(11839,9709),(11840,9710),(11841,9711),(11842,9712),(11843,9713),(11844,9714),(11845,9715),(11846,9716),(11847,9717),(11848,9719),(11849,9720),(11850,9722),(11851,9723),(11852,9725),(11853,9726),(11854,9727),(11856,9729),(11857,9732),(11858,9733),(11859,9734),(11860,9735),(11861,9736),(11862,9737),(11863,9738),(11864,9739),(11865,9740),(11866,9741),(11867,9742),(11868,9743),(11869,9744),(11870,9745),(11871,9746),(11872,9747),(11873,9749),(11874,9750),(11875,9751),(11876,9752),(11877,9754),(11878,9755),(11879,9756),(11880,9757),(11882,9759),(11883,9760),(11884,9761),(11885,9762),(11886,9765),(11887,9766),(11888,9767),(11889,9768),(11890,9771),(11891,9772),(11892,9773),(11893,9774),(11894,9775),(11895,9776),(11896,9777),(11897,9778),(11898,9779),(11899,9780),(11900,9781),(11901,9782),(11902,9783),(11903,9785),(11904,9787),(11905,9788),(11906,9789),(11907,9790),(11908,9791),(11909,9792),(11910,9793),(11911,9794),(11912,9795),(11913,9797),(11914,9798),(11915,9800),(11916,9801),(11917,9803),(11918,9804),(11919,9805),(11920,9806),(11921,9808),(11922,9809),(11923,9810),(11924,9811),(11925,9812),(11926,9813),(11927,9814),(11928,9815),(11929,9816),(11930,9818),(11931,9819),(11932,9820),(11933,9821),(11934,9822),(11935,9823),(11936,9824),(11937,9825),(11938,9826),(11939,9827),(11940,9828),(11941,9829),(11942,9830),(11943,9831),(11944,9832),(11945,9833),(11946,9834),(11947,9835),(11948,9836),(11949,9837),(11950,9838),(11951,9839),(11952,9840),(11953,9841),(11954,9842),(11955,9843),(11956,9844),(11957,9845),(11958,9846),(11959,9847),(11960,9849),(11961,9850),(11962,9851),(11963,9852),(11964,9853),(11965,9855),(11966,9856),(11967,9857),(11968,9858),(11969,9859),(11970,9861),(11971,9862),(11972,9863),(11973,9864),(11974,9866),(11975,9867),(11976,9869),(11977,9870),(11978,9871),(11979,9872),(11980,9874),(11981,9876),(11982,9877),(11983,9879),(11984,9880),(11985,9882),(11986,9883),(11987,9884),(11988,9885),(11989,9887),(11990,9888),(11991,9889),(11992,9891),(11993,9892),(11994,9893),(11995,9894),(11996,9896),(11997,9897),(11998,9898),(11999,9900),(12000,9901),(12001,9902),(12002,9903),(12003,9905),(12004,9906),(12005,9907),(12006,9909),(12007,9910),(12008,9911),(12009,9912),(12010,9914),(12011,9915),(12012,9916),(12013,9918),(12014,9919),(12015,9920),(12016,9921),(12017,9923),(12018,9924),(12019,9925),(12020,9927),(12021,9928),(12022,9929),(12023,9930),(12024,9932),(12025,9933),(12026,9934),(12027,9936),(12028,9937),(12029,9938),(12030,9939),(12031,9941),(12032,9942),(12033,9943),(12034,9945),(12035,9946),(12036,9947),(12037,9948),(12038,9950),(12039,9951),(12040,9952),(12041,9954),(12042,9955),(12043,9957),(12044,9958),(12045,9959),(12046,9960),(12047,9962),(12048,9963),(12049,9964),(12050,9965),(12051,9966),(12052,9967),(12053,9968),(12054,9970),(12055,9971),(12056,9973),(12057,9974),(12058,9975),(12059,9976),(12060,9977),(12061,9978),(12062,9979),(12063,9980),(12064,9981),(12065,9982),(12066,9983),(12067,9984),(12068,9985),(12069,9986),(12070,9987),(12071,9988),(12072,9989),(12073,9990),(12074,9991),(12075,9992),(12076,9994),(12077,9995),(12078,9996),(12079,9997),(12080,9998),(12081,9999),(12082,10000),(12083,10001),(12084,10002),(12086,10004),(12087,10005),(12088,10007),(12089,10008),(12090,10010),(12091,10011),(12092,10014),(12093,10015),(12094,10016),(12095,10017),(12096,10018),(12097,10019),(12098,10020),(12099,10021),(12100,10022),(12101,10023),(12102,10025),(12103,10026),(12104,10027),(12105,10028),(12106,10029),(12107,10030),(12108,10031),(12109,10032),(12110,10034),(12111,10035),(12112,10036),(12113,10037),(12114,10038),(12115,10039),(12116,10040),(12117,10041),(12118,10043),(12119,10044),(12120,10045),(12121,10046),(12122,10047),(12123,10048),(12124,10050),(12125,10051),(12126,10052),(12127,10053),(12128,10054),(12129,10055),(12130,10056),(12131,10057),(12132,10058),(12133,10059),(12134,10060),(12135,10061),(12136,10062),(12137,10063),(12138,10065),(12139,10066),(12140,10067),(12141,10068),(12142,10069),(12143,10070),(12144,10071),(12145,10072),(12146,10073),(12147,10074),(12148,10075),(12149,10077),(12150,10078),(12151,10079),(12152,10080),(12153,10081),(12154,10082),(12155,10083),(12156,10084),(12157,10085),(12158,10086),(12159,10088),(12160,10089),(12161,10090),(12162,10092),(12163,10093),(12164,10095),(12165,10096),(12166,10097),(12167,10099),(12168,10100),(12169,10101),(12170,10102),(12171,10103),(12172,10104),(12173,10105),(12174,10106),(12175,10107),(12176,10108),(12177,10109),(12178,10110),(12179,10111),(12180,10112),(12181,10113),(12182,10114),(12183,10116),(12184,10117),(12185,10118),(12186,10119),(12187,10120),(12188,10121),(12189,10123),(12190,10124),(12191,10125),(12192,10126),(12193,10127),(12194,10128),(12195,10129),(12196,10130),(12197,10131),(12198,10133),(12199,10134),(12200,10135),(12201,10136),(12202,10137),(12203,10138),(12204,10139),(12205,10140),(12206,10141),(12207,10142),(12208,10143),(12209,10144),(12210,10145),(12211,10146),(12212,10147),(12213,10148),(12214,10149),(12215,10150),(12216,10151),(12217,10152),(12218,10153),(12219,10154),(12220,10155),(12221,10156),(12222,10157),(12223,10158),(12224,10159),(12225,10160),(12226,10161),(12227,10162),(12228,10163),(12229,10164),(12230,10165),(12231,10166),(12232,10167),(12233,10168),(12234,10169),(12235,10170),(12236,10171),(12237,10172),(12238,10173),(12239,10174),(12240,10176),(12241,10177),(12242,10178),(12243,10179),(12244,10180),(12245,10181),(12246,10183),(12247,10184),(12248,10185),(12249,10186),(12250,10187),(12251,10188),(12252,10189),(12253,10190),(12254,10191),(12255,10192),(12256,10194),(12257,10195),(12258,10196),(12259,10197),(12260,10198),(12261,10200),(12262,10202),(12263,10203),(12264,10204),(12265,10205),(12266,10206),(12267,10207),(12268,10209),(12269,10210),(12270,10211),(12271,10212),(12272,10213),(12273,10214),(12274,10215),(12275,10216),(12276,10217),(12277,10218),(12278,10219),(12279,10220),(12280,10221),(12281,10222),(12282,10223),(12283,10224),(12284,10225),(12285,10226),(12286,10227),(12287,10228),(12288,10229),(12289,10230),(12290,10231),(12291,10232),(12292,10233),(12293,10234),(12294,10235),(12295,10236),(12296,10237),(12297,10238),(12298,10239),(12299,10240),(12300,10241),(12301,10242),(12302,10243),(12303,10244),(12304,10245),(12305,10246),(12306,10247),(12307,10248),(12308,10249),(12309,10250),(12310,10251),(12311,10252),(12312,10253),(12313,10254),(12314,10255),(12315,10256),(12316,10257),(12317,10258),(12318,10259),(12319,10260),(12320,10261),(12321,10262),(12323,10264),(12324,10265),(12326,10272),(12328,10273),(12330,10274),(12331,10275),(12332,10276),(12335,10277),(12336,10278),(12337,10279),(12338,10280),(12339,10281),(12342,10283),(12343,10285),(12345,10288),(12346,10289),(12348,10290),(12350,10291),(12352,10294),(12353,10295),(12354,10296),(12356,10297),(12357,10298),(12358,10299),(12359,10300),(12362,10301),(12363,10302),(12364,10303),(12366,10304),(12368,10305),(12369,10306),(12370,10307),(12371,10308),(12374,10309),(12375,10311),(12377,10314),(12378,10316),(12380,10319),(12381,10320),(12382,10321),(12383,10322),(12384,10323),(12387,10324),(12388,10325),(12390,10329),(12392,10330),(12393,10331),(12396,10332),(12397,10333),(12398,10334),(12399,10335),(12402,10337),(12404,10339),(12405,10341),(12406,10342),(12407,10343),(12408,10344),(12409,10345),(12410,10346),(12411,10347),(12412,10348),(12413,10349),(12414,10350),(12415,10352),(12416,10355),(12420,10358),(12421,10359),(12422,10360),(12423,10361),(12424,10362),(12425,10363),(12426,10364),(12427,10365),(12428,10366),(12429,10367),(12430,10368),(12431,10369),(12432,10370),(12433,10371),(12434,10372),(12435,10373),(12436,10374),(12437,10375),(12438,10376),(12439,10377),(12440,10378),(12441,10379),(12442,10380),(12443,10381),(12444,10382),(12445,10383),(12446,10384),(12447,10385),(12448,10386),(12449,10387),(12450,10388),(12451,10389),(12452,10390),(12453,10391),(12454,10392),(12455,10393),(12456,10394),(12457,10395),(12458,10396),(12459,10398),(12460,10399),(12461,10400),(12462,10401),(12463,10402),(12464,10403),(12465,10404),(12466,10406),(12468,10407),(12470,10408),(12472,10409),(12475,10410),(12478,10411),(12482,10412),(12484,10413),(12486,10414),(12488,10416),(12489,10417),(12492,10418),(12493,10419),(12494,10420),(12495,10421),(12496,10422),(12497,10423),(12498,10425),(12500,10426),(12502,10427),(12504,10428),(12506,10429),(12508,10430),(12510,10431),(12512,10432),(12514,10433),(12515,10434),(12516,10435),(12517,10437),(12518,10438),(12519,10440),(12520,10441),(12521,10443),(12523,10444),(12525,10445),(12527,10446),(12529,10447),(12531,10448),(12533,10449),(12535,10450),(12537,10451),(12539,10452),(12541,10453),(12543,10454),(12545,10455),(12547,10456),(12549,10457),(12551,10458),(12553,10459),(12555,10460),(12557,10461),(12559,10462),(12560,10463),(12561,10465),(12563,10466),(12565,10467),(12567,10468),(12568,10469),(12569,10471),(12570,10472),(12571,10473),(12573,10474),(12574,10476),(12576,10477),(12578,10478),(12580,10479),(12582,10480),(12584,10481),(12586,10482),(12587,10483),(12588,10485),(12590,10486),(12592,10487),(12594,10488),(12596,10491),(12598,10492),(12599,10493),(12600,10494),(12601,10495),(12602,10496),(12603,10497),(12604,10498),(12605,10499),(12606,10500),(12607,10501),(12608,10502),(12609,10503),(12610,10504),(12611,10506),(12612,10507),(12613,10508),(12614,10509),(12615,10510),(12616,10511),(12617,10512),(12618,10513),(12619,10514),(12620,10515),(12622,10516),(12623,10518),(12624,10519),(12625,10522),(12626,10523),(12627,10524),(12628,10525),(12629,10526),(12630,10527),(12631,10528),(12632,10529),(12633,10530),(12634,10531),(12635,10532),(12636,10533),(12637,10534),(12638,10535),(12639,10536),(12640,10537),(12641,10538),(12642,10539),(12643,10540),(12644,10541),(12645,10542),(12646,10543),(12647,10544),(12648,10545),(12649,10546),(12650,10547),(12651,10548),(12652,10549),(12653,10550),(12654,10551),(12655,10552),(12656,10553),(12658,10554),(12659,10555),(12660,10556),(12661,10557),(12662,10558),(12663,10559),(12664,10560),(12665,10561),(12671,10562),(12673,10563),(12674,10564),(12675,10565),(12676,10566),(12677,10567),(12678,10568),(12680,10569),(12684,10570),(12687,10571),(12691,10572),(12692,10573),(12696,10574),(12697,10576),(12698,10577),(12699,10578),(12701,10579),(12703,10580),(12706,10581),(12707,10582),(12708,10585),(12709,10586),(12710,10587),(12711,10588),(12712,10589),(12713,10590),(12714,10591),(12715,10592),(12716,10593),(12717,10594),(12718,10595),(12719,10596),(12721,10597),(12722,10598),(12723,10599),(12724,10600),(12725,10601),(12726,10602),(12727,10603),(12728,10604),(12729,10605),(12730,10606),(12731,10607),(12732,10608),(12733,10609),(12734,10610),(12735,10611),(12736,10612),(12737,10613),(12738,10614),(12739,10615),(12740,10616),(12741,10617),(12742,10618),(12743,10619),(12744,10620),(12746,10621),(12747,10622),(12748,10623),(12749,10624),(12750,10625),(12751,10626),(12752,10627),(12753,10628),(12754,10629),(12755,10630),(12756,10631),(12757,10632),(12758,10633),(12761,10634),(12762,10635),(12764,10636),(12765,10637),(12766,10638),(12767,10639),(12768,10640),(12769,10641),(12770,10642),(12771,10643),(12772,10644),(12773,10645),(12774,10646),(12775,10647),(12776,10648),(12777,10649),(12778,10650),(12779,10651),(12780,10652),(12781,10653),(12782,10654),(12783,10655),(12784,10656),(12785,10657),(12786,10658),(12787,10659),(12788,10660),(12789,10661),(12790,10662),(12791,10663),(12792,10664),(12793,10665),(12794,10666),(12795,10667),(12796,10668),(12797,10669),(12798,10670),(12799,10671),(12800,10672),(12801,10673),(12802,10674),(12803,10675),(12804,10676),(12805,10677),(12806,10678),(12807,10679),(12808,10680),(12809,10681),(12810,10682),(12811,10683),(12812,10684),(12813,10685),(12814,10686),(12815,10687),(12816,10688),(12817,10689),(12818,10690),(12819,10691),(12820,10692),(12821,10693),(12822,10694),(12823,10695),(12824,10696),(12825,10697),(12826,10698),(12827,10699),(12828,10700),(12829,10701),(12830,10702),(12831,10703),(12832,10704),(12833,10705),(12834,10706),(12835,10707),(12836,10708),(12837,10709),(12838,10710),(12839,10711),(12840,10712),(12841,10713),(12842,10714),(12843,10715),(12844,10716),(12845,10717),(12846,10718),(12847,10719),(12848,10720),(12849,10721),(12850,10722),(12851,10723),(12852,10724),(12853,10725),(12854,10726),(12855,10727),(12856,10728),(12857,10729),(12858,10730),(12859,10731),(12860,10732),(12861,10733),(12862,10734),(12863,10735),(12864,10736),(12865,10737),(12866,10740),(12867,10741),(12868,10742),(12869,10743),(12870,10745),(12871,10746),(12872,10747),(12873,10748),(12874,10749),(12875,10750),(12876,10751),(12877,10752),(12878,10753),(12881,10754),(12882,10755),(12883,10756),(12884,10757),(12887,10758),(12888,10759),(12889,10760),(12890,10761),(12891,10762),(12892,10763),(12893,10764),(12894,10765),(12895,10766),(12896,10767),(12897,10768),(12898,10769),(12899,10770),(12900,10771),(12901,10772),(12902,10773),(12903,10774),(12904,10775),(12905,10776),(12906,10777),(12907,10778),(12908,10779),(12909,10781),(12910,10782),(12911,10783),(12912,10785),(12913,10786),(12914,10787),(12915,10789),(12917,10791),(12918,10792),(12919,10794),(12920,10795),(12921,10796),(12922,10797),(12923,10798),(12924,10799),(12925,10800),(12926,10801),(12927,10802),(12928,10804),(12929,10805),(12930,10806),(12931,10808),(12932,10809),(12933,10810),(12934,10811),(12935,10813),(12936,10814),(12938,10815),(12939,10816),(12940,10817),(12941,10818),(12942,10819),(12944,10820),(12945,10821),(12947,10823),(12948,10824),(12949,10825),(12950,10826),(12951,10827),(12952,10828),(12954,10829),(12956,10830),(12957,10831),(12958,10832),(12959,10834),(12960,10835),(12961,10836),(12962,10837),(12963,10839),(12964,10840),(12965,10841),(12966,10842),(12967,10843),(12968,10844),(12969,10845),(12970,10846),(12972,10849),(12973,10850),(12974,10852),(12975,10853),(12977,10856),(12978,10857),(12980,10860),(12981,10862),(12982,10865),(12983,10866),(12984,10867),(12985,10868),(12986,10869),(12987,10871),(12988,10875),(12989,10876),(12990,10877),(12991,10878),(12993,10879),(12994,10880),(12995,10881),(12996,10882),(12998,10883),(12999,10884),(13000,10885),(13001,10886),(13003,10887),(13007,10889),(13010,10890),(13013,10891),(13015,10896),(13016,10897),(13017,10898),(13018,10899),(13019,10900),(13020,10901),(13021,10903),(13022,10904),(13023,10905),(13025,10906),(13028,10907),(13029,10909),(13031,10911),(13032,10912),(13033,10913),(13035,10914),(13038,10915),(13039,10918),(13040,10919),(13041,10920),(13042,10921),(13043,10924),(13044,10925),(13045,10926),(13046,10927),(13047,10928),(13048,10929),(13049,10930),(13050,10931),(13051,10932),(13052,10933),(13053,10934),(13054,10935),(13055,10936),(13056,10937),(13057,10938),(13063,10940),(13064,10941),(13066,10943),(13067,10944),(13068,10945),(13069,10946),(13070,10947),(13071,10949),(13072,10950),(13073,10951),(13074,10952),(13075,10954),(13076,10955),(13077,10957),(13078,10958),(13079,10959),(13080,10962),(13081,10963),(13082,10964),(13083,10965),(13084,10966),(13085,10967),(13086,10968),(13087,10969),(13088,10971),(13089,10974),(13090,10975),(13091,10976),(13092,10977),(13093,10978),(13096,10979),(13097,10981),(13098,10982),(13099,10983),(13100,10984),(13101,10988),(13102,10989),(13103,10990),(13104,10991),(13105,10992),(13106,10993),(13108,10995),(13109,10996),(13110,10998),(13111,10999),(13112,11000),(13113,11001),(13114,11002),(13115,11003),(13116,11004),(13117,11005),(13118,11006),(13119,11007),(13121,11008),(13124,11009),(13125,11011),(13126,11013),(13127,11014),(13128,11015),(13129,11016),(13131,11017),(13134,11018),(13135,11020),(13136,11022),(13137,11023),(13139,11025),(13140,11026),(13141,11027),(13143,11028),(13145,11030),(13146,11031),(13149,11032),(13150,11034),(13151,11035),(13154,11036),(13155,11037),(13158,11038),(13159,11039),(13161,11043),(13162,11044),(13163,11045),(13164,11046),(13165,11047),(13167,11048),(13168,11049),(13169,11051),(13170,11054),(13171,11055),(13172,11056),(13173,11057),(13174,11058),(13175,11059),(13176,11060),(13178,11061),(13181,11062),(13182,11064),(13183,11066),(13184,11067),(13185,11068),(13186,11069),(13188,11070),(13191,11071),(13192,11073),(13193,11075),(13194,11078),(13195,11079),(13196,11080),(13198,11081),(13199,11085),(13202,11086),(13209,11087),(13213,11088),(13222,11089),(13227,11090),(13231,11091),(13239,11092),(13250,11093),(13263,11094),(13265,11095),(13273,11096),(13276,11097),(13282,11098),(13286,11099),(13291,11100),(13295,11101),(13301,11102),(13306,11103),(13310,11104),(13324,11105),(13326,11106),(13331,11107),(13333,11108),(13337,11109),(13344,11110),(13349,11111),(13355,11112),(13357,11113)]
if __name__ == '__main__':
    _run_main(main, 2)
