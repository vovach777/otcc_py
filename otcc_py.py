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
opt_float_eval_double = 0
has_float = 0
has_fp = 0
f32_lit_off = 0
n_f32_lit = 0
f32_lit_cap = 0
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
    nb = _cast(_malloc(new_cap * 4, 380), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 382)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 391), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 393)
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
        if pool_eq_lit(start, 100, 111, 117, 98, 108, 101, 0, 0):
            return 148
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
        if pool_eq_lit(start, 102, 108, 111, 97, 116, 0, 0, 0):
            return 147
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
    elif t == 147:
        _fprintf(stderr, "'float'")
    elif t == 148:
        _fprintf(stderr, "'double'")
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
    if c == 97:
        return 7
    if c == 98:
        return 8
    if c == 102:
        return 12
    if c == 118:
        return 11
    if 1 if c >= 48 and c <= 55 else 0:
        v = c - 48
        k = 0
        while 1 if (1 if (1 if k < 2 and src_pos < src_len else 0) and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) >= 48 else 0) and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) <= 55 else 0:
            v = v * 8 + ((pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) - 48)
            src_pos += 1
            k += 1
        return v & 255
    if c == 120:
        _L1_v = 0
        while 1 if src_pos < src_len and is_hex(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) else 0:
            _L1_v = _L1_v * 16 + hex_val(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
            src_pos += 1
        return _L1_v & 255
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
    if_raw = _cast(_malloc(rcap * 4, 1743), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1794), _I32)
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
    _free(if_raw, 1815)
    _free(if_exp_buf, 1816)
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
                fname = _cast(_malloc(256, 1954), 'B')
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
                pbuf = _cast(_malloc(512, 1991), 'B')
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
                _free(pbuf, 2022)
                _free(fname, 2023)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 2032), _I32)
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
                _free(hbuf, 2058)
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
        if 1 if ch_cls[c & 255] == 2 or (1 if (1 if c == 46 and src_pos + 1 < src_len else 0) and ch_cls[((_ia3 := src_pos + 1), pool[_i0 if (_i0 := _ia3) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia3) >= 0 else _neg(src, _i0)])[-1] & 255] == 2 else 0) else 0:
            v = 0
            nstart = pool_len
            is_fp_lit = 0
            if c == 46:
                is_fp_lit = 1
            elif 0 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia4 := src_pos + 1), pool[_i0 if (_i0 := _ia4) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia4) >= 0 else _neg(src, _i0)])[-1] == 120 or ((_ia5 := src_pos + 1), pool[_i0 if (_i0 := _ia5) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia5) >= 0 else _neg(src, _i0)])[-1] == 88 else 0) else 0) else 1:
                sp = src_pos
                while 1 if sp < src_len and ch_cls[(pool[_i0 if (_i0 := sp) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := sp) >= 0 else _neg(src, _i0)]) & 255] == 2 else 0:
                    sp += 1
                if 1 if sp < src_len and (1 if (1 if (pool[_i0 if (_i0 := sp) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := sp) >= 0 else _neg(src, _i0)]) == 46 or (pool[_i0 if (_i0 := sp) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := sp) >= 0 else _neg(src, _i0)]) == 101 else 0) or (pool[_i0 if (_i0 := sp) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := sp) >= 0 else _neg(src, _i0)]) == 69 else 0) else 0:
                    is_fp_lit = 1
            if is_fp_lit:
                while 1 if src_pos < src_len and ch_cls[(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) & 255] == 2 else 0:
                    pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    src_pos += 1
                if 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 46 else 0:
                    pool_push(46)
                    src_pos += 1
                    while 1 if src_pos < src_len and ch_cls[(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) & 255] == 2 else 0:
                        pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                        src_pos += 1
                if 1 if src_pos < src_len and (1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 101 or (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 69 else 0) else 0:
                    pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    src_pos += 1
                    if 1 if src_pos < src_len and (1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 43 or (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 45 else 0) else 0:
                        pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                        src_pos += 1
                    while 1 if src_pos < src_len and ch_cls[(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) & 255] == 2 else 0:
                        pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                        src_pos += 1
                pool_push(0)
                is_f_suf = 0
                if src_pos < src_len:
                    fc = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                    if 1 if fc == 102 or fc == 70 else 0:
                        is_f_suf = 1
                        src_pos += 1
                    elif 1 if fc == 108 or fc == 76 else 0:
                        src_pos += 1
                tok = 4
                tok_num = 0
                tok_is_uns = is_f_suf
                tok_num_str = nstart
                return
            if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia6 := src_pos + 1), pool[_i0 if (_i0 := _ia6) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia6) >= 0 else _neg(src, _i0)])[-1] == 120 or ((_ia7 := src_pos + 1), pool[_i0 if (_i0 := _ia7) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia7) >= 0 else _neg(src, _i0)])[-1] == 88 else 0) else 0:
                pool_push(48)
                pool_push(120)
                src_pos += 2
                while 1 if src_pos < src_len and is_hex(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) else 0:
                    pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    if v < 134217728:
                        v = v * 16 + hex_val(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    src_pos += 1
            elif 1 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and ((_ia8 := src_pos + 1), pool[_i0 if (_i0 := _ia8) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia8) >= 0 else _neg(src, _i0)])[-1] >= 48 else 0) and ((_ia9 := src_pos + 1), pool[_i0 if (_i0 := _ia9) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia9) >= 0 else _neg(src, _i0)])[-1] <= 55 else 0:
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
                elif 1 if (1 if (1 if sc == 119 or sc == 87 else 0) and src_pos + 1 < src_len else 0) and (1 if ((_ia10 := src_pos + 1), pool[_i0 if (_i0 := _ia10) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia10) >= 0 else _neg(src, _i0)])[-1] == 98 or ((_ia11 := src_pos + 1), pool[_i0 if (_i0 := _ia11) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia11) >= 0 else _neg(src, _i0)])[-1] == 66 else 0) else 0:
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
            while 1:
                while 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) != 34 else 0:
                    ch = 0
                    if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 92:
                        if 1 if src_pos + 1 < src_len and ((_ia12 := src_pos + 1), pool[_i0 if (_i0 := _ia12) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia12) >= 0 else _neg(src, _i0)])[-1] == 10 else 0:
                            src_pos += 2
                            if in_sp == 0:
                                src_line += 1
                            continue
                        if 1 if (1 if src_pos + 2 < src_len and ((_ia13 := src_pos + 1), pool[_i0 if (_i0 := _ia13) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia13) >= 0 else _neg(src, _i0)])[-1] == 13 else 0) and ((_ia14 := src_pos + 2), pool[_i0 if (_i0 := _ia14) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia14) >= 0 else _neg(src, _i0)])[-1] == 10 else 0:
                            src_pos += 3
                            if in_sp == 0:
                                src_line += 1
                            continue
                        src_pos += 1
                        ch = parse_esc()
                    else:
                        ch = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                        if 1 if ch == 10 and in_sp == 0 else 0:
                            src_line += 1
                        src_pos += 1
                    str_push(ch)
                if 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 34 else 0:
                    src_pos += 1
                while 1:
                    while src_pos < src_len:
                        _L2_wc = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                        if ch_cls[_L2_wc & 255] != 1:
                            break
                        if 1 if _L2_wc == 10 and in_sp == 0 else 0:
                            src_line += 1
                        src_pos += 1
                    if 1 if src_pos >= src_len and in_sp > 0 else 0:
                        mac_busy[cur_mac if cur_mac >= 0 else _neg(mac_busy, cur_mac)] = 0
                        in_sp -= 1
                        cur_in_pool = in_is_pool[in_sp if in_sp >= 0 else _neg(in_is_pool, in_sp)]
                        src_pos = in_pos[in_sp if in_sp >= 0 else _neg(in_pos, in_sp)]
                        src_len = in_end[in_sp if in_sp >= 0 else _neg(in_end, in_sp)]
                        cur_mac = in_mac[in_sp if in_sp >= 0 else _neg(in_mac, in_sp)]
                        continue
                    if 1 if (1 if src_pos + 1 < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 47 else 0) and ((_ia15 := src_pos + 1), pool[_i0 if (_i0 := _ia15) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia15) >= 0 else _neg(src, _i0)])[-1] == 47 else 0:
                        while 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) != 10 else 0:
                            src_pos += 1
                        continue
                    if 1 if (1 if src_pos + 1 < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 47 else 0) and ((_ia16 := src_pos + 1), pool[_i0 if (_i0 := _ia16) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia16) >= 0 else _neg(src, _i0)])[-1] == 42 else 0:
                        src_pos += 2
                        while 1 if src_pos + 1 < src_len and (0 if (1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 42 and ((_ia17 := src_pos + 1), pool[_i0 if (_i0 := _ia17) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia17) >= 0 else _neg(src, _i0)])[-1] == 47 else 0) else 1) else 0:
                            if 1 if (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 10 and in_sp == 0 else 0:
                                src_line += 1
                            src_pos += 1
                        if src_pos + 1 < src_len:
                            src_pos += 2
                        continue
                    break
                if 1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) == 34 else 0:
                    src_pos += 1
                    continue
                break
            tok = 2
            return
        if ch_cls[c & 255] == 3:
            start = pool_len
            h = 0
            while src_pos < src_len:
                _L3_ch = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                if ch_cls[_L3_ch & 255] < 2:
                    break
                if pool_len >= pool_cap:
                    pool_cap = pool_cap * 2
                    pool = grow_i32(pool, pool_len, pool_cap)
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = _L3_ch
                h = h * 31 + _L3_ch & 4095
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
            c2 = ((_ia18 := src_pos + 1), pool[_i0 if (_i0 := _ia18) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia18) >= 0 else _neg(src, _i0)])[-1]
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
            c3 = ((_ia19 := src_pos + 2), pool[_i0 if (_i0 := _ia19) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia19) >= 0 else _neg(src, _i0)])[-1]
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
    if 1 if t == 147 or t == 148 else 0:
        return 1
    return 0

def is_type_start():
    if is_type_tok(tok):
        return 1
    if 1 if tok == 3 and find_td(tok_id) >= 0 else 0:
        return 1
    return 0

def bt_is_fp(bt):
    return 1 if (1 if bt == 8 or bt == 9 else 0) else 0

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
    if bt == 9:
        return 64
    return 32

def bt_size(bt):
    if bt == 8:
        return 4
    if bt == 9:
        return 8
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

def f32_intern(lit_off):
    global f32_lit_off, n_f32_lit, f32_lit_cap
    i = 0
    while i < n_f32_lit:
        if pool_eq(f32_lit_off[i], lit_off):
            return i
        i += 1
    if n_f32_lit >= f32_lit_cap:
        f32_lit_cap = f32_lit_cap * 2
        f32_lit_off = grow_i32(f32_lit_off, n_f32_lit, f32_lit_cap)
    idx = ((n_f32_lit := n_f32_lit + 1) - 1)
    f32_lit_off[idx if idx >= 0 else _neg(f32_lit_off, idx)] = lit_off
    return idx

def f32_intern_cstr(s):
    global pool_len
    start = pool_len
    i = 0
    while s[i] != 0:
        pool_push(s[i] & 255)
        i += 1
    pool_push(0)
    idx = f32_intern(start)
    if f32_lit_off[idx if idx >= 0 else _neg(f32_lit_off, idx)] != start:
        pool_len = start
    return idx

def e_f32_const_id(lit_off):
    if opt_float_eval_double:
        epool(lit_off)
        return
    if cur_fn_idx >= 0:
        id = f32_intern(lit_off)
        ech(95)
        ech(70)
        e_int(id)
    else:
        e_s4(95, 102, 51, 50)
        ech(40)
        epool(lit_off)
        ech(41)

def o_f32_zero():
    if opt_float_eval_double:
        o_str(_str(b"0.0"))
        return
    if cur_fn_idx >= 0:
        id = f32_intern_cstr(_str(b"0.0"))
        o_str(_str(b"_F"))
        o_int(id)
    else:
        o_str(_str(b"_f32(0.0)"))

def e_f32_one():
    if opt_float_eval_double:
        e_s4(49, 46, 48, 0)
        return
    if cur_fn_idx >= 0:
        id = f32_intern_cstr(_str(b"1.0"))
        ech(95)
        ech(70)
        e_int(id)
    else:
        e_s4(95, 102, 51, 50)
        e_s6(40, 49, 46, 48, 41, 0)

def bt_promote(bt):
    if bt_is_fp(bt):
        return bt
    if 1 if (1 if (0 if bt_is_bitint(bt) else 1) and bt != 7 else 0) and bt_bits(bt) < 32 else 0:
        return 1
    return bt

def bt_uac(a, b):
    if 1 if a == 9 or b == 9 else 0:
        return 9
    if 1 if a == 8 or b == 8 else 0:
        return 8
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
    if 1 if bt_is_fp(src_bt) or bt_is_fp(dst_bt) else 0:
        return 1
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
    if bt_is_fp(bt):
        return 0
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
    global has_float, has_fp, expr_prec
    if 1 if dst_bt == 0 or dst_bt == 7 else 0:
        r = e_mat(e, prec, src_bt, src_dirty)
        return r
    if 1 if bt_is_fp(src_bt) or bt_is_fp(dst_bt) else 0:
        if src_dirty:
            e = e_mat(e, prec, src_bt, 1)
            prec = expr_prec
        if src_bt == dst_bt:
            expr_prec = prec
            return e
        if dst_bt == 8:
            has_float = 1
            has_fp = 1
            if opt_float_eval_double:
                if src_bt == 9:
                    expr_prec = prec
                    return e
                s = epos
                e_s6(95, 102, 108, 111, 97, 116)
                e_s4(95, 116, 40, 0)
                ecopy(e)
                ech(41)
                eend()
                expr_prec = 100
                return s
            _L1_s = epos
            e_s4(95, 102, 51, 50)
            ech(40)
            ecopy(e)
            ech(41)
            eend()
            expr_prec = 100
            return _L1_s
        if dst_bt == 9:
            has_fp = 1
            if 1 if opt_float_eval_double and src_bt == 8 else 0:
                expr_prec = prec
                return e
            _L2_s = epos
            e_s6(95, 102, 108, 111, 97, 116)
            e_s4(95, 116, 40, 0)
            ecopy(e)
            ech(41)
            eend()
            expr_prec = 100
            return _L2_s
        ti = epos
        e_s4(95, 105, 110, 116)
        ech(40)
        ecopy(e)
        ech(41)
        eend()
        if 1 if dst_bt == 1 and (0 if opt_trap else 1) else 0:
            expr_prec = 100
            return ti
        _L3_s = epos
        if 1 if dst_bt == 1 and opt_trap else 0:
            e_s6(95, 99, 104, 107, 51, 50)
            ech(40)
            ecopy(ti)
            ech(41)
        else:
            e_wrap_bt(ti, 100, dst_bt)
        eend()
        expr_prec = 100
        return _L3_s
    if src_dirty:
        dn_ = bt_bits(dst_bt)
        sn_ = bt_bits(src_bt)
        if dn_ <= sn_:
            _L4_s = epos
            e_wrap_bt(e, prec, dst_bt)
            eend()
            return _L4_s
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
        _L5_s = epos
        e_wrap_bt(e, prec, dst_bt)
        eend()
        return _L5_s
    expr_prec = prec
    return e

def o_conv_to(e, prec, src_bt, src_dirty, src_hr, src_lo, src_hi, dst_bt):
    if 1 if dst_bt == 0 or dst_bt == 7 else 0:
        if src_dirty:
            o_wrap_bt(e, prec, src_bt)
        else:
            print_ebuf(e)
        return
    if 1 if bt_is_fp(src_bt) or bt_is_fp(dst_bt) else 0:
        ce = e_conv_to(e, prec, src_bt, src_dirty, src_hr, src_lo, src_hi, dst_bt)
        print_ebuf(ce)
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
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    if 1 if ebt == 0 or ebt == 7 else 0:
        ebt = 1
    if bt_is_fp(ebt):
        s = epos
        if 1 if ebt == 8 and (0 if opt_float_eval_double else 1) else 0:
            e_s4(95, 102, 51, 50)
            ech(40)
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
        if 0 if is_inc else 1:
            ech(45)
        e_s4(49, 46, 48, 0)
        ech(41)
        if 1 if ebt == 8 and (0 if opt_float_eval_double else 1) else 0:
            ech(41)
        eend()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = ebt
        expr_sz = bt_size(ebt)
        expr_prec = 100
        expr_nonneg = 0
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        expr_has_rng = 0
        expr_lo = 0
        expr_hi = 0
        expr_is_var = 0
        return s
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
    global inl_uid, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
    if bt_is_fp(ubt):
        if 1 if ebt == 8 and (0 if opt_float_eval_double else 1) else 0:
            f_old = epos
            e_s4(95, 102, 51, 50)
            ech(40)
            ecopy(old_e)
            ech(41)
            eend()
            old_e = f_old
        oe = e_conv_to(old_e, 100, ebt, 0, 0, 0, 0, ubt)
        oprec = expr_prec
        re = e_conv_to(rhs, rprec, rbt, 0, 0, 0, 0, ubt)
        rrprec = expr_prec
        raw_e = epos
        raw_prec = 100
        if op == 30:
            ecopy_p(oe, oprec, 10)
            e_s4(32, 43, 32, 0)
            ecopy_p(re, rrprec, 11)
            raw_prec = 10
        elif op == 31:
            ecopy_p(oe, oprec, 10)
            e_s4(32, 45, 32, 0)
            ecopy_p(re, rrprec, 11)
            raw_prec = 10
        elif op == 32:
            ecopy_p(oe, oprec, 11)
            e_s4(32, 42, 32, 0)
            ecopy_p(re, rrprec, 12)
            raw_prec = 11
        elif op == 33:
            if 1 if ubt == 9 or opt_float_eval_double else 0:
                e_s6(95, 102, 100, 105, 118, 40)
                ecopy(oe)
                ech(44)
                ech(32)
                ecopy(re)
                ech(41)
                raw_prec = 100
            else:
                ecopy_p(oe, oprec, 11)
                e_s4(32, 47, 32, 0)
                ecopy_p(re, rrprec, 12)
                raw_prec = 11
        eend()
        val_e = e_conv_to(raw_e, raw_prec, ubt, 0, 0, 0, 0, ebt)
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
        expr_nonneg = bt_is_uns(ebt)
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        expr_has_rng = 0
        expr_lo = 0
        expr_hi = 0
        expr_is_var = 0
        return s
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
    global last_decl_stat, last_td_ptr, last_td_dim, last_td_pta, has_float, has_fp, err_count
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
        elif tok == 147:
            kind = 6
            has_spec = 1
            has_float = 1
            has_fp = 1
        elif tok == 148:
            kind = 7
            has_spec = 1
            has_fp = 1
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
    if kind == 6:
        return 8
    if kind == 7:
        return 9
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
    if bt == 8:
        ech(39)
        ech(102)
        ech(39)
        return
    if bt == 9:
        ech(39)
        ech(100)
        ech(39)
        return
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
    if bt == 8:
        o_str(_str(b"'f'"))
        return
    if bt == 9:
        o_str(_str(b"'d'"))
        return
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
    if bt == 8:
        sl_str(_str(b"'f'"))
        return
    if bt == 9:
        sl_str(_str(b"'d'"))
        return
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
    floc = _cast(_malloc(floc_cap * 4, 3897), _I32)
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
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if t == 10 or t == 130 else 0) or t == 131 else 0) or t == 132 else 0) or t == 133 else 0) or t == 136 else 0) or t == 137 else 0) or t == 138 else 0) or t == 139 else 0) or t == 141 else 0) or t == 147 else 0) or t == 148 else 0:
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
    _free(floc, 4042)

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
    nm = _cast(_malloc(cap * 4, 4095), _I32)
    hnext = _cast(_malloc(cap * 4, 4096), _I32)
    nn_seen = _cast(_malloc(cap * 4, 4097), _I32)
    cok = _cast(_malloc(cap * 4, 4098), _I32)
    ssa_seen = _cast(_malloc(cap * 4, 4099), _I32)
    wcnt = _cast(_malloc(cap * 4, 4100), _I32)
    wpos = _cast(_malloc(cap * 4, 4101), _I32)
    wstmt = _cast(_malloc(cap * 4, 4102), _I32)
    fpos = _cast(_malloc(cap * 4, 4103), _I32)
    bad = _cast(_malloc(cap * 4, 4104), _I32)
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
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if t == 10 or t == 11 else 0) or t == 130 else 0) or t == 131 else 0) or t == 132 else 0) or t == 133 else 0) or t == 136 else 0) or t == 137 else 0) or t == 138 else 0) or t == 139 else 0) or t == 147 else 0) or t == 148 else 0:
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
    _free(nm, 4307)
    _free(hnext, 4307)
    _free(nn_seen, 4307)
    _free(cok, 4307)
    _free(ssa_seen, 4308)
    _free(wcnt, 4308)
    _free(wpos, 4308)
    _free(wstmt, 4308)
    _free(fpos, 4308)
    _free(bad, 4308)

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

def math_fn_ret(name_off):
    c = pool[name_off if name_off >= 0 else _neg(pool, name_off)]
    if c == 115:
        if pool_eq_lit(name_off, 115, 113, 114, 116, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 115, 105, 110, 0, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 115, 105, 110, 104, 0, 0, 0, 0):
            return 9
        return 0
    if c == 99:
        if pool_eq_lit(name_off, 99, 111, 115, 0, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 99, 111, 115, 104, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 99, 101, 105, 108, 0, 0, 0, 0):
            return 9
        return 0
    if c == 116:
        if pool_eq_lit(name_off, 116, 97, 110, 0, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 116, 97, 110, 104, 0, 0, 0, 0):
            return 9
        return 0
    if c == 97:
        if pool_eq_lit(name_off, 97, 115, 105, 110, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 97, 99, 111, 115, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 97, 116, 97, 110, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 97, 116, 97, 110, 50, 0, 0, 0):
            return 9
        return 0
    if c == 101:
        if pool_eq_lit(name_off, 101, 120, 112, 0, 0, 0, 0, 0):
            return 9
        return 0
    if c == 108:
        if pool_eq_lit(name_off, 108, 111, 103, 0, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 108, 111, 103, 49, 48, 0, 0, 0):
            return 9
        return 0
    if c == 112:
        if pool_eq_lit(name_off, 112, 111, 119, 0, 0, 0, 0, 0):
            return 9
        return 0
    if c == 102:
        if pool_eq_lit(name_off, 102, 108, 111, 111, 114, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 102, 97, 98, 115, 0, 0, 0, 0):
            return 9
        if pool_eq_lit(name_off, 102, 109, 111, 100, 0, 0, 0, 0):
            return 9
        return 0
    if c == 105:
        if pool_eq_lit(name_off, 105, 115, 110, 97, 110, 0, 0, 0):
            return 1
        if pool_eq_lit(name_off, 105, 115, 105, 110, 102, 0, 0, 0):
            return 1
        return 0
    return 0

def is_builtin_fn(name_off):
    if pool_eq_lit(name_off, 103, 101, 116, 99, 104, 97, 114, 0):
        return 1
    if pool_eq_lit(name_off, 112, 117, 116, 99, 104, 97, 114, 0):
        return 1
    if pool_eq_lit(name_off, 112, 117, 116, 115, 0, 0, 0, 0):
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
    if math_fn_ret(name_off) != 0:
        return 1
    return 0

def parse_primary():
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, has_float, has_fp, inl_sp, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_dim, sub_pta, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, n_eu_calls, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, cg_from, cg_to, n_cg, cg_cap
    if tok == 4:
        cur = epos
        is_f = tok_is_uns
        lstr = tok_num_str
        has_fp = 1
        if is_f:
            has_float = 1
            e_f32_const_id(lstr)
        else:
            epool(lstr)
        eend()
        next_tok()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = 8 if is_f else 9
        expr_sz = 4 if is_f else 8
        expr_prec = 100
        expr_nonneg = 0
        expr_is_const = 0
        expr_cval = 0
        expr_has_rng = 0
        expr_lo = 0
        expr_hi = 0
        expr_dirty = 0
        expr_dmul = 0
        expr_is_var = 0
        return cur
    if tok == 1:
        _L1_cur = epos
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
            base = _L1_cur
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
                sub = _L1_cur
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
                _L1_cur = nxt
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
            elem_bt = bt_promote(base_p) if (1 if base_p > 0 and base_p != 7 else 0) else 1
            _L2_nxt = epos
            if 1 if elem_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                e_s4(95, 102, 51, 50)
                ech(40)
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
            if 1 if elem_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                ech(41)
            eend()
            _L1_cur = _L2_nxt
            iprec = 100
            ibt = elem_bt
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
        return _L1_cur
    if tok == 2:
        _L3_cur = epos
        e_py_string()
        eend()
        _L4_ip = 2
        _L5_ibt = 2
        _L6_isz = str_len + 1
        _L7_iprec = 100
        _L8_inn = 0
        _L9_ihr = 0
        _L10_ilo = 0
        _L11_ihi = 0
        next_tok()
        while tok == 91:
            next_tok()
            _L12_idx = parse_expr()
            _L12_idx = e_mat_cur(_L12_idx)
            _L13_idx_nn = expr_nonneg
            expect(93)
            _L14_nxt = epos
            if 1 if (0 if opt_no_asan else 1) and (0 if _L13_idx_nn else 1) else 0:
                e_s4(95, 114, 100, 40)
                ecopy(_L3_cur)
                ech(44)
                ech(32)
                ecopy(_L12_idx)
                ech(41)
            else:
                ecopy_p(_L3_cur, _L7_iprec, 100)
                ech(91)
                ecopy(_L12_idx)
                ech(93)
            eend()
            _L3_cur = _L14_nxt
            _L7_iprec = 100
            _L5_ibt = bt_promote(_L4_ip) if _L4_ip > 0 else 1
            _L6_isz = bt_size(_L4_ip) if _L4_ip > 0 else 4
            if 1 if _L4_ip > 0 and bt_has_safe_rng(_L4_ip) else 0:
                _L9_ihr = 1
                _L10_ilo = bt_rng_lo(_L4_ip)
                _L11_ihi = bt_rng_hi(_L4_ip)
            else:
                _L9_ihr = 0
                _L10_ilo = 0
                _L11_ihi = 0
            _L8_inn = 1 if (1 if _L4_ip > 0 and bt_is_uns(_L4_ip) else 0) else 0
            _L4_ip = 0
        expr_is_ptr = _L4_ip
        expr_dim = 0
        expr_pta = 0
        expr_bt = _L5_ibt
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        expr_has_rng = _L9_ihr
        expr_lo = _L10_ilo
        expr_hi = _L11_ihi
        expr_sz = _L6_isz
        expr_prec = _L7_iprec
        expr_nonneg = _L8_inn
        expr_is_var = 0
        return _L3_cur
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
                    _L15_is_inc = tok == 28
                    next_tok()
                    return e_mem_inc(p_e, -1, p_bt, _L15_is_inc, 0)
            tok_restore(sp_t)
            epos = sp_e
        _L16_cur = parse_expr()
        _L17_ip = expr_is_ptr
        _L18_idim = expr_dim
        _L19_ipta = expr_pta
        _L20_ibt = expr_bt
        _L21_ic = expr_is_const
        _L22_icv = expr_cval
        _L23_ihr = expr_has_rng
        _L24_ilo = expr_lo
        _L25_ihi = expr_hi
        idir = expr_dirty
        idm = expr_dmul
        _L26_isz = expr_sz
        _L27_iprec = expr_prec
        _L28_inn = expr_nonneg
        ivar = expr_is_var
        expect(41)
        while tok == 91:
            next_tok()
            _L29_idx = parse_expr()
            _L29_idx = e_mat_cur(_L29_idx)
            _L30_idx_p = expr_is_ptr
            _L31_idx_dim = expr_dim
            _L32_idx_pta = expr_pta
            _L33_idx_nn = expr_nonneg
            _L34_idx_prec = expr_prec
            expect(93)
            _L35_base = _L16_cur
            _L36_base_p = _L17_ip
            _L37_base_prec = _L27_iprec
            _L38_bdim = _L18_idim
            _L39_bpta = _L19_ipta
            _L40_sub = _L29_idx
            _L41_ix_prec = _L34_idx_prec
            _L42_ix_nn = _L33_idx_nn
            if 1 if _L17_ip == 0 and _L30_idx_p != 0 else 0:
                _L35_base = _L29_idx
                _L36_base_p = _L30_idx_p
                _L37_base_prec = _L34_idx_prec
                _L38_bdim = _L31_idx_dim
                _L39_bpta = _L32_idx_pta
                _L40_sub = _L16_cur
                _L41_ix_prec = _L27_iprec
                _L42_ix_nn = _L28_inn
            if 1 if _L38_bdim > 0 and (1 if _L39_bpta != 0 or dim_next[_L38_bdim if _L38_bdim >= 0 else _neg(dim_next, _L38_bdim)] > 0 else 0) else 0:
                _L43_st = ptr_elem_stride(_L38_bdim, _L39_bpta)
                _L44_nxt = epos
                e_s6(95, 112, 97, 100, 100, 40)
                ecopy(_L35_base)
                ech(44)
                ech(32)
                e_mul_stride(_L40_sub, _L41_ix_prec, _L43_st)
                ech(41)
                eend()
                _L16_cur = _L44_nxt
                _L17_ip = _L36_base_p
                _L18_idim = _L38_bdim if _L39_bpta else dim_next[_L38_bdim if _L38_bdim >= 0 else _neg(dim_next, _L38_bdim)]
                _L19_ipta = 0
                _L20_ibt = 1
                _L26_isz = dim_total(_L18_idim) * bt_size(_L36_base_p)
                _L27_iprec = 100
                _L21_ic = 0
                idir = 0
                idm = 0
                _L23_ihr = 0
                _L24_ilo = 0
                _L25_ihi = 0
                _L28_inn = 0
                ivar = 0
                continue
            if 1 if tok == 28 or tok == 29 else 0:
                _L45_is_inc = tok == 28
                next_tok()
                _L46_ebt = _L36_base_p if (1 if _L36_base_p != 0 and _L36_base_p != 7 else 0) else 1
                return e_mem_inc(_L35_base, _L40_sub, _L46_ebt, _L45_is_inc, 0)
            _L47_elem_bt = bt_promote(_L36_base_p) if (1 if _L36_base_p > 0 and _L36_base_p != 7 else 0) else 1
            _L48_nxt = epos
            if 1 if _L47_elem_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                e_s4(95, 102, 51, 50)
                ech(40)
            if 1 if (0 if opt_no_asan else 1) and (0 if _L42_ix_nn else 1) else 0:
                e_s4(95, 114, 100, 40)
                ecopy(_L35_base)
                ech(44)
                ech(32)
                ecopy(_L40_sub)
                ech(41)
            else:
                ecopy_p(_L35_base, _L37_base_prec, 100)
                ech(91)
                ecopy(_L40_sub)
                ech(93)
            if 1 if _L47_elem_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                ech(41)
            eend()
            _L16_cur = _L48_nxt
            _L27_iprec = 100
            _L26_isz = bt_size(_L36_base_p) if (1 if _L36_base_p > 0 and _L36_base_p != 7 else 0) else 4
            _L20_ibt = _L47_elem_bt
            _L21_ic = 0
            idir = 0
            idm = 0
            if 1 if (1 if _L36_base_p > 0 and _L36_base_p != 7 else 0) and bt_has_safe_rng(_L36_base_p) else 0:
                _L23_ihr = 1
                _L24_ilo = bt_rng_lo(_L36_base_p)
                _L25_ihi = bt_rng_hi(_L36_base_p)
            else:
                _L23_ihr = 0
                _L24_ilo = 0
                _L25_ihi = 0
            _L28_inn = 1 if (1 if (1 if _L36_base_p > 0 and _L36_base_p != 7 else 0) and bt_is_uns(_L36_base_p) else 0) else 0
            ivar = 0
            _L17_ip = 0
            _L18_idim = 0
            _L19_ipta = 0
        expr_is_ptr = _L17_ip
        expr_dim = _L18_idim
        expr_pta = _L19_ipta
        expr_bt = _L20_ibt
        expr_is_const = _L21_ic
        expr_cval = _L22_icv
        expr_has_rng = _L23_ihr
        expr_lo = _L24_ilo
        expr_hi = _L25_ihi
        expr_dirty = idir
        expr_dmul = idm
        expr_sz = _L26_isz
        expr_prec = _L27_iprec
        expr_nonneg = _L28_inn
        expr_is_var = ivar
        return _L16_cur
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
                bind_names = _cast(_malloc(32 * 4, 4942), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 4943), _I32)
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
                        _L49_tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        bind_names[nbind] = _L49_tname
                        bind_exprs[nbind] = ae
                        nbind += 1
                        sub_ebuf[sub_len if sub_len >= 0 else _neg(sub_ebuf, sub_len)] = _L49_tname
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
                _free(bind_names, 5099)
                _free(bind_exprs, 5099)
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
            mret = math_fn_ret(name)
            is_puts = pool_eq_lit(name, 112, 117, 116, 115, 0, 0, 0, 0)
            _L50_s = epos
            if is_puts:
                e_s6(95, 112, 114, 105, 110, 116)
                e_s6(102, 40, 39, 37, 115, 92)
                e_s4(110, 39, 44, 32)
                if nargs > 0:
                    ecopy(ca_e[abase if abase >= 0 else _neg(ca_e, abase)])
                else:
                    ech(39)
                    ech(39)
                ech(41)
            else:
                if mret != 0:
                    has_fp = 1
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
                    if 1 if mret != 0 and ca_bt[_i0 if (_i0 := abase + i) >= 0 else _neg(ca_bt, _i0)] != 9 else 0:
                        e_s6(95, 102, 108, 111, 97, 116)
                        e_s4(95, 116, 40, 0)
                        ecopy(ca_e[_i0 if (_i0 := abase + i) >= 0 else _neg(ca_e, _i0)])
                        ech(41)
                    else:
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
            expr_is_ptr = 0 if (1 if mret != 0 or is_puts else 0) else get_fn_ret(name)
            expr_dim = 0
            expr_pta = 0
            expr_bt = mret if mret != 0 else 1 if is_puts else 1 if expr_is_ptr else get_fn_ret_bt(name)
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
            return _L50_s
        if 1 if tok == 28 or tok == 29 else 0:
            _L51_is_inc = tok == 28
            eu_note_mod(name)
            next_tok()
            vpk = is_sym_ptr(name)
            vdim = get_sym_dim(name)
            vpta = get_sym_pta(name)
            vbt = get_sym_bt(name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            do_t = 1 if (1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) and (0 if bt_is_fp(vbt) else 1) else 0) else 0
            _L52_cur = -1
            _L53_ip = vpk
            _L54_idim = vdim
            _L55_ipta = vpta
            _L56_ibt = 1 if vpk else vbt
            _L57_isz = 8 if vpk else bt_size(vbt)
            _L58_iprec = 8 if vu else 100
            _L59_inn = vu
            _L60_ihr = 0
            _L61_ilo = 0
            _L62_ihi = 0
            if is_loc_esc(name):
                na = epos
                e_py_ident(name)
                eend()
                _L52_cur = e_mem_inc(na, -1, vbt, _L51_is_inc, 0)
                _L53_ip = expr_is_ptr
                _L54_idim = expr_dim
                _L55_ipta = expr_pta
                _L56_ibt = expr_bt
                _L57_isz = expr_sz
                _L58_iprec = expr_prec
                _L59_inn = expr_nonneg
                _L60_ihr = expr_has_rng
                _L61_ilo = expr_lo
                _L62_ihi = expr_hi
            else:
                _L63_s = epos
                if vpk != 0:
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
                    if 0 if _L51_is_inc else 1:
                        ech(45)
                    e_int(vst)
                    ech(41)
                    e_s6(41, 41, 91, 48, 93, 0)
                elif bt_is_fp(vbt):
                    _L64_pid_n = ((inl_uid := inl_uid + 1) - 1)
                    ech(40)
                    ech(40)
                    ech(95)
                    ech(105)
                    e_int(_L64_pid_n)
                    e_s4(32, 58, 61, 32)
                    e_py_ident(name)
                    e_s4(41, 44, 32, 40)
                    e_py_ident(name)
                    e_s4(32, 58, 61, 32)
                    e_py_ident(name)
                    if _L51_is_inc:
                        e_s4(32, 43, 32, 0)
                    else:
                        e_s4(32, 45, 32, 0)
                    if vbt == 8:
                        e_f32_one()
                    else:
                        e_s4(49, 46, 48, 0)
                    e_s6(41, 41, 91, 48, 93, 0)
                elif vu:
                    ech(40)
                    ech(40)
                    e_py_ident(name)
                    e_s4(32, 58, 61, 32)
                    ech(40)
                    e_py_ident(name)
                    if _L51_is_inc:
                        e_s4(32, 43, 32, 49)
                    else:
                        e_s4(32, 45, 32, 49)
                    e_s4(41, 32, 38, 32)
                    e_mask(vn)
                    ech(41)
                    if _L51_is_inc:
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
                    if _L51_is_inc:
                        e_s4(32, 43, 32, 49)
                    else:
                        e_s4(32, 45, 32, 49)
                    if vn != 32:
                        ech(44)
                        ech(32)
                        e_int(vn)
                    ech(41)
                    ech(41)
                    if _L51_is_inc:
                        e_s6(32, 45, 32, 49, 41, 0)
                    else:
                        e_s6(32, 43, 32, 49, 41, 0)
                else:
                    ech(40)
                    ech(40)
                    e_py_ident(name)
                    e_s4(32, 58, 61, 32)
                    e_py_ident(name)
                    if _L51_is_inc:
                        e_s6(32, 43, 32, 49, 41, 32)
                    else:
                        e_s6(32, 45, 32, 49, 41, 32)
                    if _L51_is_inc:
                        e_s4(45, 32, 49, 41)
                    else:
                        e_s4(43, 32, 49, 41)
                eend()
                _L52_cur = _L63_s
                if 1 if vpk == 0 and bt_has_safe_rng(vbt) else 0:
                    _L60_ihr = 1
                    _L61_ilo = bt_rng_lo(vbt)
                    _L62_ihi = bt_rng_hi(vbt)
            while tok == 91:
                next_tok()
                _L65_idx = parse_expr()
                _L65_idx = e_mat_cur(_L65_idx)
                _L66_idx_p = expr_is_ptr
                _L67_idx_dim = expr_dim
                _L68_idx_pta = expr_pta
                _L69_idx_nn = expr_nonneg
                _L70_idx_prec = expr_prec
                expect(93)
                _L71_base = _L52_cur
                _L72_base_p = _L53_ip
                _L73_base_prec = _L58_iprec
                _L74_bdim = _L54_idim
                _L75_bpta = _L55_ipta
                _L76_sub = _L65_idx
                _L77_ix_prec = _L70_idx_prec
                _L78_ix_nn = _L69_idx_nn
                if 1 if _L53_ip == 0 and _L66_idx_p != 0 else 0:
                    _L71_base = _L65_idx
                    _L72_base_p = _L66_idx_p
                    _L73_base_prec = _L70_idx_prec
                    _L74_bdim = _L67_idx_dim
                    _L75_bpta = _L68_idx_pta
                    _L76_sub = _L52_cur
                    _L77_ix_prec = _L58_iprec
                    _L78_ix_nn = _L59_inn
                if 1 if _L74_bdim > 0 and (1 if _L75_bpta != 0 or dim_next[_L74_bdim if _L74_bdim >= 0 else _neg(dim_next, _L74_bdim)] > 0 else 0) else 0:
                    _L79_st = ptr_elem_stride(_L74_bdim, _L75_bpta)
                    _L80_nxt = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(_L71_base)
                    ech(44)
                    ech(32)
                    e_mul_stride(_L76_sub, _L77_ix_prec, _L79_st)
                    ech(41)
                    eend()
                    _L52_cur = _L80_nxt
                    _L53_ip = _L72_base_p
                    _L54_idim = _L74_bdim if _L75_bpta else dim_next[_L74_bdim if _L74_bdim >= 0 else _neg(dim_next, _L74_bdim)]
                    _L55_ipta = 0
                    _L56_ibt = 1
                    _L57_isz = dim_total(_L54_idim) * bt_size(_L72_base_p)
                    _L58_iprec = 100
                    _L60_ihr = 0
                    _L61_ilo = 0
                    _L62_ihi = 0
                    _L59_inn = 0
                    continue
                if 1 if tok == 28 or tok == 29 else 0:
                    is_inc2 = tok == 28
                    next_tok()
                    _L81_ebt = _L72_base_p if (1 if _L72_base_p != 0 and _L72_base_p != 7 else 0) else 1
                    return e_mem_inc(_L71_base, _L76_sub, _L81_ebt, is_inc2, 0)
                _L82_elem_bt = bt_promote(_L72_base_p) if (1 if _L72_base_p > 0 and _L72_base_p != 7 else 0) else 1
                _L83_nxt = epos
                if 1 if _L82_elem_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                    e_s4(95, 102, 51, 50)
                    ech(40)
                if 1 if (0 if opt_no_asan else 1) and (0 if _L78_ix_nn else 1) else 0:
                    e_s4(95, 114, 100, 40)
                    ecopy(_L71_base)
                    ech(44)
                    ech(32)
                    ecopy(_L76_sub)
                    ech(41)
                else:
                    ecopy_p(_L71_base, _L73_base_prec, 100)
                    ech(91)
                    ecopy(_L76_sub)
                    ech(93)
                if 1 if _L82_elem_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                    ech(41)
                eend()
                _L52_cur = _L83_nxt
                _L58_iprec = 100
                _L57_isz = bt_size(_L72_base_p) if (1 if _L72_base_p > 0 and _L72_base_p != 7 else 0) else 4
                _L56_ibt = _L82_elem_bt
                if 1 if (1 if _L72_base_p > 0 and _L72_base_p != 7 else 0) and bt_has_safe_rng(_L72_base_p) else 0:
                    _L60_ihr = 1
                    _L61_ilo = bt_rng_lo(_L72_base_p)
                    _L62_ihi = bt_rng_hi(_L72_base_p)
                else:
                    _L60_ihr = 0
                    _L61_ilo = 0
                    _L62_ihi = 0
                _L59_inn = 1 if (1 if (1 if _L72_base_p > 0 and _L72_base_p != 7 else 0) and bt_is_uns(_L72_base_p) else 0) else 0
                _L53_ip = 0
                _L54_idim = 0
                _L55_ipta = 0
            expr_is_ptr = _L53_ip
            expr_dim = _L54_idim
            expr_pta = _L55_ipta
            expr_bt = _L56_ibt
            expr_sz = _L57_isz
            expr_prec = _L58_iprec
            expr_nonneg = _L59_inn
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            expr_has_rng = _L60_ihr
            expr_lo = _L61_ilo
            expr_hi = _L62_ihi
            expr_is_var = 0
            return _L52_cur
        if tok == 91:
            apk = is_sym_ptr(name)
            aparr = is_sym_parr(name)
            adim = get_sym_dim(name)
            apta = get_sym_pta(name)
            was_md = 1 if adim > 0 else 0
            _L84_cur = -1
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
                            _L84_cur = sub_first[sk if sk >= 0 else _neg(sub_first, sk)]
                            sub_first[sk if sk >= 0 else _neg(sub_first, sk)] = -1
                        else:
                            _L84_cur = sub_ebuf[sk if sk >= 0 else _neg(sub_ebuf, sk)]
                        break
                    si += 1
            if _L84_cur < 0:
                _L84_cur = epos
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
                _L85_idx = parse_expr()
                _L85_idx = e_mat_cur(_L85_idx)
                _L86_idx_p = expr_is_ptr
                _L87_idx_dim = expr_dim
                _L88_idx_pta = expr_pta
                _L89_idx_nn = expr_nonneg
                idx_var = expr_is_var
                _L90_idx_prec = expr_prec
                expect(93)
                depth += 1
                _L91_base = _L84_cur
                _L92_sub = _L85_idx
                _L93_ix_prec = _L90_idx_prec
                _L94_ix_nn = _L89_idx_nn
                sub_var = idx_var
                _L95_base_prec = 100
                if 1 if (1 if depth == 1 and apk == 0 else 0) and _L86_idx_p != 0 else 0:
                    _L91_base = _L85_idx
                    _L95_base_prec = _L90_idx_prec
                    _L92_sub = _L84_cur
                    _L93_ix_prec = 100
                    _L94_ix_nn = 0
                    sub_var = 0 if is_loc_esc(name) else 1
                    apk = _L86_idx_p
                    adim = _L87_idx_dim
                    apta = _L88_idx_pta
                    if adim > 0:
                        was_md = 1
                if 1 if adim > 0 and (1 if apta != 0 or dim_next[adim if adim >= 0 else _neg(dim_next, adim)] > 0 else 0) else 0:
                    _L96_st = ptr_elem_stride(adim, apta)
                    _L97_nxt = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(_L91_base)
                    ech(44)
                    ech(32)
                    e_mul_stride(_L92_sub, _L93_ix_prec, _L96_st)
                    ech(41)
                    eend()
                    _L84_cur = _L97_nxt
                    adim = adim if apta else dim_next[adim if adim >= 0 else _neg(dim_next, adim)]
                    apta = 0
                    continue
                if 1 if tok == 28 or tok == 29 else 0:
                    _L98_is_inc = tok == 28
                    next_tok()
                    _L99_ebt = apk if (1 if (1 if (1 if depth == 1 or was_md else 0) and apk != 0 else 0) and apk != 7 else 0) else 1
                    return e_mem_inc(_L91_base, _L92_sub, _L99_ebt, _L98_is_inc, 0)
                _L100_nxt = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if _L94_ix_nn else 1) else 0:
                    if 1 if (1 if depth == 1 and (0 if opt_no_inline else 1) else 0) and _L95_base_prec == 100 else 0:
                        ecopy(_L91_base)
                        ech(91)
                        if sub_var:
                            ecopy(_L92_sub)
                            e_s6(32, 105, 102, 32, 0, 0)
                            ecopy(_L92_sub)
                            e_s6(32, 62, 61, 32, 48, 32)
                            e_s6(101, 108, 115, 101, 32, 95)
                            e_s4(110, 101, 103, 40)
                            ecopy(_L91_base)
                            ech(44)
                            ech(32)
                            ecopy(_L92_sub)
                            ech(41)
                        else:
                            e_s6(95, 105, 48, 32, 105, 102)
                            e_s6(32, 40, 95, 105, 48, 32)
                            e_s4(58, 61, 32, 0)
                            ecopy(_L92_sub)
                            e_s6(41, 32, 62, 61, 32, 48)
                            e_s6(32, 101, 108, 115, 101, 32)
                            e_s6(95, 110, 101, 103, 40, 0)
                            ecopy(_L91_base)
                            e_s6(44, 32, 95, 105, 48, 41)
                        ech(93)
                    else:
                        e_s4(95, 114, 100, 40)
                        ecopy(_L91_base)
                        ech(44)
                        ech(32)
                        ecopy(_L92_sub)
                        ech(41)
                else:
                    ecopy_p(_L91_base, _L95_base_prec, 100)
                    ech(91)
                    ecopy(_L92_sub)
                    ech(93)
                eend()
                _L84_cur = _L100_nxt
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
                return _L84_cur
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
                return _L84_cur
            expr_is_ptr = 0
            expr_dim = 0
            expr_pta = 0
            if 1 if (1 if depth == 2 and aparr != 0 else 0) and aparr != 7 else 0:
                expr_bt = aparr
            else:
                expr_bt = apk if (1 if (1 if (1 if depth == 1 or was_md else 0) and apk != 0 else 0) and apk != 7 else 0) else 1
            if 1 if expr_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                fcur = epos
                e_s4(95, 102, 51, 50)
                ech(40)
                ecopy(_L84_cur)
                ech(41)
                eend()
                _L84_cur = fcur
            expr_sz = bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            set_expr_bt_rng(expr_bt)
            expr_is_var = 0
            return _L84_cur
        if inl_sp > 0:
            _L101_sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
            _L102_snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
            _L103_si = 0
            while _L103_si < _L102_snp:
                if sub_name[_i0 if (_i0 := _L101_sb + _L103_si) >= 0 else _neg(sub_name, _i0)] == name:
                    _L104_k = _L101_sb + _L103_si
                    expr_is_ptr = sub_ptr[_L104_k if _L104_k >= 0 else _neg(sub_ptr, _L104_k)]
                    expr_dim = sub_dim[_L104_k if _L104_k >= 0 else _neg(sub_dim, _L104_k)]
                    expr_pta = sub_pta[_L104_k if _L104_k >= 0 else _neg(sub_pta, _L104_k)]
                    expr_bt = sub_bt[_L104_k if _L104_k >= 0 else _neg(sub_bt, _L104_k)]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = sub_prec[_L104_k if _L104_k >= 0 else _neg(sub_prec, _L104_k)]
                    expr_nonneg = sub_nn[_L104_k if _L104_k >= 0 else _neg(sub_nn, _L104_k)]
                    expr_is_const = sub_c[_L104_k if _L104_k >= 0 else _neg(sub_c, _L104_k)]
                    expr_cval = sub_cv[_L104_k if _L104_k >= 0 else _neg(sub_cv, _L104_k)]
                    expr_has_rng = sub_hr[_L104_k if _L104_k >= 0 else _neg(sub_hr, _L104_k)]
                    expr_lo = sub_rlo[_L104_k if _L104_k >= 0 else _neg(sub_rlo, _L104_k)]
                    expr_hi = sub_rhi[_L104_k if _L104_k >= 0 else _neg(sub_rhi, _L104_k)]
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_is_var = 0
                    if sub_first[_L104_k if _L104_k >= 0 else _neg(sub_first, _L104_k)] >= 0:
                        _L105_fe = sub_first[_L104_k if _L104_k >= 0 else _neg(sub_first, _L104_k)]
                        sub_first[_L104_k if _L104_k >= 0 else _neg(sub_first, _L104_k)] = -1
                        return _L105_fe
                    return sub_ebuf[_L104_k if _L104_k >= 0 else _neg(sub_ebuf, _L104_k)]
                _L103_si += 1
        eu_note_read(name)
        _L106_s = epos
        lesc = is_loc_esc(name)
        pv_bt = get_sym_bt(name)
        if lesc:
            if 1 if pv_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                e_s4(95, 102, 51, 50)
                ech(40)
            e_py_ident(name)
            ech(91)
            ech(48)
            ech(93)
            if 1 if pv_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                ech(41)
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
        return _L106_s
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
            if 1 if _L3_bt != 7 and (1 if bt_is_fp(_L3_bt) or bt_is_fp(abt) else 0) else 0:
                _L6_s = e_conv_to(a, aprec, abt, adir, ahr, alo, ahi, _L3_bt)
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                expr_bt = _L3_bt
                expr_sz = bt_size(_L3_bt)
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_nonneg = bt_is_uns(_L3_bt)
                expr_is_const = 0
                expr_cval = 0
                expr_is_var = 0
                return _L6_s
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
                _L7_s = epos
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
                return _L7_s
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
                _L8_cur = epos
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
                    ecopy(_L8_cur)
                    ech(44)
                    ech(32)
                    e_mul_stride(idx, idx_prec, st)
                    ech(41)
                    eend()
                    _L8_cur = nxt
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
                return _L8_cur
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
            _L9_s = epos
            e_py_ident(name)
            eend()
            expr_is_ptr = get_sym_bt(name)
            _L10_adim = get_sym_dim(name)
            _L11_apta = get_sym_pta(name)
            if 1 if _L10_adim > 0 and _L11_apta == 0 else 0:
                expr_dim = _L10_adim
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
            return _L9_s
        if tok == 42:
            next_tok()
            _L12_a = parse_unary()
            expr_sz = 8
            expr_bt = 1
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
            return _L12_a
        err_loc()
        _fprintf(stderr, "unsupported operand to unary '&'\n")
        _exit(1)
    if tok == 45:
        next_tok()
        _L13_a = parse_unary()
        _L14_abt = bt_promote(expr_bt)
        au = bt_is_uns(_L14_abt)
        an = bt_bits(_L14_abt)
        _L15_aprec = expr_prec
        _L16_ac = expr_is_const
        _L17_acv = expr_cval
        _L18_ahr = expr_has_rng
        _L19_alo = expr_lo
        _L20_ahi = expr_hi
        adm = expr_dmul
        _L21_s = epos
        if au:
            ech(45)
            ecopy_p(_L13_a, _L15_aprec, 13)
            expr_prec = 13
            expr_dirty = 1
            expr_dmul = adm
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
        elif 1 if opt_trap and (0 if bt_is_fp(_L14_abt) else 1) else 0:
            if an == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
                ech(45)
                ecopy_p(_L13_a, _L15_aprec, 13)
                ech(41)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
                ech(45)
                ecopy_p(_L13_a, _L15_aprec, 13)
                ech(44)
                ech(32)
                e_int(an)
                ech(41)
            expr_prec = 100
            expr_dirty = 0
            expr_dmul = 0
            if 1 if _L18_ahr and _L19_alo > -1073741824 else 0:
                expr_has_rng = 1
                expr_lo = -_L20_ahi
                expr_hi = -_L19_alo
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
        else:
            ech(45)
            ecopy_p(_L13_a, _L15_aprec, 13)
            expr_prec = 13
            expr_dirty = 0
            expr_dmul = 0
            if 1 if _L18_ahr and _L19_alo > -1073741824 else 0:
                expr_has_rng = 1
                expr_lo = -_L20_ahi
                expr_hi = -_L19_alo
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
        eend()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = _L14_abt
        expr_sz = bt_size(_L14_abt)
        expr_nonneg = 1 if (1 if au or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) else 0
        expr_is_const = 1 if (1 if (0 if au else 1) and _L16_ac else 0) else 0
        expr_cval = -_L17_acv
        expr_is_var = 0
        return _L21_s
    if tok == 43:
        next_tok()
        _L22_a = parse_unary()
        expr_bt = bt_promote(expr_bt)
        expr_sz = bt_size(expr_bt)
        return _L22_a
    if tok == 33:
        next_tok()
        _L23_a = parse_unary()
        _L23_a = e_mat_cur(_L23_a)
        _L24_aprec = expr_prec
        _L25_s = epos
        e_s6(48, 32, 105, 102, 32, 0)
        ecopy_p(_L23_a, _L24_aprec, 2)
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
        return _L25_s
    if tok == 126:
        next_tok()
        _L26_a = parse_unary()
        _L27_abt = bt_promote(expr_bt)
        _L28_au = bt_is_uns(_L27_abt)
        _L29_aprec = expr_prec
        _L30_adm = expr_dmul
        _L31_s = epos
        ech(126)
        ecopy_p(_L26_a, _L29_aprec, 13)
        expr_prec = 13
        eend()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = _L27_abt
        expr_sz = bt_size(_L27_abt)
        expr_nonneg = _L28_au
        expr_is_const = 0
        expr_dirty = 1 if _L28_au else 0
        expr_dmul = _L30_adm if _L28_au else 0
        expr_has_rng = 0
        expr_lo = 0
        expr_hi = 0
        expr_is_var = 0
        return _L31_s
    if tok == 42:
        next_tok()
        _L32_a = parse_unary()
        _L32_a = e_mat_cur(_L32_a)
        ap = expr_is_ptr
        _L33_adim = expr_dim
        _L34_apta = expr_pta
        _L35_aprec = expr_prec
        if 1 if _L33_adim > 0 and (1 if _L34_apta != 0 or dim_next[_L33_adim if _L33_adim >= 0 else _neg(dim_next, _L33_adim)] > 0 else 0) else 0:
            ndim = _L33_adim if _L34_apta else dim_next[_L33_adim if _L33_adim >= 0 else _neg(dim_next, _L33_adim)]
            expr_is_ptr = ap
            expr_dim = ndim
            expr_pta = 0
            expr_bt = 1
            expr_sz = dim_total(ndim) * bt_size(ap)
            expr_prec = _L35_aprec
            expr_nonneg = 0
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
            expr_is_var = 0
            return _L32_a
        deref_bt = ap if (1 if ap != 0 and ap != 7 else 0) else 1
        _L36_s = epos
        if 1 if deref_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
            e_s4(95, 102, 51, 50)
            ech(40)
        ecopy_p(_L32_a, _L35_aprec, 100)
        ech(91)
        ech(48)
        ech(93)
        if 1 if deref_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
            ech(41)
        eend()
        expr_is_ptr = 0
        expr_dim = 0
        expr_pta = 0
        expr_bt = deref_bt
        expr_sz = bt_size(expr_bt)
        expr_prec = 100
        expr_nonneg = bt_is_uns(expr_bt)
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        set_expr_bt_rng(expr_bt)
        expr_is_var = 0
        return _L36_s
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
                _L37_p_e = parse_unary()
                _L38_p_bt = expr_is_ptr
                expect(41)
                return e_mem_inc(_L37_p_e, -1, _L38_p_bt, is_inc, 1)
            if tok == 3:
                aname = tok_id
                next_tok()
                if tok == 91:
                    next_tok()
                    _L39_idx = parse_expr()
                    expect(93)
                    expect(41)
                    _L40_cur = epos
                    e_py_ident(aname)
                    eend()
                    return e_mem_inc(_L40_cur, _L39_idx, is_sym_ptr(aname), is_inc, 1)
            err_loc()
            _fprintf(stderr, "invalid lvalue for prefix ++/--\n")
            _exit(1)
        _L41_name = tok_id
        eu_note_mod(_L41_name)
        next_tok()
        if tok == 91:
            _L42_apk = is_sym_ptr(_L41_name)
            _L43_adim = get_sym_dim(_L41_name)
            _L44_apta = get_sym_pta(_L41_name)
            _L45_cur = epos
            e_py_ident(_L41_name)
            eend()
            while 1:
                next_tok()
                _L46_idx = parse_expr()
                _L46_idx = e_mat_cur(_L46_idx)
                _L47_idx_prec = expr_prec
                expect(93)
                if 1 if (1 if tok == 91 and _L43_adim > 0 else 0) and (1 if _L44_apta != 0 or dim_next[_L43_adim if _L43_adim >= 0 else _neg(dim_next, _L43_adim)] > 0 else 0) else 0:
                    _L48_st = ptr_elem_stride(_L43_adim, _L44_apta)
                    _L49_nxt = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(_L45_cur)
                    ech(44)
                    ech(32)
                    e_mul_stride(_L46_idx, _L47_idx_prec, _L48_st)
                    ech(41)
                    eend()
                    _L45_cur = _L49_nxt
                    _L43_adim = _L43_adim if _L44_apta else dim_next[_L43_adim if _L43_adim >= 0 else _neg(dim_next, _L43_adim)]
                    _L44_apta = 0
                    continue
                return e_mem_inc(_L45_cur, _L46_idx, _L42_apk, is_inc, 1)
        vpk = is_sym_ptr(_L41_name)
        vdim = get_sym_dim(_L41_name)
        vpta = get_sym_pta(_L41_name)
        vbt = get_sym_bt(_L41_name)
        vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
        vn = bt_bits(vbt)
        _L50_s = epos
        if is_loc_esc(_L41_name):
            na = epos
            e_py_ident(_L41_name)
            eend()
            return e_mem_inc(na, -1, vbt, is_inc, 1)
        elif vpk != 0:
            vst = ptr_elem_stride(vdim, vpta)
            ech(40)
            e_py_ident(_L41_name)
            e_s4(32, 58, 61, 32)
            e_s6(95, 112, 97, 100, 100, 40)
            e_py_ident(_L41_name)
            ech(44)
            ech(32)
            if 0 if is_inc else 1:
                ech(45)
            e_int(vst)
            ech(41)
            ech(41)
        elif vu:
            ech(40)
            e_py_ident(_L41_name)
            e_s4(32, 58, 61, 32)
            ech(40)
            e_py_ident(_L41_name)
            if is_inc:
                e_s4(32, 43, 32, 49)
            else:
                e_s4(32, 45, 32, 49)
            e_s4(41, 32, 38, 32)
            e_mask(vn)
            ech(41)
        elif 1 if vpk == 0 and bt_is_fp(vbt) else 0:
            ech(40)
            e_py_ident(_L41_name)
            e_s4(32, 58, 61, 32)
            e_py_ident(_L41_name)
            if is_inc:
                e_s4(32, 43, 32, 0)
            else:
                e_s4(32, 45, 32, 0)
            if vbt == 8:
                e_f32_one()
            else:
                e_s4(49, 46, 48, 0)
            ech(41)
        elif 1 if opt_trap and vpk == 0 else 0:
            ech(40)
            e_py_ident(_L41_name)
            e_s4(32, 58, 61, 32)
            if vn == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
            e_py_ident(_L41_name)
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
            e_py_ident(_L41_name)
            e_s4(32, 58, 61, 32)
            e_py_ident(_L41_name)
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
        return _L50_s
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
        if bt_is_fp(res_bt):
            a = e_conv_to(a, lprec, lbt, ldir, lhr, llo, lhi, res_bt)
            lprec = expr_prec
            b = e_conv_to(b, rprec, rbt, rdir, rhr, rlo, rhi, res_bt)
            rprec = expr_prec
            s = epos
            if op == 42:
                ecopy_p(a, lprec, 11)
                e_s4(32, 42, 32, 0)
                ecopy_p(b, rprec, 12)
                lprec = 11
            else:
                if 1 if res_bt == 9 or opt_float_eval_double else 0:
                    e_s6(95, 102, 100, 105, 118, 40)
                    ecopy(a)
                    ech(44)
                    ech(32)
                    ecopy(b)
                    ech(41)
                    lprec = 100
                else:
                    ecopy_p(a, lprec, 11)
                    e_s4(32, 47, 32, 0)
                    ecopy_p(b, rprec, 12)
                    lprec = 11
            eend()
            a = s
            lp = 0
            lbt = res_bt
            lsz = bt_size(res_bt)
            lhr = 0
            llo = 0
            lhi = 0
            ldir = 0
            ldm = 0
            lnn = 0
            lc = 0
            lcv = 0
            expr_is_var = 0
            continue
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
        _L1_s = epos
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
        a = _L1_s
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
            if bt_is_fp(res_bt):
                a = e_conv_to(a, lprec, lbt, ldir, lhr, llo, lhi, res_bt)
                lprec = expr_prec
                b = e_conv_to(b, rprec, rbt, rdir, rhr, rlo, rhi, res_bt)
                rprec = expr_prec
                _L5_s = epos
                ecopy_p(a, lprec, 10)
                ech(32)
                ech(op)
                ech(32)
                ecopy_p(b, rprec, 11)
                eend()
                a = _L5_s
                lp = 0
                ldim = 0
                lpta = 0
                lbt = res_bt
                lsz = bt_size(res_bt)
                lprec = 10
                lhr = 0
                llo = 0
                lhi = 0
                ldir = 0
                ldm = 0
                lnn = 0
                lc = 0
                lcv = 0
                expr_is_var = 0
                continue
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
            _L6_s = epos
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
            a = _L6_s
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
        if bt_is_fp(res_bt):
            a = e_conv_to(a, lprec, lbt, 0, 0, 0, 0, res_bt)
            lprec = expr_prec
            b = e_conv_to(b, rprec, rbt, 0, 0, 0, 0, res_bt)
            rprec = expr_prec
            s = epos
            e_s6(40, 49, 32, 105, 102, 32)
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
            e_s6(32, 101, 108, 115, 101, 32)
            ech(48)
            ech(41)
            eend()
            a = s
            lp = 0
            lbt = 1
            lsz = 4
            lprec = 100
            lnn = 1
            lc = 0
            lcv = 0
            lhr = 1
            llo = 0
            lhi = 1
            ldir = 0
            ldm = 0
            continue
        is_u = bt_is_uns(res_bt)
        lu = bt_is_uns(lbt)
        ru = bt_is_uns(rbt)
        if 1 if (1 if (0 if in_sizeof else 1) and is_u else 0) and lu != ru else 0:
            s_nn = lnn if (0 if lu else 1) else rnn
            if 0 if s_nn else 1:
                warn_loc()
                _fprintf(stderr, "comparison of integers of different signs\n")
        _L1_s = epos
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
            _L2_saved_p = expr_prec
            e_wrap_bt(b, rprec, res_bt)
            expr_prec = _L2_saved_p
        else:
            ecopy_p(b, rprec, 6)
        eend()
        a = _L1_s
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
        if bt_is_fp(res_bt):
            a = e_conv_to(a, lprec, lbt, 0, 0, 0, 0, res_bt)
            lprec = expr_prec
            b = e_conv_to(b, rprec, rbt, 0, 0, 0, 0, res_bt)
            rprec = expr_prec
            s = epos
            e_s6(40, 49, 32, 105, 102, 32)
            ecopy_p(a, lprec, 6)
            if op == 20:
                e_s4(32, 61, 61, 32)
            else:
                e_s4(32, 33, 61, 32)
            ecopy_p(b, rprec, 6)
            e_s6(32, 101, 108, 115, 101, 32)
            ech(48)
            ech(41)
            eend()
            a = s
            lp = 0
            lbt = 1
            lsz = 4
            lprec = 100
            lnn = 1
            lc = 0
            lcv = 0
            lhr = 1
            llo = 0
            lhi = 1
            ldir = 0
            ldm = 0
            continue
        is_u = bt_is_uns(res_bt)
        lu = bt_is_uns(lbt)
        ru = bt_is_uns(rbt)
        if 1 if (1 if (0 if in_sizeof else 1) and is_u else 0) and lu != ru else 0:
            s_nn = lnn if (0 if lu else 1) else rnn
            if 0 if s_nn else 1:
                warn_loc()
                _fprintf(stderr, "comparison of integers of different signs\n")
        _L1_s = epos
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
            _L2_saved_p = expr_prec
            e_wrap_bt(b, rprec, res_bt)
            expr_prec = _L2_saved_p
        else:
            ecopy_p(b, rprec, 6)
        eend()
        a = _L1_s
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
        if 1 if (0 if tp else 1) and bt_is_fp(res_bt) else 0:
            tv = e_conv_to(tv, tprec, tbt, 0, 0, 0, 0, res_bt)
            tprec = expr_prec
            fv = e_conv_to(fv, fprec, fbt, 0, 0, 0, 0, res_bt)
            fprec = expr_prec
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
                elif 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L32_rbt) else 0) else 0) and (1 if _L30_op >= 30 and _L30_op <= 33 else 0) else 0:
                    ubt = bt_uac(lbt, _L32_rbt)
                    le = epos
                    e_py_ident(name)
                    eend()
                    le = e_conv_to(le, 100, lbt, 0, 0, 0, 0, ubt)
                    lp2 = expr_prec
                    re = e_conv_to(_L31_rhs, _L33_rprec, _L32_rbt, 0, 0, 0, 0, ubt)
                    rp2 = expr_prec
                    raw = epos
                    rawp = 10
                    if _L30_op == 30:
                        ecopy_p(le, lp2, 10)
                        e_s4(32, 43, 32, 0)
                        ecopy_p(re, rp2, 11)
                        rawp = 10
                    elif _L30_op == 31:
                        ecopy_p(le, lp2, 10)
                        e_s4(32, 45, 32, 0)
                        ecopy_p(re, rp2, 11)
                        rawp = 10
                    elif _L30_op == 32:
                        ecopy_p(le, lp2, 11)
                        e_s4(32, 42, 32, 0)
                        ecopy_p(re, rp2, 12)
                        rawp = 11
                    else:
                        if 1 if ubt == 9 or opt_float_eval_double else 0:
                            e_s6(95, 102, 100, 105, 118, 40)
                            ecopy(le)
                            ech(44)
                            ech(32)
                            ecopy(re)
                            ech(41)
                            rawp = 100
                        else:
                            ecopy_p(le, lp2, 11)
                            e_s4(32, 47, 32, 0)
                            ecopy_p(re, rp2, 12)
                            rawp = 11
                    eend()
                    fe = e_conv_to(raw, rawp, ubt, 0, 0, 0, 0, lbt)
                    ecopy(fe)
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
    ce = _cast(_malloc(cap * 4, 7684), _I32)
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
    _free(ce, 7705)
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
                elif 1 if vpk == 0 and bt_is_fp(vbt) else 0:
                    o_str(_str(b" = "))
                    if 1 if (1 if lesc and vbt == 8 else 0) and (0 if opt_float_eval_double else 1) else 0:
                        o_str(_str(b"_f32("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    if 1 if (1 if lesc and vbt == 8 else 0) and (0 if opt_float_eval_double else 1) else 0:
                        o_ch(41)
                    if is_inc:
                        o_str(_str(b" + "))
                    else:
                        o_str(_str(b" - "))
                    if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                        id = f32_intern_cstr(_str(b"1.0"))
                        o_str(_str(b"_F"))
                        o_int(id)
                    else:
                        o_str(_str(b"1.0"))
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
            elif 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L12_rbt) else 0) else 0) and (1 if op >= 30 and op <= 33 else 0) else 0:
                ubt = bt_uac(lbt, _L12_rbt)
                le = epos
                if 1 if (1 if _L18_lesc and lbt == 8 else 0) and (0 if opt_float_eval_double else 1) else 0:
                    e_s4(95, 102, 51, 50)
                    ech(40)
                e_py_ident(name)
                if _L18_lesc:
                    ech(91)
                    ech(48)
                    ech(93)
                if 1 if (1 if _L18_lesc and lbt == 8 else 0) and (0 if opt_float_eval_double else 1) else 0:
                    ech(41)
                eend()
                le = e_conv_to(le, 100, lbt, 0, 0, 0, 0, ubt)
                lp2 = expr_prec
                re = e_conv_to(_L11_rhs, _L13_rprec, _L12_rbt, 0, 0, 0, 0, ubt)
                rp2 = expr_prec
                raw = epos
                rawp = 10
                if op == 30:
                    ecopy_p(le, lp2, 10)
                    e_s4(32, 43, 32, 0)
                    ecopy_p(re, rp2, 11)
                    rawp = 10
                elif op == 31:
                    ecopy_p(le, lp2, 10)
                    e_s4(32, 45, 32, 0)
                    ecopy_p(re, rp2, 11)
                    rawp = 10
                elif op == 32:
                    ecopy_p(le, lp2, 11)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(re, rp2, 12)
                    rawp = 11
                else:
                    if 1 if ubt == 9 or opt_float_eval_double else 0:
                        e_s6(95, 102, 100, 105, 118, 40)
                        ecopy(le)
                        ech(44)
                        ech(32)
                        ecopy(re)
                        ech(41)
                        rawp = 100
                    else:
                        ecopy_p(le, lp2, 11)
                        e_s4(32, 47, 32, 0)
                        ecopy_p(re, rp2, 12)
                        rawp = 11
                eend()
                o_str(_str(b" = "))
                o_conv_to(raw, rawp, ubt, 0, 0, 0, 0, lbt)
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
                            if unsized_arr:
                                loc_arr[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_arr, _i0)] = arr_n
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
                        if 1 if pk == 0 and bt == 8 else 0:
                            sl_str(_str(b" = 0.0\n") if opt_float_eval_double else _str(b" = _f32(0.0)\n"))
                        elif 1 if pk == 0 and bt == 9 else 0:
                            sl_str(_str(b" = 0.0\n"))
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
                        if unsized_arr:
                            loc_arr[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_arr, _i0)] = arr_n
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
                if 1 if pk == 0 and bt == 8 else 0:
                    o_str(_str(b" = "))
                    o_f32_zero()
                elif 1 if pk == 0 and bt == 9 else 0:
                    o_str(_str(b" = 0.0"))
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
        cond_save = _cast(_malloc((clen + 1) * 4, 9165), _I32)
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
        _free(cond_save, 9278)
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
        cvals = _cast(_malloc(cval_cap * 4, 9390), _I32)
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
                g_vals = _cast(_malloc(g_cap * 4, 9485), _I32)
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
                _free(g_vals, 9568)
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
        _free(cvals, 9597)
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
                pnames = _cast(_malloc(32 * 4, 9711), _I32)
                pptr = _cast(_malloc(32 * 4, 9712), _I32)
                pbt_arr = _cast(_malloc(32 * 4, 9713), _I32)
                pdim = _cast(_malloc(32 * 4, 9714), _I32)
                ppta = _cast(_malloc(32 * 4, 9715), _I32)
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
                    _free(pnames, 9858)
                    _free(pptr, 9859)
                    _free(pbt_arr, 9860)
                    _free(pdim, 9861)
                    _free(ppta, 9862)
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
                        if pb == 8:
                            o_str(_str(b"_float_t(") if opt_float_eval_double else _str(b"_f32("))
                            print_py_ident(pnames[i])
                            o_ch(41)
                        elif pb == 9:
                            o_str(_str(b"_float_t("))
                            print_py_ident(pnames[i])
                            o_ch(41)
                        elif bt_is_uns(pb):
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
                _free(pnames, 10123)
                _free(pptr, 10124)
                _free(pbt_arr, 10125)
                _free(pdim, 10126)
                _free(ppta, 10127)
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
                                    if 1 if is_ptr == 0 and bt == 8 else 0:
                                        o_f32_zero()
                                    elif 1 if is_ptr == 0 and bt == 9 else 0:
                                        o_str(_str(b"0.0"))
                                    else:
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
        if 1 if n_f32_lit > 0 and (0 if opt_float_eval_double else 1) else 0:
            fi_lit = 0
            while fi_lit < n_f32_lit:
                o_str(_str(b"_F"))
                o_int(fi_lit)
                o_str(_str(b" = _f32("))
                print_pool(f32_lit_off[fi_lit])
                o_ch(41)
                nl()
                fi_lit += 1
    finally:
        for _v in _stk: _v.release()

def prescan_is_fp_id(s_off, len):
    if 1 if (1 if (1 if (1 if (1 if len == 5 and src[s_off if s_off >= 0 else _neg(src, s_off)] == 102 else 0) and src[_i0 if (_i0 := s_off + 1) >= 0 else _neg(src, _i0)] == 108 else 0) and src[_i0 if (_i0 := s_off + 2) >= 0 else _neg(src, _i0)] == 111 else 0) and src[_i0 if (_i0 := s_off + 3) >= 0 else _neg(src, _i0)] == 97 else 0) and src[_i0 if (_i0 := s_off + 4) >= 0 else _neg(src, _i0)] == 116 else 0:
        return 2
    if 1 if (1 if (1 if (1 if (1 if (1 if len == 6 and src[s_off if s_off >= 0 else _neg(src, s_off)] == 100 else 0) and src[_i0 if (_i0 := s_off + 1) >= 0 else _neg(src, _i0)] == 111 else 0) and src[_i0 if (_i0 := s_off + 2) >= 0 else _neg(src, _i0)] == 117 else 0) and src[_i0 if (_i0 := s_off + 3) >= 0 else _neg(src, _i0)] == 98 else 0) and src[_i0 if (_i0 := s_off + 4) >= 0 else _neg(src, _i0)] == 108 else 0) and src[_i0 if (_i0 := s_off + 5) >= 0 else _neg(src, _i0)] == 101 else 0:
        return 1
    if len == 3:
        c0 = src[s_off if s_off >= 0 else _neg(src, s_off)]
        c1 = src[_i0 if (_i0 := s_off + 1) >= 0 else _neg(src, _i0)]
        c2 = src[_i0 if (_i0 := s_off + 2) >= 0 else _neg(src, _i0)]
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if c0 == 115 and c1 == 105 else 0) and c2 == 110 else 0) or (1 if (1 if c0 == 99 and c1 == 111 else 0) and c2 == 115 else 0) else 0) or (1 if (1 if c0 == 116 and c1 == 97 else 0) and c2 == 110 else 0) else 0) or (1 if (1 if c0 == 101 and c1 == 120 else 0) and c2 == 112 else 0) else 0) or (1 if (1 if c0 == 108 and c1 == 111 else 0) and c2 == 103 else 0) else 0) or (1 if (1 if c0 == 112 and c1 == 111 else 0) and c2 == 119 else 0) else 0:
            return 1
    elif len == 4:
        _L1_c0 = src[s_off if s_off >= 0 else _neg(src, s_off)]
        _L2_c1 = src[_i0 if (_i0 := s_off + 1) >= 0 else _neg(src, _i0)]
        _L3_c2 = src[_i0 if (_i0 := s_off + 2) >= 0 else _neg(src, _i0)]
        c3 = src[_i0 if (_i0 := s_off + 3) >= 0 else _neg(src, _i0)]
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _L1_c0 == 115 and _L2_c1 == 113 else 0) and _L3_c2 == 114 else 0) and c3 == 116 else 0) or (1 if (1 if (1 if _L1_c0 == 115 and _L2_c1 == 105 else 0) and _L3_c2 == 110 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 99 and _L2_c1 == 111 else 0) and _L3_c2 == 115 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 116 and _L2_c1 == 97 else 0) and _L3_c2 == 110 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 115 else 0) and _L3_c2 == 105 else 0) and c3 == 110 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 99 else 0) and _L3_c2 == 111 else 0) and c3 == 115 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 116 else 0) and _L3_c2 == 97 else 0) and c3 == 110 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 99 and _L2_c1 == 101 else 0) and _L3_c2 == 105 else 0) and c3 == 108 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 102 and _L2_c1 == 97 else 0) and _L3_c2 == 98 else 0) and c3 == 115 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 102 and _L2_c1 == 109 else 0) and _L3_c2 == 111 else 0) and c3 == 100 else 0) else 0:
            return 1
    elif len == 5:
        _L4_c0 = src[s_off if s_off >= 0 else _neg(src, s_off)]
        _L5_c1 = src[_i0 if (_i0 := s_off + 1) >= 0 else _neg(src, _i0)]
        _L6_c2 = src[_i0 if (_i0 := s_off + 2) >= 0 else _neg(src, _i0)]
        _L7_c3 = src[_i0 if (_i0 := s_off + 3) >= 0 else _neg(src, _i0)]
        c4 = src[_i0 if (_i0 := s_off + 4) >= 0 else _neg(src, _i0)]
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _L4_c0 == 97 and _L5_c1 == 116 else 0) and _L6_c2 == 97 else 0) and _L7_c3 == 110 else 0) and c4 == 50 else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 108 and _L5_c1 == 111 else 0) and _L6_c2 == 103 else 0) and _L7_c3 == 49 else 0) and c4 == 48 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 102 and _L5_c1 == 108 else 0) and _L6_c2 == 111 else 0) and _L7_c3 == 111 else 0) and c4 == 114 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 105 and _L5_c1 == 115 else 0) and _L6_c2 == 110 else 0) and _L7_c3 == 97 else 0) and c4 == 110 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 105 and _L5_c1 == 115 else 0) and _L6_c2 == 105 else 0) and _L7_c3 == 110 else 0) and c4 == 102 else 0) else 0:
            return 1
    return 0

def prescan_float_usage():
    global has_float, has_fp
    p = src_pos
    while p < src_len:
        c = src[p if p >= 0 else _neg(src, p)]
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 47 else 0:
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
        if ch_cls[c & 255] == 3:
            st = p
            while 1 if p < src_len and ch_cls[src[p if p >= 0 else _neg(src, p)] & 255] >= 2 else 0:
                p += 1
            r = prescan_is_fp_id(st, p - st)
            if r == 2:
                has_float = 1
                has_fp = 1
            elif r == 1:
                has_fp = 1
            continue
        if 1 if ch_cls[c & 255] == 2 or (1 if (1 if c == 46 and p + 1 < src_len else 0) and ch_cls[src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] & 255] == 2 else 0) else 0:
            if 1 if (1 if c == 48 and p + 1 < src_len else 0) and (1 if src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 120 or src[_i0 if (_i0 := p + 1) >= 0 else _neg(src, _i0)] == 88 else 0) else 0:
                p += 2
                while 1 if p < src_len and is_hex(src[p if p >= 0 else _neg(src, p)]) else 0:
                    p += 1
                continue
            while 1 if p < src_len and ch_cls[src[p if p >= 0 else _neg(src, p)] & 255] == 2 else 0:
                p += 1
            fp = 0
            if 1 if p < src_len and src[p if p >= 0 else _neg(src, p)] == 46 else 0:
                fp = 1
                p += 1
                while 1 if p < src_len and ch_cls[src[p if p >= 0 else _neg(src, p)] & 255] == 2 else 0:
                    p += 1
            if 1 if p < src_len and (1 if src[p if p >= 0 else _neg(src, p)] == 101 or src[p if p >= 0 else _neg(src, p)] == 69 else 0) else 0:
                fp = 1
                p += 1
                if 1 if p < src_len and (1 if src[p if p >= 0 else _neg(src, p)] == 43 or src[p if p >= 0 else _neg(src, p)] == 45 else 0) else 0:
                    p += 1
                while 1 if p < src_len and ch_cls[src[p if p >= 0 else _neg(src, p)] & 255] == 2 else 0:
                    p += 1
            if fp:
                has_fp = 1
                if 1 if p < src_len and (1 if src[p if p >= 0 else _neg(src, p)] == 102 or src[p if p >= 0 else _neg(src, p)] == 70 else 0) else 0:
                    has_float = 1
                    p += 1
            continue
        p += 1

def emit_float_runtime():
    if opt_compact:
        _printf("_ValueError,_OverflowError,_ZeroDivisionError = ValueError,OverflowError,ZeroDivisionError\n")
    _printf("import math as _math\n")
    _printf("_float_t = float\n")
    _printf("_FMTSZ['f'] = 4\n")
    _printf("_FMTSZ['d'] = 8\n")
    if has_float:
        if 0 if opt_float_eval_double else 1:
            _printf("try:\n")
            _printf("    import numpy as _np\n")
            _printf("except _Exception:\n")
            _printf("    raise _RuntimeError('numpy (version >= 2) is required to run programs using C float (or compile with --float-eval=double)')\n")
            _printf("_np.seterr(all='ignore')\n")
            _printf("_f32 = _np.float32\n")
        else:
            _printf("_f32 = _float_t\n")
    _printf("def _fdiv(a, b):\n")
    _printf("    if b == 0.0:\n")
    _printf("        if a == 0.0 or _math.isnan(a):\n")
    _printf("            return _float_t('nan')\n")
    _printf("        return _math.copysign(_float_t('inf'), _math.copysign(1.0, a) * _math.copysign(1.0, b))\n")
    _printf("    return a / b\n")
    _printf("def _sqrt(x):\n    try: return _math.sqrt(x)\n    except _ValueError: return _float_t('nan')\n")
    _printf("def _sin(x):\n    try: return _math.sin(x)\n    except _ValueError: return _float_t('nan')\n")
    _printf("def _cos(x):\n    try: return _math.cos(x)\n    except _ValueError: return _float_t('nan')\n")
    _printf("def _tan(x):\n    try: return _math.tan(x)\n    except _ValueError: return _float_t('nan')\n")
    _printf("def _asin(x):\n    try: return _math.asin(x)\n    except _ValueError: return _float_t('nan')\n")
    _printf("def _acos(x):\n    try: return _math.acos(x)\n    except _ValueError: return _float_t('nan')\n")
    _printf("def _atan(x): return _math.atan(x)\n")
    _printf("def _atan2(y, x): return _math.atan2(y, x)\n")
    _printf("def _sinh(x):\n    try: return _math.sinh(x)\n    except _OverflowError: return _math.copysign(_float_t('inf'), x)\n")
    _printf("def _cosh(x):\n    try: return _math.cosh(x)\n    except _OverflowError: return _float_t('inf')\n")
    _printf("def _tanh(x): return _math.tanh(x)\n")
    _printf("def _exp(x):\n    try: return _math.exp(x)\n    except _OverflowError: return _float_t('inf')\n")
    _printf("def _log(x):\n    try: return _math.log(x)\n    except _ValueError: return _float_t('-inf') if x == 0.0 else _float_t('nan')\n")
    _printf("def _log10(x):\n    try: return _math.log10(x)\n    except _ValueError: return _float_t('-inf') if x == 0.0 else _float_t('nan')\n")
    _printf("def _pow(x, y):\n    try: return _math.pow(x, y)\n    except _OverflowError: return _float_t('inf')\n    except _ValueError: return _float_t('inf') if x == 0.0 and y < 0.0 else _float_t('nan')\n")
    _printf("def _floor(x): return _float_t(x) if (_math.isnan(x) or _math.isinf(x)) else _float_t(_math.floor(x))\n")
    _printf("def _ceil(x): return _float_t(x) if (_math.isnan(x) or _math.isinf(x)) else _float_t(_math.ceil(x))\n")
    _printf("def _fabs(x): return _math.fabs(x)\n")
    _printf("def _fmod(x, y):\n    try: return _math.fmod(x, y)\n    except _ValueError: return _float_t('nan')\n")
    _printf("def _isnan(x): return 1 if _math.isnan(x) else 0\n")
    _printf("def _isinf(x): return 1 if _math.isinf(x) else 0\n")
    _printf("def _fmt_hex_fp(v, flags, prec, up):\n")
    _printf("    v = _float_t(v)\n")
    _printf("    if _math.isnan(v): s = 'NAN' if up else 'nan'\n")
    _printf("    elif _math.isinf(v): s = ('-' if v < 0 else ('+' if '+' in flags else (' ' if ' ' in flags else ''))) + ('INF' if up else 'inf')\n")
    _printf("    else:\n")
    _printf("        h = v.hex()\n")
    _printf("        neg = h.startswith('-')\n")
    _printf("        if neg: h = h[1:]\n")
    _printf("        sgn = '-' if neg else ('+' if '+' in flags else (' ' if ' ' in flags else ''))\n")
    _printf("        mant, exp = h[2:].split('p')\n")
    _printf("        ip, fp = mant.split('.')\n")
    _printf("        if prec is None:\n")
    _printf("            fp = fp.rstrip('0')\n")
    _printf("        else:\n")
    _printf("            if prec < _len(fp):\n")
    _printf("                iv = _int(ip + fp[:prec], 16)\n")
    _printf("                nxt = _int(fp[prec], 16)\n")
    _printf("                rest = fp[prec+1:].rstrip('0')\n")
    _printf("                if nxt > 8 or (nxt == 8 and (rest or (iv & 1))): iv += 1\n")
    _printf("                hx = _format(iv, 'x').zfill(prec + 1)\n")
    _printf("                if _len(hx) > prec + 1:\n")
    _printf("                    ev = _int(exp) + 4\n")
    _printf("                    exp = ('+' if ev >= 0 else '') + _str_t(ev)\n")
    _printf("                    ip, fp = hx[0], hx[1:1+prec]\n")
    _printf("                else:\n")
    _printf("                    ip, fp = hx[0], hx[1:]\n")
    _printf("            else:\n")
    _printf("                fp = fp + '0' * (prec - _len(fp))\n")
    _printf("        body = ip + ('.' + fp if (fp or '#' in flags) else '') + 'p' + exp\n")
    _printf("        s = sgn + '0x' + body\n")
    _printf("        if up: s = s.upper()\n")
    _printf("    return s\n")
    _printf("def _fmt_c(fmt, args):\n")
    _printf("    if not _isinstance(fmt, _str_t): fmt = _cstr(fmt)\n")
    _printf("    ai = 0; i = 0; n = _len(fmt); out = []\n")
    _printf("    while i < n:\n")
    _printf("        if fmt[i] == '%%' and i + 1 < n:\n")
    _printf("            if fmt[i + 1] == '%%': out.append('%%'); i += 2; continue\n")
    _printf("            j = i + 1; flags = ''\n")
    _printf("            while j < n and fmt[j] in '-+ #0': flags += fmt[j]; j += 1\n")
    _printf("            w = None\n")
    _printf("            if j < n and fmt[j] == '*':\n")
    _printf("                w = _int(args[ai]); ai += 1; j += 1\n")
    _printf("                if w < 0: flags += '-'; w = -w\n")
    _printf("            else:\n")
    _printf("                ws = j\n")
    _printf("                while j < n and '0' <= fmt[j] <= '9': j += 1\n")
    _printf("                if j > ws: w = _int(fmt[ws:j])\n")
    _printf("            pr = None\n")
    _printf("            if j < n and fmt[j] == '.':\n")
    _printf("                j += 1\n")
    _printf("                if j < n and fmt[j] == '*':\n")
    _printf("                    pr = _int(args[ai]); ai += 1; j += 1\n")
    _printf("                    if pr < 0: pr = None\n")
    _printf("                else:\n")
    _printf("                    ps = j\n")
    _printf("                    while j < n and '0' <= fmt[j] <= '9': j += 1\n")
    _printf("                    pr = _int(fmt[ps:j]) if j > ps else 0\n")
    _printf("            while j < n and fmt[j] in 'hlLzj': j += 1\n")
    _printf("            if j < n:\n")
    _printf("                c = fmt[j]\n")
    _printf("                if c in 'diuxXo':\n")
    _printf("                    val = _int(args[ai]); ai += 1\n")
    _printf("                    if c in 'uxXo': val = val & 4294967295\n")
    _printf("                    sp = '%%' + flags + (_str_t(w) if w is not None else '') + ('.' + _str_t(pr) if pr is not None else '') + ('d' if c == 'i' else c)\n")
    _printf("                    out.append(sp %% val); i = j + 1; continue\n")
    _printf("                if c in 'fFeEgG':\n")
    _printf("                    val = _float_t(args[ai]); ai += 1\n")
    _printf("                    sp = '%%' + flags + (_str_t(w) if w is not None else '') + ('.' + _str_t(pr) if pr is not None else '') + c\n")
    _printf("                    out.append(sp %% val); i = j + 1; continue\n")
    _printf("                if c in 'aA':\n")
    _printf("                    val = _float_t(args[ai]); ai += 1\n")
    _printf("                    s = _fmt_hex_fp(val, flags, pr, c == 'A')\n")
    _printf("                    if w is not None and _len(s) < w:\n")
    _printf("                        pad = w - _len(s)\n")
    _printf("                        if '-' in flags: s = s + ' ' * pad\n")
    _printf("                        elif '0' in flags and ('x' in s or 'X' in s):\n")
    _printf("                            ix = s.find('x') if 'x' in s else s.find('X')\n")
    _printf("                            s = s[:ix+1] + '0' * pad + s[ix+1:]\n")
    _printf("                        else: s = ' ' * pad + s\n")
    _printf("                    out.append(s); i = j + 1; continue\n")
    _printf("                if c == 's':\n")
    _printf("                    s = _cstr(args[ai]); ai += 1\n")
    _printf("                    if pr is not None: s = s[:pr]\n")
    _printf("                    if w is not None and _len(s) < w: s = (s + ' ' * (w - _len(s))) if '-' in flags else (' ' * (w - _len(s)) + s)\n")
    _printf("                    out.append(s); i = j + 1; continue\n")
    _printf("                if c == 'c':\n")
    _printf("                    s = _chr(_int(args[ai]) & 255); ai += 1\n")
    _printf("                    if w is not None and _len(s) < w: s = (s + ' ' * (w - _len(s))) if '-' in flags else (' ' * (w - _len(s)) + s)\n")
    _printf("                    out.append(s); i = j + 1; continue\n")
    _printf("        out.append(fmt[i]); i += 1\n")
    _printf("    return ''.join(out).encode('latin1')\n\n")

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
        _free(dead_to, 11199)
    dead_to = _cast(_malloc((out_len + 1) * 4, 11200), _I32)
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
        _free(dead_to, 11281)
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
    if has_fp:
        if 0 if u_fmtsz else 1:
            _printf("_FMTSZ={'b':1,'B':1,'h':2,'H':2,'f':4,'d':8}\n")
        emit_float_runtime()
    return u_out

def main(argc, argv):
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_parr, loc_dim, loc_pta, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, stat_loc_uid, last_decl_stat, block_depth, sl_buf, sl_len, sl_cap, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_len, id_tok, id_mac, ch_cls, scan_hhead, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_parr, glb_dim, glb_pta, glb_file, glb_line, glb_stat, glb_written, glb_esc, gesc_name, n_gesc, gesc_cap, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, td_name, td_bt, td_ptr, td_dim, td_pta, n_td, td_cap, last_td_ptr, last_td_dim, last_td_pta, dim_len, dim_stride, dim_next, n_dim, dim_cap, iv_buf, iv_len, iv_cap, stmt_elided, fn_cap, opt_no_inline, opt_float_eval_double, has_float, has_fp, f32_lit_off, n_f32_lit, f32_lit_cap, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_pdim, inl_ppta, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_dim, sub_pta, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, sw_st, sw_has_c, sw_sp, sw_inner_loop, sw_uid, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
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
    opt_float_eval_double = 0
    has_float = 0
    has_fp = 0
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
    src = _cast(_malloc(src_cap * 4, 11456), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 11458), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 11460), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 11462), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 11464), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 11465), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 11466), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 11467), _I32)
    loc_parr = _cast(_malloc(loc_cap * 4, 11468), _I32)
    loc_dim = _cast(_malloc(loc_cap * 4, 11469), _I32)
    loc_pta = _cast(_malloc(loc_cap * 4, 11470), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 11471), _I32)
    loc_py = _cast(_malloc(loc_cap * 4, 11472), _I32)
    loc_has_rng = _cast(_malloc(loc_cap * 4, 11473), _I32)
    loc_rlo = _cast(_malloc(loc_cap * 4, 11474), _I32)
    loc_rhi = _cast(_malloc(loc_cap * 4, 11475), _I32)
    ssa_loc_cap = 128
    ssa_loc_name = _cast(_malloc(ssa_loc_cap * 4, 11477), _I32)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _cast(_malloc(seen_loc_cap * 4, 11480), _I32)
    n_seen_loc = 0
    loc_uid = 0
    stat_loc_uid = 0
    last_decl_stat = 0
    block_depth = 0
    sl_cap = 1024
    sl_len = 0
    sl_buf = _cast(_malloc(sl_cap, 11487), 'B')
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 11489), _I32)
    glb_hnext = _cast(_malloc(glb_cap * 4, 11490), _I32)
    glb_hhead = _cast(_malloc(4096 * 4, 11491), _I32)
    fn_hhead = _cast(_malloc(4096 * 4, 11492), _I32)
    id_hhead = _cast(_malloc(4096 * 4, 11493), _I32)
    hi = 0
    while hi < 4096:
        glb_hhead[hi] = -1
        fn_hhead[hi] = -1
        id_hhead[hi] = -1
        hi += 1
    id_cap = 1024
    n_id = 0
    id_hnext = _cast(_malloc(id_cap * 4, 11496), _I32)
    id_off = _cast(_malloc(id_cap * 4, 11497), _I32)
    id_len = _cast(_malloc(id_cap * 4, 11498), _I32)
    id_tok = _cast(_malloc(id_cap * 4, 11499), _I32)
    id_mac = _cast(_malloc(id_cap * 4, 11500), _I32)
    ca_cap = 512
    ca_sp = 0
    ca_e = _cast(_malloc(ca_cap * 4, 11502), _I32)
    ca_prec = _cast(_malloc(ca_cap * 4, 11502), _I32)
    ca_bt = _cast(_malloc(ca_cap * 4, 11502), _I32)
    ca_ptr = _cast(_malloc(ca_cap * 4, 11502), _I32)
    ca_c = _cast(_malloc(ca_cap * 4, 11503), _I32)
    ca_cv = _cast(_malloc(ca_cap * 4, 11503), _I32)
    ca_hr = _cast(_malloc(ca_cap * 4, 11503), _I32)
    ca_rlo = _cast(_malloc(ca_cap * 4, 11504), _I32)
    ca_rhi = _cast(_malloc(ca_cap * 4, 11504), _I32)
    ca_nn = _cast(_malloc(ca_cap * 4, 11504), _I32)
    ca_var = _cast(_malloc(ca_cap * 4, 11504), _I32)
    scan_hhead = _cast(_malloc(256 * 4, 11505), _I32)
    _L1_hi = 0
    while _L1_hi < 256:
        scan_hhead[_L1_hi] = -1
        _L1_hi += 1
    ch_cls = _cast(_malloc(256 * 4, 11507), _I32)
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
    glb_ptr = _cast(_malloc(glb_cap * 4, 11518), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 11519), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 11520), _I32)
    glb_parr = _cast(_malloc(glb_cap * 4, 11521), _I32)
    glb_dim = _cast(_malloc(glb_cap * 4, 11522), _I32)
    glb_pta = _cast(_malloc(glb_cap * 4, 11523), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 11524), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 11525), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 11526), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 11527), _I32)
    glb_esc = _cast(_malloc(glb_cap * 4, 11528), _I32)
    gesc_cap = 64
    n_gesc = 0
    gesc_name = _cast(_malloc(gesc_cap * 4, 11530), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 11532), _I32)
    fn_hnext = _cast(_malloc(fn_cap * 4, 11533), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 11534), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 11535), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 11536), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 11537), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 11538), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 11539), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 11540), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 11541), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 11542), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 11543), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 11544), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 11545), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 11546), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 11547), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 11548), _I32)
    fn_has_rng = _cast(_malloc(fn_cap * 4, 11549), _I32)
    fn_rlo = _cast(_malloc(fn_cap * 4, 11550), _I32)
    fn_rhi = _cast(_malloc(fn_cap * 4, 11551), _I32)
    fn_is_empty = _cast(_malloc(fn_cap * 4, 11552), _I32)
    f32_lit_cap = 64
    n_f32_lit = 0
    f32_lit_off = _cast(_malloc(f32_lit_cap * 4, 11554), _I32)
    td_cap = 128
    n_td = 0
    td_name = _cast(_malloc(td_cap * 4, 11556), _I32)
    td_bt = _cast(_malloc(td_cap * 4, 11557), _I32)
    td_ptr = _cast(_malloc(td_cap * 4, 11558), _I32)
    td_dim = _cast(_malloc(td_cap * 4, 11559), _I32)
    td_pta = _cast(_malloc(td_cap * 4, 11560), _I32)
    last_td_ptr = 0
    last_td_dim = 0
    last_td_pta = 0
    dim_cap = 256
    dim_len = _cast(_malloc(dim_cap * 4, 11565), _I32)
    dim_stride = _cast(_malloc(dim_cap * 4, 11566), _I32)
    dim_next = _cast(_malloc(dim_cap * 4, 11567), _I32)
    dim_len[0] = 0
    dim_stride[0] = 1
    dim_next[0] = 0
    n_dim = 1
    iv_cap = 256
    iv_len = 0
    iv_buf = _cast(_malloc(iv_cap * 4, 11571), _I32)
    stmt_elided = 0
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 11576), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 11577), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 11578), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 11579), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 11580), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 11581), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 11584), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 11585), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 11586), _I32)
    inl_pdim = _cast(_malloc(inl_pcap * 4, 11587), _I32)
    inl_ppta = _cast(_malloc(inl_pcap * 4, 11588), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 11591), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 11592), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 11593), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 11594), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 11597), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 11598), _I32)
    sub_first = _cast(_malloc(sub_cap * 4, 11599), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 11600), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 11601), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 11602), _I32)
    sub_dim = _cast(_malloc(sub_cap * 4, 11603), _I32)
    sub_pta = _cast(_malloc(sub_cap * 4, 11604), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 11605), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 11606), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 11607), _I32)
    sub_hr = _cast(_malloc(sub_cap * 4, 11608), _I32)
    sub_rlo = _cast(_malloc(sub_cap * 4, 11609), _I32)
    sub_rhi = _cast(_malloc(sub_cap * 4, 11610), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 11612), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 11615), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 11618), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 11619), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 11620), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 11621), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 11622), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 11624), _I32)
    pp_taken = _cast(_malloc(64 * 4, 11625), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 11629), _I32)
    in_pos = _cast(_malloc(32 * 4, 11630), _I32)
    in_end = _cast(_malloc(32 * 4, 11631), _I32)
    in_mac = _cast(_malloc(32 * 4, 11632), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 11636), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 11637), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 11638), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 11639), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 11640), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 11641), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 11643), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 11651), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 11652), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 11653), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 11654), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 11656), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 11659), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 11660), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 11662), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 11664), _I32)
    eu_mod = _cast(_malloc(128 * 4, 11665), _I32)
    eu_read = _cast(_malloc(128 * 4, 11666), _I32)
    sw_st = _cast(_malloc(64 * 4, 11667), _I32)
    sw_has_c = _cast(_malloc(64 * 4, 11668), _I32)
    sw_sp = 0
    sw_inner_loop = 0
    sw_uid = 0
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"906"))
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
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if argv[ai][2] == 102 and argv[ai][3] == 108 else 0) and argv[ai][4] == 111 else 0) and argv[ai][5] == 97 else 0) and argv[ai][6] == 116 else 0) and argv[ai][7] == 45 else 0) and argv[ai][8] == 101 else 0) and argv[ai][9] == 118 else 0) and argv[ai][10] == 97 else 0) and argv[ai][11] == 108 else 0) and argv[ai][12] == 61 else 0) and argv[ai][13] == 100 else 0:
                opt_float_eval_double = 1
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
        out_buf = _cast(_malloc(out_cap, 11867), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 11868), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 11869), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 11870), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 11872), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 11873), _I32)
        _L9_ci = 0
        while _L9_ci < fn_cap:
            fn_out_s[_L9_ci] = -1
            fn_out_e[_L9_ci] = -1
            fn_live[_L9_ci] = 0
            _L9_ci += 1
    else:
        prescan_float_usage()
        if out_mode == 0:
            emit_runtime()
        else:
            _printf("#!/usr/bin/env python3\n")
            _printf("import sys as _sys\n")
            _printf("from otcc_rt import *\n")
            _printf("if _ASAN != %d:\n", 0 if opt_no_asan else 1)
            _printf("    raise _RuntimeError('otcc_rt.py ASan mode mismatch; rebuild otcc_rt.py with matching --no-asan')\n\n")
        if has_fp:
            emit_float_runtime()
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
        _free(dead_to, 12024)
        dead_ready = 0
    if opt_compact:
        _free(out_buf, 12025)
        _free(fn_out_s, 12025)
        _free(fn_out_e, 12025)
        _free(fn_live, 12025)
        _free(cg_from, 12025)
        _free(cg_to, 12025)
    _free(src, 12026)
    _free(pool, 12026)
    _free(ebuf, 12026)
    _free(str_buf, 12026)
    _free(loc_name, 12027)
    _free(loc_ptr, 12027)
    _free(loc_bt, 12027)
    _free(loc_arr, 12027)
    _free(loc_parr, 12027)
    _free(loc_dim, 12027)
    _free(loc_pta, 12027)
    _free(loc_esc, 12027)
    _free(loc_py, 12027)
    _free(loc_has_rng, 12028)
    _free(loc_rlo, 12028)
    _free(loc_rhi, 12028)
    _free(ssa_loc_name, 12028)
    _free(seen_loc, 12028)
    _free(glb_name, 12029)
    _free(glb_hnext, 12029)
    _free(glb_hhead, 12029)
    _free(fn_hhead, 12029)
    _free(id_hhead, 12030)
    _free(id_hnext, 12030)
    _free(id_off, 12030)
    _free(id_len, 12030)
    _free(id_tok, 12030)
    _free(id_mac, 12030)
    _free(ch_cls, 12030)
    _free(scan_hhead, 12030)
    _free(ca_e, 12031)
    _free(ca_prec, 12031)
    _free(ca_bt, 12031)
    _free(ca_ptr, 12031)
    _free(ca_c, 12031)
    _free(ca_cv, 12031)
    _free(ca_hr, 12031)
    _free(ca_rlo, 12031)
    _free(ca_rhi, 12031)
    _free(ca_nn, 12031)
    _free(ca_var, 12031)
    _free(sl_buf, 12032)
    _free(glb_ptr, 12032)
    _free(glb_bt, 12032)
    _free(glb_arr, 12032)
    _free(glb_parr, 12032)
    _free(glb_dim, 12032)
    _free(glb_pta, 12032)
    _free(glb_file, 12032)
    _free(glb_line, 12032)
    _free(glb_stat, 12032)
    _free(glb_written, 12032)
    _free(glb_esc, 12032)
    _free(gesc_name, 12032)
    _free(sw_st, 12033)
    _free(sw_has_c, 12033)
    _free(fn_name, 12034)
    _free(fn_hnext, 12034)
    _free(fn_ret, 12034)
    _free(fn_ret_bt, 12034)
    _free(fn_def, 12034)
    _free(fn_file, 12034)
    _free(fn_line, 12034)
    _free(fn_stat, 12034)
    _free(fn_called, 12035)
    _free(fn_cfile, 12035)
    _free(fn_cline, 12035)
    _free(fn_is_inl, 12036)
    _free(fn_inl_pos, 12036)
    _free(fn_inl_end, 12036)
    _free(fn_inl_np, 12036)
    _free(fn_inl_pbase, 12036)
    _free(fn_inl_busy, 12036)
    _free(fn_has_rng, 12037)
    _free(fn_rlo, 12037)
    _free(fn_rhi, 12037)
    _free(fn_is_empty, 12037)
    _free(f32_lit_off, 12038)
    _free(td_name, 12039)
    _free(td_bt, 12039)
    _free(td_ptr, 12039)
    _free(td_dim, 12039)
    _free(td_pta, 12039)
    _free(dim_len, 12040)
    _free(dim_stride, 12040)
    _free(dim_next, 12040)
    _free(iv_buf, 12040)
    _free(inl_tok, 12041)
    _free(inl_num, 12041)
    _free(inl_id, 12041)
    _free(inl_uns, 12041)
    _free(inl_nstr, 12041)
    _free(inl_line, 12041)
    _free(inl_pname, 12042)
    _free(inl_pptr, 12042)
    _free(inl_pbt, 12042)
    _free(inl_pdim, 12042)
    _free(inl_ppta, 12042)
    _free(inl_pos_st, 12043)
    _free(inl_end_st, 12043)
    _free(inl_sbase_st, 12043)
    _free(inl_np_st, 12043)
    _free(sub_name, 12044)
    _free(sub_ebuf, 12044)
    _free(sub_first, 12044)
    _free(sub_prec, 12044)
    _free(sub_bt, 12044)
    _free(sub_ptr, 12044)
    _free(sub_dim, 12044)
    _free(sub_pta, 12044)
    _free(sub_nn, 12044)
    _free(sub_c, 12044)
    _free(sub_cv, 12044)
    _free(sub_hr, 12044)
    _free(sub_rlo, 12044)
    _free(sub_rhi, 12044)
    _free(esc_name, 12045)
    _free(nn_loc_name, 12045)
    _free(mac_name, 12046)
    _free(mac_body, 12046)
    _free(mac_blen, 12046)
    _free(mac_def, 12046)
    _free(mac_busy, 12046)
    _free(pp_active, 12047)
    _free(pp_taken, 12047)
    _free(in_is_pool, 12048)
    _free(in_pos, 12048)
    _free(in_end, 12048)
    _free(in_mac, 12048)
    _free(ft_tok, 12049)
    _free(ft_num, 12049)
    _free(ft_id, 12049)
    _free(ft_uns, 12049)
    _free(ft_nstr, 12049)
    _free(ft_line, 12049)
    _free(ft_sbuf, 12049)
    _free(ext_name, 12050)
    _free(ext_mod, 12050)
    _free(ext_ptr, 12050)
    _free(ext_bt, 12050)
    _free(imp_mod, 12050)
    _free(lmap_py, 12051)
    _free(lmap_c, 12051)
    _free(inc_dirs, 12051)
    _free(eu_calls, 12051)
    _free(eu_mod, 12051)
    _free(eu_read, 12051)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(302,375),(303,376),(304,377),(305,378),(306,380),(307,381),(309,382),(310,383),(312,386),(313,387),(314,388),(315,389),(316,391),(317,392),(319,393),(320,394),(322,397),(324,398),(325,399),(326,400),(327,402),(329,405),(331,406),(332,407),(333,408),(334,410),(336,413),(338,414),(339,415),(340,416),(341,418),(343,422),(344,423),(346,424),(347,425),(348,426),(350,427),(352,428),(353,430),(355,433),(356,434),(358,437),(359,438),(361,439),(363,440),(365,441),(367,442),(369,443),(371,444),(373,445),(375,446),(377,447),(379,448),(381,449),(383,450),(385,451),(387,452),(389,453),(391,454),(393,455),(395,458),(396,459),(397,460),(398,461),(400,462),(402,463),(404,464),(405,466),(406,467),(408,468),(410,469),(411,471),(412,472),(414,473),(416,474),(418,475),(420,476),(421,478),(422,479),(424,480),(426,481),(428,482),(429,484),(430,485),(432,486),(434,487),(436,488),(438,489),(440,490),(441,492),(445,493),(449,494),(450,495),(452,496),(454,497),(455,499),(459,500),(463,501),(467,502),(471,503),(475,504),(479,505),(481,508),(483,509),(484,510),(485,511),(486,512),(487,513),(488,514),(489,516),(490,518),(491,519),(492,520),(493,521),(494,522),(495,523),(496,524),(497,526),(498,527),(499,528),(500,529),(501,530),(502,531),(503,532),(504,533),(506,536),(508,537),(509,538),(510,539),(511,540),(512,541),(513,543),(514,544),(515,545),(516,546),(518,547),(519,549),(520,550),(521,551),(522,552),(523,553),(524,554),(525,555),(526,557),(527,558),(528,559),(529,560),(530,561),(531,562),(532,563),(533,564),(535,567),(537,568),(538,569),(539,570),(540,572),(541,573),(543,576),(544,577),(546,580),(548,581),(549,582),(550,583),(553,584),(554,585),(556,589),(558,590),(559,591),(560,592),(563,593),(564,594),(566,598),(567,599),(568,600),(569,601),(570,602),(575,603),(580,604),(581,606),(582,608),(584,609),(586,612),(587,613),(588,614),(591,617),(592,618),(593,619),(595,620),(597,621),(600,624),(601,625),(602,626),(604,627),(606,628),(608,629),(610,630),(613,633),(615,634),(616,635),(617,636),(618,637),(619,639),(620,640),(622,642),(624,646),(625,647),(626,648),(627,649),(628,650),(630,654),(631,655),(632,656),(633,657),(636,658),(637,660),(639,661),(641,664),(642,665),(643,666),(644,667),(645,668),(647,672),(648,673),(649,674),(650,675),(651,676),(653,680),(654,681),(655,684),(657,685),(659,686),(661,687),(663,688),(665,689),(667,690),(669,691),(671,692),(673,693),(675,694),(677,695),(679,696),(681,697),(683,698),(685,699),(687,700),(689,701),(691,702),(693,703),(695,704),(697,711),(698,712),(699,713),(700,714),(702,715),(703,717),(705,720),(707,721),(708,722),(711,724),(712,725),(714,729),(716,730),(717,731),(718,732),(719,733),(720,734),(721,736),(722,737),(723,738),(725,742),(726,743),(727,744),(728,745),(729,746),(731,750),(732,751),(733,752),(735,755),(737,756),(738,757),(739,758),(740,759),(742,761),(744,765),(746,766),(747,767),(748,768),(750,771),(751,772),(752,773),(753,774),(755,775),(756,777),(758,780),(760,781),(762,782),(763,783),(764,784),(765,785),(766,786),(767,788),(768,789),(770,793),(772,794),(774,795),(775,796),(776,797),(777,798),(778,799),(779,801),(780,802),(782,806),(783,807),(785,808),(787,809),(789,810),(793,811),(795,812),(797,813),(799,814),(801,815),(803,816),(805,817),(807,818),(809,819),(811,820),(813,821),(815,822),(817,823),(819,824),(821,825),(823,826),(825,827),(827,828),(829,829),(831,830),(833,831),(835,832),(837,833),(839,834),(841,835),(843,836),(846,837),(848,840),(850,841),(852,842),(853,843),(854,844),(855,845),(856,846),(857,847),(858,849),(859,850),(860,851),(861,852),(862,853),(864,856),(866,857),(867,858),(868,859),(870,860),(871,862),(872,863),(873,864),(874,865),(875,867),(876,868),(877,869),(878,870),(879,871),(881,874),(882,875),(883,876),(884,877),(885,878),(886,879),(887,880),(888,882),(890,885),(891,886),(892,887),(893,888),(894,889),(895,890),(896,891),(897,892),(899,893),(900,895),(901,896),(902,897),(903,898),(904,899),(905,902),(906,903),(907,905),(908,906),(909,907),(910,908),(911,910),(912,911),(913,913),(914,914),(915,915),(916,916),(917,917),(918,920),(920,923),(921,924),(922,925),(923,926),(924,927),(925,928),(926,930),(928,931),(929,932),(930,934),(931,935),(932,936),(933,937),(934,938),(935,941),(937,942),(939,945),(940,946),(941,947),(942,948),(943,949),(944,950),(946,954),(947,955),(948,956),(949,957),(950,958),(952,960),(954,964),(955,965),(956,966),(957,967),(958,968),(960,969),(961,971),(963,974),(964,975),(965,976),(966,977),(967,978),(968,979),(971,980),(974,981),(977,982),(980,983),(983,984),(984,985),(985,986),(986,987),(988,988),(989,989),(991,991),(992,993),(993,995),(995,998),(996,999),(997,1000),(998,1001),(1000,1005),(1001,1006),(1003,1007),(1005,1008),(1007,1009),(1009,1012),(1010,1013),(1012,1014),(1014,1017),(1015,1018),(1017,1019),(1019,1020),(1021,1021),(1023,1024),(1024,1025),(1026,1026),(1028,1027),(1030,1030),(1031,1031),(1033,1034),(1035,1035),(1036,1036),(1037,1037),(1039,1038),(1041,1039),(1043,1040),(1045,1041),(1047,1042),(1049,1043),(1051,1044),(1052,1045),(1053,1046),(1054,1047),(1055,1048),(1056,1049),(1057,1050),(1058,1052),(1059,1054),(1060,1055),(1061,1056),(1062,1057),(1063,1058),(1064,1060),(1065,1062),(1067,1066),(1068,1067),(1069,1068),(1070,1069),(1072,1070),(1073,1072),(1075,1075),(1076,1076),(1077,1077),(1079,1078),(1081,1081),(1083,1082),(1084,1083),(1085,1084),(1086,1085),(1087,1086),(1088,1087),(1089,1089),(1090,1090),(1091,1091),(1092,1092),(1093,1093),(1094,1094),(1095,1095),(1096,1097),(1097,1098),(1098,1099),(1099,1100),(1100,1101),(1101,1102),(1102,1103),(1103,1104),(1105,1107),(1106,1108),(1107,1109),(1108,1110),(1111,1111),(1112,1112),(1113,1113),(1114,1114),(1117,1115),(1118,1116),(1120,1119),(1121,1120),(1122,1121),(1125,1124),(1127,1125),(1130,1128),(1132,1129),(1134,1130),(1135,1131),(1136,1132),(1138,1136),(1140,1137),(1141,1138),(1142,1139),(1143,1140),(1144,1142),(1145,1143),(1147,1146),(1149,1147),(1151,1148),(1152,1149),(1153,1150),(1154,1151),(1155,1152),(1157,1156),(1159,1157),(1160,1158),(1161,1159),(1162,1160),(1163,1161),(1164,1163),(1165,1164),(1166,1165),(1167,1166),(1168,1168),(1169,1169),(1170,1170),(1171,1171),(1172,1173),(1173,1174),(1174,1175),(1175,1176),(1177,1177),(1178,1179),(1179,1180),(1181,1182),(1182,1183),(1183,1184),(1184,1186),(1185,1188),(1187,1192),(1188,1193),(1190,1194),(1191,1195),(1193,1196),(1195,1197),(1197,1202),(1199,1203),(1200,1204),(1202,1205),(1203,1206),(1204,1207),(1205,1209),(1206,1210),(1207,1211),(1208,1212),(1209,1213),(1211,1214),(1212,1215),(1213,1216),(1214,1217),(1215,1219),(1216,1220),(1217,1222),(1218,1223),(1219,1224),(1220,1225),(1221,1226),(1222,1228),(1223,1229),(1224,1230),(1225,1231),(1226,1232),(1227,1233),(1228,1235),(1230,1237),(1231,1238),(1232,1240),(1233,1241),(1234,1242),(1235,1244),(1236,1245),(1238,1246),(1239,1247),(1240,1249),(1241,1250),(1242,1251),(1243,1252),(1244,1253),(1245,1254),(1246,1255),(1247,1256),(1248,1257),(1249,1258),(1250,1260),(1251,1261),(1252,1262),(1253,1263),(1254,1265),(1256,1266),(1257,1267),(1258,1268),(1259,1269),(1260,1270),(1261,1271),(1262,1273),(1263,1274),(1264,1275),(1265,1277),(1268,1279),(1269,1280),(1270,1281),(1271,1282),(1272,1285),(1273,1286),(1274,1287),(1275,1288),(1278,1289),(1279,1290),(1280,1292),(1281,1293),(1282,1294),(1283,1296),(1284,1297),(1285,1298),(1286,1300),(1287,1301),(1288,1303),(1289,1304),(1290,1305),(1291,1306),(1292,1307),(1293,1308),(1294,1309),(1295,1310),(1296,1311),(1297,1312),(1298,1313),(1299,1315),(1300,1316),(1301,1317),(1302,1319),(1303,1320),(1304,1321),(1305,1322),(1306,1323),(1307,1324),(1308,1325),(1309,1326),(1310,1328),(1311,1330),(1312,1331),(1313,1333),(1314,1334),(1315,1335),(1316,1337),(1317,1338),(1319,1341),(1321,1342),(1322,1343),(1324,1344),(1325,1345),(1326,1346),(1327,1348),(1328,1349),(1329,1350),(1330,1351),(1331,1352),(1333,1353),(1334,1355),(1337,1356),(1340,1357),(1345,1358),(1347,1361),(1349,1362),(1350,1363),(1351,1364),(1352,1365),(1353,1366),(1355,1367),(1356,1368),(1357,1369),(1358,1370),(1359,1371),(1360,1372),(1362,1373),(1363,1374),(1364,1375),(1367,1376),(1369,1378),(1370,1379),(1371,1380),(1372,1381),(1373,1383),(1374,1384),(1375,1385),(1376,1386),(1377,1387),(1379,1389),(1380,1392),(1382,1394),(1383,1397),(1384,1398),(1386,1401),(1388,1402),(1389,1403),(1390,1404),(1391,1405),(1392,1406),(1394,1407),(1395,1408),(1396,1409),(1397,1410),(1398,1411),(1399,1412),(1401,1413),(1402,1414),(1403,1415),(1405,1417),(1406,1419),(1408,1421),(1409,1424),(1410,1425),(1412,1428),(1414,1429),(1415,1430),(1416,1431),(1417,1432),(1418,1433),(1420,1434),(1421,1435),(1422,1436),(1423,1437),(1424,1438),(1425,1439),(1427,1440),(1430,1441),(1431,1442),(1432,1443),(1433,1444),(1434,1445),(1436,1446),(1439,1447),(1441,1449),(1442,1452),(1443,1453),(1445,1456),(1447,1457),(1448,1458),(1449,1459),(1450,1460),(1451,1461),(1453,1462),(1454,1463),(1455,1464),(1456,1465),(1459,1466),(1462,1467),(1465,1468),(1469,1469),(1470,1470),(1471,1471),(1472,1472),(1473,1473),(1475,1474),(1477,1475),(1480,1476),(1482,1478),(1484,1479),(1486,1480),(1489,1481),(1490,1483),(1491,1485),(1492,1486),(1494,1489),(1496,1490),(1497,1491),(1498,1492),(1499,1493),(1500,1494),(1502,1495),(1503,1496),(1504,1497),(1505,1498),(1506,1499),(1507,1500),(1508,1501),(1509,1502),(1510,1503),(1511,1504),(1512,1505),(1513,1506),(1515,1508),(1516,1511),(1517,1512),(1519,1515),(1521,1516),(1522,1517),(1523,1518),(1524,1519),(1525,1520),(1527,1521),(1528,1522),(1529,1523),(1530,1524),(1531,1525),(1532,1526),(1533,1527),(1535,1529),(1536,1532),(1537,1533),(1539,1536),(1541,1537),(1542,1538),(1543,1539),(1544,1540),(1545,1541),(1547,1542),(1548,1543),(1549,1544),(1550,1545),(1551,1546),(1553,1548),(1554,1551),(1555,1552),(1557,1555),(1559,1556),(1560,1557),(1561,1558),(1562,1559),(1563,1560),(1565,1561),(1566,1562),(1567,1563),(1568,1564),(1569,1565),(1570,1566),(1571,1567),(1573,1569),(1574,1572),(1575,1573),(1577,1576),(1579,1577),(1580,1578),(1581,1579),(1582,1580),(1583,1581),(1585,1582),(1586,1583),(1587,1584),(1588,1585),(1589,1586),(1590,1587),(1592,1588),(1593,1589),(1594,1590),(1595,1591),(1597,1593),(1598,1596),(1599,1597),(1601,1600),(1603,1601),(1604,1602),(1605,1603),(1606,1604),(1607,1605),(1609,1606),(1610,1607),(1611,1608),(1612,1609),(1613,1610),(1614,1611),(1616,1612),(1617,1613),(1618,1614),(1619,1615),(1621,1617),(1622,1620),(1623,1621),(1625,1624),(1627,1625),(1628,1626),(1629,1627),(1631,1628),(1632,1629),(1633,1630),(1634,1631),(1635,1632),(1637,1633),(1638,1634),(1639,1635),(1640,1636),(1642,1637),(1643,1638),(1644,1639),(1645,1640),(1646,1642),(1647,1643),(1649,1644),(1650,1645),(1651,1646),(1652,1647),(1653,1648),(1654,1650),(1655,1651),(1657,1654),(1659,1655),(1660,1656),(1661,1657),(1662,1659),(1664,1662),(1666,1663),(1667,1664),(1668,1665),(1669,1666),(1670,1667),(1671,1668),(1672,1669),(1673,1670),(1674,1671),(1675,1672),(1676,1673),(1677,1674),(1678,1675),(1679,1676),(1680,1677),(1681,1678),(1682,1679),(1683,1682),(1684,1684),(1685,1685),(1686,1686),(1687,1687),(1688,1688),(1689,1689),(1691,1690),(1692,1691),(1693,1693),(1694,1694),(1695,1695),(1696,1696),(1697,1697),(1700,1698),(1701,1699),(1702,1700),(1704,1701),(1705,1702),(1706,1704),(1707,1705),(1708,1706),(1709,1707),(1710,1708),(1711,1709),(1713,1710),(1714,1711),(1715,1714),(1716,1715),(1717,1716),(1719,1717),(1720,1718),(1721,1720),(1722,1722),(1723,1723),(1724,1724),(1725,1725),(1726,1726),(1728,1727),(1729,1728),(1730,1729),(1732,1731),(1733,1732),(1736,1734),(1737,1736),(1738,1737),(1740,1741),(1742,1742),(1743,1743),(1744,1744),(1745,1745),(1746,1746),(1747,1747),(1748,1748),(1749,1749),(1750,1750),(1751,1751),(1754,1753),(1755,1754),(1758,1756),(1759,1757),(1760,1758),(1761,1759),(1763,1760),(1764,1762),(1765,1763),(1766,1764),(1769,1765),(1771,1767),(1772,1768),(1773,1770),(1774,1772),(1775,1773),(1776,1774),(1779,1775),(1781,1776),(1782,1777),(1783,1778),(1786,1779),(1787,1780),(1788,1781),(1791,1782),(1792,1783),(1793,1784),(1794,1787),(1795,1789),(1798,1790),(1799,1791),(1800,1793),(1801,1794),(1802,1795),(1803,1796),(1804,1797),(1805,1799),(1809,1800),(1813,1801),(1814,1802),(1815,1803),(1816,1804),(1817,1805),(1818,1806),(1819,1807),(1820,1808),(1821,1809),(1822,1810),(1823,1814),(1827,1815),(1828,1816),(1829,1817),(1830,1818),(1832,1821),(1834,1822),(1835,1823),(1836,1824),(1837,1825),(1838,1826),(1839,1827),(1840,1828),(1841,1829),(1842,1830),(1843,1831),(1844,1832),(1845,1833),(1846,1835),(1847,1836),(1848,1837),(1849,1838),(1850,1839),(1851,1840),(1852,1841),(1853,1842),(1854,1843),(1855,1844),(1856,1845),(1857,1847),(1858,1848),(1859,1849),(1860,1850),(1861,1851),(1862,1852),(1864,1853),(1865,1854),(1866,1855),(1867,1856),(1868,1857),(1869,1859),(1870,1860),(1871,1861),(1872,1862),(1873,1863),(1874,1864),(1875,1865),(1876,1866),(1877,1867),(1878,1868),(1881,1870),(1882,1873),(1883,1874),(1884,1875),(1885,1876),(1886,1877),(1887,1879),(1888,1880),(1890,1881),(1891,1882),(1892,1883),(1893,1884),(1894,1885),(1895,1886),(1896,1887),(1898,1889),(1899,1890),(1900,1891),(1901,1892),(1902,1893),(1903,1894),(1904,1895),(1906,1897),(1907,1898),(1908,1899),(1909,1900),(1910,1901),(1911,1902),(1912,1903),(1913,1904),(1916,1906),(1917,1907),(1920,1909),(1921,1910),(1922,1911),(1923,1912),(1925,1913),(1926,1915),(1930,1916),(1932,1917),(1933,1919),(1934,1920),(1935,1921),(1937,1922),(1938,1923),(1939,1924),(1940,1925),(1941,1926),(1942,1927),(1943,1928),(1944,1931),(1945,1933),(1946,1934),(1947,1936),(1949,1937),(1950,1938),(1951,1939),(1953,1943),(1954,1944),(1955,1945),(1956,1946),(1957,1947),(1958,1949),(1959,1950),(1960,1951),(1961,1952),(1962,1953),(1963,1954),(1964,1955),(1965,1956),(1966,1957),(1967,1958),(1968,1959),(1969,1961),(1970,1962),(1971,1963),(1973,1964),(1974,1967),(1975,1968),(1976,1969),(1977,1970),(1979,1971),(1980,1973),(1981,1974),(1982,1975),(1983,1976),(1984,1977),(1985,1979),(1986,1981),(1987,1982),(1988,1983),(1989,1984),(1990,1985),(1991,1987),(1992,1990),(1993,1991),(1994,1992),(1995,1993),(1996,1994),(1997,1995),(1999,1996),(2000,1998),(2001,1999),(2002,2000),(2003,2001),(2006,2002),(2007,2003),(2009,2004),(2010,2005),(2011,2007),(2012,2008),(2013,2010),(2014,2011),(2015,2012),(2016,2013),(2017,2014),(2019,2015),(2021,2016),(2022,2017),(2024,2018),(2025,2019),(2026,2020),(2027,2022),(2028,2023),(2029,2024),(2030,2025),(2031,2026),(2032,2027),(2033,2028),(2034,2029),(2035,2031),(2036,2032),(2037,2033),(2038,2034),(2039,2035),(2040,2036),(2042,2037),(2043,2038),(2044,2039),(2045,2041),(2046,2042),(2047,2044),(2048,2045),(2052,2046),(2055,2047),(2057,2048),(2059,2049),(2063,2050),(2065,2051),(2066,2052),(2067,2053),(2068,2054),(2072,2055),(2075,2056),(2077,2057),(2079,2058),(2080,2059),(2081,2063),(2083,2066),(2084,2067),(2086,2068),(2088,2069),(2090,2070),(2092,2073),(2093,2074),(2095,2075),(2097,2076),(2099,2077),(2101,2078),(2103,2081),(2105,2082),(2106,2083),(2111,2084),(2112,2086),(2113,2087),(2114,2088),(2115,2089),(2116,2090),(2117,2091),(2118,2092),(2119,2093),(2120,2095),(2121,2096),(2124,2097),(2125,2098),(2126,2099),(2127,2100),(2129,2102),(2130,2103),(2131,2104),(2132,2105),(2134,2109),(2136,2110),(2137,2111),(2138,2112),(2139,2113),(2140,2114),(2141,2115),(2143,2118),(2145,2119),(2146,2120),(2149,2121),(2155,2124),(2156,2125),(2158,2126),(2160,2129),(2161,2130),(2163,2131),(2165,2134),(2166,2135),(2168,2136),(2170,2139),(2171,2140),(2172,2141),(2173,2142),(2175,2144),(2177,2148),(2178,2149),(2180,2152),(2182,2153),(2183,2154),(2184,2155),(2185,2156),(2186,2157),(2188,2159),(2189,2161),(2190,2163),(2191,2164),(2192,2165),(2193,2166),(2194,2167),(2195,2168),(2196,2169),(2197,2170),(2198,2171),(2199,2172),(2200,2173),(2201,2175),(2203,2177),(2204,2179),(2205,2181),(2206,2182),(2207,2183),(2208,2184),(2209,2185),(2211,2186),(2213,2187),(2214,2189),(2215,2190),(2216,2191),(2217,2192),(2218,2193),(2219,2194),(2220,2195),(2221,2196),(2222,2197),(2223,2199),(2224,2200),(2225,2202),(2226,2203),(2227,2204),(2228,2206),(2229,2207),(2230,2208),(2231,2210),(2232,2211),(2234,2212),(2235,2214),(2236,2215),(2237,2216),(2238,2217),(2240,2218),(2241,2220),(2243,2221),(2244,2223),(2245,2226),(2246,2229),(2247,2230),(2248,2231),(2249,2232),(2250,2233),(2251,2234),(2252,2235),(2253,2236),(2254,2237),(2256,2238),(2258,2240),(2259,2241),(2260,2242),(2261,2243),(2262,2245),(2263,2246),(2264,2247),(2265,2248),(2266,2249),(2267,2250),(2268,2253),(2269,2254),(2270,2255),(2271,2256),(2272,2257),(2273,2258),(2274,2260),(2275,2261),(2276,2262),(2277,2265),(2278,2266),(2279,2267),(2280,2268),(2281,2269),(2284,2270),(2286,2272),(2287,2273),(2288,2274),(2289,2275),(2290,2276),(2291,2278),(2292,2279),(2293,2280),(2294,2281),(2295,2282),(2296,2283),(2297,2284),(2299,2285),(2300,2287),(2301,2288),(2302,2289),(2303,2290),(2304,2291),(2305,2292),(2306,2293),(2308,2294),(2310,2297),(2311,2298),(2312,2299),(2314,2300),(2315,2301),(2317,2302),(2318,2305),(2319,2306),(2320,2307),(2321,2308),(2322,2309),(2323,2310),(2324,2311),(2327,2312),(2330,2313),(2331,2314),(2334,2315),(2335,2317),(2336,2318),(2337,2319),(2338,2320),(2339,2322),(2340,2323),(2341,2324),(2342,2325),(2343,2326),(2344,2327),(2347,2328),(2351,2329),(2354,2330),(2356,2331),(2358,2333),(2359,2335),(2360,2336),(2361,2340),(2362,2341),(2363,2342),(2364,2343),(2365,2344),(2366,2345),(2368,2347),(2369,2348),(2370,2350),(2372,2351),(2374,2352),(2375,2353),(2376,2354),(2377,2355),(2378,2356),(2379,2360),(2380,2361),(2381,2362),(2382,2363),(2383,2364),(2384,2365),(2385,2366),(2386,2367),(2387,2368),(2388,2369),(2390,2370),(2391,2372),(2392,2373),(2393,2374),(2395,2375),(2396,2377),(2397,2378),(2399,2380),(2400,2381),(2402,2382),(2403,2384),(2404,2386),(2406,2387),(2407,2388),(2408,2389),(2409,2390),(2411,2391),(2413,2392),(2414,2394),(2415,2395),(2416,2396),(2417,2397),(2418,2398),(2419,2399),(2420,2400),(2421,2401),(2422,2403),(2423,2404),(2425,2405),(2426,2407),(2427,2408),(2428,2409),(2429,2410),(2431,2411),(2432,2413),(2434,2414),(2435,2416),(2436,2418),(2437,2419),(2438,2420),(2439,2422),(2440,2424),(2441,2425),(2442,2429),(2443,2430),(2444,2431),(2445,2432),(2446,2433),(2447,2434),(2449,2435),(2452,2436),(2453,2437),(2454,2438),(2455,2440),(2456,2441),(2457,2442),(2458,2443),(2459,2444),(2460,2445),(2461,2446),(2462,2447),(2463,2448),(2464,2449),(2467,2450),(2470,2452),(2472,2453),(2473,2454),(2474,2455),(2475,2458),(2478,2459),(2479,2460),(2480,2461),(2481,2464),(2482,2465),(2483,2466),(2484,2467),(2485,2468),(2486,2469),(2487,2470),(2488,2471),(2489,2473),(2490,2474),(2491,2475),(2492,2476),(2493,2477),(2494,2478),(2495,2479),(2496,2480),(2497,2481),(2498,2482),(2499,2483),(2500,2486),(2501,2487),(2502,2488),(2503,2492),(2504,2493),(2506,2494),(2510,2495),(2514,2496),(2518,2497),(2522,2498),(2526,2499),(2530,2500),(2531,2501),(2533,2502),(2537,2503),(2541,2504),(2545,2505),(2549,2506),(2553,2507),(2557,2508),(2561,2509),(2565,2510),(2569,2511),(2573,2512),(2577,2513),(2581,2514),(2585,2515),(2589,2517),(2590,2518),(2591,2519),(2593,2523),(2594,2524),(2595,2525),(2596,2526),(2597,2527),(2598,2528),(2599,2529),(2600,2530),(2601,2531),(2602,2533),(2604,2539),(2605,2540),(2606,2541),(2607,2542),(2609,2543),(2610,2545),(2612,2548),(2614,2549),(2615,2550),(2616,2551),(2617,2552),(2618,2553),(2619,2554),(2620,2555),(2621,2557),(2622,2558),(2623,2559),(2624,2560),(2625,2561),(2626,2562),(2628,2565),(2630,2566),(2631,2567),(2632,2568),(2633,2569),(2634,2570),(2635,2572),(2636,2573),(2637,2574),(2638,2575),(2639,2576),(2641,2579),(2642,2580),(2644,2581),(2646,2584),(2647,2585),(2648,2586),(2649,2587),(2650,2588),(2651,2589),(2652,2591),(2654,2594),(2655,2595),(2657,2596),(2659,2597),(2661,2600),(2662,2601),(2663,2602),(2665,2604),(2666,2605),(2667,2606),(2669,2610),(2670,2611),(2671,2612),(2673,2614),(2678,2615),(2679,2616),(2680,2617),(2682,2621),(2684,2622),(2685,2623),(2686,2624),(2687,2626),(2689,2629),(2690,2630),(2692,2631),(2694,2632),(2696,2633),(2698,2634),(2700,2637),(2701,2638),(2703,2639),(2705,2640),(2707,2643),(2708,2644),(2710,2647),(2711,2648),(2713,2651),(2714,2652),(2716,2653),(2718,2654),(2720,2657),(2721,2658),(2723,2659),(2725,2660),(2727,2661),(2729,2662),(2731,2663),(2733,2664),(2735,2667),(2736,2668),(2738,2669),(2740,2670),(2741,2671),(2743,2672),(2745,2673),(2747,2674),(2749,2675),(2751,2678),(2752,2679),(2754,2682),(2756,2683),(2757,2684),(2758,2685),(2760,2686),(2761,2688),(2762,2689),(2763,2690),(2764,2692),(2765,2693),(2766,2694),(2768,2697),(2770,2698),(2771,2699),(2772,2700),(2775,2701),(2776,2702),(2777,2703),(2779,2704),(2781,2707),(2782,2708),(2783,2709),(2784,2710),(2785,2712),(2786,2713),(2787,2714),(2791,2716),(2796,2720),(2797,2721),(2800,2722),(2801,2723),(2802,2724),(2805,2726),(2807,2730),(2808,2731),(2811,2732),(2812,2733),(2813,2734),(2817,2736),(2820,2741),(2821,2742),(2823,2743),(2825,2744),(2827,2748),(2828,2749),(2830,2750),(2832,2751),(2833,2752),(2834,2753),(2836,2754),(2837,2755),(2838,2756),(2839,2757),(2840,2758),(2841,2759),(2842,2760),(2844,2761),(2846,2762),(2847,2764),(2848,2765),(2849,2766),(2850,2767),(2851,2768),(2852,2769),(2853,2770),(2855,2771),(2857,2773),(2859,2776),(2860,2777),(2862,2778),(2864,2779),(2865,2780),(2866,2781),(2867,2782),(2868,2783),(2869,2784),(2871,2785),(2872,2787),(2874,2788),(2876,2789),(2878,2793),(2879,2794),(2881,2797),(2882,2798),(2884,2799),(2886,2802),(2887,2803),(2889,2804),(2890,2805),(2892,2806),(2894,2809),(2895,2810),(2896,2811),(2897,2812),(2899,2813),(2901,2814),(2902,2816),(2904,2817),(2906,2820),(2907,2821),(2909,2822),(2910,2823),(2911,2824),(2913,2825),(2915,2826),(2916,2828),(2918,2829),(2919,2830),(2921,2833),(2922,2834),(2924,2835),(2926,2836),(2928,2839),(2929,2840),(2931,2841),(2933,2842),(2935,2845),(2936,2846),(2938,2847),(2940,2848),(2942,2851),(2943,2852),(2945,2853),(2947,2856),(2948,2857),(2949,2858),(2951,2859),(2953,2860),(2955,2863),(2957,2864),(2958,2865),(2959,2866),(2960,2867),(2962,2869),(2963,2870),(2964,2871),(2966,2875),(2967,2876),(2968,2877),(2969,2878),(2970,2879),(2971,2880),(2972,2881),(2973,2882),(2974,2884),(2976,2888),(2977,2889),(2978,2890),(2979,2891),(2980,2892),(2981,2893),(2982,2894),(2983,2895),(2984,2897),(2986,2901),(2987,2902),(2992,2903),(2995,2904),(2997,2905),(2998,2906),(2999,2907),(3001,2909),(3002,2910),(3003,2911),(3005,2915),(3006,2916),(3009,2917),(3012,2918),(3013,2919),(3014,2920),(3015,2921),(3017,2923),(3018,2924),(3019,2925),(3021,2929),(3022,2930),(3027,2931),(3030,2932),(3032,2933),(3033,2934),(3034,2935),(3036,2937),(3037,2938),(3038,2939),(3040,2943),(3041,2944),(3044,2945),(3047,2946),(3048,2947),(3049,2948),(3050,2949),(3052,2951),(3053,2952),(3054,2953),(3056,2958),(3058,2959),(3059,2960),(3060,2961),(3061,2962),(3065,2963),(3066,2964),(3067,2965),(3073,2966),(3075,2968),(3076,2969),(3077,2970),(3078,2971),(3080,2974),(3081,2975),(3085,2976),(3086,2977),(3087,2978),(3090,2979),(3091,2980),(3092,2981),(3097,2982),(3101,2983),(3103,2985),(3104,2986),(3105,2987),(3106,2988),(3107,2989),(3108,2990),(3109,2991),(3110,2992),(3111,2993),(3113,2998),(3114,2999),(3115,3000),(3116,3001),(3117,3002),(3120,3003),(3121,3004),(3127,3006),(3132,3007),(3133,3008),(3136,3011),(3137,3012),(3140,3013),(3141,3014),(3144,3015),(3145,3016),(3153,3018),(3154,3019),(3159,3020),(3160,3021),(3162,3022),(3164,3023),(3167,3029),(3169,3030),(3170,3031),(3171,3032),(3172,3034),(3173,3035),(3174,3036),(3175,3037),(3177,3040),(3179,3041),(3181,3042),(3182,3043),(3183,3044),(3184,3045),(3186,3046),(3188,3047),(3190,3051),(3192,3052),(3193,3053),(3194,3054),(3195,3056),(3196,3057),(3199,3058),(3202,3059),(3203,3060),(3205,3061),(3206,3062),(3209,3063),(3210,3064),(3212,3065),(3215,3066),(3216,3067),(3217,3069),(3218,3070),(3220,3071),(3223,3072),(3224,3073),(3225,3075),(3226,3076),(3227,3077),(3230,3078),(3231,3079),(3233,3080),(3236,3081),(3237,3082),(3238,3084),(3239,3085),(3244,3086),(3247,3087),(3248,3088),(3249,3089),(3254,3091),(3255,3093),(3256,3094),(3257,3095),(3258,3097),(3259,3098),(3261,3099),(3262,3100),(3263,3101),(3264,3102),(3265,3103),(3266,3105),(3267,3106),(3268,3107),(3269,3108),(3274,3109),(3275,3111),(3276,3112),(3277,3113),(3278,3114),(3279,3115),(3280,3117),(3281,3118),(3283,3121),(3284,3122),(3285,3123),(3288,3124),(3289,3125),(3290,3127),(3291,3128),(3292,3129),(3293,3130),(3294,3132),(3295,3133),(3297,3134),(3298,3135),(3299,3136),(3300,3138),(3301,3139),(3302,3140),(3307,3141),(3308,3143),(3309,3144),(3311,3146),(3313,3151),(3315,3152),(3317,3153),(3318,3154),(3319,3155),(3322,3156),(3325,3157),(3326,3158),(3329,3159),(3333,3160),(3335,3161),(3337,3162),(3338,3163),(3339,3164),(3341,3165),(3342,3166),(3345,3167),(3347,3168),(3350,3169),(3355,3170),(3356,3171),(3357,3173),(3358,3174),(3359,3175),(3360,3176),(3361,3177),(3364,3178),(3365,3179),(3367,3180),(3370,3181),(3374,3182),(3376,3183),(3381,3184),(3385,3185),(3386,3186),(3389,3187),(3390,3188),(3392,3189),(3395,3190),(3399,3191),(3401,3192),(3406,3193),(3410,3194),(3411,3195),(3414,3196),(3415,3197),(3417,3198),(3420,3199),(3424,3200),(3426,3201),(3431,3202),(3434,3203),(3439,3205),(3442,3206),(3443,3207),(3446,3208),(3450,3209),(3452,3210),(3457,3211),(3458,3213),(3459,3214),(3460,3215),(3462,3216),(3463,3217),(3464,3218),(3465,3219),(3466,3220),(3467,3221),(3469,3222),(3470,3223),(3471,3224),(3473,3229),(3475,3230),(3477,3231),(3478,3232),(3479,3233),(3480,3234),(3481,3236),(3482,3237),(3483,3238),(3484,3241),(3485,3242),(3486,3243),(3487,3244),(3490,3245),(3491,3247),(3492,3248),(3493,3249),(3494,3250),(3497,3251),(3498,3255),(3499,3256),(3500,3257),(3504,3258),(3505,3259),(3506,3260),(3513,3262),(3515,3263),(3518,3264),(3520,3265),(3526,3266),(3528,3269),(3532,3271),(3533,3273),(3534,3274),(3535,3275),(3541,3276),(3542,3278),(3544,3279),(3546,3280),(3547,3281),(3548,3282),(3553,3283),(3558,3284),(3563,3285),(3564,3286),(3565,3287),(3573,3289),(3577,3292),(3578,3293),(3579,3294),(3580,3295),(3581,3296),(3583,3297),(3588,3298),(3591,3299),(3592,3301),(3593,3302),(3596,3303),(3600,3304),(3602,3305),(3603,3306),(3604,3307),(3606,3308),(3607,3309),(3610,3310),(3612,3311),(3615,3312),(3620,3313),(3621,3314),(3622,3318),(3623,3319),(3624,3320),(3625,3321),(3626,3322),(3630,3323),(3631,3324),(3634,3325),(3638,3326),(3641,3328),(3645,3330),(3646,3331),(3647,3332),(3651,3333),(3652,3334),(3655,3335),(3659,3336),(3662,3338),(3666,3340),(3667,3341),(3668,3342),(3672,3343),(3673,3344),(3676,3345),(3680,3346),(3683,3348),(3687,3350),(3688,3351),(3694,3352),(3700,3353),(3706,3354),(3707,3355),(3708,3356),(3714,3357),(3715,3358),(3716,3359),(3717,3360),(3726,3361),(3727,3362),(3728,3363),(3732,3364),(3733,3365),(3737,3366),(3741,3367),(3744,3369),(3748,3371),(3749,3372),(3750,3373),(3759,3374),(3760,3375),(3761,3376),(3765,3377),(3766,3378),(3770,3379),(3774,3380),(3777,3382),(3781,3384),(3782,3385),(3786,3386),(3787,3387),(3792,3389),(3796,3391),(3797,3394),(3798,3395),(3799,3396),(3801,3397),(3802,3398),(3804,3401),(3805,3402),(3806,3403),(3807,3404),(3808,3405),(3809,3408),(3810,3409),(3811,3410),(3813,3411),(3818,3412),(3821,3413),(3822,3415),(3823,3416),(3826,3417),(3830,3418),(3832,3419),(3833,3420),(3834,3421),(3835,3422),(3836,3424),(3837,3425),(3838,3426),(3840,3427),(3841,3428),(3842,3429),(3843,3430),(3844,3431),(3845,3432),(3847,3433),(3848,3434),(3849,3435),(3851,3438),(3853,3439),(3854,3440),(3855,3441),(3856,3442),(3857,3443),(3858,3444),(3859,3445),(3860,3446),(3861,3447),(3862,3448),(3863,3449),(3864,3450),(3865,3451),(3866,3452),(3867,3453),(3868,3454),(3869,3455),(3870,3456),(3871,3457),(3872,3458),(3873,3459),(3874,3461),(3877,3462),(3879,3463),(3881,3464),(3883,3465),(3886,3466),(3889,3467),(3892,3468),(3897,3469),(3901,3470),(3904,3471),(3905,3472),(3906,3473),(3907,3474),(3908,3475),(3909,3476),(3910,3477),(3911,3478),(3912,3480),(3913,3482),(3915,3483),(3916,3484),(3917,3485),(3918,3486),(3919,3488),(3920,3489),(3921,3490),(3922,3491),(3923,3492),(3924,3493),(3925,3494),(3926,3495),(3927,3496),(3928,3497),(3929,3498),(3930,3499),(3931,3500),(3932,3501),(3933,3502),(3934,3503),(3935,3505),(3936,3507),(3938,3508),(3940,3509),(3942,3510),(3944,3511),(3946,3512),(3948,3515),(3950,3516),(3951,3517),(3952,3518),(3953,3519),(3954,3520),(3955,3521),(3957,3525),(3958,3526),(3963,3527),(3968,3528),(3969,3529),(3970,3530),(3974,3531),(3978,3532),(3984,3533),(3988,3536),(3989,3537),(3992,3538),(3995,3539),(3996,3540),(3997,3541),(3999,3542),(4001,3543),(4004,3544),(4006,3548),(4007,3549),(4008,3550),(4009,3551),(4011,3552),(4012,3554),(4014,3557),(4015,3558),(4016,3559),(4017,3560),(4019,3561),(4020,3563),(4022,3566),(4023,3567),(4024,3568),(4025,3569),(4027,3570),(4028,3572),(4030,3575),(4032,3576),(4034,3577),(4035,3578),(4036,3579),(4037,3581),(4039,3584),(4043,3585),(4044,3586),(4045,3587),(4046,3588),(4047,3589),(4048,3590),(4049,3591),(4050,3592),(4053,3593),(4056,3594),(4057,3595),(4058,3596),(4059,3597),(4060,3598),(4061,3599),(4062,3601),(4063,3602),(4067,3605),(4071,3606),(4072,3607),(4073,3608),(4074,3609),(4075,3610),(4076,3611),(4077,3612),(4078,3613),(4081,3614),(4084,3615),(4085,3616),(4086,3617),(4087,3618),(4088,3619),(4089,3620),(4090,3622),(4091,3623),(4095,3626),(4097,3627),(4098,3628),(4099,3629),(4100,3631),(4102,3634),(4103,3635),(4104,3636),(4108,3639),(4111,3640),(4114,3641),(4117,3642),(4119,3643),(4122,3644),(4128,3647),(4129,3648),(4130,3649),(4134,3652),(4135,3653),(4136,3654),(4140,3657),(4141,3658),(4144,3659),(4147,3660),(4148,3661),(4149,3662),(4151,3663),(4153,3664),(4156,3665),(4158,3668),(4160,3669),(4161,3670),(4162,3671),(4163,3672),(4165,3673),(4167,3674),(4169,3675),(4171,3676),(4173,3678),(4174,3679),(4175,3680),(4176,3681),(4177,3682),(4178,3683),(4179,3684),(4180,3685),(4181,3686),(4182,3687),(4183,3688),(4184,3689),(4185,3690),(4186,3691),(4187,3692),(4188,3694),(4189,3695),(4190,3696),(4191,3697),(4192,3698),(4193,3699),(4194,3700),(4195,3701),(4196,3702),(4197,3703),(4198,3704),(4199,3705),(4200,3706),(4202,3708),(4203,3709),(4204,3710),(4205,3712),(4206,3713),(4209,3716),(4210,3717),(4212,3720),(4213,3721),(4214,3722),(4215,3723),(4217,3724),(4218,3726),(4220,3729),(4221,3730),(4222,3731),(4223,3732),(4225,3733),(4226,3735),(4228,3738),(4230,3739),(4231,3740),(4232,3741),(4233,3742),(4234,3743),(4235,3744),(4236,3745),(4238,3746),(4239,3748),(4240,3749),(4241,3750),(4243,3751),(4245,3752),(4246,3754),(4247,3755),(4248,3756),(4249,3757),(4250,3758),(4253,3759),(4254,3761),(4256,3762),(4257,3763),(4258,3765),(4259,3766),(4260,3767),(4261,3768),(4262,3769),(4263,3770),(4265,3771),(4266,3772),(4267,3773),(4268,3774),(4269,3775),(4270,3776),(4271,3777),(4272,3778),(4273,3779),(4274,3780),(4275,3782),(4276,3783),(4277,3784),(4279,3785),(4280,3786),(4281,3787),(4282,3788),(4283,3789),(4284,3790),(4285,3791),(4286,3793),(4288,3796),(4289,3798),(4290,3799),(4291,3800),(4292,3803),(4296,3804),(4297,3805),(4298,3806),(4299,3808),(4301,3809),(4303,3813),(4304,3814),(4305,3815),(4306,3816),(4308,3818),(4309,3819),(4311,3820),(4313,3823),(4314,3824),(4315,3825),(4316,3826),(4317,3827),(4319,3829),(4320,3830),(4322,3831),(4323,3832),(4325,3833),(4327,3836),(4328,3837),(4329,3838),(4331,3839),(4332,3840),(4334,3841),(4336,3844),(4338,3845),(4339,3846),(4340,3847),(4341,3848),(4342,3849),(4343,3850),(4344,3851),(4345,3852),(4346,3853),(4347,3854),(4348,3855),(4349,3856),(4350,3858),(4351,3859),(4352,3860),(4353,3861),(4354,3862),(4355,3863),(4356,3865),(4357,3866),(4358,3867),(4359,3868),(4360,3869),(4361,3870),(4362,3871),(4364,3874),(4365,3875),(4366,3876),(4367,3877),(4368,3879),(4369,3880),(4371,3881),(4372,3882),(4373,3883),(4375,3885),(4376,3887),(4378,3890),(4380,3891),(4381,3892),(4382,3893),(4383,3894),(4384,3895),(4387,3896),(4388,3897),(4389,3898),(4390,3899),(4391,3900),(4392,3901),(4393,3902),(4394,3903),(4395,3904),(4396,3905),(4397,3906),(4398,3907),(4399,3908),(4400,3909),(4401,3910),(4402,3911),(4403,3912),(4404,3913),(4405,3914),(4406,3915),(4407,3916),(4408,3917),(4409,3918),(4410,3920),(4411,3921),(4412,3922),(4413,3923),(4414,3924),(4415,3926),(4416,3927),(4418,3928),(4419,3929),(4420,3930),(4421,3932),(4422,3933),(4424,3934),(4425,3935),(4426,3936),(4427,3938),(4428,3939),(4431,3940),(4432,3941),(4433,3942),(4434,3944),(4435,3945),(4437,3946),(4438,3947),(4439,3948),(4440,3950),(4441,3951),(4442,3952),(4445,3953),(4446,3955),(4447,3956),(4448,3957),(4449,3959),(4450,3960),(4452,3961),(4455,3962),(4456,3963),(4457,3964),(4458,3965),(4460,3966),(4461,3967),(4463,3968),(4465,3969),(4466,3972),(4467,3974),(4468,3975),(4469,3976),(4470,3977),(4471,3978),(4472,3979),(4473,3980),(4474,3981),(4475,3982),(4476,3984),(4477,3985),(4478,3988),(4479,3989),(4480,3990),(4481,3992),(4482,3993),(4483,3994),(4484,3996),(4485,3997),(4486,3998),(4487,3999),(4488,4000),(4489,4001),(4490,4002),(4491,4003),(4492,4004),(4493,4005),(4494,4006),(4495,4008),(4496,4009),(4497,4010),(4498,4011),(4499,4012),(4500,4014),(4502,4017),(4503,4018),(4504,4019),(4505,4020),(4506,4021),(4507,4022),(4510,4023),(4511,4025),(4512,4026),(4513,4027),(4514,4028),(4515,4029),(4517,4031),(4519,4035),(4520,4036),(4521,4037),(4522,4039),(4523,4040),(4524,4042),(4526,4045),(4527,4046),(4528,4047),(4529,4048),(4531,4049),(4532,4051),(4534,4055),(4535,4056),(4536,4057),(4539,4058),(4541,4059),(4542,4060),(4543,4061),(4545,4062),(4547,4064),(4549,4065),(4551,4069),(4552,4070),(4554,4071),(4555,4072),(4556,4073),(4557,4076),(4559,4079),(4560,4080),(4561,4081),(4562,4082),(4564,4083),(4565,4085),(4567,4091),(4569,4092),(4570,4093),(4571,4094),(4572,4095),(4573,4096),(4574,4097),(4575,4098),(4576,4099),(4577,4100),(4578,4101),(4579,4102),(4580,4103),(4581,4104),(4582,4105),(4583,4106),(4584,4108),(4585,4109),(4586,4110),(4587,4111),(4588,4112),(4589,4113),(4590,4114),(4591,4115),(4592,4116),(4593,4117),(4594,4118),(4595,4119),(4596,4120),(4597,4121),(4598,4122),(4599,4123),(4600,4124),(4601,4126),(4602,4127),(4603,4128),(4604,4129),(4605,4130),(4606,4132),(4607,4133),(4608,4134),(4609,4135),(4610,4136),(4611,4138),(4612,4139),(4613,4140),(4614,4141),(4615,4142),(4616,4143),(4617,4144),(4618,4145),(4619,4146),(4620,4147),(4622,4148),(4624,4150),(4625,4151),(4627,4153),(4628,4154),(4629,4155),(4630,4156),(4632,4157),(4633,4158),(4635,4159),(4637,4160),(4638,4163),(4639,4165),(4640,4166),(4641,4167),(4642,4168),(4643,4169),(4644,4170),(4646,4171),(4647,4173),(4648,4174),(4649,4175),(4650,4176),(4655,4178),(4656,4181),(4657,4182),(4658,4183),(4659,4184),(4661,4185),(4662,4186),(4663,4187),(4664,4188),(4665,4189),(4666,4190),(4667,4191),(4668,4192),(4669,4193),(4670,4194),(4671,4195),(4672,4196),(4673,4197),(4674,4199),(4675,4200),(4676,4201),(4678,4202),(4680,4203),(4686,4204),(4687,4205),(4690,4207),(4693,4210),(4695,4212),(4697,4213),(4698,4214),(4700,4215),(4702,4216),(4704,4217),(4707,4218),(4710,4219),(4712,4223),(4713,4224),(4714,4225),(4715,4226),(4716,4227),(4717,4228),(4718,4229),(4719,4230),(4720,4231),(4721,4232),(4722,4233),(4723,4234),(4724,4235),(4725,4236),(4726,4238),(4727,4239),(4728,4240),(4730,4241),(4732,4242),(4738,4243),(4739,4244),(4741,4246),(4742,4248),(4743,4249),(4746,4250),(4747,4251),(4748,4252),(4749,4253),(4750,4255),(4751,4256),(4752,4257),(4753,4258),(4754,4260),(4755,4261),(4756,4262),(4757,4263),(4758,4264),(4759,4265),(4760,4266),(4761,4267),(4762,4268),(4763,4269),(4767,4270),(4768,4271),(4769,4272),(4771,4274),(4773,4275),(4775,4279),(4776,4280),(4777,4281),(4778,4283),(4779,4284),(4780,4287),(4781,4288),(4782,4289),(4783,4290),(4784,4291),(4785,4292),(4786,4294),(4787,4296),(4788,4297),(4789,4298),(4790,4299),(4791,4301),(4792,4303),(4793,4305),(4794,4306),(4797,4307),(4801,4308),(4808,4311),(4809,4312),(4810,4313),(4811,4314),(4812,4315),(4814,4316),(4815,4318),(4817,4321),(4819,4322),(4820,4323),(4821,4324),(4822,4325),(4823,4326),(4824,4327),(4825,4328),(4826,4329),(4827,4330),(4828,4331),(4829,4332),(4830,4333),(4831,4334),(4833,4336),(4834,4337),(4835,4338),(4836,4339),(4837,4341),(4838,4342),(4839,4344),(4840,4346),(4841,4347),(4842,4348),(4843,4349),(4844,4350),(4845,4351),(4846,4352),(4847,4353),(4848,4354),(4849,4355),(4850,4356),(4851,4357),(4852,4358),(4853,4359),(4854,4360),(4855,4361),(4856,4362),(4857,4363),(4858,4364),(4859,4365),(4860,4366),(4861,4367),(4862,4368),(4863,4369),(4864,4370),(4865,4371),(4866,4372),(4867,4373),(4868,4374),(4869,4375),(4874,4378),(4875,4379),(4878,4380),(4879,4381),(4880,4382),(4881,4383),(4882,4384),(4883,4385),(4884,4386),(4885,4387),(4886,4388),(4887,4389),(4888,4390),(4889,4391),(4890,4392),(4891,4393),(4892,4394),(4893,4395),(4894,4396),(4895,4397),(4896,4398),(4897,4399),(4898,4400),(4900,4403),(4901,4404),(4903,4405),(4905,4406),(4907,4407),(4909,4408),(4911,4409),(4913,4410),(4914,4411),(4916,4412),(4918,4415),(4919,4416),(4920,4417),(4922,4418),(4924,4421),(4925,4422),(4926,4423),(4927,4424),(4928,4425),(4930,4427),(4931,4428),(4933,4429),(4934,4430),(4936,4431),(4938,4434),(4939,4435),(4940,4436),(4941,4437),(4942,4438),(4944,4440),(4945,4441),(4947,4442),(4949,4445),(4950,4446),(4951,4447),(4952,4448),(4953,4449),(4955,4451),(4956,4452),(4958,4453),(4960,4456),(4961,4457),(4962,4458),(4963,4459),(4964,4460),(4966,4462),(4967,4463),(4969,4464),(4971,4467),(4972,4468),(4973,4469),(4974,4470),(4976,4471),(4978,4472),(4980,4473),(4981,4475),(4982,4476),(4984,4477),(4986,4478),(4988,4479),(4989,4481),(4990,4482),(4992,4483),(4994,4484),(4995,4486),(4996,4487),(4998,4488),(5000,4489),(5002,4490),(5004,4491),(5005,4493),(5006,4494),(5008,4495),(5009,4497),(5010,4498),(5012,4499),(5014,4500),(5015,4502),(5016,4503),(5018,4504),(5019,4506),(5020,4507),(5022,4508),(5024,4509),(5026,4510),(5027,4512),(5028,4513),(5030,4514),(5032,4515),(5033,4517),(5035,4520),(5036,4521),(5038,4522),(5040,4523),(5042,4524),(5044,4525),(5046,4526),(5048,4527),(5050,4528),(5052,4529),(5054,4530),(5056,4531),(5058,4532),(5060,4533),(5062,4534),(5064,4535),(5066,4536),(5068,4537),(5070,4538),(5072,4545),(5074,4546),(5075,4547),(5076,4548),(5077,4549),(5078,4550),(5079,4551),(5080,4552),(5081,4553),(5083,4555),(5084,4557),(5085,4558),(5086,4559),(5089,4560),(5090,4561),(5091,4562),(5092,4563),(5093,4564),(5095,4565),(5098,4566),(5100,4567),(5101,4568),(5102,4570),(5103,4571),(5104,4572),(5107,4573),(5108,4574),(5109,4575),(5110,4576),(5112,4577),(5113,4578),(5114,4579),(5115,4580),(5116,4581),(5117,4582),(5118,4583),(5121,4584),(5125,4585),(5126,4586),(5127,4587),(5128,4588),(5129,4589),(5130,4590),(5131,4591),(5133,4592),(5134,4593),(5135,4594),(5136,4595),(5139,4596),(5141,4597),(5144,4598),(5145,4599),(5148,4600),(5150,4601),(5153,4603),(5154,4604),(5155,4605),(5156,4606),(5157,4607),(5160,4608),(5161,4609),(5162,4610),(5163,4611),(5164,4612),(5165,4613),(5166,4614),(5167,4615),(5168,4616),(5169,4617),(5176,4618),(5177,4620),(5178,4621),(5179,4622),(5180,4623),(5181,4624),(5182,4626),(5183,4627),(5184,4628),(5187,4629),(5188,4630),(5189,4631),(5195,4633),(5196,4634),(5199,4636),(5201,4637),(5202,4638),(5203,4639),(5204,4640),(5205,4641),(5206,4642),(5208,4643),(5213,4644),(5216,4645),(5217,4646),(5220,4648),(5221,4649),(5223,4650),(5224,4651),(5225,4652),(5226,4653),(5227,4654),(5228,4655),(5229,4656),(5231,4657),(5234,4658),(5235,4659),(5236,4661),(5237,4662),(5238,4663),(5239,4664),(5240,4665),(5241,4666),(5242,4667),(5243,4668),(5244,4669),(5245,4670),(5248,4671),(5249,4672),(5250,4673),(5251,4674),(5252,4675),(5253,4676),(5254,4677),(5255,4678),(5256,4679),(5257,4680),(5258,4681),(5264,4683),(5265,4684),(5268,4686),(5269,4687),(5270,4688),(5271,4689),(5272,4690),(5273,4691),(5278,4692),(5281,4693),(5282,4694),(5283,4696),(5284,4697),(5286,4698),(5287,4699),(5290,4700),(5293,4701),(5294,4702),(5295,4703),(5296,4704),(5297,4705),(5298,4707),(5299,4708),(5300,4709),(5301,4710),(5302,4711),(5303,4712),(5304,4713),(5305,4714),(5306,4715),(5307,4716),(5308,4717),(5309,4718),(5310,4719),(5311,4720),(5312,4723),(5313,4724),(5314,4726),(5315,4727),(5316,4728),(5318,4729),(5319,4730),(5321,4731),(5324,4732),(5326,4733),(5327,4734),(5328,4735),(5329,4736),(5330,4737),(5331,4738),(5332,4739),(5333,4740),(5334,4741),(5335,4742),(5336,4743),(5338,4744),(5339,4745),(5340,4746),(5341,4747),(5344,4748),(5346,4749),(5349,4750),(5350,4751),(5353,4752),(5355,4753),(5358,4755),(5359,4756),(5360,4757),(5361,4758),(5362,4759),(5365,4760),(5366,4761),(5367,4762),(5368,4763),(5369,4764),(5370,4765),(5371,4766),(5372,4767),(5373,4768),(5374,4769),(5383,4770),(5384,4772),(5385,4773),(5386,4774),(5387,4775),(5388,4776),(5389,4778),(5390,4779),(5391,4780),(5394,4781),(5395,4782),(5396,4783),(5397,4784),(5399,4785),(5400,4786),(5402,4788),(5403,4789),(5404,4790),(5405,4791),(5406,4793),(5408,4794),(5409,4795),(5410,4796),(5411,4797),(5412,4798),(5413,4799),(5416,4800),(5421,4801),(5424,4802),(5425,4803),(5426,4804),(5429,4806),(5430,4807),(5432,4808),(5433,4809),(5435,4810),(5438,4811),(5440,4812),(5441,4813),(5442,4814),(5443,4815),(5444,4816),(5445,4818),(5446,4819),(5447,4820),(5448,4823),(5449,4824),(5450,4825),(5451,4826),(5452,4827),(5453,4828),(5454,4829),(5455,4830),(5456,4831),(5457,4832),(5458,4833),(5459,4834),(5460,4835),(5461,4836),(5462,4837),(5463,4838),(5464,4839),(5465,4840),(5466,4842),(5467,4843),(5468,4844),(5469,4845),(5470,4846),(5471,4847),(5472,4848),(5473,4849),(5474,4850),(5475,4851),(5476,4852),(5477,4853),(5478,4854),(5479,4855),(5481,4856),(5483,4857),(5486,4858),(5488,4859),(5489,4860),(5490,4861),(5493,4862),(5494,4865),(5495,4866),(5496,4867),(5497,4868),(5498,4870),(5499,4871),(5500,4872),(5501,4873),(5502,4874),(5503,4875),(5504,4876),(5505,4877),(5506,4878),(5507,4879),(5508,4880),(5509,4881),(5510,4882),(5511,4883),(5512,4884),(5515,4885),(5516,4888),(5517,4889),(5518,4890),(5519,4891),(5520,4892),(5521,4893),(5522,4894),(5523,4896),(5524,4897),(5525,4898),(5526,4899),(5527,4900),(5528,4902),(5529,4903),(5530,4904),(5531,4906),(5532,4907),(5533,4908),(5534,4909),(5535,4910),(5536,4912),(5538,4914),(5539,4915),(5540,4916),(5541,4917),(5542,4918),(5543,4919),(5544,4920),(5545,4921),(5546,4922),(5547,4923),(5548,4924),(5549,4925),(5550,4926),(5552,4927),(5556,4928),(5559,4929),(5560,4930),(5561,4931),(5562,4932),(5563,4933),(5564,4936),(5565,4937),(5566,4938),(5567,4939),(5568,4940),(5569,4941),(5570,4942),(5571,4943),(5572,4944),(5573,4945),(5574,4946),(5575,4947),(5576,4948),(5577,4949),(5578,4950),(5579,4951),(5580,4952),(5581,4953),(5582,4954),(5583,4955),(5585,4956),(5586,4958),(5587,4959),(5588,4960),(5589,4961),(5590,4962),(5591,4963),(5592,4964),(5593,4965),(5594,4966),(5595,4968),(5596,4969),(5597,4970),(5598,4971),(5599,4972),(5600,4973),(5602,4974),(5604,4975),(5605,4977),(5606,4978),(5608,4979),(5610,4980),(5612,4982),(5613,4983),(5614,4984),(5615,4985),(5616,4986),(5617,4987),(5618,4988),(5619,4989),(5620,4990),(5621,4991),(5622,4992),(5623,4993),(5624,4994),(5625,4995),(5626,4996),(5627,4997),(5628,4999),(5629,5000),(5630,5001),(5631,5002),(5632,5003),(5633,5004),(5634,5005),(5635,5006),(5636,5007),(5637,5008),(5638,5009),(5639,5010),(5640,5011),(5641,5012),(5646,5013),(5647,5014),(5648,5015),(5649,5016),(5650,5017),(5651,5018),(5653,5020),(5654,5021),(5655,5022),(5656,5023),(5657,5024),(5658,5025),(5659,5026),(5660,5027),(5661,5028),(5662,5029),(5663,5030),(5664,5032),(5665,5033),(5666,5034),(5667,5035),(5668,5036),(5669,5037),(5670,5038),(5673,5039),(5674,5040),(5678,5042),(5681,5044),(5682,5045),(5683,5049),(5686,5050),(5689,5051),(5690,5052),(5691,5053),(5692,5054),(5693,5055),(5694,5056),(5695,5057),(5696,5058),(5697,5059),(5698,5060),(5699,5061),(5700,5062),(5701,5063),(5702,5064),(5705,5065),(5706,5066),(5707,5067),(5708,5068),(5709,5069),(5712,5070),(5715,5072),(5716,5073),(5717,5074),(5718,5075),(5719,5076),(5720,5077),(5721,5078),(5722,5079),(5723,5080),(5728,5081),(5729,5084),(5730,5085),(5731,5086),(5732,5087),(5733,5088),(5734,5089),(5735,5090),(5736,5091),(5741,5092),(5742,5094),(5743,5095),(5744,5096),(5745,5097),(5746,5099),(5748,5100),(5749,5101),(5750,5102),(5752,5103),(5753,5104),(5754,5105),(5755,5106),(5756,5107),(5758,5108),(5760,5109),(5761,5110),(5762,5111),(5763,5112),(5764,5113),(5765,5116),(5766,5117),(5767,5118),(5768,5119),(5769,5120),(5770,5121),(5771,5122),(5772,5123),(5775,5124),(5777,5125),(5779,5127),(5781,5128),(5782,5129),(5783,5130),(5784,5131),(5785,5132),(5786,5133),(5787,5134),(5788,5135),(5791,5137),(5792,5139),(5793,5140),(5794,5141),(5795,5142),(5798,5143),(5799,5144),(5801,5145),(5804,5147),(5805,5149),(5806,5151),(5807,5152),(5810,5153),(5811,5155),(5812,5157),(5813,5158),(5814,5159),(5815,5160),(5817,5161),(5818,5162),(5819,5163),(5820,5164),(5822,5165),(5823,5166),(5824,5167),(5827,5168),(5828,5169),(5830,5171),(5833,5173),(5834,5174),(5835,5175),(5836,5176),(5837,5180),(5838,5181),(5839,5182),(5840,5183),(5841,5184),(5842,5185),(5843,5186),(5844,5187),(5845,5188),(5846,5189),(5847,5190),(5848,5191),(5849,5192),(5850,5193),(5852,5194),(5853,5195),(5854,5196),(5855,5197),(5856,5198),(5859,5199),(5860,5200),(5863,5201),(5864,5202),(5867,5203),(5871,5204),(5875,5206),(5876,5207),(5877,5208),(5878,5209),(5879,5210),(5884,5211),(5886,5212),(5887,5213),(5889,5214),(5891,5215),(5893,5216),(5895,5217),(5897,5218),(5898,5219),(5899,5220),(5900,5221),(5905,5222),(5907,5223),(5908,5224),(5910,5225),(5911,5226),(5914,5227),(5915,5228),(5918,5229),(5919,5230),(5920,5231),(5921,5232),(5923,5233),(5924,5234),(5925,5235),(5927,5236),(5930,5237),(5931,5238),(5933,5239),(5934,5240),(5937,5241),(5938,5242),(5940,5243),(5941,5244),(5943,5245),(5944,5246),(5945,5247),(5949,5248),(5950,5249),(5951,5250),(5954,5251),(5955,5252),(5959,5253),(5961,5254),(5964,5255),(5966,5257),(5968,5258),(5969,5259),(5970,5260),(5971,5261),(5974,5262),(5975,5263),(5978,5264),(5979,5266),(5980,5267),(5981,5268),(5985,5270),(5986,5271),(5987,5272),(5988,5273),(5989,5274),(5990,5275),(5992,5276),(5993,5277),(5994,5278),(5995,5279),(5998,5280),(6000,5281),(6003,5282),(6004,5283),(6007,5284),(6009,5285),(6012,5287),(6013,5288),(6014,5289),(6015,5290),(6016,5291),(6019,5292),(6020,5293),(6021,5294),(6022,5295),(6023,5296),(6024,5297),(6025,5298),(6026,5299),(6027,5300),(6028,5301),(6033,5302),(6034,5304),(6035,5305),(6036,5306),(6037,5307),(6038,5308),(6039,5310),(6040,5311),(6041,5312),(6044,5313),(6045,5314),(6046,5315),(6047,5316),(6049,5317),(6050,5318),(6052,5320),(6053,5321),(6054,5322),(6055,5323),(6056,5325),(6058,5326),(6059,5327),(6060,5328),(6061,5329),(6062,5330),(6063,5331),(6068,5332),(6071,5333),(6072,5334),(6075,5336),(6076,5337),(6078,5338),(6079,5339),(6080,5340),(6081,5341),(6082,5342),(6083,5343),(6085,5344),(6088,5345),(6089,5346),(6090,5350),(6091,5351),(6092,5352),(6093,5353),(6094,5354),(6095,5355),(6096,5356),(6097,5357),(6098,5358),(6099,5359),(6100,5360),(6101,5361),(6102,5362),(6103,5363),(6104,5364),(6105,5365),(6106,5366),(6107,5367),(6108,5368),(6109,5369),(6113,5370),(6114,5371),(6115,5373),(6116,5376),(6117,5377),(6118,5378),(6119,5379),(6124,5381),(6125,5383),(6126,5385),(6127,5386),(6128,5387),(6129,5388),(6130,5389),(6131,5390),(6132,5391),(6134,5392),(6135,5393),(6136,5394),(6137,5395),(6138,5396),(6139,5397),(6140,5398),(6141,5399),(6142,5400),(6143,5401),(6144,5402),(6145,5403),(6146,5404),(6148,5405),(6152,5406),(6153,5407),(6155,5408),(6157,5410),(6158,5411),(6159,5412),(6160,5413),(6161,5414),(6164,5415),(6165,5416),(6166,5417),(6167,5418),(6168,5419),(6169,5420),(6170,5421),(6171,5424),(6172,5425),(6173,5426),(6174,5427),(6175,5428),(6176,5430),(6177,5431),(6178,5432),(6179,5433),(6180,5434),(6181,5435),(6182,5436),(6183,5437),(6184,5438),(6185,5439),(6186,5440),(6187,5441),(6188,5442),(6189,5443),(6191,5444),(6192,5445),(6194,5447),(6195,5448),(6196,5449),(6197,5450),(6198,5451),(6199,5452),(6200,5453),(6201,5454),(6202,5455),(6203,5457),(6205,5459),(6206,5460),(6207,5461),(6209,5462),(6210,5463),(6212,5466),(6213,5467),(6214,5468),(6215,5469),(6216,5471),(6217,5472),(6218,5473),(6220,5475),(6221,5476),(6222,5477),(6224,5478),(6225,5479),(6226,5480),(6227,5481),(6228,5482),(6229,5483),(6231,5484),(6234,5485),(6235,5486),(6236,5488),(6237,5489),(6238,5490),(6240,5491),(6241,5492),(6242,5493),(6243,5494),(6244,5495),(6245,5496),(6247,5497),(6250,5498),(6251,5499),(6252,5501),(6253,5502),(6255,5503),(6258,5504),(6259,5505),(6260,5506),(6261,5507),(6265,5508),(6266,5509),(6267,5511),(6268,5512),(6269,5513),(6270,5514),(6271,5515),(6273,5516),(6274,5517),(6275,5518),(6276,5522),(6277,5523),(6278,5524),(6279,5525),(6280,5526),(6281,5527),(6282,5528),(6283,5529),(6284,5530),(6286,5531),(6287,5532),(6288,5533),(6289,5534),(6290,5535),(6291,5536),(6292,5537),(6295,5538),(6297,5539),(6298,5540),(6299,5541),(6300,5542),(6301,5543),(6302,5545),(6303,5547),(6304,5552),(6305,5553),(6306,5554),(6307,5555),(6308,5556),(6309,5557),(6312,5558),(6313,5559),(6316,5560),(6319,5562),(6320,5564),(6321,5565),(6322,5566),(6323,5567),(6324,5568),(6325,5569),(6326,5570),(6327,5571),(6329,5572),(6330,5573),(6332,5574),(6335,5575),(6336,5576),(6337,5577),(6338,5578),(6340,5579),(6341,5580),(6342,5581),(6345,5582),(6346,5583),(6348,5585),(6351,5587),(6352,5588),(6353,5589),(6354,5592),(6355,5593),(6356,5594),(6357,5595),(6358,5596),(6359,5597),(6361,5600),(6363,5601),(6364,5602),(6365,5603),(6366,5604),(6367,5605),(6368,5606),(6371,5607),(6375,5608),(6376,5609),(6377,5610),(6378,5611),(6380,5612),(6381,5613),(6386,5614),(6387,5615),(6388,5616),(6394,5617),(6395,5619),(6396,5620),(6397,5621),(6398,5622),(6400,5623),(6401,5625),(6402,5626),(6404,5627),(6407,5628),(6409,5630),(6412,5631),(6419,5632),(6420,5633),(6421,5634),(6422,5635),(6423,5636),(6424,5637),(6426,5640),(6427,5641),(6428,5642),(6429,5643),(6430,5644),(6431,5645),(6432,5647),(6433,5648),(6434,5649),(6435,5650),(6436,5651),(6438,5652),(6439,5653),(6441,5654),(6444,5655),(6446,5656),(6447,5657),(6448,5658),(6449,5659),(6450,5660),(6451,5662),(6452,5663),(6453,5664),(6454,5665),(6455,5666),(6456,5667),(6457,5668),(6462,5669),(6463,5670),(6464,5671),(6465,5672),(6466,5673),(6467,5674),(6469,5675),(6472,5676),(6473,5677),(6474,5678),(6475,5679),(6476,5680),(6477,5681),(6478,5682),(6479,5683),(6480,5684),(6482,5685),(6483,5686),(6484,5687),(6486,5689),(6487,5690),(6488,5692),(6489,5693),(6490,5694),(6492,5695),(6493,5696),(6496,5697),(6499,5698),(6500,5699),(6501,5700),(6502,5702),(6503,5703),(6504,5704),(6505,5705),(6507,5706),(6508,5707),(6509,5708),(6511,5709),(6514,5710),(6515,5711),(6516,5712),(6517,5713),(6518,5714),(6519,5716),(6520,5717),(6521,5718),(6523,5719),(6524,5720),(6525,5721),(6526,5722),(6527,5723),(6532,5724),(6533,5727),(6534,5728),(6535,5729),(6537,5730),(6539,5732),(6540,5733),(6541,5734),(6542,5735),(6544,5737),(6545,5739),(6546,5740),(6547,5741),(6549,5742),(6550,5743),(6551,5744),(6553,5745),(6554,5746),(6558,5748),(6559,5750),(6560,5751),(6561,5752),(6562,5753),(6563,5754),(6565,5756),(6566,5757),(6572,5758),(6575,5759),(6578,5760),(6579,5761),(6580,5764),(6581,5765),(6583,5767),(6584,5768),(6585,5769),(6586,5772),(6587,5773),(6588,5774),(6589,5775),(6590,5776),(6591,5777),(6592,5778),(6593,5779),(6595,5780),(6596,5781),(6597,5782),(6598,5783),(6604,5784),(6605,5785),(6606,5786),(6607,5787),(6608,5788),(6609,5789),(6610,5790),(6611,5791),(6612,5792),(6613,5793),(6614,5794),(6615,5795),(6618,5796),(6619,5797),(6620,5798),(6621,5799),(6622,5800),(6623,5801),(6626,5802),(6627,5805),(6628,5806),(6629,5807),(6630,5808),(6634,5809),(6637,5810),(6638,5811),(6639,5812),(6640,5813),(6641,5814),(6642,5816),(6643,5817),(6644,5818),(6645,5819),(6646,5820),(6647,5821),(6648,5822),(6649,5823),(6650,5824),(6651,5825),(6652,5826),(6653,5827),(6654,5828),(6655,5829),(6656,5830),(6657,5831),(6658,5835),(6659,5836),(6660,5837),(6661,5838),(6662,5840),(6663,5841),(6664,5842),(6668,5843),(6670,5845),(6674,5846),(6677,5847),(6678,5848),(6679,5849),(6680,5851),(6681,5852),(6682,5853),(6683,5854),(6684,5855),(6688,5856),(6691,5857),(6692,5859),(6693,5860),(6694,5861),(6695,5863),(6696,5864),(6697,5865),(6698,5866),(6699,5867),(6700,5868),(6701,5869),(6702,5870),(6704,5871),(6707,5872),(6708,5873),(6709,5874),(6710,5876),(6712,5877),(6713,5878),(6715,5879),(6718,5880),(6719,5881),(6726,5882),(6733,5883),(6734,5884),(6736,5885),(6741,5886),(6745,5888),(6746,5889),(6747,5890),(6748,5891),(6750,5892),(6755,5893),(6758,5895),(6759,5896),(6760,5897),(6762,5898),(6763,5899),(6764,5900),(6765,5901),(6766,5902),(6767,5903),(6768,5904),(6769,5906),(6770,5907),(6771,5908),(6772,5909),(6773,5910),(6774,5911),(6775,5913),(6776,5914),(6777,5915),(6778,5916),(6779,5917),(6780,5918),(6781,5919),(6782,5920),(6783,5921),(6784,5922),(6785,5923),(6786,5924),(6787,5925),(6789,5926),(6790,5927),(6791,5928),(6792,5929),(6793,5930),(6794,5931),(6797,5932),(6799,5933),(6800,5934),(6801,5936),(6802,5937),(6803,5938),(6804,5939),(6805,5940),(6806,5941),(6807,5942),(6808,5943),(6809,5944),(6810,5945),(6811,5946),(6812,5947),(6813,5948),(6814,5949),(6816,5950),(6817,5951),(6818,5952),(6819,5953),(6820,5954),(6821,5955),(6822,5956),(6825,5957),(6826,5958),(6827,5960),(6828,5961),(6829,5962),(6830,5963),(6831,5964),(6832,5965),(6833,5966),(6834,5967),(6835,5968),(6836,5969),(6837,5970),(6838,5971),(6839,5972),(6840,5973),(6841,5974),(6842,5975),(6843,5976),(6844,5977),(6845,5978),(6847,5979),(6850,5980),(6851,5981),(6852,5983),(6853,5984),(6854,5985),(6857,5986),(6858,5987),(6861,5988),(6863,5989),(6864,5990),(6865,5991),(6867,5992),(6868,5993),(6869,5994),(6870,5995),(6871,5996),(6872,5997),(6874,5998),(6875,5999),(6876,6000),(6877,6002),(6878,6003),(6879,6004),(6880,6006),(6881,6007),(6882,6008),(6883,6009),(6884,6010),(6885,6012),(6886,6013),(6887,6014),(6888,6015),(6889,6016),(6890,6017),(6891,6018),(6892,6019),(6893,6022),(6894,6023),(6895,6024),(6896,6025),(6897,6026),(6898,6027),(6899,6028),(6900,6029),(6901,6030),(6904,6031),(6905,6034),(6908,6036),(6909,6037),(6910,6038),(6911,6040),(6912,6041),(6913,6042),(6914,6043),(6915,6044),(6918,6045),(6919,6046),(6920,6047),(6921,6048),(6922,6049),(6923,6050),(6924,6051),(6925,6052),(6926,6053),(6927,6054),(6928,6055),(6931,6056),(6932,6057),(6933,6058),(6934,6059),(6935,6060),(6936,6061),(6937,6062),(6938,6064),(6939,6067),(6940,6068),(6941,6069),(6942,6070),(6943,6071),(6944,6072),(6945,6073),(6946,6074),(6947,6075),(6950,6076),(6951,6077),(6952,6078),(6953,6079),(6954,6080),(6955,6081),(6956,6082),(6957,6083),(6958,6084),(6960,6085),(6962,6086),(6964,6087),(6965,6088),(6966,6089),(6967,6090),(6968,6091),(6969,6092),(6971,6093),(6974,6094),(6975,6095),(6977,6096),(6978,6097),(6979,6098),(6980,6099),(6981,6100),(6982,6101),(6983,6102),(6986,6103),(6987,6104),(6990,6105),(6991,6106),(6992,6107),(6993,6108),(6994,6109),(6995,6110),(6996,6111),(7000,6112),(7001,6113),(7002,6114),(7005,6115),(7006,6116),(7010,6117),(7013,6119),(7014,6120),(7015,6121),(7016,6122),(7017,6123),(7020,6124),(7021,6125),(7022,6127),(7023,6128),(7024,6129),(7026,6130),(7027,6131),(7028,6132),(7029,6133),(7030,6134),(7031,6135),(7033,6136),(7039,6137),(7040,6138),(7041,6140),(7043,6144),(7045,6145),(7046,6146),(7048,6147),(7049,6148),(7050,6149),(7051,6150),(7052,6152),(7053,6154),(7054,6155),(7055,6156),(7056,6157),(7057,6159),(7058,6160),(7060,6163),(7062,6164),(7063,6165),(7064,6166),(7066,6167),(7067,6168),(7068,6169),(7069,6170),(7070,6171),(7072,6172),(7075,6173),(7077,6174),(7078,6175),(7080,6176),(7081,6177),(7082,6178),(7083,6179),(7084,6180),(7085,6181),(7086,6182),(7088,6183),(7091,6184),(7093,6185),(7094,6186),(7095,6187),(7097,6188),(7099,6189),(7100,6190),(7101,6191),(7104,6192),(7106,6194),(7107,6195),(7108,6196),(7113,6197),(7115,6199),(7118,6200),(7119,6203),(7120,6204),(7124,6205),(7132,6206),(7133,6207),(7134,6209),(7135,6210),(7136,6213),(7137,6214),(7139,6215),(7140,6216),(7144,6217),(7150,6219),(7151,6220),(7155,6221),(7162,6224),(7163,6225),(7167,6226),(7173,6228),(7174,6229),(7178,6230),(7184,6235),(7187,6236),(7188,6237),(7189,6238),(7191,6239),(7193,6240),(7200,6241),(7207,6242),(7209,6244),(7210,6245),(7211,6246),(7214,6247),(7215,6248),(7219,6251),(7220,6252),(7221,6253),(7222,6254),(7223,6255),(7224,6256),(7227,6260),(7228,6261),(7230,6262),(7231,6263),(7232,6264),(7235,6265),(7236,6266),(7237,6267),(7240,6269),(7243,6271),(7244,6272),(7248,6273),(7249,6274),(7252,6275),(7256,6276),(7259,6278),(7262,6279),(7263,6281),(7264,6282),(7265,6283),(7269,6284),(7270,6286),(7271,6287),(7274,6288),(7275,6289),(7277,6290),(7280,6291),(7281,6292),(7282,6293),(7283,6294),(7287,6295),(7288,6297),(7290,6299),(7291,6300),(7294,6301),(7295,6302),(7297,6303),(7300,6304),(7301,6305),(7302,6306),(7303,6308),(7304,6309),(7305,6310),(7306,6311),(7307,6312),(7308,6313),(7311,6314),(7313,6315),(7314,6316),(7316,6317),(7317,6319),(7318,6320),(7320,6321),(7321,6322),(7322,6323),(7323,6324),(7324,6325),(7326,6326),(7329,6327),(7331,6328),(7333,6331),(7335,6332),(7336,6333),(7337,6334),(7339,6335),(7340,6336),(7341,6337),(7342,6338),(7343,6339),(7345,6340),(7348,6341),(7350,6342),(7351,6343),(7352,6344),(7353,6345),(7354,6346),(7355,6347),(7357,6348),(7358,6349),(7359,6350),(7360,6351),(7363,6352),(7365,6353),(7366,6354),(7370,6355),(7371,6356),(7372,6357),(7373,6358),(7374,6359),(7376,6360),(7377,6361),(7383,6362),(7386,6364),(7387,6366),(7388,6367),(7389,6368),(7390,6369),(7391,6370),(7392,6371),(7393,6373),(7394,6374),(7395,6375),(7396,6376),(7397,6377),(7399,6378),(7404,6379),(7405,6380),(7409,6381),(7410,6382),(7411,6383),(7412,6384),(7413,6385),(7415,6386),(7416,6387),(7417,6388),(7418,6389),(7419,6390),(7420,6391),(7421,6392),(7422,6393),(7424,6395),(7426,6397),(7427,6398),(7428,6399),(7429,6400),(7430,6401),(7432,6402),(7437,6403),(7438,6404),(7439,6405),(7440,6406),(7441,6407),(7442,6408),(7449,6409),(7455,6410),(7456,6411),(7461,6412),(7463,6413),(7467,6414),(7469,6415),(7473,6416),(7475,6417),(7479,6418),(7481,6419),(7484,6420),(7485,6421),(7486,6422),(7487,6423),(7490,6424),(7491,6425),(7492,6426),(7493,6427),(7494,6428),(7496,6429),(7502,6431),(7503,6432),(7504,6433),(7506,6434),(7508,6435),(7509,6436),(7514,6437),(7515,6438),(7521,6439),(7530,6440),(7531,6441),(7532,6443),(7533,6444),(7534,6445),(7536,6446),(7537,6447),(7541,6448),(7547,6450),(7548,6451),(7552,6452),(7558,6454),(7561,6455),(7562,6456),(7563,6457),(7566,6458),(7567,6459),(7570,6462),(7571,6463),(7573,6464),(7574,6465),(7579,6466),(7580,6467),(7581,6468),(7584,6470),(7587,6472),(7588,6473),(7592,6474),(7593,6475),(7598,6476),(7602,6477),(7605,6479),(7610,6480),(7611,6482),(7612,6483),(7613,6484),(7616,6485),(7617,6486),(7618,6487),(7621,6488),(7623,6489),(7624,6490),(7626,6491),(7627,6494),(7628,6495),(7630,6496),(7631,6497),(7632,6498),(7633,6499),(7634,6500),(7636,6501),(7639,6502),(7641,6503),(7643,6506),(7645,6507),(7646,6508),(7647,6509),(7649,6510),(7650,6511),(7651,6512),(7652,6513),(7653,6514),(7655,6515),(7658,6516),(7660,6517),(7661,6518),(7663,6519),(7664,6520),(7665,6521),(7666,6523),(7667,6524),(7668,6525),(7670,6526),(7671,6527),(7672,6528),(7673,6530),(7674,6531),(7675,6532),(7679,6533),(7685,6535),(7688,6536),(7689,6537),(7690,6538),(7691,6539),(7695,6542),(7698,6545),(7699,6546),(7701,6547),(7702,6548),(7703,6549),(7704,6550),(7707,6551),(7708,6552),(7715,6554),(7718,6555),(7719,6556),(7728,6559),(7731,6560),(7732,6561),(7740,6563),(7741,6564),(7746,6566),(7747,6567),(7750,6568),(7751,6569),(7752,6570),(7753,6571),(7754,6572),(7758,6573),(7761,6574),(7762,6575),(7765,6578),(7766,6579),(7767,6580),(7768,6581),(7769,6582),(7770,6583),(7773,6584),(7775,6585),(7776,6586),(7778,6587),(7779,6589),(7780,6590),(7782,6591),(7783,6592),(7784,6593),(7785,6594),(7786,6595),(7788,6596),(7791,6597),(7793,6598),(7795,6601),(7797,6602),(7798,6603),(7799,6604),(7801,6605),(7802,6606),(7803,6607),(7804,6608),(7805,6609),(7807,6610),(7810,6611),(7812,6612),(7813,6613),(7815,6614),(7816,6615),(7817,6616),(7818,6617),(7819,6618),(7820,6619),(7821,6620),(7822,6622),(7827,6623),(7831,6624),(7832,6625),(7833,6626),(7835,6627),(7837,6628),(7838,6629),(7839,6630),(7840,6631),(7842,6632),(7844,6633),(7847,6634),(7848,6635),(7849,6636),(7850,6637),(7852,6638),(7853,6639),(7858,6640),(7866,6641),(7867,6643),(7868,6644),(7869,6645),(7870,6646),(7871,6647),(7872,6648),(7873,6649),(7874,6650),(7875,6653),(7876,6654),(7877,6655),(7878,6656),(7879,6657),(7881,6659),(7882,6661),(7884,6662),(7886,6663),(7889,6664),(7890,6665),(7891,6666),(7892,6667),(7893,6668),(7895,6670),(7896,6672),(7897,6673),(7898,6674),(7899,6675),(7900,6676),(7901,6677),(7902,6678),(7905,6679),(7910,6681),(7911,6682),(7913,6683),(7914,6684),(7915,6685),(7916,6686),(7917,6687),(7919,6688),(7922,6689),(7924,6690),(7927,6691),(7929,6694),(7931,6695),(7932,6696),(7933,6697),(7935,6698),(7936,6699),(7937,6700),(7938,6701),(7939,6702),(7941,6703),(7944,6704),(7946,6705),(7947,6706),(7949,6707),(7950,6708),(7951,6709),(7952,6710),(7953,6711),(7954,6712),(7955,6713),(7956,6714),(7961,6715),(7965,6716),(7966,6717),(7967,6718),(7969,6719),(7971,6720),(7972,6721),(7973,6722),(7974,6723),(7977,6724),(7978,6725),(7979,6726),(7980,6727),(7982,6728),(7983,6729),(7988,6730),(7996,6731),(7997,6733),(7998,6734),(7999,6735),(8000,6736),(8001,6737),(8002,6738),(8003,6739),(8004,6740),(8005,6743),(8006,6744),(8007,6745),(8008,6746),(8009,6747),(8011,6749),(8012,6751),(8015,6752),(8016,6753),(8017,6754),(8018,6755),(8019,6756),(8021,6758),(8022,6760),(8023,6761),(8024,6762),(8025,6763),(8026,6764),(8027,6765),(8028,6766),(8031,6767),(8036,6769),(8037,6770),(8039,6771),(8040,6772),(8041,6773),(8042,6774),(8043,6775),(8045,6776),(8048,6777),(8050,6778),(8053,6779),(8055,6782),(8057,6783),(8058,6784),(8059,6785),(8061,6786),(8062,6787),(8063,6788),(8064,6789),(8065,6790),(8067,6791),(8070,6792),(8072,6793),(8073,6794),(8075,6795),(8076,6796),(8077,6797),(8078,6798),(8079,6799),(8080,6800),(8082,6801),(8085,6802),(8087,6803),(8088,6804),(8089,6806),(8090,6807),(8091,6808),(8094,6809),(8095,6810),(8099,6812),(8100,6813),(8104,6815),(8105,6816),(8108,6817),(8109,6818),(8110,6819),(8113,6820),(8114,6821),(8115,6822),(8118,6823),(8120,6824),(8121,6825),(8126,6826),(8127,6827),(8133,6829),(8134,6830),(8135,6831),(8136,6832),(8137,6833),(8140,6834),(8141,6835),(8144,6836),(8145,6837),(8148,6838),(8149,6839),(8152,6843),(8153,6844),(8154,6845),(8155,6846),(8156,6847),(8157,6848),(8160,6849),(8162,6850),(8163,6851),(8165,6852),(8166,6854),(8167,6855),(8169,6856),(8170,6857),(8171,6858),(8172,6859),(8173,6860),(8175,6861),(8178,6862),(8180,6863),(8182,6866),(8184,6867),(8185,6868),(8186,6869),(8188,6870),(8189,6871),(8190,6872),(8191,6873),(8192,6874),(8194,6875),(8197,6876),(8199,6877),(8200,6878),(8202,6879),(8203,6880),(8204,6881),(8205,6882),(8206,6883),(8207,6884),(8210,6885),(8212,6886),(8213,6887),(8214,6888),(8217,6889),(8218,6890),(8222,6892),(8223,6893),(8227,6895),(8228,6896),(8231,6897),(8232,6898),(8233,6899),(8236,6900),(8237,6901),(8238,6902),(8239,6903),(8240,6904),(8243,6905),(8244,6906),(8245,6907),(8246,6908),(8249,6909),(8250,6910),(8253,6913),(8254,6914),(8255,6915),(8256,6916),(8257,6917),(8258,6918),(8261,6919),(8263,6920),(8264,6921),(8266,6922),(8267,6924),(8268,6925),(8270,6926),(8271,6927),(8272,6928),(8273,6929),(8274,6930),(8276,6931),(8279,6932),(8281,6933),(8283,6936),(8285,6937),(8286,6938),(8287,6939),(8289,6940),(8290,6941),(8291,6942),(8292,6943),(8293,6944),(8295,6945),(8298,6946),(8300,6947),(8301,6948),(8303,6949),(8304,6950),(8305,6951),(8306,6952),(8307,6953),(8308,6954),(8311,6955),(8313,6956),(8314,6957),(8315,6958),(8318,6959),(8319,6960),(8323,6962),(8324,6963),(8328,6965),(8329,6966),(8332,6967),(8333,6968),(8334,6969),(8337,6970),(8338,6971),(8339,6972),(8340,6973),(8341,6974),(8344,6975),(8345,6976),(8346,6977),(8347,6978),(8350,6979),(8351,6980),(8354,6983),(8355,6984),(8356,6985),(8357,6986),(8358,6987),(8359,6988),(8362,6989),(8364,6990),(8365,6991),(8367,6992),(8368,6994),(8369,6995),(8371,6996),(8372,6997),(8373,6998),(8374,6999),(8375,7000),(8377,7001),(8380,7002),(8382,7003),(8384,7006),(8386,7007),(8387,7008),(8388,7009),(8390,7010),(8391,7011),(8392,7012),(8393,7013),(8394,7014),(8396,7015),(8399,7016),(8401,7017),(8402,7018),(8404,7019),(8409,7020),(8410,7021),(8411,7022),(8412,7023),(8413,7024),(8414,7025),(8415,7026),(8416,7027),(8417,7028),(8418,7029),(8419,7030),(8420,7031),(8421,7032),(8422,7033),(8423,7034),(8424,7035),(8425,7036),(8426,7037),(8427,7038),(8430,7039),(8435,7040),(8436,7042),(8437,7043),(8439,7044),(8440,7045),(8441,7046),(8442,7047),(8443,7048),(8445,7049),(8448,7050),(8450,7051),(8452,7054),(8454,7055),(8455,7056),(8456,7057),(8458,7058),(8459,7059),(8460,7060),(8461,7061),(8462,7062),(8464,7063),(8467,7064),(8469,7065),(8470,7066),(8472,7067),(8477,7068),(8478,7069),(8479,7070),(8480,7071),(8481,7072),(8482,7073),(8483,7074),(8484,7075),(8485,7076),(8486,7077),(8487,7078),(8488,7079),(8489,7080),(8490,7081),(8491,7082),(8492,7083),(8493,7084),(8494,7085),(8495,7086),(8498,7087),(8503,7088),(8504,7090),(8505,7091),(8507,7092),(8508,7093),(8509,7094),(8510,7095),(8511,7096),(8513,7097),(8516,7098),(8518,7099),(8520,7102),(8522,7103),(8523,7104),(8524,7105),(8526,7106),(8527,7107),(8528,7108),(8529,7109),(8530,7110),(8532,7111),(8535,7112),(8537,7113),(8538,7114),(8543,7115),(8544,7116),(8545,7117),(8546,7118),(8547,7119),(8548,7120),(8550,7121),(8551,7122),(8552,7123),(8553,7124),(8556,7125),(8557,7126),(8558,7127),(8559,7128),(8560,7129),(8561,7130),(8562,7131),(8563,7132),(8566,7133),(8567,7134),(8568,7135),(8569,7136),(8571,7137),(8573,7139),(8574,7140),(8577,7141),(8578,7142),(8579,7143),(8580,7144),(8581,7145),(8584,7146),(8585,7147),(8586,7148),(8587,7149),(8589,7150),(8590,7151),(8591,7152),(8592,7153),(8594,7154),(8595,7155),(8596,7156),(8597,7157),(8598,7158),(8599,7159),(8601,7161),(8604,7163),(8605,7164),(8606,7165),(8607,7166),(8608,7168),(8609,7169),(8611,7170),(8612,7171),(8613,7172),(8614,7173),(8615,7174),(8617,7175),(8620,7176),(8622,7177),(8624,7180),(8626,7181),(8627,7182),(8628,7183),(8629,7184),(8630,7185),(8631,7186),(8632,7187),(8633,7188),(8634,7189),(8635,7190),(8636,7191),(8637,7192),(8639,7193),(8642,7194),(8643,7195),(8644,7196),(8646,7197),(8647,7199),(8648,7200),(8649,7201),(8650,7202),(8651,7203),(8652,7204),(8653,7205),(8654,7206),(8655,7207),(8656,7208),(8657,7209),(8659,7210),(8660,7211),(8661,7212),(8662,7213),(8663,7214),(8666,7215),(8667,7216),(8668,7217),(8669,7219),(8670,7220),(8671,7222),(8672,7223),(8673,7224),(8674,7225),(8675,7226),(8678,7227),(8679,7228),(8680,7229),(8681,7230),(8682,7231),(8683,7232),(8684,7233),(8685,7234),(8686,7235),(8687,7236),(8689,7237),(8691,7238),(8692,7240),(8693,7241),(8694,7242),(8695,7243),(8696,7244),(8697,7245),(8698,7246),(8699,7247),(8700,7248),(8701,7249),(8703,7250),(8706,7251),(8707,7252),(8708,7253),(8710,7254),(8711,7256),(8712,7257),(8713,7258),(8714,7259),(8722,7260),(8723,7261),(8724,7262),(8726,7263),(8727,7264),(8728,7265),(8729,7266),(8730,7267),(8733,7268),(8734,7269),(8735,7270),(8736,7273),(8737,7274),(8738,7276),(8739,7277),(8740,7278),(8741,7279),(8742,7280),(8743,7281),(8744,7282),(8745,7283),(8747,7284),(8749,7285),(8750,7287),(8751,7288),(8752,7289),(8753,7290),(8754,7291),(8755,7292),(8756,7293),(8758,7294),(8760,7295),(8761,7297),(8762,7299),(8763,7300),(8764,7301),(8765,7302),(8766,7303),(8770,7304),(8771,7305),(8775,7306),(8777,7307),(8778,7308),(8779,7309),(8780,7310),(8781,7311),(8782,7312),(8785,7313),(8787,7314),(8788,7315),(8789,7316),(8790,7317),(8794,7318),(8797,7320),(8798,7321),(8799,7322),(8800,7323),(8801,7324),(8804,7325),(8805,7326),(8806,7327),(8807,7328),(8808,7329),(8812,7331),(8814,7333),(8815,7335),(8816,7336),(8817,7337),(8818,7338),(8820,7339),(8823,7340),(8824,7341),(8825,7342),(8827,7343),(8828,7345),(8829,7346),(8830,7347),(8831,7348),(8839,7349),(8840,7350),(8841,7351),(8843,7352),(8844,7353),(8845,7354),(8846,7355),(8847,7356),(8850,7357),(8851,7358),(8852,7359),(8853,7362),(8854,7363),(8855,7365),(8856,7366),(8857,7367),(8858,7368),(8859,7371),(8860,7372),(8861,7373),(8862,7374),(8863,7375),(8864,7376),(8865,7377),(8866,7378),(8867,7379),(8868,7381),(8870,7382),(8871,7383),(8872,7384),(8875,7385),(8876,7386),(8880,7387),(8881,7388),(8882,7389),(8883,7390),(8884,7391),(8885,7392),(8886,7393),(8887,7394),(8888,7395),(8889,7396),(8890,7397),(8891,7398),(8892,7399),(8893,7400),(8894,7401),(8895,7402),(8896,7403),(8897,7404),(8898,7405),(8901,7406),(8904,7407),(8906,7408),(8907,7409),(8910,7410),(8913,7411),(8915,7412),(8916,7413),(8919,7414),(8922,7415),(8924,7416),(8925,7417),(8928,7418),(8934,7419),(8936,7420),(8937,7421),(8943,7422),(8944,7423),(8945,7424),(8947,7425),(8953,7427),(8957,7429),(8958,7430),(8959,7431),(8961,7432),(8967,7434),(8971,7436),(8972,7437),(8975,7438),(8976,7439),(8980,7441),(8983,7443),(8985,7445),(8986,7446),(8987,7447),(8988,7448),(8989,7449),(8990,7450),(8991,7451),(8992,7452),(8994,7453),(8995,7454),(8996,7455),(8997,7456),(8998,7457),(9000,7459),(9001,7460),(9002,7462),(9003,7463),(9004,7464),(9007,7465),(9009,7466),(9011,7467),(9013,7468),(9018,7469),(9023,7470),(9029,7472),(9030,7473),(9038,7475),(9042,7478),(9043,7479),(9044,7480),(9045,7481),(9046,7482),(9047,7483),(9048,7484),(9055,7486),(9058,7487),(9061,7488),(9063,7490),(9064,7491),(9065,7492),(9066,7493),(9073,7495),(9076,7496),(9079,7497),(9081,7499),(9082,7500),(9085,7501),(9088,7502),(9090,7503),(9091,7504),(9094,7505),(9100,7506),(9102,7507),(9103,7508),(9109,7509),(9110,7510),(9111,7511),(9113,7512),(9119,7514),(9122,7516),(9123,7517),(9124,7518),(9133,7519),(9134,7520),(9138,7521),(9139,7522),(9143,7523),(9147,7524),(9149,7526),(9152,7528),(9153,7529),(9156,7530),(9157,7531),(9165,7532),(9169,7534),(9177,7535),(9180,7537),(9181,7539),(9182,7540),(9183,7541),(9185,7542),(9186,7543),(9187,7544),(9188,7545),(9189,7546),(9192,7547),(9198,7548),(9199,7549),(9200,7553),(9201,7554),(9202,7555),(9203,7556),(9204,7557),(9205,7558),(9206,7559),(9207,7560),(9209,7561),(9211,7562),(9212,7564),(9213,7565),(9216,7566),(9217,7568),(9218,7569),(9219,7570),(9220,7571),(9221,7572),(9222,7573),(9223,7574),(9229,7575),(9230,7576),(9231,7577),(9233,7578),(9236,7579),(9237,7580),(9238,7581),(9239,7582),(9240,7583),(9241,7584),(9244,7585),(9246,7586),(9247,7587),(9248,7588),(9249,7589),(9250,7590),(9252,7591),(9256,7592),(9260,7594),(9261,7595),(9262,7596),(9263,7597),(9264,7598),(9265,7599),(9268,7600),(9269,7601),(9270,7602),(9271,7603),(9273,7604),(9274,7605),(9276,7607),(9277,7608),(9278,7609),(9285,7611),(9289,7613),(9290,7614),(9292,7615),(9296,7618),(9299,7620),(9300,7622),(9301,7623),(9302,7624),(9303,7625),(9305,7626),(9308,7627),(9309,7628),(9310,7629),(9311,7630),(9313,7631),(9314,7633),(9315,7634),(9316,7635),(9318,7637),(9319,7639),(9320,7640),(9321,7641),(9322,7642),(9324,7643),(9325,7644),(9327,7645),(9328,7646),(9335,7648),(9336,7650),(9337,7651),(9338,7652),(9339,7653),(9340,7654),(9342,7655),(9345,7656),(9349,7657),(9353,7658),(9354,7660),(9355,7661),(9357,7662),(9358,7663),(9359,7664),(9360,7665),(9361,7666),(9364,7667),(9365,7668),(9366,7669),(9367,7674),(9368,7676),(9370,7679),(9372,7680),(9373,7681),(9375,7682),(9376,7683),(9377,7684),(9378,7685),(9379,7686),(9380,7687),(9381,7688),(9382,7689),(9383,7690),(9384,7691),(9385,7692),(9388,7693),(9389,7695),(9390,7696),(9391,7697),(9392,7698),(9393,7699),(9396,7700),(9397,7701),(9398,7703),(9399,7704),(9400,7705),(9401,7706),(9402,7707),(9403,7708),(9405,7709),(9406,7710),(9408,7714),(9410,7715),(9411,7716),(9412,7717),(9413,7718),(9414,7719),(9415,7720),(9416,7721),(9417,7722),(9418,7723),(9419,7724),(9420,7725),(9422,7726),(9425,7727),(9426,7728),(9431,7729),(9432,7730),(9433,7731),(9434,7732),(9435,7734),(9436,7735),(9437,7737),(9438,7738),(9439,7739),(9440,7740),(9441,7741),(9444,7742),(9445,7743),(9446,7744),(9447,7745),(9448,7746),(9449,7747),(9450,7748),(9451,7749),(9452,7750),(9454,7751),(9456,7752),(9457,7754),(9458,7755),(9459,7756),(9460,7757),(9461,7758),(9462,7759),(9463,7760),(9464,7761),(9465,7762),(9466,7763),(9468,7764),(9471,7765),(9472,7766),(9473,7767),(9478,7768),(9479,7769),(9480,7770),(9481,7772),(9486,7773),(9487,7774),(9490,7775),(9491,7776),(9492,7779),(9493,7780),(9494,7782),(9495,7783),(9496,7784),(9497,7785),(9498,7788),(9499,7789),(9500,7790),(9503,7792),(9504,7793),(9506,7795),(9507,7797),(9508,7798),(9509,7799),(9510,7800),(9512,7801),(9514,7802),(9515,7804),(9516,7805),(9517,7806),(9518,7807),(9519,7808),(9520,7809),(9521,7810),(9522,7811),(9523,7812),(9524,7813),(9525,7814),(9526,7815),(9527,7816),(9530,7817),(9533,7818),(9534,7820),(9535,7821),(9537,7822),(9538,7823),(9539,7824),(9540,7826),(9543,7827),(9544,7830),(9545,7831),(9547,7832),(9548,7838),(9549,7839),(9550,7840),(9551,7841),(9552,7842),(9553,7843),(9554,7844),(9555,7845),(9556,7846),(9557,7847),(9558,7848),(9559,7849),(9560,7850),(9561,7851),(9563,7852),(9564,7853),(9565,7854),(9566,7855),(9567,7856),(9569,7857),(9570,7858),(9572,7859),(9573,7860),(9574,7861),(9575,7862),(9576,7863),(9577,7864),(9579,7865),(9582,7866),(9583,7867),(9584,7868),(9585,7869),(9586,7870),(9588,7871),(9589,7872),(9591,7873),(9593,7874),(9596,7875),(9597,7876),(9598,7877),(9599,7878),(9602,7880),(9603,7882),(9604,7883),(9607,7884),(9608,7885),(9609,7886),(9611,7887),(9614,7888),(9615,7889),(9618,7890),(9620,7892),(9623,7893),(9624,7895),(9625,7900),(9626,7901),(9627,7902),(9628,7903),(9629,7904),(9630,7905),(9631,7906),(9632,7907),(9633,7908),(9634,7910),(9636,7911),(9639,7912),(9640,7913),(9644,7914),(9645,7915),(9646,7916),(9648,7917),(9649,7918),(9650,7919),(9651,7920),(9652,7921),(9653,7922),(9654,7923),(9655,7924),(9656,7925),(9657,7926),(9658,7927),(9663,7928),(9664,7929),(9665,7930),(9666,7932),(9667,7933),(9668,7934),(9669,7935),(9670,7936),(9671,7937),(9672,7938),(9673,7939),(9674,7940),(9675,7941),(9677,7943),(9679,7947),(9681,7950),(9682,7951),(9683,7952),(9684,7953),(9687,7954),(9692,7955),(9694,7956),(9695,7957),(9697,7958),(9699,7959),(9701,7960),(9706,7961),(9711,7962),(9717,7964),(9718,7965),(9726,7967),(9730,7970),(9731,7971),(9732,7972),(9733,7974),(9734,7975),(9743,7976),(9757,7977),(9775,7978),(9790,7979),(9792,7981),(9793,7982),(9802,7983),(9816,7984),(9834,7985),(9849,7986),(9851,7988),(9852,7989),(9866,7990),(9884,7991),(9899,7992),(9901,7994),(9902,7995),(9909,7996),(9915,7997),(9920,7999),(9921,8000),(9928,8002),(9929,8003),(9939,8004),(9953,8005),(9968,8006),(9970,8008),(9971,8009),(9981,8010),(9996,8011),(9998,8013),(9999,8014),(10001,8016),(10002,8017),(10016,8018),(10035,8019),(10038,8022),(10052,8023),(10071,8024),(10073,8026),(10074,8030),(10075,8031),(10076,8032),(10077,8033),(10078,8034),(10079,8035),(10080,8036),(10082,8037),(10084,8038),(10085,8040),(10086,8041),(10089,8042),(10090,8044),(10091,8045),(10092,8046),(10093,8047),(10094,8048),(10095,8049),(10096,8050),(10102,8051),(10103,8052),(10104,8053),(10106,8054),(10107,8055),(10108,8056),(10109,8057),(10110,8058),(10111,8059),(10113,8060),(10114,8061),(10115,8062),(10116,8063),(10117,8064),(10118,8065),(10119,8066),(10122,8067),(10123,8068),(10124,8069),(10125,8070),(10126,8071),(10127,8072),(10129,8074),(10130,8075),(10131,8076),(10138,8078),(10142,8080),(10143,8081),(10144,8082),(10148,8085),(10150,8087),(10151,8089),(10152,8090),(10153,8091),(10155,8092),(10158,8093),(10159,8094),(10160,8095),(10165,8096),(10166,8097),(10167,8098),(10168,8100),(10172,8101),(10173,8102),(10174,8104),(10175,8105),(10176,8106),(10177,8107),(10178,8108),(10179,8109),(10180,8110),(10181,8111),(10182,8112),(10183,8113),(10184,8114),(10185,8115),(10187,8116),(10190,8117),(10191,8118),(10192,8119),(10193,8120),(10194,8121),(10195,8122),(10196,8123),(10202,8124),(10203,8125),(10204,8126),(10205,8127),(10210,8128),(10211,8129),(10212,8130),(10213,8132),(10218,8133),(10219,8134),(10222,8135),(10223,8136),(10224,8138),(10225,8139),(10226,8140),(10227,8141),(10228,8142),(10229,8143),(10230,8144),(10231,8145),(10232,8146),(10239,8147),(10241,8149),(10242,8151),(10243,8152),(10244,8154),(10245,8155),(10246,8156),(10247,8157),(10248,8158),(10249,8159),(10250,8160),(10251,8161),(10252,8162),(10253,8163),(10254,8164),(10255,8165),(10257,8167),(10258,8168),(10259,8169),(10260,8170),(10261,8171),(10263,8174),(10264,8176),(10265,8177),(10266,8178),(10267,8179),(10274,8180),(10276,8182),(10277,8184),(10278,8189),(10279,8192),(10280,8193),(10281,8194),(10283,8197),(10285,8198),(10286,8199),(10287,8200),(10288,8201),(10289,8202),(10290,8203),(10291,8204),(10292,8205),(10293,8206),(10295,8208),(10296,8209),(10297,8211),(10298,8212),(10299,8213),(10300,8214),(10301,8215),(10302,8216),(10303,8218),(10304,8220),(10305,8221),(10306,8222),(10307,8223),(10308,8224),(10310,8226),(10312,8234),(10313,8235),(10314,8236),(10315,8237),(10316,8238),(10317,8239),(10318,8241),(10320,8242),(10321,8243),(10322,8244),(10324,8247),(10325,8248),(10328,8249),(10331,8250),(10334,8251),(10337,8252),(10339,8255),(10340,8256),(10341,8257),(10342,8258),(10344,8259),(10345,8260),(10347,8261),(10349,8263),(10351,8266),(10352,8267),(10353,8268),(10354,8269),(10356,8270),(10357,8271),(10358,8273),(10360,8276),(10361,8277),(10362,8278),(10363,8279),(10365,8280),(10366,8281),(10367,8283),(10369,8286),(10370,8287),(10371,8288),(10372,8289),(10374,8290),(10375,8291),(10377,8292),(10380,8293),(10381,8295),(10383,8299),(10384,8300),(10385,8301),(10386,8302),(10389,8303),(10390,8304),(10391,8305),(10392,8306),(10393,8307),(10394,8308),(10395,8309),(10396,8310),(10398,8312),(10399,8313),(10400,8314),(10401,8315),(10404,8316),(10405,8317),(10406,8319),(10407,8321),(10408,8322),(10409,8323),(10410,8324),(10411,8325),(10412,8326),(10414,8327),(10417,8328),(10418,8329),(10419,8331),(10422,8332),(10424,8334),(10425,8335),(10428,8336),(10429,8337),(10430,8339),(10435,8340),(10436,8342),(10437,8343),(10438,8344),(10441,8348),(10444,8349),(10445,8350),(10446,8351),(10447,8352),(10448,8353),(10449,8354),(10450,8355),(10455,8356),(10456,8357),(10457,8358),(10458,8359),(10464,8360),(10466,8361),(10467,8362),(10468,8363),(10470,8365),(10472,8366),(10473,8367),(10474,8369),(10475,8370),(10476,8371),(10477,8372),(10478,8373),(10479,8374),(10481,8375),(10482,8376),(10484,8377),(10485,8379),(10486,8380),(10487,8381),(10488,8382),(10489,8384),(10492,8385),(10493,8387),(10497,8390),(10498,8391),(10499,8392),(10500,8393),(10501,8394),(10503,8395),(10505,8396),(10507,8400),(10511,8401),(10512,8402),(10513,8403),(10514,8404),(10515,8405),(10516,8406),(10517,8407),(10518,8408),(10519,8409),(10520,8410),(10521,8411),(10526,8412),(10527,8413),(10528,8414),(10529,8415),(10535,8416),(10537,8417),(10538,8418),(10539,8419),(10541,8421),(10543,8422),(10544,8423),(10545,8425),(10546,8426),(10547,8427),(10548,8428),(10549,8429),(10552,8430),(10553,8432),(10554,8433),(10555,8434),(10556,8435),(10557,8436),(10558,8437),(10559,8438),(10563,8439),(10564,8440),(10565,8441),(10567,8443),(10568,8444),(10569,8445),(10570,8446),(10571,8447),(10572,8448),(10573,8449),(10574,8450),(10575,8451),(10576,8452),(10577,8453),(10578,8454),(10579,8455),(10581,8456),(10582,8457),(10583,8458),(10585,8459),(10586,8460),(10587,8461),(10588,8462),(10589,8464),(10590,8465),(10591,8466),(10592,8468),(10593,8469),(10594,8470),(10595,8471),(10596,8472),(10597,8473),(10598,8474),(10599,8475),(10600,8476),(10601,8477),(10602,8478),(10603,8479),(10604,8480),(10605,8481),(10606,8482),(10607,8483),(10608,8484),(10609,8485),(10610,8486),(10611,8487),(10612,8488),(10613,8489),(10615,8490),(10617,8491),(10622,8492),(10623,8493),(10624,8494),(10628,8495),(10629,8496),(10631,8497),(10633,8498),(10634,8500),(10635,8501),(10636,8502),(10637,8503),(10638,8504),(10639,8505),(10640,8506),(10642,8507),(10645,8508),(10646,8509),(10648,8510),(10649,8511),(10650,8512),(10652,8514),(10653,8516),(10654,8518),(10659,8519),(10664,8520),(10665,8521),(10666,8522),(10667,8523),(10671,8524),(10673,8526),(10675,8530),(10677,8531),(10682,8532),(10688,8535),(10689,8536),(10690,8537),(10691,8538),(10692,8539),(10693,8540),(10694,8541),(10695,8542),(10696,8543),(10698,8544),(10701,8545),(10702,8546),(10703,8547),(10704,8548),(10705,8549),(10706,8550),(10709,8551),(10710,8554),(10711,8555),(10712,8556),(10713,8557),(10714,8558),(10715,8559),(10716,8561),(10717,8562),(10718,8563),(10719,8564),(10720,8565),(10722,8567),(10723,8570),(10724,8571),(10727,8572),(10730,8573),(10731,8574),(10732,8575),(10733,8576),(10734,8577),(10737,8578),(10740,8580),(10744,8583),(10746,8584),(10749,8585),(10750,8588),(10751,8589),(10754,8590),(10755,8592),(10756,8593),(10757,8594),(10758,8595),(10759,8596),(10760,8597),(10761,8598),(10762,8599),(10763,8600),(10765,8601),(10767,8602),(10771,8603),(10776,8604),(10777,8605),(10778,8606),(10779,8607),(10780,8608),(10785,8609),(10786,8610),(10788,8611),(10790,8612),(10791,8614),(10792,8615),(10793,8616),(10794,8617),(10795,8618),(10796,8619),(10797,8620),(10799,8621),(10802,8622),(10803,8623),(10805,8624),(10806,8625),(10807,8626),(10809,8628),(10810,8630),(10811,8632),(10812,8633),(10814,8634),(10819,8636),(10823,8637),(10828,8638),(10829,8640),(10830,8641),(10831,8642),(10832,8643),(10833,8644),(10838,8645),(10840,8647),(10842,8651),(10844,8652),(10845,8653),(10847,8654),(10848,8655),(10849,8656),(10850,8657),(10852,8660),(10855,8661),(10856,8662),(10857,8663),(10858,8664),(10859,8665),(10861,8667),(10862,8670),(10863,8672),(10864,8673),(10865,8674),(10866,8675),(10867,8676),(10869,8677),(10872,8678),(10873,8679),(10874,8680),(10875,8681),(10876,8682),(10877,8683),(10878,8684),(10879,8685),(10880,8686),(10882,8688),(10883,8690),(10885,8692),(10886,8693),(10887,8694),(10888,8695),(10889,8696),(10890,8697),(10892,8699),(10893,8701),(10894,8703),(10895,8704),(10896,8705),(10897,8706),(10898,8707),(10900,8708),(10903,8709),(10904,8710),(10905,8711),(10906,8712),(10907,8713),(10908,8714),(10909,8715),(10910,8716),(10911,8717),(10912,8718),(10913,8719),(10914,8720),(10915,8721),(10916,8722),(10917,8723),(10918,8724),(10921,8725),(10922,8726),(10926,8728),(10928,8732),(10929,8733),(10930,8734),(10932,8737),(10935,8738),(10938,8739),(10939,8740),(10940,8742),(10941,8743),(10944,8744),(10945,8746),(10947,8747),(10951,8750),(10953,8751),(10954,8752),(10955,8753),(10956,8754),(10957,8755),(10958,8756),(10959,8757),(10962,8758),(10963,8759),(10966,8760),(10969,8761),(10970,8762),(10972,8764),(10973,8765),(10974,8766),(10975,8767),(10976,8769),(10977,8770),(10978,8771),(10979,8772),(10981,8775),(10982,8776),(10984,8777),(10986,8778),(10987,8779),(10988,8780),(10989,8781),(10990,8782),(10992,8783),(10994,8784),(10996,8785),(10997,8787),(10999,8790),(11000,8791),(11001,8792),(11002,8793),(11003,8794),(11004,8795),(11006,8796),(11008,8797),(11009,8799),(11010,8801),(11012,8802),(11013,8803),(11014,8804),(11015,8805),(11016,8806),(11018,8807),(11020,8808),(11022,8809),(11024,8810),(11025,8812),(11027,8815),(11028,8816),(11029,8817),(11030,8818),(11031,8819),(11032,8820),(11033,8821),(11034,8822),(11035,8823),(11036,8824),(11038,8825),(11039,8826),(11040,8827),(11041,8829),(11042,8830),(11043,8831),(11044,8833),(11045,8834),(11046,8835),(11047,8836),(11049,8837),(11050,8838),(11051,8839),(11053,8842),(11054,8843),(11055,8844),(11056,8846),(11057,8847),(11058,8849),(11060,8852),(11061,8853),(11062,8854),(11063,8855),(11064,8856),(11065,8857),(11066,8858),(11067,8859),(11073,8860),(11079,8861),(11083,8862),(11084,8863),(11085,8864),(11086,8865),(11087,8866),(11088,8868),(11089,8869),(11090,8870),(11091,8872),(11092,8873),(11093,8874),(11094,8875),(11095,8876),(11096,8878),(11097,8879),(11098,8880),(11099,8881),(11100,8882),(11101,8883),(11102,8884),(11105,8885),(11108,8886),(11109,8888),(11111,8890),(11112,8892),(11115,8894),(11116,8896),(11118,8899),(11119,8900),(11121,8901),(11122,8902),(11123,8903),(11124,8904),(11126,8905),(11128,8906),(11130,8910),(11131,8911),(11132,8912),(11133,8913),(11134,8914),(11135,8915),(11137,8916),(11139,8917),(11140,8919),(11141,8921),(11144,8922),(11145,8923),(11148,8924),(11151,8925),(11152,8927),(11153,8928),(11156,8929),(11157,8931),(11158,8932),(11160,8933),(11163,8934),(11165,8935),(11166,8937),(11168,8938),(11171,8941),(11173,8942),(11174,8943),(11175,8944),(11176,8945),(11177,8946),(11178,8947),(11181,8949),(11182,8950),(11183,8951),(11184,8952),(11185,8953),(11187,8954),(11189,8959),(11191,8960),(11192,8961),(11193,8962),(11196,8963),(11199,8964),(11200,8966),(11201,8967),(11202,8968),(11203,8969),(11204,8970),(11205,8971),(11206,8972),(11207,8973),(11208,8974),(11209,8975),(11210,8976),(11212,8977),(11213,8978),(11214,8979),(11215,8980),(11216,8981),(11217,8982),(11218,8983),(11219,8984),(11220,8985),(11221,8986),(11222,8987),(11223,8988),(11224,8989),(11225,8990),(11226,8991),(11227,8992),(11228,8993),(11229,8994),(11230,8995),(11232,8996),(11233,8997),(11234,8998),(11235,8999),(11237,9001),(11238,9002),(11240,9003),(11241,9004),(11242,9005),(11243,9006),(11244,9009),(11245,9012),(11246,9013),(11247,9014),(11248,9015),(11249,9016),(11250,9017),(11251,9018),(11252,9019),(11253,9020),(11254,9021),(11255,9022),(11257,9023),(11258,9024),(11259,9025),(11261,9026),(11262,9027),(11263,9028),(11264,9029),(11265,9030),(11266,9031),(11267,9032),(11268,9033),(11269,9034),(11270,9037),(11271,9038),(11272,9039),(11273,9040),(11274,9041),(11275,9042),(11276,9045),(11277,9046),(11278,9047),(11279,9048),(11280,9049),(11283,9050),(11284,9051),(11285,9052),(11286,9053),(11287,9054),(11290,9056),(11292,9058),(11294,9059),(11295,9060),(11299,9061),(11302,9062),(11303,9063),(11306,9064),(11311,9065),(11312,9067),(11316,9068),(11320,9069),(11324,9070),(11327,9071),(11328,9072),(11331,9073),(11336,9074),(11337,9076),(11341,9077),(11342,9078),(11343,9079),(11344,9080),(11348,9081),(11349,9082),(11350,9083),(11352,9084),(11353,9085),(11354,9086),(11358,9087),(11359,9088),(11360,9089),(11364,9090),(11368,9091),(11373,9092),(11375,9093),(11376,9095),(11380,9096),(11381,9097),(11382,9098),(11384,9099),(11386,9100),(11387,9101),(11389,9102),(11391,9105),(11392,9106),(11394,9107),(11395,9108),(11396,9109),(11397,9110),(11398,9111),(11399,9112),(11400,9113),(11403,9114),(11405,9116),(11408,9117),(11409,9118),(11410,9119),(11413,9120),(11414,9122),(11416,9123),(11417,9124),(11419,9125),(11420,9126),(11421,9127),(11422,9128),(11423,9129),(11424,9130),(11425,9131),(11426,9132),(11427,9133),(11428,9134),(11429,9135),(11430,9137),(11431,9139),(11432,9140),(11433,9141),(11434,9142),(11435,9143),(11436,9144),(11438,9146),(11439,9149),(11440,9150),(11441,9151),(11442,9152),(11443,9153),(11444,9154),(11445,9155),(11446,9156),(11447,9158),(11448,9161),(11449,9162),(11450,9163),(11452,9165),(11453,9166),(11454,9167),(11455,9168),(11458,9169),(11459,9171),(11460,9174),(11461,9175),(11462,9176),(11463,9177),(11464,9178),(11465,9179),(11467,9180),(11469,9181),(11470,9183),(11471,9185),(11472,9186),(11473,9187),(11474,9188),(11475,9189),(11476,9190),(11480,9191),(11481,9192),(11483,9193),(11484,9194),(11485,9195),(11489,9196),(11490,9197),(11491,9198),(11495,9199),(11496,9200),(11497,9201),(11499,9202),(11500,9204),(11501,9205),(11502,9206),(11503,9207),(11504,9208),(11505,9209),(11506,9210),(11507,9211),(11508,9212),(11509,9213),(11510,9214),(11511,9215),(11512,9216),(11515,9217),(11517,9219),(11518,9220),(11520,9221),(11521,9222),(11522,9223),(11523,9224),(11524,9225),(11525,9226),(11526,9227),(11527,9228),(11528,9229),(11529,9230),(11530,9231),(11531,9232),(11532,9233),(11533,9234),(11536,9235),(11539,9237),(11541,9239),(11542,9240),(11544,9241),(11545,9242),(11546,9243),(11547,9244),(11548,9245),(11549,9246),(11550,9247),(11551,9249),(11552,9250),(11553,9251),(11554,9252),(11555,9253),(11556,9254),(11557,9255),(11559,9257),(11560,9258),(11561,9259),(11562,9260),(11563,9261),(11564,9262),(11567,9263),(11570,9265),(11572,9267),(11573,9268),(11575,9269),(11576,9270),(11577,9271),(11578,9272),(11579,9273),(11580,9274),(11581,9275),(11582,9276),(11583,9278),(11584,9279),(11585,9280),(11586,9281),(11587,9284),(11588,9285),(11589,9286),(11590,9287),(11591,9288),(11592,9289),(11593,9290),(11596,9292),(11597,9293),(11599,9294),(11602,9295),(11603,9296),(11604,9297),(11605,9298),(11606,9299),(11607,9301),(11610,9302),(11611,9303),(11614,9304),(11615,9305),(11618,9307),(11619,9308),(11624,9309),(11629,9311),(11631,9314),(11632,9315),(11633,9316),(11634,9318),(11635,9320),(11636,9321),(11637,9324),(11638,9325),(11639,9326),(11640,9327),(11641,9328),(11642,9329),(11643,9330),(11644,9331),(11645,9332),(11646,9333),(11647,9334),(11648,9335),(11649,9336),(11650,9337),(11651,9338),(11652,9339),(11653,9340),(11657,9341),(11658,9342),(11661,9343),(11662,9344),(11664,9345),(11665,9346),(11666,9347),(11667,9348),(11671,9349),(11672,9350),(11674,9351),(11675,9352),(11676,9353),(11677,9354),(11678,9355),(11679,9356),(11680,9357),(11681,9358),(11682,9359),(11683,9360),(11684,9363),(11685,9364),(11686,9365),(11687,9366),(11688,9369),(11689,9370),(11690,9371),(11691,9372),(11692,9373),(11693,9374),(11694,9375),(11695,9376),(11696,9377),(11697,9378),(11698,9379),(11699,9380),(11702,9381),(11704,9382),(11705,9383),(11706,9384),(11707,9385),(11708,9388),(11709,9389),(11710,9390),(11711,9391),(11712,9392),(11713,9393),(11714,9394),(11715,9395),(11716,9396),(11717,9397),(11718,9398),(11719,9399),(11722,9400),(11723,9401),(11724,9403),(11725,9404),(11726,9405),(11727,9406),(11728,9408),(11729,9409),(11730,9410),(11731,9411),(11732,9413),(11733,9414),(11734,9415),(11735,9416),(11736,9417),(11737,9418),(11738,9419),(11739,9420),(11740,9421),(11743,9422),(11745,9423),(11746,9425),(11747,9426),(11748,9428),(11749,9430),(11750,9431),(11751,9432),(11752,9433),(11753,9434),(11754,9435),(11757,9436),(11758,9437),(11759,9438),(11760,9439),(11761,9441),(11762,9443),(11763,9444),(11764,9446),(11768,9447),(11773,9448),(11775,9449),(11776,9451),(11777,9453),(11778,9454),(11779,9455),(11780,9456),(11781,9457),(11782,9458),(11786,9459),(11787,9460),(11788,9461),(11789,9464),(11790,9465),(11793,9466),(11796,9467),(11799,9469),(11800,9472),(11801,9473),(11802,9474),(11806,9475),(11807,9476),(11808,9477),(11812,9479),(11813,9480),(11815,9481),(11816,9482),(11817,9483),(11818,9484),(11819,9485),(11820,9486),(11821,9487),(11822,9488),(11823,9489),(11824,9490),(11825,9491),(11826,9492),(11827,9493),(11828,9494),(11831,9495),(11833,9497),(11834,9498),(11835,9499),(11836,9502),(11837,9503),(11838,9504),(11839,9506),(11840,9507),(11841,9508),(11842,9509),(11843,9510),(11844,9511),(11849,9512),(11851,9513),(11852,9515),(11853,9516),(11855,9518),(11856,9519),(11860,9520),(11862,9521),(11863,9522),(11864,9523),(11865,9524),(11866,9525),(11867,9526),(11868,9527),(11873,9528),(11876,9529),(11877,9531),(11879,9533),(11880,9534),(11881,9535),(11882,9536),(11883,9537),(11884,9538),(11885,9539),(11890,9540),(11891,9541),(11893,9542),(11894,9543),(11895,9545),(11896,9547),(11898,9551),(11899,9552),(11903,9553),(11905,9554),(11906,9555),(11910,9557),(11911,9558),(11912,9559),(11913,9560),(11915,9561),(11916,9562),(11917,9564),(11918,9567),(11919,9568),(11920,9569),(11921,9570),(11922,9571),(11926,9572),(11927,9573),(11930,9574),(11931,9575),(11934,9576),(11937,9577),(11938,9579),(11939,9580),(11940,9582),(11941,9583),(11943,9584),(11944,9585),(11945,9586),(11946,9587),(11949,9588),(11950,9589),(11954,9591),(11955,9593),(11956,9596),(11957,9597),(11958,9598),(11959,9599),(11960,9600),(11961,9601),(11962,9602),(11963,9603),(11964,9606),(11965,9607),(11966,9608),(11967,9609),(11968,9610),(11969,9611),(11971,9612),(11972,9615),(11973,9616),(11974,9617),(11975,9618),(11976,9619),(11977,9620),(11978,9621),(11983,9623),(11985,9625),(11986,9628),(11987,9629),(11989,9633),(11990,9634),(11991,9635),(11992,9636),(11993,9637),(11994,9638),(11995,9639),(11996,9640),(11998,9641),(11999,9643),(12000,9644),(12001,9645),(12002,9646),(12003,9647),(12005,9649),(12006,9651),(12007,9653),(12008,9655),(12011,9658),(12015,9659),(12016,9660),(12019,9661),(12020,9662),(12021,9663),(12022,9665),(12023,9666),(12024,9667),(12025,9668),(12026,9669),(12028,9670),(12030,9671),(12032,9672),(12033,9674),(12034,9675),(12035,9676),(12036,9677),(12037,9678),(12038,9679),(12039,9680),(12040,9682),(12041,9683),(12043,9685),(12044,9686),(12045,9687),(12046,9688),(12047,9689),(12048,9691),(12049,9692),(12050,9693),(12051,9694),(12056,9695),(12057,9696),(12058,9697),(12059,9698),(12065,9699),(12067,9700),(12068,9701),(12069,9702),(12071,9704),(12073,9705),(12074,9706),(12075,9709),(12076,9710),(12077,9711),(12078,9712),(12079,9713),(12080,9714),(12081,9715),(12082,9716),(12083,9717),(12084,9718),(12085,9719),(12086,9720),(12087,9721),(12088,9722),(12089,9723),(12090,9724),(12091,9725),(12092,9726),(12093,9727),(12094,9729),(12099,9730),(12100,9731),(12101,9732),(12102,9733),(12108,9734),(12111,9735),(12112,9736),(12113,9737),(12114,9738),(12115,9740),(12116,9741),(12117,9742),(12118,9743),(12119,9744),(12120,9745),(12122,9746),(12123,9747),(12125,9748),(12126,9750),(12127,9751),(12128,9752),(12129,9753),(12130,9754),(12131,9755),(12132,9756),(12133,9757),(12134,9758),(12135,9760),(12136,9761),(12137,9762),(12138,9763),(12139,9764),(12140,9766),(12141,9767),(12142,9768),(12143,9769),(12144,9770),(12145,9771),(12146,9773),(12149,9774),(12150,9777),(12151,9780),(12152,9781),(12153,9782),(12154,9783),(12155,9784),(12156,9785),(12157,9786),(12158,9787),(12159,9788),(12164,9789),(12165,9790),(12166,9791),(12167,9792),(12173,9793),(12175,9794),(12176,9795),(12177,9796),(12179,9798),(12181,9799),(12182,9800),(12183,9802),(12184,9803),(12185,9804),(12186,9805),(12187,9806),(12188,9807),(12190,9808),(12191,9809),(12193,9810),(12194,9812),(12195,9813),(12196,9814),(12197,9815),(12198,9816),(12199,9817),(12200,9818),(12201,9819),(12202,9821),(12203,9822),(12204,9823),(12205,9824),(12206,9825),(12207,9826),(12208,9827),(12209,9828),(12210,9829),(12211,9831),(12212,9833),(12215,9834),(12216,9836),(12217,9840),(12218,9841),(12219,9842),(12220,9843),(12221,9844),(12222,9845),(12223,9846),(12224,9847),(12225,9848),(12226,9849),(12227,9850),(12228,9851),(12229,9852),(12230,9853),(12233,9854),(12235,9856),(12236,9858),(12237,9859),(12238,9860),(12239,9861),(12240,9862),(12241,9863),(12243,9864),(12244,9865),(12245,9866),(12250,9867),(12252,9868),(12253,9869),(12254,9870),(12255,9871),(12256,9872),(12257,9873),(12258,9874),(12259,9875),(12260,9876),(12263,9877),(12266,9878),(12271,9880),(12273,9883),(12276,9884),(12277,9885),(12278,9886),(12281,9887),(12282,9888),(12283,9889),(12285,9890),(12286,9892),(12288,9893),(12289,9894),(12290,9895),(12291,9896),(12292,9897),(12293,9898),(12294,9899),(12295,9900),(12296,9901),(12297,9902),(12298,9903),(12299,9904),(12300,9905),(12301,9906),(12302,9907),(12303,9908),(12304,9910),(12305,9911),(12308,9912),(12312,9913),(12314,9914),(12317,9915),(12318,9916),(12319,9917),(12320,9918),(12321,9919),(12322,9920),(12327,9921),(12333,9922),(12334,9923),(12339,9925),(12341,9929),(12344,9930),(12345,9932),(12346,9933),(12347,9936),(12348,9937),(12349,9938),(12350,9939),(12351,9940),(12353,9941),(12355,9942),(12356,9943),(12357,9944),(12358,9945),(12359,9946),(12360,9947),(12361,9948),(12364,9949),(12367,9950),(12368,9951),(12369,9952),(12370,9953),(12373,9954),(12376,9956),(12377,9957),(12378,9958),(12379,9959),(12382,9960),(12383,9962),(12384,9964),(12385,9965),(12386,9966),(12388,9967),(12389,9969),(12390,9970),(12391,9971),(12392,9973),(12393,9974),(12394,9975),(12395,9976),(12400,9977),(12401,9978),(12402,9979),(12404,9980),(12405,9982),(12406,9983),(12407,9984),(12408,9985),(12409,9986),(12410,9987),(12411,9988),(12412,9989),(12413,9990),(12414,9991),(12415,9992),(12416,9993),(12417,9995),(12418,9996),(12419,9997),(12420,9998),(12421,9999),(12422,10000),(12423,10001),(12424,10002),(12425,10004),(12426,10005),(12427,10006),(12428,10007),(12429,10008),(12430,10009),(12431,10010),(12432,10011),(12433,10012),(12434,10013),(12435,10015),(12436,10016),(12437,10017),(12438,10018),(12439,10019),(12440,10020),(12441,10021),(12442,10023),(12443,10024),(12444,10025),(12445,10026),(12446,10027),(12447,10030),(12448,10031),(12449,10032),(12450,10033),(12452,10035),(12456,10037),(12457,10038),(12458,10039),(12459,10040),(12460,10041),(12461,10042),(12462,10043),(12463,10044),(12464,10045),(12466,10046),(12467,10047),(12468,10048),(12469,10049),(12470,10050),(12471,10051),(12472,10053),(12474,10054),(12475,10055),(12476,10056),(12477,10057),(12478,10058),(12482,10059),(12486,10060),(12487,10061),(12489,10062),(12490,10064),(12491,10065),(12492,10066),(12493,10067),(12494,10068),(12495,10069),(12496,10070),(12497,10071),(12498,10072),(12499,10073),(12500,10074),(12501,10075),(12502,10076),(12503,10077),(12504,10078),(12505,10079),(12506,10080),(12507,10081),(12508,10082),(12509,10083),(12510,10084),(12511,10085),(12512,10086),(12513,10087),(12515,10089),(12516,10090),(12517,10091),(12518,10092),(12519,10093),(12520,10094),(12521,10095),(12522,10096),(12523,10098),(12524,10100),(12525,10102),(12526,10103),(12527,10104),(12528,10105),(12529,10106),(12530,10107),(12531,10108),(12532,10109),(12533,10110),(12534,10111),(12535,10112),(12536,10113),(12537,10114),(12538,10115),(12541,10117),(12543,10120),(12544,10123),(12545,10124),(12546,10125),(12547,10126),(12548,10127),(12549,10128),(12553,10129),(12554,10130),(12555,10131),(12556,10132),(12557,10133),(12558,10134),(12559,10136),(12560,10137),(12561,10138),(12564,10139),(12567,10141),(12568,10142),(12569,10143),(12570,10144),(12572,10145),(12573,10146),(12577,10147),(12581,10148),(12582,10150),(12583,10151),(12584,10152),(12585,10153),(12586,10154),(12589,10155),(12590,10156),(12591,10158),(12593,10159),(12595,10162),(12596,10163),(12597,10164),(12598,10165),(12599,10166),(12600,10167),(12601,10168),(12606,10169),(12607,10170),(12608,10171),(12614,10172),(12616,10173),(12617,10174),(12618,10175),(12620,10177),(12622,10178),(12623,10179),(12624,10182),(12625,10183),(12626,10184),(12627,10185),(12628,10186),(12629,10187),(12630,10188),(12631,10189),(12634,10190),(12637,10191),(12642,10193),(12643,10195),(12646,10196),(12647,10198),(12648,10199),(12649,10200),(12650,10201),(12651,10202),(12652,10203),(12653,10204),(12657,10205),(12658,10206),(12659,10207),(12661,10209),(12662,10210),(12663,10211),(12664,10212),(12665,10213),(12666,10214),(12667,10215),(12668,10216),(12669,10217),(12670,10218),(12671,10219),(12672,10220),(12673,10221),(12675,10222),(12676,10223),(12677,10224),(12679,10225),(12680,10226),(12681,10227),(12682,10228),(12683,10230),(12684,10231),(12685,10232),(12686,10234),(12687,10235),(12688,10236),(12691,10237),(12695,10238),(12697,10239),(12698,10240),(12699,10241),(12700,10242),(12701,10243),(12702,10244),(12703,10245),(12704,10246),(12705,10247),(12706,10248),(12707,10249),(12709,10250),(12712,10251),(12713,10252),(12715,10253),(12716,10254),(12718,10256),(12719,10259),(12720,10260),(12721,10261),(12722,10262),(12724,10263),(12726,10265),(12727,10266),(12728,10267),(12729,10268),(12732,10269),(12733,10272),(12735,10273),(12736,10274),(12737,10275),(12738,10276),(12739,10277),(12740,10278),(12741,10279),(12742,10280),(12743,10281),(12746,10282),(12747,10283),(12748,10284),(12749,10285),(12750,10286),(12751,10287),(12752,10288),(12753,10289),(12754,10290),(12755,10291),(12756,10292),(12757,10293),(12759,10295),(12760,10296),(12761,10297),(12762,10298),(12763,10299),(12764,10300),(12765,10301),(12766,10302),(12767,10303),(12768,10304),(12769,10305),(12770,10306),(12771,10307),(12772,10308),(12773,10309),(12774,10311),(12775,10312),(12778,10313),(12779,10314),(12780,10315),(12781,10316),(12782,10317),(12783,10318),(12784,10319),(12785,10320),(12786,10321),(12787,10322),(12788,10323),(12789,10324),(12790,10325),(12791,10326),(12792,10327),(12793,10328),(12797,10330),(12800,10331),(12801,10332),(12803,10334),(12804,10335),(12805,10336),(12806,10337),(12810,10338),(12811,10339),(12813,10340),(12815,10341),(12816,10343),(12817,10344),(12818,10345),(12819,10346),(12820,10347),(12824,10348),(12826,10350),(12827,10353),(12828,10354),(12831,10355),(12832,10356),(12834,10358),(12835,10360),(12838,10362),(12839,10363),(12840,10364),(12842,10365),(12845,10366),(12846,10367),(12847,10368),(12849,10370),(12850,10371),(12851,10373),(12852,10377),(12855,10378),(12856,10380),(12857,10383),(12858,10384),(12859,10385),(12860,10386),(12863,10387),(12864,10388),(12866,10389),(12870,10395),(12871,10396),(12873,10397),(12875,10398),(12876,10399),(12879,10400),(12880,10402),(12881,10403),(12882,10404),(12886,10405),(12887,10414),(12888,10415),(12889,10416),(12894,10417),(12895,10421),(12896,10423),(12898,10426),(12900,10427),(12901,10428),(12902,10429),(12903,10430),(12904,10431),(12906,10432),(12907,10434),(12908,10435),(12909,10436),(12911,10437),(12913,10438),(12914,10440),(12915,10441),(12917,10442),(12918,10443),(12921,10444),(12922,10446),(12924,10447),(12925,10449),(12926,10450),(12927,10451),(12929,10452),(12930,10453),(12933,10454),(12935,10455),(12936,10457),(12937,10458),(12938,10459),(12939,10460),(12941,10461),(12942,10463),(12944,10464),(12945,10465),(12946,10466),(12948,10467),(12950,10469),(12951,10470),(12953,10471),(12955,10472),(12957,10474),(12958,10475),(12959,10476),(12962,10478),(12963,10480),(12965,10484),(12966,10485),(12968,10486),(12969,10487),(12970,10488),(12971,10489),(12972,10490),(12973,10491),(12974,10492),(12975,10493),(12976,10494),(12977,10495),(12978,10496),(12979,10497),(12981,10499),(12982,10502),(12983,10503),(12984,10504),(12985,10505),(12986,10506),(12987,10507),(12988,10508),(12989,10509),(12990,10510),(12991,10511),(12992,10512),(12993,10513),(12994,10514),(12995,10515),(12996,10516),(12997,10517),(12998,10518),(12999,10519),(13000,10520),(13001,10521),(13002,10522),(13003,10523),(13004,10524),(13005,10525),(13006,10526),(13007,10527),(13008,10528),(13009,10529),(13010,10530),(13011,10531),(13012,10532),(13013,10533),(13014,10534),(13015,10535),(13016,10536),(13017,10537),(13018,10538),(13019,10539),(13020,10540),(13021,10541),(13022,10542),(13023,10543),(13024,10544),(13025,10545),(13026,10546),(13027,10547),(13028,10548),(13029,10549),(13030,10550),(13031,10551),(13032,10552),(13033,10553),(13034,10554),(13035,10555),(13036,10556),(13037,10557),(13038,10558),(13039,10559),(13040,10560),(13041,10561),(13042,10562),(13043,10563),(13044,10564),(13045,10565),(13046,10566),(13047,10567),(13048,10568),(13049,10569),(13050,10570),(13051,10571),(13052,10572),(13053,10573),(13054,10574),(13055,10575),(13056,10576),(13057,10577),(13058,10578),(13059,10579),(13060,10580),(13061,10581),(13062,10582),(13063,10583),(13064,10584),(13065,10585),(13066,10586),(13067,10587),(13068,10588),(13069,10589),(13070,10590),(13071,10591),(13072,10592),(13073,10593),(13074,10594),(13075,10595),(13076,10596),(13077,10597),(13078,10598),(13079,10599),(13080,10600),(13081,10601),(13082,10602),(13083,10603),(13084,10604),(13085,10605),(13086,10606),(13087,10607),(13088,10608),(13089,10609),(13090,10610),(13091,10611),(13092,10612),(13093,10613),(13094,10614),(13095,10615),(13096,10616),(13097,10617),(13098,10618),(13099,10619),(13100,10620),(13102,10623),(13103,10624),(13104,10625),(13105,10626),(13106,10627),(13107,10628),(13108,10629),(13109,10630),(13110,10631),(13111,10632),(13112,10633),(13113,10634),(13114,10635),(13115,10636),(13116,10637),(13117,10638),(13118,10639),(13119,10640),(13120,10641),(13121,10642),(13122,10643),(13123,10645),(13124,10646),(13125,10648),(13126,10649),(13127,10651),(13128,10652),(13129,10653),(13131,10655),(13132,10658),(13133,10659),(13134,10660),(13135,10661),(13136,10662),(13137,10663),(13138,10664),(13139,10665),(13140,10666),(13141,10667),(13142,10668),(13143,10669),(13144,10670),(13145,10671),(13146,10672),(13147,10673),(13148,10675),(13149,10676),(13150,10677),(13151,10678),(13152,10680),(13153,10681),(13154,10682),(13155,10683),(13157,10685),(13158,10686),(13159,10687),(13160,10688),(13161,10691),(13162,10692),(13163,10693),(13164,10694),(13165,10697),(13166,10698),(13167,10699),(13168,10700),(13169,10701),(13170,10702),(13171,10703),(13172,10704),(13173,10705),(13174,10706),(13175,10707),(13176,10708),(13177,10709),(13178,10711),(13179,10713),(13180,10714),(13181,10715),(13182,10716),(13183,10717),(13184,10718),(13185,10719),(13186,10720),(13187,10721),(13188,10723),(13189,10724),(13190,10726),(13191,10727),(13192,10729),(13193,10730),(13194,10731),(13195,10732),(13196,10734),(13197,10735),(13198,10736),(13199,10737),(13200,10738),(13201,10739),(13202,10740),(13203,10741),(13204,10742),(13205,10744),(13206,10745),(13207,10746),(13208,10747),(13209,10748),(13210,10749),(13211,10750),(13212,10751),(13213,10752),(13214,10753),(13215,10754),(13216,10755),(13217,10756),(13218,10757),(13219,10758),(13220,10759),(13221,10760),(13222,10761),(13223,10762),(13224,10763),(13225,10764),(13226,10765),(13227,10766),(13228,10767),(13229,10768),(13230,10769),(13231,10770),(13232,10771),(13233,10772),(13234,10773),(13235,10775),(13236,10776),(13237,10777),(13238,10778),(13239,10779),(13240,10781),(13241,10782),(13242,10783),(13243,10784),(13244,10785),(13245,10787),(13246,10788),(13247,10789),(13248,10790),(13249,10792),(13250,10793),(13251,10795),(13252,10796),(13253,10797),(13254,10798),(13255,10800),(13256,10802),(13257,10803),(13258,10805),(13259,10806),(13260,10808),(13261,10809),(13262,10810),(13263,10811),(13264,10813),(13265,10814),(13266,10815),(13267,10817),(13268,10818),(13269,10819),(13270,10820),(13271,10822),(13272,10823),(13273,10824),(13274,10826),(13275,10827),(13276,10828),(13277,10829),(13278,10831),(13279,10832),(13280,10833),(13281,10835),(13282,10836),(13283,10837),(13284,10838),(13285,10840),(13286,10841),(13287,10842),(13288,10844),(13289,10845),(13290,10846),(13291,10847),(13292,10849),(13293,10850),(13294,10851),(13295,10853),(13296,10854),(13297,10855),(13298,10856),(13299,10858),(13300,10859),(13301,10860),(13302,10862),(13303,10863),(13304,10864),(13305,10865),(13306,10867),(13307,10868),(13308,10869),(13309,10871),(13310,10872),(13311,10873),(13312,10874),(13313,10876),(13314,10877),(13315,10878),(13316,10880),(13317,10881),(13318,10883),(13319,10884),(13320,10885),(13321,10886),(13322,10888),(13323,10889),(13324,10890),(13325,10891),(13326,10892),(13327,10893),(13328,10894),(13329,10896),(13330,10897),(13331,10899),(13332,10900),(13333,10901),(13334,10902),(13335,10903),(13336,10904),(13337,10905),(13338,10906),(13339,10907),(13340,10908),(13341,10909),(13342,10910),(13343,10911),(13344,10912),(13345,10913),(13346,10914),(13347,10915),(13348,10916),(13349,10917),(13350,10918),(13351,10920),(13352,10921),(13353,10922),(13354,10923),(13355,10924),(13356,10925),(13357,10926),(13358,10927),(13359,10928),(13361,10930),(13362,10931),(13363,10933),(13364,10934),(13365,10936),(13366,10937),(13367,10940),(13368,10941),(13369,10942),(13370,10943),(13371,10944),(13372,10945),(13373,10946),(13374,10947),(13375,10948),(13376,10949),(13377,10951),(13378,10952),(13379,10953),(13380,10954),(13381,10955),(13382,10956),(13383,10957),(13384,10958),(13385,10960),(13386,10961),(13387,10962),(13388,10963),(13389,10964),(13390,10965),(13391,10966),(13392,10967),(13393,10969),(13394,10970),(13395,10971),(13396,10972),(13397,10973),(13398,10974),(13399,10976),(13400,10977),(13401,10978),(13402,10979),(13403,10980),(13404,10981),(13405,10982),(13406,10983),(13407,10984),(13408,10985),(13409,10986),(13410,10987),(13411,10988),(13412,10989),(13413,10991),(13414,10992),(13415,10993),(13416,10994),(13417,10995),(13418,10996),(13419,10997),(13420,10998),(13421,10999),(13422,11000),(13423,11001),(13424,11003),(13425,11004),(13426,11005),(13427,11006),(13428,11007),(13429,11008),(13430,11009),(13431,11010),(13432,11011),(13433,11012),(13434,11014),(13435,11015),(13436,11016),(13437,11018),(13438,11019),(13439,11021),(13440,11022),(13441,11023),(13442,11025),(13443,11026),(13444,11027),(13445,11028),(13446,11029),(13447,11030),(13448,11031),(13449,11032),(13450,11033),(13451,11034),(13452,11035),(13453,11036),(13454,11037),(13455,11038),(13456,11039),(13457,11040),(13458,11042),(13459,11043),(13460,11044),(13461,11045),(13462,11046),(13463,11047),(13464,11049),(13465,11050),(13466,11051),(13467,11052),(13468,11053),(13469,11054),(13470,11055),(13471,11056),(13472,11057),(13473,11059),(13474,11060),(13475,11061),(13476,11062),(13477,11063),(13478,11064),(13479,11065),(13480,11066),(13481,11067),(13482,11068),(13483,11069),(13484,11070),(13485,11071),(13486,11072),(13487,11073),(13488,11074),(13489,11075),(13490,11076),(13491,11077),(13492,11078),(13493,11079),(13494,11080),(13495,11081),(13496,11082),(13497,11083),(13498,11084),(13499,11085),(13500,11086),(13501,11087),(13502,11088),(13503,11089),(13504,11090),(13505,11091),(13506,11092),(13507,11093),(13508,11094),(13509,11095),(13510,11096),(13511,11097),(13512,11098),(13513,11099),(13514,11100),(13515,11102),(13516,11103),(13517,11104),(13518,11105),(13519,11106),(13520,11107),(13521,11109),(13522,11110),(13523,11111),(13524,11112),(13525,11113),(13526,11114),(13527,11115),(13528,11116),(13529,11117),(13530,11118),(13531,11120),(13532,11121),(13533,11122),(13534,11123),(13535,11124),(13536,11126),(13537,11128),(13538,11129),(13539,11130),(13540,11131),(13541,11132),(13542,11133),(13543,11135),(13544,11136),(13545,11137),(13546,11138),(13547,11139),(13548,11140),(13549,11141),(13550,11142),(13551,11143),(13552,11144),(13553,11145),(13554,11146),(13555,11147),(13556,11148),(13557,11149),(13558,11150),(13559,11151),(13560,11152),(13561,11153),(13562,11154),(13563,11155),(13564,11156),(13565,11157),(13566,11158),(13567,11159),(13568,11160),(13569,11161),(13570,11162),(13571,11163),(13572,11164),(13573,11165),(13574,11166),(13575,11167),(13576,11168),(13577,11169),(13578,11170),(13579,11171),(13580,11172),(13581,11173),(13582,11174),(13583,11175),(13584,11176),(13585,11177),(13586,11178),(13587,11179),(13588,11180),(13589,11181),(13590,11182),(13591,11183),(13592,11184),(13593,11185),(13594,11186),(13595,11187),(13596,11188),(13598,11190),(13599,11191),(13601,11198),(13603,11199),(13605,11200),(13606,11201),(13607,11202),(13610,11203),(13611,11204),(13612,11205),(13613,11206),(13614,11207),(13617,11209),(13618,11211),(13620,11214),(13621,11215),(13623,11216),(13625,11217),(13627,11220),(13628,11221),(13629,11222),(13631,11223),(13632,11224),(13633,11225),(13634,11226),(13637,11227),(13638,11228),(13639,11229),(13641,11230),(13643,11231),(13644,11232),(13645,11233),(13646,11234),(13649,11235),(13650,11237),(13652,11240),(13653,11242),(13655,11245),(13656,11246),(13657,11247),(13658,11248),(13659,11249),(13662,11250),(13663,11251),(13665,11255),(13667,11256),(13668,11257),(13671,11258),(13672,11259),(13673,11260),(13674,11261),(13677,11263),(13679,11265),(13680,11267),(13681,11268),(13682,11269),(13683,11270),(13684,11271),(13685,11272),(13686,11273),(13687,11274),(13688,11275),(13689,11276),(13690,11278),(13691,11281),(13695,11284),(13696,11285),(13697,11286),(13698,11287),(13699,11288),(13700,11289),(13701,11290),(13702,11291),(13703,11292),(13704,11293),(13705,11294),(13706,11295),(13707,11296),(13708,11297),(13709,11298),(13710,11299),(13711,11300),(13712,11301),(13713,11302),(13714,11303),(13715,11304),(13716,11305),(13717,11306),(13718,11307),(13719,11308),(13720,11309),(13721,11310),(13722,11311),(13723,11312),(13724,11313),(13725,11314),(13726,11315),(13727,11316),(13728,11317),(13729,11318),(13730,11319),(13731,11320),(13732,11321),(13733,11322),(13734,11324),(13735,11325),(13736,11326),(13737,11327),(13738,11328),(13739,11329),(13740,11330),(13741,11332),(13743,11333),(13745,11334),(13747,11335),(13750,11336),(13753,11337),(13757,11338),(13759,11339),(13761,11340),(13763,11342),(13764,11343),(13767,11344),(13768,11345),(13769,11346),(13770,11347),(13771,11348),(13772,11349),(13773,11351),(13775,11352),(13777,11353),(13779,11354),(13781,11355),(13783,11356),(13785,11357),(13787,11358),(13789,11359),(13790,11360),(13791,11361),(13792,11363),(13793,11364),(13794,11366),(13795,11367),(13796,11369),(13798,11370),(13800,11371),(13802,11372),(13804,11373),(13806,11374),(13808,11375),(13810,11376),(13812,11377),(13814,11378),(13816,11379),(13818,11380),(13820,11381),(13822,11382),(13824,11383),(13826,11384),(13828,11385),(13830,11386),(13832,11387),(13834,11388),(13835,11389),(13836,11391),(13838,11392),(13840,11393),(13842,11394),(13843,11395),(13844,11397),(13845,11398),(13846,11399),(13848,11400),(13849,11402),(13851,11403),(13853,11404),(13855,11405),(13857,11406),(13859,11407),(13861,11408),(13862,11409),(13863,11411),(13865,11412),(13867,11413),(13869,11414),(13870,11415),(13872,11416),(13873,11418),(13875,11421),(13877,11422),(13878,11423),(13879,11424),(13880,11425),(13881,11426),(13882,11427),(13883,11428),(13884,11429),(13885,11430),(13886,11431),(13887,11432),(13888,11433),(13889,11434),(13890,11436),(13891,11437),(13892,11438),(13893,11439),(13894,11440),(13895,11441),(13896,11442),(13897,11443),(13898,11444),(13899,11445),(13900,11446),(13901,11447),(13902,11448),(13904,11449),(13905,11451),(13906,11452),(13907,11455),(13908,11456),(13909,11457),(13910,11458),(13911,11459),(13912,11460),(13913,11461),(13914,11462),(13915,11463),(13916,11464),(13917,11465),(13918,11466),(13919,11467),(13920,11468),(13921,11469),(13922,11470),(13923,11471),(13924,11472),(13925,11473),(13926,11474),(13927,11475),(13928,11476),(13929,11477),(13930,11478),(13931,11479),(13932,11480),(13933,11481),(13934,11482),(13935,11483),(13936,11484),(13937,11485),(13938,11486),(13940,11487),(13941,11488),(13942,11489),(13943,11490),(13944,11491),(13945,11492),(13946,11493),(13947,11494),(13953,11495),(13955,11496),(13956,11497),(13957,11498),(13958,11499),(13959,11500),(13960,11501),(13962,11502),(13966,11503),(13969,11504),(13973,11505),(13974,11506),(13978,11507),(13979,11509),(13980,11510),(13981,11511),(13983,11512),(13985,11513),(13988,11514),(13989,11515),(13990,11518),(13991,11519),(13992,11520),(13993,11521),(13994,11522),(13995,11523),(13996,11524),(13997,11525),(13998,11526),(13999,11527),(14000,11528),(14001,11529),(14003,11530),(14004,11531),(14005,11532),(14006,11533),(14007,11534),(14008,11535),(14009,11536),(14010,11537),(14011,11538),(14012,11539),(14013,11540),(14014,11541),(14015,11542),(14016,11543),(14017,11544),(14018,11545),(14019,11546),(14020,11547),(14021,11548),(14022,11549),(14023,11550),(14024,11551),(14025,11552),(14026,11553),(14028,11554),(14029,11555),(14031,11556),(14032,11557),(14033,11558),(14034,11559),(14035,11560),(14036,11561),(14037,11562),(14038,11563),(14039,11564),(14040,11565),(14041,11566),(14042,11567),(14043,11568),(14046,11569),(14047,11570),(14049,11571),(14050,11572),(14051,11573),(14052,11574),(14053,11575),(14054,11576),(14055,11577),(14056,11578),(14057,11579),(14058,11580),(14059,11581),(14060,11582),(14061,11583),(14062,11584),(14063,11585),(14064,11586),(14065,11587),(14066,11588),(14067,11589),(14068,11590),(14069,11591),(14070,11592),(14071,11593),(14072,11594),(14073,11595),(14074,11596),(14075,11597),(14076,11598),(14077,11599),(14078,11600),(14079,11601),(14080,11602),(14081,11603),(14082,11604),(14083,11605),(14084,11606),(14085,11607),(14086,11608),(14087,11609),(14088,11610),(14089,11611),(14090,11612),(14091,11613),(14092,11614),(14093,11615),(14094,11616),(14095,11617),(14096,11618),(14097,11619),(14098,11620),(14099,11621),(14100,11622),(14101,11623),(14102,11624),(14103,11625),(14104,11626),(14105,11627),(14106,11628),(14107,11629),(14108,11630),(14109,11631),(14110,11632),(14111,11633),(14112,11634),(14113,11635),(14114,11636),(14115,11637),(14116,11638),(14117,11639),(14118,11640),(14119,11641),(14120,11642),(14121,11643),(14122,11644),(14123,11645),(14124,11646),(14125,11647),(14126,11648),(14127,11649),(14128,11650),(14129,11651),(14130,11652),(14131,11653),(14132,11654),(14133,11655),(14134,11656),(14135,11657),(14136,11658),(14137,11659),(14138,11660),(14139,11661),(14140,11662),(14141,11663),(14142,11664),(14143,11665),(14144,11666),(14145,11667),(14146,11668),(14147,11669),(14148,11670),(14149,11671),(14150,11672),(14151,11675),(14152,11676),(14153,11677),(14154,11678),(14155,11680),(14156,11681),(14157,11682),(14158,11683),(14159,11684),(14160,11685),(14161,11686),(14162,11687),(14163,11688),(14166,11689),(14167,11690),(14168,11691),(14169,11692),(14172,11693),(14173,11694),(14174,11695),(14175,11696),(14176,11697),(14177,11698),(14178,11699),(14179,11700),(14180,11701),(14181,11702),(14182,11703),(14183,11704),(14184,11705),(14185,11706),(14186,11707),(14187,11708),(14188,11709),(14189,11710),(14190,11711),(14191,11712),(14192,11713),(14193,11714),(14194,11715),(14195,11716),(14196,11718),(14197,11719),(14198,11720),(14199,11722),(14200,11723),(14201,11724),(14202,11726),(14204,11728),(14205,11729),(14206,11731),(14207,11732),(14208,11733),(14209,11734),(14210,11735),(14211,11736),(14212,11737),(14213,11738),(14214,11739),(14215,11741),(14216,11742),(14217,11743),(14218,11745),(14219,11746),(14220,11747),(14221,11748),(14222,11750),(14223,11751),(14225,11752),(14226,11753),(14227,11754),(14228,11755),(14229,11756),(14231,11757),(14232,11758),(14234,11760),(14235,11761),(14236,11762),(14237,11763),(14238,11764),(14239,11765),(14241,11766),(14243,11767),(14244,11768),(14245,11769),(14246,11771),(14247,11772),(14248,11773),(14249,11774),(14250,11776),(14251,11777),(14252,11778),(14253,11779),(14254,11780),(14255,11781),(14256,11782),(14257,11783),(14259,11786),(14260,11787),(14261,11789),(14262,11790),(14264,11793),(14265,11794),(14267,11797),(14268,11799),(14269,11802),(14270,11803),(14271,11804),(14272,11805),(14273,11806),(14274,11808),(14275,11812),(14276,11813),(14277,11814),(14278,11815),(14280,11816),(14281,11817),(14282,11818),(14283,11819),(14285,11820),(14286,11821),(14287,11822),(14288,11823),(14290,11824),(14294,11826),(14297,11827),(14300,11828),(14302,11833),(14303,11834),(14304,11835),(14305,11836),(14306,11837),(14307,11838),(14308,11840),(14309,11841),(14310,11842),(14312,11843),(14315,11844),(14316,11846),(14318,11848),(14319,11849),(14320,11850),(14322,11851),(14325,11852),(14326,11855),(14327,11856),(14328,11857),(14329,11858),(14330,11861),(14331,11862),(14332,11863),(14333,11864),(14334,11865),(14335,11866),(14336,11867),(14337,11868),(14338,11869),(14339,11870),(14340,11871),(14341,11872),(14342,11873),(14343,11874),(14344,11875),(14350,11877),(14351,11878),(14352,11879),(14354,11881),(14355,11882),(14356,11883),(14357,11884),(14358,11885),(14359,11887),(14361,11888),(14362,11889),(14363,11890),(14364,11891),(14365,11893),(14366,11894),(14367,11896),(14368,11897),(14369,11898),(14370,11901),(14371,11902),(14372,11903),(14373,11904),(14374,11905),(14375,11906),(14376,11907),(14377,11908),(14378,11910),(14379,11913),(14380,11914),(14381,11915),(14382,11916),(14383,11917),(14386,11918),(14387,11920),(14388,11921),(14389,11922),(14390,11923),(14391,11927),(14392,11928),(14393,11929),(14394,11930),(14395,11931),(14396,11932),(14398,11934),(14399,11935),(14400,11937),(14401,11938),(14402,11939),(14403,11940),(14404,11941),(14405,11942),(14406,11943),(14407,11944),(14408,11945),(14409,11946),(14411,11947),(14414,11948),(14415,11950),(14416,11952),(14417,11953),(14418,11954),(14419,11955),(14421,11956),(14424,11957),(14425,11959),(14426,11961),(14427,11962),(14429,11964),(14430,11965),(14431,11966),(14433,11967),(14435,11969),(14436,11970),(14439,11971),(14440,11973),(14441,11974),(14444,11975),(14445,11976),(14448,11977),(14449,11978),(14451,11982),(14452,11983),(14453,11984),(14454,11985),(14455,11986),(14457,11987),(14458,11988),(14459,11990),(14460,11993),(14461,11994),(14462,11995),(14463,11996),(14464,11997),(14465,11998),(14466,11999),(14468,12000),(14471,12001),(14472,12003),(14473,12005),(14474,12006),(14475,12007),(14476,12008),(14478,12009),(14481,12010),(14482,12012),(14483,12014),(14484,12017),(14485,12018),(14486,12019),(14488,12020),(14489,12024),(14492,12025),(14499,12026),(14503,12027),(14512,12028),(14517,12029),(14521,12030),(14529,12031),(14540,12032),(14553,12033),(14555,12034),(14563,12035),(14566,12036),(14572,12037),(14576,12038),(14577,12039),(14582,12040),(14586,12041),(14592,12042),(14597,12043),(14601,12044),(14615,12045),(14617,12046),(14622,12047),(14624,12048),(14628,12049),(14635,12050),(14640,12051),(14646,12052),(14648,12053)]
if __name__ == '__main__':
    _run_main(main, 2)
