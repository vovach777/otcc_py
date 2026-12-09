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
n_td = 0
td_cap = 0
last_td_ptr = 0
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
    nb = _cast(_malloc(new_cap * 4, 350), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 352)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 361), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 363)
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
    if_raw = _cast(_malloc(rcap * 4, 1693), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1744), _I32)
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
    _free(if_raw, 1765)
    _free(if_exp_buf, 1766)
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
                fname = _cast(_malloc(256, 1904), 'B')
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
                pbuf = _cast(_malloc(512, 1941), 'B')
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
                _free(pbuf, 1972)
                _free(fname, 1973)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 1982), _I32)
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
                _free(hbuf, 2008)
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
    global td_name, td_bt, td_ptr, n_td, td_cap
    if n_td >= td_cap:
        td_cap = td_cap * 2
        td_name = grow_i32(td_name, n_td, td_cap)
        td_bt = grow_i32(td_bt, n_td, td_cap)
        td_ptr = grow_i32(td_ptr, n_td, td_cap)
    td_name[n_td if n_td >= 0 else _neg(td_name, n_td)] = name_off
    td_bt[n_td if n_td >= 0 else _neg(td_bt, n_td)] = bt
    td_ptr[n_td if n_td >= 0 else _neg(td_ptr, n_td)] = ptr
    n_td += 1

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
    global expr_is_ptr, expr_bt, expr_is_const, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
    expr_dirty = 0
    expr_dmul = 0
    set_expr_bt_rng(ebt)
    expr_is_var = 0
    return s

def e_mem_aug(arr_off, arr_var, idx_off, idx_var, idx_nn, ebt, op, rhs, rbt, rprec):
    global inl_uid, expr_is_ptr, expr_bt, expr_is_const, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
    expr_dirty = 0
    expr_dmul = 0
    set_expr_bt_rng(ebt)
    expr_is_var = 0
    return s

def parse_base_type():
    global last_decl_stat, last_td_ptr, err_count
    last_decl_stat = 0
    last_td_ptr = 0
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
    global loc_name, loc_ptr, loc_bt, loc_arr, loc_parr, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, n_loc, loc_cap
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
    floc = _cast(_malloc(floc_cap * 4, 3483), _I32)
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
            if 1 if (1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and (0 if saw_static else 1) else 0) and paren_d == 0 else 0:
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
            if 1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and paren_d == 0 else 0:
                if 1 if k + 1 >= k_end or (1 if ft_tok[k + 1] != 41 and ft_tok[k + 1] != 40 else 0) else 0:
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
    _free(floc, 3628)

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
    nm = _cast(_malloc(cap * 4, 3681), _I32)
    hnext = _cast(_malloc(cap * 4, 3682), _I32)
    nn_seen = _cast(_malloc(cap * 4, 3683), _I32)
    cok = _cast(_malloc(cap * 4, 3684), _I32)
    ssa_seen = _cast(_malloc(cap * 4, 3685), _I32)
    wcnt = _cast(_malloc(cap * 4, 3686), _I32)
    wpos = _cast(_malloc(cap * 4, 3687), _I32)
    wstmt = _cast(_malloc(cap * 4, 3688), _I32)
    fpos = _cast(_malloc(cap * 4, 3689), _I32)
    bad = _cast(_malloc(cap * 4, 3690), _I32)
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
    _free(nm, 3893)
    _free(hnext, 3893)
    _free(nn_seen, 3893)
    _free(cok, 3893)
    _free(ssa_seen, 3894)
    _free(wcnt, 3894)
    _free(wpos, 3894)
    _free(wstmt, 3894)
    _free(fpos, 3894)
    _free(bad, 3894)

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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, inl_sp, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, n_eu_calls, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, cg_from, cg_to, n_cg, cg_cap
    if tok == 1:
        cur = epos
        if tok_num_str >= 0:
            epool(tok_num_str)
        else:
            e_int(tok_num)
        eend()
        ip = 0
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
            idx_nn = expr_nonneg
            idx_prec = expr_prec
            expect(93)
            base = cur
            base_p = ip
            base_prec = iprec
            sub = idx
            ix_nn = idx_nn
            if 1 if ip == 0 and idx_p != 0 else 0:
                base = idx
                base_p = idx_p
                base_prec = idx_prec
                sub = cur
                ix_nn = inn
            if 1 if tok == 28 or tok == 29 else 0:
                is_inc = tok == 28
                next_tok()
                ebt = base_p if (1 if base_p != 0 and base_p != 7 else 0) else 1
                return e_mem_inc(base, sub, ebt, is_inc, 0)
            nxt = epos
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
            cur = nxt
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
        expr_is_ptr = ip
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
        _L1_cur = epos
        e_py_string()
        eend()
        _L2_ip = 2
        _L3_ibt = 2
        _L4_isz = str_len + 1
        _L5_iprec = 100
        _L6_inn = 0
        _L7_ihr = 0
        _L8_ilo = 0
        _L9_ihi = 0
        next_tok()
        while tok == 91:
            next_tok()
            _L10_idx = parse_expr()
            _L10_idx = e_mat_cur(_L10_idx)
            _L11_idx_nn = expr_nonneg
            expect(93)
            _L12_nxt = epos
            if 1 if (0 if opt_no_asan else 1) and (0 if _L11_idx_nn else 1) else 0:
                e_s4(95, 114, 100, 40)
                ecopy(_L1_cur)
                ech(44)
                ech(32)
                ecopy(_L10_idx)
                ech(41)
            else:
                ecopy_p(_L1_cur, _L5_iprec, 100)
                ech(91)
                ecopy(_L10_idx)
                ech(93)
            eend()
            _L1_cur = _L12_nxt
            _L5_iprec = 100
            _L3_ibt = bt_promote(_L2_ip) if _L2_ip > 0 else 1
            _L4_isz = bt_size(_L2_ip) if _L2_ip > 0 else 4
            if 1 if _L2_ip > 0 and bt_has_safe_rng(_L2_ip) else 0:
                _L7_ihr = 1
                _L8_ilo = bt_rng_lo(_L2_ip)
                _L9_ihi = bt_rng_hi(_L2_ip)
            else:
                _L7_ihr = 0
                _L8_ilo = 0
                _L9_ihi = 0
            _L6_inn = 1 if (1 if _L2_ip > 0 and bt_is_uns(_L2_ip) else 0) else 0
            _L2_ip = 0
        expr_is_ptr = _L2_ip
        expr_bt = _L3_ibt
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        expr_has_rng = _L7_ihr
        expr_lo = _L8_ilo
        expr_hi = _L9_ihi
        expr_sz = _L4_isz
        expr_prec = _L5_iprec
        expr_nonneg = _L6_inn
        expr_is_var = 0
        return _L1_cur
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
                    _L13_is_inc = tok == 28
                    next_tok()
                    return e_mem_inc(p_e, -1, p_bt, _L13_is_inc, 0)
            tok_restore(sp_t)
            epos = sp_e
        _L14_cur = parse_expr()
        _L15_ip = expr_is_ptr
        _L16_ibt = expr_bt
        _L17_ic = expr_is_const
        _L18_icv = expr_cval
        _L19_ihr = expr_has_rng
        _L20_ilo = expr_lo
        _L21_ihi = expr_hi
        idir = expr_dirty
        idm = expr_dmul
        _L22_isz = expr_sz
        _L23_iprec = expr_prec
        _L24_inn = expr_nonneg
        ivar = expr_is_var
        expect(41)
        while tok == 91:
            next_tok()
            _L25_idx = parse_expr()
            _L25_idx = e_mat_cur(_L25_idx)
            _L26_idx_p = expr_is_ptr
            _L27_idx_nn = expr_nonneg
            _L28_idx_prec = expr_prec
            expect(93)
            _L29_base = _L14_cur
            _L30_base_p = _L15_ip
            _L31_base_prec = _L23_iprec
            _L32_sub = _L25_idx
            _L33_ix_nn = _L27_idx_nn
            if 1 if _L15_ip == 0 and _L26_idx_p != 0 else 0:
                _L29_base = _L25_idx
                _L30_base_p = _L26_idx_p
                _L31_base_prec = _L28_idx_prec
                _L32_sub = _L14_cur
                _L33_ix_nn = _L24_inn
            _L34_nxt = epos
            if 1 if (0 if opt_no_asan else 1) and (0 if _L33_ix_nn else 1) else 0:
                e_s4(95, 114, 100, 40)
                ecopy(_L29_base)
                ech(44)
                ech(32)
                ecopy(_L32_sub)
                ech(41)
            else:
                ecopy_p(_L29_base, _L31_base_prec, 100)
                ech(91)
                ecopy(_L32_sub)
                ech(93)
            eend()
            _L14_cur = _L34_nxt
            _L23_iprec = 100
            _L22_isz = bt_size(_L30_base_p) if (1 if _L30_base_p > 0 and _L30_base_p != 7 else 0) else 4
            _L16_ibt = bt_promote(_L30_base_p) if (1 if _L30_base_p > 0 and _L30_base_p != 7 else 0) else 1
            _L17_ic = 0
            idir = 0
            idm = 0
            if 1 if (1 if _L30_base_p > 0 and _L30_base_p != 7 else 0) and bt_has_safe_rng(_L30_base_p) else 0:
                _L19_ihr = 1
                _L20_ilo = bt_rng_lo(_L30_base_p)
                _L21_ihi = bt_rng_hi(_L30_base_p)
            else:
                _L19_ihr = 0
                _L20_ilo = 0
                _L21_ihi = 0
            _L24_inn = 1 if (1 if (1 if _L30_base_p > 0 and _L30_base_p != 7 else 0) and bt_is_uns(_L30_base_p) else 0) else 0
            ivar = 0
            _L15_ip = 0
        expr_is_ptr = _L15_ip
        expr_bt = _L16_ibt
        expr_is_const = _L17_ic
        expr_cval = _L18_icv
        expr_has_rng = _L19_ihr
        expr_lo = _L20_ilo
        expr_hi = _L21_ihi
        expr_dirty = idir
        expr_dmul = idm
        expr_sz = _L22_isz
        expr_prec = _L23_iprec
        expr_nonneg = _L24_inn
        expr_is_var = ivar
        return _L14_cur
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
                bind_names = _cast(_malloc(32 * 4, 4369), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 4370), _I32)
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
                        _L35_tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        bind_names[nbind] = _L35_tname
                        bind_exprs[nbind] = ae
                        nbind += 1
                        sub_ebuf[sub_len if sub_len >= 0 else _neg(sub_ebuf, sub_len)] = _L35_tname
                        sub_prec[sub_len if sub_len >= 0 else _neg(sub_prec, sub_len)] = 100
                        sub_c[sub_len if sub_len >= 0 else _neg(sub_c, sub_len)] = 0
                        sub_cv[sub_len if sub_len >= 0 else _neg(sub_cv, sub_len)] = 0
                    sub_bt[sub_len if sub_len >= 0 else _neg(sub_bt, sub_len)] = 1 if pp else pb
                    sub_ptr[sub_len if sub_len >= 0 else _neg(sub_ptr, sub_len)] = pp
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
                _free(bind_names, 4520)
                _free(bind_exprs, 4520)
                ca_sp = abase
                expr_is_ptr = rptr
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
            _L36_s = epos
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
            return _L36_s
        if 1 if tok == 28 or tok == 29 else 0:
            _L37_is_inc = tok == 28
            eu_note_mod(name)
            next_tok()
            vpk = is_sym_ptr(name)
            vbt = get_sym_bt(name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            do_t = 1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) else 0
            _L38_s = epos
            if is_loc_esc(name):
                na = epos
                e_py_ident(name)
                eend()
                return e_mem_inc(na, -1, vbt, _L37_is_inc, 0)
            elif vpk != 0:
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
                if _L37_is_inc:
                    e_s4(44, 32, 49, 41)
                else:
                    ech(44)
                    ech(32)
                    ech(45)
                    ech(49)
                    ech(41)
                e_s6(41, 41, 91, 48, 93, 0)
            elif vu:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                ech(40)
                e_py_ident(name)
                if _L37_is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                e_s4(41, 32, 38, 32)
                e_mask(vn)
                ech(41)
                if _L37_is_inc:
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
                if _L37_is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                if vn != 32:
                    ech(44)
                    ech(32)
                    e_int(vn)
                ech(41)
                ech(41)
                if _L37_is_inc:
                    e_s6(32, 45, 32, 49, 41, 0)
                else:
                    e_s6(32, 43, 32, 49, 41, 0)
            else:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                e_py_ident(name)
                if _L37_is_inc:
                    e_s6(32, 43, 32, 49, 41, 32)
                else:
                    e_s6(32, 45, 32, 49, 41, 32)
                if _L37_is_inc:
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
            expr_dirty = 0
            expr_dmul = 0
            if vpk == 0:
                set_expr_bt_rng(vbt)
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
            expr_is_var = 0
            return _L38_s
        if tok == 91:
            apk = is_sym_ptr(name)
            aparr = is_sym_parr(name)
            _L39_cur = -1
            if inl_sp > 0:
                sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
                snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
                si = 0
                while si < snp:
                    if sub_name[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_name, _i0)] == name:
                        sk = sb + si
                        apk = sub_ptr[sk if sk >= 0 else _neg(sub_ptr, sk)]
                        aparr = 0
                        if sub_first[sk if sk >= 0 else _neg(sub_first, sk)] >= 0:
                            _L39_cur = sub_first[sk if sk >= 0 else _neg(sub_first, sk)]
                            sub_first[sk if sk >= 0 else _neg(sub_first, sk)] = -1
                        else:
                            _L39_cur = sub_ebuf[sk if sk >= 0 else _neg(sub_ebuf, sk)]
                        break
                    si += 1
            if _L39_cur < 0:
                _L39_cur = epos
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
                _L40_idx = parse_expr()
                _L40_idx = e_mat_cur(_L40_idx)
                _L41_idx_p = expr_is_ptr
                _L42_idx_nn = expr_nonneg
                idx_var = expr_is_var
                _L43_idx_prec = expr_prec
                expect(93)
                depth += 1
                _L44_base = _L39_cur
                _L45_sub = _L40_idx
                _L46_ix_nn = _L42_idx_nn
                sub_var = idx_var
                _L47_base_prec = 100
                if 1 if (1 if depth == 1 and apk == 0 else 0) and _L41_idx_p != 0 else 0:
                    _L44_base = _L40_idx
                    _L47_base_prec = _L43_idx_prec
                    _L45_sub = _L39_cur
                    _L46_ix_nn = 0
                    sub_var = 0 if is_loc_esc(name) else 1
                    apk = _L41_idx_p
                if 1 if tok == 28 or tok == 29 else 0:
                    _L48_is_inc = tok == 28
                    next_tok()
                    _L49_ebt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
                    return e_mem_inc(_L44_base, _L45_sub, _L49_ebt, _L48_is_inc, 0)
                _L50_nxt = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if _L46_ix_nn else 1) else 0:
                    if 1 if (1 if depth == 1 and (0 if opt_no_inline else 1) else 0) and _L47_base_prec == 100 else 0:
                        ecopy(_L44_base)
                        ech(91)
                        if sub_var:
                            ecopy(_L45_sub)
                            e_s6(32, 105, 102, 32, 0, 0)
                            ecopy(_L45_sub)
                            e_s6(32, 62, 61, 32, 48, 32)
                            e_s6(101, 108, 115, 101, 32, 95)
                            e_s4(110, 101, 103, 40)
                            ecopy(_L44_base)
                            ech(44)
                            ech(32)
                            ecopy(_L45_sub)
                            ech(41)
                        else:
                            e_s6(95, 105, 48, 32, 105, 102)
                            e_s6(32, 40, 95, 105, 48, 32)
                            e_s4(58, 61, 32, 0)
                            ecopy(_L45_sub)
                            e_s6(41, 32, 62, 61, 32, 48)
                            e_s6(32, 101, 108, 115, 101, 32)
                            e_s6(95, 110, 101, 103, 40, 0)
                            ecopy(_L44_base)
                            e_s6(44, 32, 95, 105, 48, 41)
                        ech(93)
                    else:
                        e_s4(95, 114, 100, 40)
                        ecopy(_L44_base)
                        ech(44)
                        ech(32)
                        ecopy(_L45_sub)
                        ech(41)
                else:
                    ecopy_p(_L44_base, _L47_base_prec, 100)
                    ech(91)
                    ecopy(_L45_sub)
                    ech(93)
                eend()
                _L39_cur = _L50_nxt
            if 1 if depth == 1 and aparr != 0 else 0:
                expr_is_ptr = aparr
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
                return _L39_cur
            expr_is_ptr = 0
            if 1 if (1 if depth == 2 and aparr != 0 else 0) and aparr != 7 else 0:
                expr_bt = aparr
            else:
                expr_bt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
            expr_sz = bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            set_expr_bt_rng(expr_bt)
            expr_is_var = 0
            return _L39_cur
        if inl_sp > 0:
            _L51_sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
            _L52_snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
            _L53_si = 0
            while _L53_si < _L52_snp:
                if sub_name[_i0 if (_i0 := _L51_sb + _L53_si) >= 0 else _neg(sub_name, _i0)] == name:
                    _L54_k = _L51_sb + _L53_si
                    expr_is_ptr = sub_ptr[_L54_k if _L54_k >= 0 else _neg(sub_ptr, _L54_k)]
                    expr_bt = sub_bt[_L54_k if _L54_k >= 0 else _neg(sub_bt, _L54_k)]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = sub_prec[_L54_k if _L54_k >= 0 else _neg(sub_prec, _L54_k)]
                    expr_nonneg = sub_nn[_L54_k if _L54_k >= 0 else _neg(sub_nn, _L54_k)]
                    expr_is_const = sub_c[_L54_k if _L54_k >= 0 else _neg(sub_c, _L54_k)]
                    expr_cval = sub_cv[_L54_k if _L54_k >= 0 else _neg(sub_cv, _L54_k)]
                    expr_has_rng = sub_hr[_L54_k if _L54_k >= 0 else _neg(sub_hr, _L54_k)]
                    expr_lo = sub_rlo[_L54_k if _L54_k >= 0 else _neg(sub_rlo, _L54_k)]
                    expr_hi = sub_rhi[_L54_k if _L54_k >= 0 else _neg(sub_rhi, _L54_k)]
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_is_var = 0
                    if sub_first[_L54_k if _L54_k >= 0 else _neg(sub_first, _L54_k)] >= 0:
                        _L55_fe = sub_first[_L54_k if _L54_k >= 0 else _neg(sub_first, _L54_k)]
                        sub_first[_L54_k if _L54_k >= 0 else _neg(sub_first, _L54_k)] = -1
                        return _L55_fe
                    return sub_ebuf[_L54_k if _L54_k >= 0 else _neg(sub_ebuf, _L54_k)]
                _L53_si += 1
        eu_note_read(name)
        _L56_s = epos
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
        return _L56_s
    err_loc()
    _fprintf(stderr, "unexpected ")
    err_tok_name(tok)
    _fprintf(stderr, " in expression\n")
    _exit(1)
    return 0

def parse_unary():
    global src_pos, src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, err_count, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, in_sizeof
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
                is_p = 1 if last_td_ptr != 0 else 0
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
                next_tok()
                idx = parse_expr()
                idx = e_mat_cur(idx)
                expect(93)
                _L7_s = epos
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
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_sz = 8
                expr_prec = 100
                return _L7_s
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
            _L9_a = parse_unary()
            expr_sz = 8
            expr_bt = 1
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
            return _L9_a
        err_loc()
        _fprintf(stderr, "unsupported operand to unary '&'\n")
        _exit(1)
    if tok == 45:
        next_tok()
        _L10_a = parse_unary()
        _L11_abt = bt_promote(expr_bt)
        au = bt_is_uns(_L11_abt)
        an = bt_bits(_L11_abt)
        _L12_aprec = expr_prec
        _L13_ac = expr_is_const
        _L14_acv = expr_cval
        _L15_ahr = expr_has_rng
        _L16_alo = expr_lo
        _L17_ahi = expr_hi
        adm = expr_dmul
        _L18_s = epos
        if au:
            ech(45)
            ecopy_p(_L10_a, _L12_aprec, 13)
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
                ecopy_p(_L10_a, _L12_aprec, 13)
                ech(41)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
                ech(45)
                ecopy_p(_L10_a, _L12_aprec, 13)
                ech(44)
                ech(32)
                e_int(an)
                ech(41)
            expr_prec = 100
            expr_dirty = 0
            expr_dmul = 0
            if 1 if _L15_ahr and _L16_alo > -1073741824 else 0:
                expr_has_rng = 1
                expr_lo = -_L17_ahi
                expr_hi = -_L16_alo
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
        else:
            ech(45)
            ecopy_p(_L10_a, _L12_aprec, 13)
            expr_prec = 13
            expr_dirty = 0
            expr_dmul = 0
            if 1 if _L15_ahr and _L16_alo > -1073741824 else 0:
                expr_has_rng = 1
                expr_lo = -_L17_ahi
                expr_hi = -_L16_alo
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
        eend()
        expr_is_ptr = 0
        expr_bt = _L11_abt
        expr_sz = bt_size(_L11_abt)
        expr_nonneg = 1 if (1 if au or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) else 0
        expr_is_const = 1 if (1 if (0 if au else 1) and _L13_ac else 0) else 0
        expr_cval = -_L14_acv
        expr_is_var = 0
        return _L18_s
    if tok == 43:
        next_tok()
        _L19_a = parse_unary()
        expr_bt = bt_promote(expr_bt)
        expr_sz = bt_size(expr_bt)
        return _L19_a
    if tok == 33:
        next_tok()
        _L20_a = parse_unary()
        _L20_a = e_mat_cur(_L20_a)
        _L21_aprec = expr_prec
        _L22_s = epos
        e_s6(48, 32, 105, 102, 32, 0)
        ecopy_p(_L20_a, _L21_aprec, 2)
        e_s6(32, 101, 108, 115, 101, 32)
        ech(49)
        eend()
        expr_is_ptr = 0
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
        return _L22_s
    if tok == 126:
        next_tok()
        _L23_a = parse_unary()
        _L24_abt = bt_promote(expr_bt)
        _L25_au = bt_is_uns(_L24_abt)
        _L26_aprec = expr_prec
        _L27_adm = expr_dmul
        _L28_s = epos
        ech(126)
        ecopy_p(_L23_a, _L26_aprec, 13)
        expr_prec = 13
        eend()
        expr_is_ptr = 0
        expr_bt = _L24_abt
        expr_sz = bt_size(_L24_abt)
        expr_nonneg = _L25_au
        expr_is_const = 0
        expr_dirty = 1 if _L25_au else 0
        expr_dmul = _L27_adm if _L25_au else 0
        expr_has_rng = 0
        expr_lo = 0
        expr_hi = 0
        expr_is_var = 0
        return _L28_s
    if tok == 42:
        next_tok()
        _L29_a = parse_unary()
        _L29_a = e_mat_cur(_L29_a)
        ap = expr_is_ptr
        _L30_aprec = expr_prec
        _L31_s = epos
        ecopy_p(_L29_a, _L30_aprec, 100)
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
        expr_dirty = 0
        expr_dmul = 0
        set_expr_bt_rng(expr_bt)
        expr_is_var = 0
        return _L31_s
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
                _L32_p_e = parse_unary()
                _L33_p_bt = expr_is_ptr
                expect(41)
                return e_mem_inc(_L32_p_e, -1, _L33_p_bt, is_inc, 1)
            if tok == 3:
                aname = tok_id
                next_tok()
                if tok == 91:
                    next_tok()
                    _L34_idx = parse_expr()
                    expect(93)
                    expect(41)
                    _L35_cur = epos
                    e_py_ident(aname)
                    eend()
                    return e_mem_inc(_L35_cur, _L34_idx, is_sym_ptr(aname), is_inc, 1)
            err_loc()
            _fprintf(stderr, "invalid lvalue for prefix ++/--\n")
            _exit(1)
        _L36_name = tok_id
        eu_note_mod(_L36_name)
        next_tok()
        if tok == 91:
            next_tok()
            _L37_idx = parse_expr()
            expect(93)
            apk = is_sym_ptr(_L36_name)
            _L38_cur = epos
            e_py_ident(_L36_name)
            eend()
            return e_mem_inc(_L38_cur, _L37_idx, apk, is_inc, 1)
        vpk = is_sym_ptr(_L36_name)
        vbt = get_sym_bt(_L36_name)
        vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
        vn = bt_bits(vbt)
        _L39_s = epos
        if is_loc_esc(_L36_name):
            na = epos
            e_py_ident(_L36_name)
            eend()
            return e_mem_inc(na, -1, vbt, is_inc, 1)
        elif vpk != 0:
            ech(40)
            e_py_ident(_L36_name)
            e_s4(32, 58, 61, 32)
            e_s6(95, 112, 97, 100, 100, 40)
            e_py_ident(_L36_name)
            if is_inc:
                e_s4(44, 32, 49, 41)
            else:
                ech(44)
                ech(32)
                ech(45)
                ech(49)
                ech(41)
            ech(41)
        elif vu:
            ech(40)
            e_py_ident(_L36_name)
            e_s4(32, 58, 61, 32)
            ech(40)
            e_py_ident(_L36_name)
            if is_inc:
                e_s4(32, 43, 32, 49)
            else:
                e_s4(32, 45, 32, 49)
            e_s4(41, 32, 38, 32)
            e_mask(vn)
            ech(41)
        elif 1 if opt_trap and vpk == 0 else 0:
            ech(40)
            e_py_ident(_L36_name)
            e_s4(32, 58, 61, 32)
            if vn == 32:
                e_s6(95, 99, 104, 107, 51, 50)
                ech(40)
            else:
                e_s6(95, 99, 104, 107, 115, 40)
            e_py_ident(_L36_name)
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
            e_py_ident(_L36_name)
            e_s4(32, 58, 61, 32)
            e_py_ident(_L36_name)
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
        expr_dirty = 0
        expr_dmul = 0
        if vpk == 0:
            set_expr_bt_rng(vbt)
        else:
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
        expr_is_var = 0
        return _L39_s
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_unary()
    lp = expr_is_ptr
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
    global inl_uid, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_mul()
    lp = expr_is_ptr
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
            s = epos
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
            _L1_s = epos
            e_s6(95, 112, 97, 100, 100, 40)
            ecopy(b)
            ech(44)
            ech(32)
            ecopy(a)
            ech(41)
            eend()
            a = _L1_s
            lp = rp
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
            _L2_s = epos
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
            e_s6(32, 48, 41, 41, 41, 91)
            ech(50)
            ech(93)
            eend()
            a = _L2_s
            lp = 0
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
            _L3_s = epos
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
            a = _L3_s
            lp = 0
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_add()
    lp = expr_is_ptr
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_shift()
    lp = expr_is_ptr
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_rel()
    lp = expr_is_ptr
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_eq()
    lp = expr_is_ptr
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitand()
    lp = expr_is_ptr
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitxor()
    lp = expr_is_ptr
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_bitor()
    lp = expr_is_ptr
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    a = parse_and()
    lp = expr_is_ptr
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    c = parse_or()
    lp = expr_is_ptr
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
    global epos, n_eu_mod, expr_is_ptr, expr_bt, expr_is_const, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
            bd = 1
            _L15_p += 1
            while 1 if _L15_p < _L16_pend and bd > 0 else 0:
                if tok_at(_L15_p) == 91:
                    bd += 1
                elif tok_at(_L15_p) == 93:
                    bd -= 1
                _L15_p += 1
            if 1 if _L15_p < _L16_pend and is_assign_op(tok_at(_L15_p)) else 0:
                next_tok()
                _L17_lhs = parse_expr()
                _L17_lhs = e_mat_cur(_L17_lhs)
                lp = expr_is_ptr
                lnn = expr_nonneg
                expect(41)
                expect(91)
                idx = parse_expr()
                idx = e_mat_cur(idx)
                idx_p = expr_is_ptr
                idx_nn = expr_nonneg
                expect(93)
                _L18_op = tok
                next_tok()
                _L19_rhs = parse_assign()
                _L20_rbt = expr_bt
                _L21_rprec = expr_prec
                _L22_rhr = expr_has_rng
                _L23_rlo = expr_lo
                _L24_rhi = expr_hi
                _L25_rdir = expr_dirty
                base_e = _L17_lhs
                _L26_bpk = lp
                sub_e = idx
                ix_nn = idx_nn
                if 1 if lp == 0 and idx_p != 0 else 0:
                    base_e = idx
                    _L26_bpk = idx_p
                    sub_e = _L17_lhs
                    ix_nn = lnn
                if _L18_op != 61:
                    _L19_rhs = e_mat(_L19_rhs, _L21_rprec, _L20_rbt, _L25_rdir)
                    _L21_rprec = expr_prec
                    return e_mem_aug(base_e, 0, sub_e, 0, ix_nn, _L26_bpk, _L18_op, _L19_rhs, _L20_rbt, _L21_rprec)
                _L27_cv_rhs = e_conv_to(_L19_rhs, _L21_rprec, _L20_rbt, _L25_rdir, _L22_rhr, _L23_rlo, _L24_rhi, _L26_bpk)
                _L28_s = epos
                e_s6(95, 97, 115, 101, 116, 40)
                ecopy(base_e)
                ech(44)
                ech(32)
                ecopy(sub_e)
                ech(44)
                ech(32)
                ecopy(_L27_cv_rhs)
                ech(41)
                eend()
                expr_is_ptr = 0
                expr_bt = _L26_bpk if (1 if _L26_bpk != 0 and _L26_bpk != 7 else 0) else 1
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
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            lesc = is_loc_esc(name)
            do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            _L38_s = epos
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
                        _L39_cv_e = e_conv_to(_L31_rhs, _L33_rprec, _L32_rbt, _L37_rdir, _L34_rhr, _L35_rlo, _L36_rhi, lbt)
                        ecopy(_L39_cv_e)
                    else:
                        _L40_cv_e = e_mat(_L31_rhs, _L33_rprec, _L32_rbt, _L37_rdir)
                        ecopy(_L40_cv_e)
                elif _L30_op == 30:
                    if lpk != 0:
                        e_s6(95, 112, 97, 100, 100, 40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(_L31_rhs)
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
                        e_s6(95, 112, 97, 100, 100, 40)
                        e_py_ident(name)
                        e_s4(44, 32, 45, 40)
                        ecopy(_L31_rhs)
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
            return _L38_s
        if tok == 91:
            _L41_depth = 1
            _L42_p = cur_tok_pos()
            _L43_pend = cur_tok_end()
            while 1 if _L42_p < _L43_pend and _L41_depth > 0 else 0:
                if tok_at(_L42_p) == 91:
                    _L41_depth += 1
                elif tok_at(_L42_p) == 93:
                    _L41_depth -= 1
                _L42_p += 1
            if 1 if _L42_p < _L43_pend and is_assign_op(tok_at(_L42_p)) else 0:
                next_tok()
                _L44_idx = parse_expr()
                _L44_idx = e_mat_cur(_L44_idx)
                _L45_idx_p = expr_is_ptr
                _L46_idx_nn = expr_nonneg
                idx_var = 1 if (1 if expr_is_var or expr_is_const else 0) else 0
                expect(93)
                _L47_op = tok
                next_tok()
                _L48_rhs = parse_assign()
                _L49_rbt = expr_bt
                _L50_rprec = expr_prec
                _L51_rhr = expr_has_rng
                _L52_rlo = expr_lo
                _L53_rhi = expr_hi
                _L54_rdir = expr_dirty
                rp = expr_is_ptr
                apk = is_sym_ptr(name)
                aparr = is_sym_parr(name)
                arr_e = epos
                if is_loc_esc(name):
                    e_py_ident(name)
                    ech(91)
                    ech(48)
                    ech(93)
                else:
                    e_py_ident(name)
                eend()
                _L55_base_e = arr_e
                base_var = 0 if is_loc_esc(name) else 1
                _L56_sub_e = _L44_idx
                sub_var = idx_var
                _L57_ix_nn = _L46_idx_nn
                if 1 if apk == 0 and _L45_idx_p != 0 else 0:
                    _L55_base_e = _L44_idx
                    base_var = 0
                    _L56_sub_e = arr_e
                    sub_var = 0 if is_loc_esc(name) else 1
                    _L57_ix_nn = 0
                    apk = _L45_idx_p
                    aparr = 0
                if _L47_op != 61:
                    _L48_rhs = e_mat(_L48_rhs, _L50_rprec, _L49_rbt, _L54_rdir)
                    _L50_rprec = expr_prec
                    return e_mem_aug(_L55_base_e, base_var, _L56_sub_e, sub_var, _L57_ix_nn, apk, _L47_op, _L48_rhs, _L49_rbt, _L50_rprec)
                _L58_cv_rhs = _L48_rhs
                if aparr != 0:
                    _L58_cv_rhs = e_mat(_L48_rhs, _L50_rprec, _L49_rbt, _L54_rdir)
                else:
                    _L58_cv_rhs = e_conv_to(_L48_rhs, _L50_rprec, _L49_rbt, _L54_rdir, _L51_rhr, _L52_rlo, _L53_rhi, apk)
                _L59_s = epos
                e_s6(95, 97, 115, 101, 116, 40)
                ecopy(_L55_base_e)
                ech(44)
                ech(32)
                ecopy(_L56_sub_e)
                ech(44)
                ech(32)
                if 1 if (1 if (1 if aparr != 0 and aparr != 7 else 0) and rp != 0 else 0) and rp != aparr else 0:
                    e_s6(95, 99, 97, 115, 116, 40)
                    ecopy(_L58_cv_rhs)
                    ech(44)
                    ech(32)
                    e_fmt_tok(aparr)
                    ech(41)
                else:
                    ecopy(_L58_cv_rhs)
                ech(41)
                eend()
                if aparr != 0:
                    expr_is_ptr = aparr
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
                    return _L59_s
                expr_is_ptr = 0
                expr_bt = apk if (1 if apk != 0 and apk != 7 else 0) else 1
                expr_sz = bt_size(expr_bt)
                expr_prec = 100
                expr_nonneg = bt_is_uns(expr_bt)
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                set_expr_bt_rng(expr_bt)
                expr_is_var = 0
                return _L59_s
        tok_restore(_L29_saved_ft)
    return parse_ternary()

def parse_expr():
    global expr_is_const, expr_dirty, expr_dmul, expr_prec, expr_is_var
    a = parse_assign()
    if tok != 44:
        return a
    a = e_mat_cur(a)
    cap = 16
    ce = _cast(_malloc(cap * 4, 6608), _I32)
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
    _free(ce, 6629)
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
                vbt = get_sym_bt(name)
                vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
                vn = bt_bits(vbt)
                do_t = 1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) else 0
                print_py_ident(name)
                if lesc:
                    o_str(_str(b"[0]"))
                if vpk != 0:
                    o_str(_str(b" = _padd("))
                    print_py_ident(name)
                    if lesc:
                        o_str(_str(b"[0]"))
                    if is_inc:
                        o_str(_str(b", 1)"))
                    else:
                        o_str(_str(b", -1)"))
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
                    o_str(_str(b" = _padd("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L11_rhs)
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
                    o_str(_str(b" = _padd("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", -("))
                    print_ebuf(_L11_rhs)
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
            _L20_depth = 1
            _L21_p = ft_pos
            while 1 if _L21_p < n_ft and _L20_depth > 0 else 0:
                if ft_tok[_L21_p if _L21_p >= 0 else _neg(ft_tok, _L21_p)] == 91:
                    _L20_depth += 1
                elif ft_tok[_L21_p if _L21_p >= 0 else _neg(ft_tok, _L21_p)] == 93:
                    _L20_depth -= 1
                _L21_p += 1
            if 1 if _L21_p < n_ft and ft_tok[_L21_p if _L21_p >= 0 else _neg(ft_tok, _L21_p)] == 61 else 0:
                next_tok()
                idx = parse_expr()
                idx = e_mat_cur(idx)
                idx_p = expr_is_ptr
                idx_nn = expr_nonneg
                idx_var = expr_is_var
                idx_prec = expr_prec
                expect(93)
                expect(61)
                _L22_rhs = parse_assign()
                _L23_rbt = expr_bt
                _L24_rprec = expr_prec
                _L25_rhr = expr_has_rng
                _L26_rlo = expr_lo
                _L27_rhi = expr_hi
                _L28_rdir = expr_dirty
                rp = expr_is_ptr
                apk = is_sym_ptr(name)
                aparr = is_sym_parr(name)
                if 1 if apk == 0 and idx_p != 0 else 0:
                    _L29_n_e = epos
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
                        print_ebuf(idx)
                        o_str(_str(b", "))
                        print_ebuf(_L29_n_e)
                        o_str(_str(b", "))
                        o_conv_to(_L22_rhs, _L24_rprec, _L23_rbt, _L28_rdir, _L25_rhr, _L26_rlo, _L27_rhi, idx_p)
                        o_ch(41)
                        return
                    if idx_prec < 100:
                        o_ch(40)
                        print_ebuf(idx)
                        o_ch(41)
                    else:
                        print_ebuf(idx)
                    o_ch(91)
                    print_ebuf(_L29_n_e)
                    o_str(_str(b"] = "))
                    o_conv_to(_L22_rhs, _L24_rprec, _L23_rbt, _L28_rdir, _L25_rhr, _L26_rlo, _L27_rhi, idx_p)
                    return
                if 1 if (1 if opt_no_inline and (0 if opt_no_asan else 1) else 0) and (0 if idx_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(idx)
                    o_str(_str(b", "))
                    if aparr != 0:
                        _L22_rhs = e_mat(_L22_rhs, _L24_rprec, _L23_rbt, _L28_rdir)
                        if 1 if (1 if aparr != 7 and rp != 0 else 0) and rp != aparr else 0:
                            o_str(_str(b"_cast("))
                            print_ebuf(_L22_rhs)
                            o_str(_str(b", "))
                            print_fmt_tok(aparr)
                            o_ch(41)
                        else:
                            print_ebuf(_L22_rhs)
                    else:
                        o_conv_to(_L22_rhs, _L24_rprec, _L23_rbt, _L28_rdir, _L25_rhr, _L26_rlo, _L27_rhi, apk)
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
                if aparr != 0:
                    _L22_rhs = e_mat(_L22_rhs, _L24_rprec, _L23_rbt, _L28_rdir)
                    if 1 if (1 if aparr != 7 and rp != 0 else 0) and rp != aparr else 0:
                        o_str(_str(b"_cast("))
                        print_ebuf(_L22_rhs)
                        o_str(_str(b", "))
                        print_fmt_tok(aparr)
                        o_ch(41)
                    else:
                        print_ebuf(_L22_rhs)
                else:
                    o_conv_to(_L22_rhs, _L24_rprec, _L23_rbt, _L28_rdir, _L25_rhr, _L26_rlo, _L27_rhi, apk)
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

def parse_typedef_decl():
    next_tok()
    bt = parse_base_type()
    base_ptr = last_td_ptr
    while 1:
        pk = base_ptr
        while tok == 42:
            pk = bt
            next_tok()
            if tok == 137:
                next_tok()
        if tok != 3:
            expect(3)
        name = tok_id
        next_tok()
        if tok == 91:
            next_tok()
            if tok != 93:
                pc_bor()
            expect(93)
            pk = bt
        add_td(name, bt, pk)
        if tok == 44:
            next_tok()
            continue
        break
    expect(59)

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
    global epos, stmt_elided, err_count
    decl_line = src_line
    bt = parse_base_type()
    is_stat = last_decl_stat
    base_ptr = last_td_ptr
    emitted_any = 0
    while 1:
        pk = base_ptr
        while tok == 42:
            pk = bt
            next_tok()
            if tok == 137:
                next_tok()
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
        arr_n = 0
        unsized_arr = 0
        parr_pk = 0
        if tok == 91:
            next_tok()
            if tok == 93:
                unsized_arr = 1
            else:
                arr_n = pc_bor()
            expect(93)
            if pk != 0:
                parr_pk = pk
            pk = bt
        check_unsigned_scalar(name, bt, pk, 1 if arr_n or unsized_arr else 0)
        is_esc = 1 if (1 if (1 if pk == 0 and arr_n == 0 else 0) and is_esc_name(name) else 0) else 0
        add_loc(name, pk, bt, arr_n, is_esc)
        loc_parr[_i0 if (_i0 := n_loc - 1) >= 0 else _neg(loc_parr, _i0)] = parr_pk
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
                        next_tok()
                        iv_e = _cast(_malloc(256 * 4, 7207), _I32)
                        iv_cap = 256
                        niv = 0
                        while 1 if tok != 125 and tok != 0 else 0:
                            ae = parse_assign()
                            if parr_pk != 0:
                                ae = e_mat_cur(ae)
                            else:
                                ae = e_conv_to(ae, expr_prec, expr_bt, expr_dirty, expr_has_rng, expr_lo, expr_hi, bt)
                            if niv >= iv_cap:
                                iv_cap = iv_cap * 2
                                iv_e = grow_i32(iv_e, niv, iv_cap)
                            iv_e[_i0 if (_i0 := ((niv := niv + 1) - 1)) >= 0 else _neg(iv_e, _i0)] = ae
                            if tok == 44:
                                next_tok()
                                if tok == 125:
                                    break
                                continue
                            break
                        expect(125)
                        if unsized_arr:
                            arr_n = niv if niv > 0 else 1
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
                        while 1 if _L1_si < niv and _L1_si < arr_n else 0:
                            sl_pool(py_off)
                            sl_ch(91)
                            sl_int(_L1_si)
                            sl_str(_str(b"] = "))
                            sl_ebuf(iv_e[_L1_si])
                            sl_ch(10)
                            _L1_si += 1
                        _free(iv_e, 7227)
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
                    next_tok()
                    _L5_iv_e = _cast(_malloc(256 * 4, 7314), _I32)
                    _L6_iv_cap = 256
                    _L7_niv = 0
                    while 1 if tok != 125 and tok != 0 else 0:
                        _L8_ae = parse_assign()
                        if parr_pk != 0:
                            _L8_ae = e_mat_cur(_L8_ae)
                        else:
                            _L8_ae = e_conv_to(_L8_ae, expr_prec, expr_bt, expr_dirty, expr_has_rng, expr_lo, expr_hi, bt)
                        if _L7_niv >= _L6_iv_cap:
                            _L6_iv_cap = _L6_iv_cap * 2
                            _L5_iv_e = grow_i32(_L5_iv_e, _L7_niv, _L6_iv_cap)
                        _L5_iv_e[_i0 if (_i0 := ((_L7_niv := _L7_niv + 1) - 1)) >= 0 else _neg(_L5_iv_e, _i0)] = _L8_ae
                        if tok == 44:
                            next_tok()
                            if tok == 125:
                                break
                            continue
                        break
                    expect(125)
                    if unsized_arr:
                        arr_n = _L7_niv if _L7_niv > 0 else 1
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
                    _L9_si = 0
                    while 1 if _L9_si < _L7_niv and _L9_si < arr_n else 0:
                        emit_indent()
                        print_py_ident(name)
                        o_ch(91)
                        o_int(_L9_si)
                        o_str(_str(b"] = "))
                        print_ebuf(_L5_iv_e[_L9_si])
                        nl()
                        _L9_si += 1
                    _free(_L5_iv_e, 7341)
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
                _L10_init = parse_assign()
                _L11_ibt = expr_bt
                _L12_iprec = expr_prec
                _L13_ihr = expr_has_rng
                _L14_ilo = expr_lo
                _L15_ihi = expr_hi
                _L16_idir = expr_dirty
                o_str(_str(b" = _slot("))
                print_fmt_tok(bt)
                o_str(_str(b", "))
                o_conv_to(_L10_init, _L12_iprec, _L11_ibt, _L16_idir, _L13_ihr, _L14_ilo, _L15_ihi, bt)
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
            _L17_init = parse_assign()
            _L18_ibt = expr_bt
            _L19_iprec = expr_prec
            _L20_ihr = expr_has_rng
            _L21_ilo = expr_lo
            _L22_ihi = expr_hi
            _L23_idir = expr_dirty
            if 1 if (1 if pk != 0 and pk != 7 else 0) and expr_is_ptr != pk else 0:
                o_str(_str(b" = _cast("))
                print_ebuf(_L17_init)
                o_str(_str(b", "))
                print_fmt_tok(pk)
                o_ch(41)
                nl()
            elif pk == 0:
                o_str(_str(b" = "))
                o_conv_to(_L17_init, _L19_iprec, _L18_ibt, _L23_idir, _L20_ihr, _L21_ilo, _L22_ihi, bt)
                nl()
                s_li = n_loc - 1
                if is_ssa_loc(name):
                    if 1 if (1 if _L20_ihr and (0 if _L23_idir else 1) else 0) and (1 if (0 if needs_conv(_L18_ibt, bt) else 1) or rng_fits_bt(_L21_ilo, _L22_ihi, bt) else 0) else 0:
                        loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                        loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = _L21_ilo
                        loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = _L22_ihi
                    elif bt_has_safe_rng(bt):
                        loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                        loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = bt_rng_lo(bt)
                        loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = bt_rng_hi(bt)
                    else:
                        loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 0
            else:
                o_str(_str(b" = "))
                print_ebuf(_L17_init)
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
        cond_save = _cast(_malloc((clen + 1) * 4, 7856), _I32)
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
        _free(cond_save, 7969)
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
        cvals = _cast(_malloc(cval_cap * 4, 8081), _I32)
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
                g_vals = _cast(_malloc(g_cap * 4, 8176), _I32)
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
                _free(g_vals, 8259)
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
        _free(cvals, 8288)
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, n_seen_loc, loc_uid, block_depth, sl_len, glb_name, glb_hnext, glb_ptr, glb_bt, glb_arr, glb_parr, glb_file, glb_line, glb_stat, glb_written, glb_esc, n_glb, glb_cap, n_td, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, n_esc, n_nn_loc, fn_has_stack, fn_has_parr, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_ret_bt, cur_fn_ret_ptr, cur_fn_idx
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
            pnames = _cast(_malloc(32 * 4, 8390), _I32)
            pptr = _cast(_malloc(32 * 4, 8391), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 8392), _I32)
            nparams = 0
            if tok != 41:
                while 1:
                    pbt = 1
                    pp = 0
                    if is_type_start():
                        pbt = parse_base_type()
                        pp = last_td_ptr
                    while tok == 42:
                        pp = pbt
                        next_tok()
                        if tok == 137:
                            next_tok()
                    if tok == 3:
                        pid = tok_id
                        next_tok()
                        if tok == 91:
                            next_tok()
                            if tok != 93:
                                pc_bor()
                            expect(93)
                            pp = pbt
                        check_unsigned_scalar(pid, pbt, pp, 0)
                        if nparams >= 32:
                            err_loc()
                            _fprintf(stderr, "too many function parameters (limit 32)\n")
                            _exit(1)
                        pnames[nparams] = pid
                        pptr[nparams] = pp
                        pbt_arr[nparams] = pbt
                        nparams += 1
                    if tok == 44:
                        next_tok()
                        continue
                    break
            expect(41)
            while is_type_start():
                kbt = parse_base_type()
                kbptr = last_td_ptr
                while 1:
                    kpp = kbptr
                    while tok == 42:
                        kpp = kbt
                        next_tok()
                        if tok == 137:
                            next_tok()
                    if tok != 3:
                        expect(3)
                    knm = tok_id
                    next_tok()
                    if tok == 91:
                        next_tok()
                        if tok != 93:
                            pc_bor()
                        expect(93)
                        kpp = kbt
                    check_unsigned_scalar(knm, kbt, kpp, 0)
                    pi = 0
                    while pi < nparams:
                        if pnames[pi] == knm:
                            pptr[pi] = kpp
                            pbt_arr[pi] = kbt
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
                _free(pnames, 8480)
                _free(pptr, 8481)
                _free(pbt_arr, 8482)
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
                        _L1_pi = 0
                        while _L1_pi < nparams:
                            if inl_plen >= inl_pcap:
                                inl_pcap = inl_pcap * 2
                                inl_pname = grow_i32(inl_pname, inl_plen, inl_pcap)
                                inl_pptr = grow_i32(inl_pptr, inl_plen, inl_pcap)
                                inl_pbt = grow_i32(inl_pbt, inl_plen, inl_pcap)
                            inl_pname[inl_plen if inl_plen >= 0 else _neg(inl_pname, inl_plen)] = pnames[_L1_pi]
                            inl_pptr[inl_plen if inl_plen >= 0 else _neg(inl_pptr, inl_plen)] = pptr[_L1_pi]
                            inl_pbt[inl_plen if inl_plen >= 0 else _neg(inl_pbt, inl_plen)] = pbt_arr[_L1_pi]
                            inl_plen += 1
                            _L1_pi += 1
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
            _free(pnames, 8726)
            _free(pptr, 8727)
            _free(pbt_arr, 8728)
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
                if 0 if g_first else 1:
                    is_ptr = base_ptr
                    while tok == 42:
                        is_ptr = bt
                        next_tok()
                        if tok == 137:
                            next_tok()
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
                arr_n = 0
                unsized_arr = 0
                parr_pk = 0
                if tok == 91:
                    next_tok()
                    if tok == 93:
                        unsized_arr = 1
                    else:
                        arr_n = pc_bor()
                    expect(93)
                    if is_ptr != 0:
                        parr_pk = is_ptr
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
                g_iv = _cast(0, _I32)
                g_niv = 0
                g_str_init = 0
                if tok == 61:
                    next_tok()
                    has_init = 1
                    epos = 0
                    if 1 if (1 if arr_n > 0 or unsized_arr else 0) and tok == 123 else 0:
                        next_tok()
                        g_cap = 256
                        g_iv = _cast(_malloc(g_cap * 4, 8811), _I32)
                        while 1 if tok != 125 and tok != 0 else 0:
                            ae = parse_assign()
                            if parr_pk != 0:
                                ae = e_mat_cur(ae)
                            else:
                                ae = e_conv_to(ae, expr_prec, expr_bt, expr_dirty, expr_has_rng, expr_lo, expr_hi, bt)
                            if g_niv >= g_cap:
                                g_cap = g_cap * 2
                                g_iv = grow_i32(g_iv, g_niv, g_cap)
                            g_iv[_i0 if (_i0 := ((g_niv := g_niv + 1) - 1)) >= 0 else _neg(g_iv, _i0)] = ae
                            if tok == 44:
                                next_tok()
                                if tok == 125:
                                    break
                                continue
                            break
                        expect(125)
                        if unsized_arr:
                            arr_n = g_niv if g_niv > 0 else 1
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
                            glb_file = grow_i32(glb_file, n_glb, glb_cap)
                            glb_line = grow_i32(glb_line, n_glb, glb_cap)
                            glb_stat = grow_i32(glb_stat, n_glb, glb_cap)
                            glb_written = grow_i32(glb_written, n_glb, glb_cap)
                            glb_esc = grow_i32(glb_esc, n_glb, glb_cap)
                        glb_name[n_glb if n_glb >= 0 else _neg(glb_name, n_glb)] = name
                        _L2_gh = id_bucket(name)
                        glb_hnext[n_glb if n_glb >= 0 else _neg(glb_hnext, n_glb)] = glb_hhead[_L2_gh if _L2_gh >= 0 else _neg(glb_hhead, _L2_gh)]
                        glb_hhead[_L2_gh if _L2_gh >= 0 else _neg(glb_hhead, _L2_gh)] = n_glb
                        glb_ptr[n_glb if n_glb >= 0 else _neg(glb_ptr, n_glb)] = is_ptr
                        glb_bt[n_glb if n_glb >= 0 else _neg(glb_bt, n_glb)] = bt
                        glb_arr[n_glb if n_glb >= 0 else _neg(glb_arr, n_glb)] = arr_n
                        glb_parr[n_glb if n_glb >= 0 else _neg(glb_parr, n_glb)] = parr_pk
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
                                _L3_si = 0
                                while _L3_si < str_len:
                                    print_py_ident(name)
                                    o_ch(91)
                                    o_int(_L3_si)
                                    o_str(_str(b"] = "))
                                    cv = str_buf[_L3_si] & 255
                                    if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and cv >= 128 else 0:
                                        cv = cv - 256
                                    o_int(cv)
                                    nl()
                                    _L3_si += 1
                            elif g_iv:
                                _L4_si = 0
                                while 1 if _L4_si < g_niv and _L4_si < arr_n else 0:
                                    print_py_ident(name)
                                    o_ch(91)
                                    o_int(_L4_si)
                                    o_str(_str(b"] = "))
                                    print_ebuf(g_iv[_L4_si])
                                    nl()
                                    _L4_si += 1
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
                if g_iv:
                    _free(g_iv, 8933)
                if tok == 44:
                    next_tok()
                    continue
                break
            expect(59)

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
        _free(dead_to, 9518)
    dead_to = _cast(_malloc((out_len + 1) * 4, 9519), _I32)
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
        _free(dead_to, 9600)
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_parr, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, stat_loc_uid, last_decl_stat, block_depth, sl_buf, sl_len, sl_cap, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_len, id_tok, id_mac, ch_cls, scan_hhead, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_parr, glb_file, glb_line, glb_stat, glb_written, glb_esc, gesc_name, n_gesc, gesc_cap, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, td_name, td_bt, td_ptr, n_td, td_cap, last_td_ptr, stmt_elided, fn_cap, opt_no_inline, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, sw_st, sw_has_c, sw_sp, sw_inner_loop, sw_uid, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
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
    src = _cast(_malloc(src_cap * 4, 9768), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 9770), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 9772), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 9774), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 9776), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 9777), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 9778), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 9779), _I32)
    loc_parr = _cast(_malloc(loc_cap * 4, 9780), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 9781), _I32)
    loc_py = _cast(_malloc(loc_cap * 4, 9782), _I32)
    loc_has_rng = _cast(_malloc(loc_cap * 4, 9783), _I32)
    loc_rlo = _cast(_malloc(loc_cap * 4, 9784), _I32)
    loc_rhi = _cast(_malloc(loc_cap * 4, 9785), _I32)
    ssa_loc_cap = 128
    ssa_loc_name = _cast(_malloc(ssa_loc_cap * 4, 9787), _I32)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _cast(_malloc(seen_loc_cap * 4, 9790), _I32)
    n_seen_loc = 0
    loc_uid = 0
    stat_loc_uid = 0
    last_decl_stat = 0
    block_depth = 0
    sl_cap = 1024
    sl_len = 0
    sl_buf = _cast(_malloc(sl_cap, 9797), 'B')
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 9799), _I32)
    glb_hnext = _cast(_malloc(glb_cap * 4, 9800), _I32)
    glb_hhead = _cast(_malloc(4096 * 4, 9801), _I32)
    fn_hhead = _cast(_malloc(4096 * 4, 9802), _I32)
    id_hhead = _cast(_malloc(4096 * 4, 9803), _I32)
    hi = 0
    while hi < 4096:
        glb_hhead[hi] = -1
        fn_hhead[hi] = -1
        id_hhead[hi] = -1
        hi += 1
    id_cap = 1024
    n_id = 0
    id_hnext = _cast(_malloc(id_cap * 4, 9806), _I32)
    id_off = _cast(_malloc(id_cap * 4, 9807), _I32)
    id_len = _cast(_malloc(id_cap * 4, 9808), _I32)
    id_tok = _cast(_malloc(id_cap * 4, 9809), _I32)
    id_mac = _cast(_malloc(id_cap * 4, 9810), _I32)
    ca_cap = 512
    ca_sp = 0
    ca_e = _cast(_malloc(ca_cap * 4, 9812), _I32)
    ca_prec = _cast(_malloc(ca_cap * 4, 9812), _I32)
    ca_bt = _cast(_malloc(ca_cap * 4, 9812), _I32)
    ca_ptr = _cast(_malloc(ca_cap * 4, 9812), _I32)
    ca_c = _cast(_malloc(ca_cap * 4, 9813), _I32)
    ca_cv = _cast(_malloc(ca_cap * 4, 9813), _I32)
    ca_hr = _cast(_malloc(ca_cap * 4, 9813), _I32)
    ca_rlo = _cast(_malloc(ca_cap * 4, 9814), _I32)
    ca_rhi = _cast(_malloc(ca_cap * 4, 9814), _I32)
    ca_nn = _cast(_malloc(ca_cap * 4, 9814), _I32)
    ca_var = _cast(_malloc(ca_cap * 4, 9814), _I32)
    scan_hhead = _cast(_malloc(256 * 4, 9815), _I32)
    _L1_hi = 0
    while _L1_hi < 256:
        scan_hhead[_L1_hi] = -1
        _L1_hi += 1
    ch_cls = _cast(_malloc(256 * 4, 9817), _I32)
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
    glb_ptr = _cast(_malloc(glb_cap * 4, 9828), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 9829), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 9830), _I32)
    glb_parr = _cast(_malloc(glb_cap * 4, 9831), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 9832), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 9833), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 9834), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 9835), _I32)
    glb_esc = _cast(_malloc(glb_cap * 4, 9836), _I32)
    gesc_cap = 64
    n_gesc = 0
    gesc_name = _cast(_malloc(gesc_cap * 4, 9838), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 9840), _I32)
    fn_hnext = _cast(_malloc(fn_cap * 4, 9841), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 9842), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 9843), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 9844), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 9845), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 9846), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 9847), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 9848), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 9849), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 9850), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 9851), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 9852), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 9853), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 9854), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 9855), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 9856), _I32)
    fn_has_rng = _cast(_malloc(fn_cap * 4, 9857), _I32)
    fn_rlo = _cast(_malloc(fn_cap * 4, 9858), _I32)
    fn_rhi = _cast(_malloc(fn_cap * 4, 9859), _I32)
    fn_is_empty = _cast(_malloc(fn_cap * 4, 9860), _I32)
    td_cap = 128
    n_td = 0
    td_name = _cast(_malloc(td_cap * 4, 9862), _I32)
    td_bt = _cast(_malloc(td_cap * 4, 9863), _I32)
    td_ptr = _cast(_malloc(td_cap * 4, 9864), _I32)
    last_td_ptr = 0
    stmt_elided = 0
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 9870), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 9871), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 9872), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 9873), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 9874), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 9875), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 9878), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 9879), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 9880), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 9883), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 9884), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 9885), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 9886), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 9889), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 9890), _I32)
    sub_first = _cast(_malloc(sub_cap * 4, 9891), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 9892), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 9893), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 9894), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 9895), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 9896), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 9897), _I32)
    sub_hr = _cast(_malloc(sub_cap * 4, 9898), _I32)
    sub_rlo = _cast(_malloc(sub_cap * 4, 9899), _I32)
    sub_rhi = _cast(_malloc(sub_cap * 4, 9900), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 9902), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 9905), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 9908), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 9909), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 9910), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 9911), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 9912), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 9914), _I32)
    pp_taken = _cast(_malloc(64 * 4, 9915), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 9919), _I32)
    in_pos = _cast(_malloc(32 * 4, 9920), _I32)
    in_end = _cast(_malloc(32 * 4, 9921), _I32)
    in_mac = _cast(_malloc(32 * 4, 9922), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 9926), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 9927), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 9928), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 9929), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 9930), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 9931), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 9933), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 9941), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 9942), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 9943), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 9944), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 9946), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 9949), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 9950), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 9952), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 9954), _I32)
    eu_mod = _cast(_malloc(128 * 4, 9955), _I32)
    eu_read = _cast(_malloc(128 * 4, 9956), _I32)
    sw_st = _cast(_malloc(64 * 4, 9957), _I32)
    sw_has_c = _cast(_malloc(64 * 4, 9958), _I32)
    sw_sp = 0
    sw_inner_loop = 0
    sw_uid = 0
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"904"))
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
        out_buf = _cast(_malloc(out_cap, 10155), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 10156), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 10157), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 10158), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 10160), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 10161), _I32)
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
        _free(dead_to, 10310)
        dead_ready = 0
    if opt_compact:
        _free(out_buf, 10311)
        _free(fn_out_s, 10311)
        _free(fn_out_e, 10311)
        _free(fn_live, 10311)
        _free(cg_from, 10311)
        _free(cg_to, 10311)
    _free(src, 10312)
    _free(pool, 10312)
    _free(ebuf, 10312)
    _free(str_buf, 10312)
    _free(loc_name, 10313)
    _free(loc_ptr, 10313)
    _free(loc_bt, 10313)
    _free(loc_arr, 10313)
    _free(loc_parr, 10313)
    _free(loc_esc, 10313)
    _free(loc_py, 10313)
    _free(loc_has_rng, 10314)
    _free(loc_rlo, 10314)
    _free(loc_rhi, 10314)
    _free(ssa_loc_name, 10314)
    _free(seen_loc, 10314)
    _free(glb_name, 10315)
    _free(glb_hnext, 10315)
    _free(glb_hhead, 10315)
    _free(fn_hhead, 10315)
    _free(id_hhead, 10316)
    _free(id_hnext, 10316)
    _free(id_off, 10316)
    _free(id_len, 10316)
    _free(id_tok, 10316)
    _free(id_mac, 10316)
    _free(ch_cls, 10316)
    _free(scan_hhead, 10316)
    _free(ca_e, 10317)
    _free(ca_prec, 10317)
    _free(ca_bt, 10317)
    _free(ca_ptr, 10317)
    _free(ca_c, 10317)
    _free(ca_cv, 10317)
    _free(ca_hr, 10317)
    _free(ca_rlo, 10317)
    _free(ca_rhi, 10317)
    _free(ca_nn, 10317)
    _free(ca_var, 10317)
    _free(sl_buf, 10318)
    _free(glb_ptr, 10318)
    _free(glb_bt, 10318)
    _free(glb_arr, 10318)
    _free(glb_parr, 10318)
    _free(glb_file, 10318)
    _free(glb_line, 10318)
    _free(glb_stat, 10318)
    _free(glb_written, 10318)
    _free(glb_esc, 10318)
    _free(gesc_name, 10318)
    _free(sw_st, 10319)
    _free(sw_has_c, 10319)
    _free(fn_name, 10320)
    _free(fn_hnext, 10320)
    _free(fn_ret, 10320)
    _free(fn_ret_bt, 10320)
    _free(fn_def, 10320)
    _free(fn_file, 10320)
    _free(fn_line, 10320)
    _free(fn_stat, 10320)
    _free(fn_called, 10321)
    _free(fn_cfile, 10321)
    _free(fn_cline, 10321)
    _free(fn_is_inl, 10322)
    _free(fn_inl_pos, 10322)
    _free(fn_inl_end, 10322)
    _free(fn_inl_np, 10322)
    _free(fn_inl_pbase, 10322)
    _free(fn_inl_busy, 10322)
    _free(fn_has_rng, 10323)
    _free(fn_rlo, 10323)
    _free(fn_rhi, 10323)
    _free(fn_is_empty, 10323)
    _free(td_name, 10324)
    _free(td_bt, 10324)
    _free(td_ptr, 10324)
    _free(inl_tok, 10325)
    _free(inl_num, 10325)
    _free(inl_id, 10325)
    _free(inl_uns, 10325)
    _free(inl_nstr, 10325)
    _free(inl_line, 10325)
    _free(inl_pname, 10326)
    _free(inl_pptr, 10326)
    _free(inl_pbt, 10326)
    _free(inl_pos_st, 10327)
    _free(inl_end_st, 10327)
    _free(inl_sbase_st, 10327)
    _free(inl_np_st, 10327)
    _free(sub_name, 10328)
    _free(sub_ebuf, 10328)
    _free(sub_first, 10328)
    _free(sub_prec, 10328)
    _free(sub_bt, 10328)
    _free(sub_ptr, 10328)
    _free(sub_nn, 10328)
    _free(sub_c, 10328)
    _free(sub_cv, 10328)
    _free(sub_hr, 10328)
    _free(sub_rlo, 10328)
    _free(sub_rhi, 10328)
    _free(esc_name, 10329)
    _free(nn_loc_name, 10329)
    _free(mac_name, 10330)
    _free(mac_body, 10330)
    _free(mac_blen, 10330)
    _free(mac_def, 10330)
    _free(mac_busy, 10330)
    _free(pp_active, 10331)
    _free(pp_taken, 10331)
    _free(in_is_pool, 10332)
    _free(in_pos, 10332)
    _free(in_end, 10332)
    _free(in_mac, 10332)
    _free(ft_tok, 10333)
    _free(ft_num, 10333)
    _free(ft_id, 10333)
    _free(ft_uns, 10333)
    _free(ft_nstr, 10333)
    _free(ft_line, 10333)
    _free(ft_sbuf, 10333)
    _free(ext_name, 10334)
    _free(ext_mod, 10334)
    _free(ext_ptr, 10334)
    _free(ext_bt, 10334)
    _free(imp_mod, 10334)
    _free(lmap_py, 10335)
    _free(lmap_c, 10335)
    _free(inc_dirs, 10335)
    _free(eu_calls, 10335)
    _free(eu_mod, 10335)
    _free(eu_read, 10335)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(274,345),(275,346),(276,347),(277,348),(278,350),(279,351),(281,352),(282,353),(284,356),(285,357),(286,358),(287,359),(288,361),(289,362),(291,363),(292,364),(294,367),(296,368),(297,369),(298,370),(299,372),(301,375),(303,376),(304,377),(305,378),(306,380),(308,383),(310,384),(311,385),(312,386),(313,388),(315,392),(316,393),(318,394),(319,395),(320,396),(322,397),(324,398),(325,400),(327,403),(328,404),(330,407),(331,408),(333,409),(335,410),(337,411),(339,412),(341,413),(343,414),(345,415),(347,416),(349,417),(351,418),(353,419),(355,420),(357,421),(359,422),(361,423),(363,424),(365,425),(367,428),(368,429),(369,430),(370,431),(372,432),(374,433),(376,434),(377,436),(378,437),(380,438),(382,439),(383,441),(384,442),(386,443),(388,444),(390,445),(392,446),(393,448),(394,449),(396,450),(398,451),(399,453),(400,454),(402,455),(404,456),(406,457),(408,458),(410,459),(411,461),(415,462),(419,463),(423,464),(427,465),(431,466),(435,467),(439,468),(443,469),(447,470),(449,473),(451,474),(452,475),(453,476),(454,477),(455,478),(456,479),(457,481),(458,483),(459,484),(460,485),(461,486),(462,487),(463,488),(464,489),(465,491),(466,492),(467,493),(468,494),(469,495),(470,496),(471,497),(472,498),(474,501),(476,502),(477,503),(478,504),(479,505),(480,506),(481,508),(482,509),(483,510),(484,511),(486,512),(487,514),(488,515),(489,516),(490,517),(491,518),(492,519),(493,520),(494,522),(495,523),(496,524),(497,525),(498,526),(499,527),(500,528),(501,529),(503,532),(505,533),(506,534),(507,535),(508,537),(509,538),(511,541),(512,542),(514,545),(516,546),(517,547),(518,548),(521,549),(522,550),(524,554),(526,555),(527,556),(528,557),(531,558),(532,559),(534,563),(535,564),(536,565),(537,566),(538,567),(543,568),(548,569),(549,571),(550,573),(552,574),(554,577),(555,578),(556,579),(559,582),(560,583),(561,584),(563,585),(565,586),(568,589),(569,590),(570,591),(572,592),(574,593),(576,594),(578,595),(581,598),(583,599),(584,600),(585,601),(586,602),(587,604),(588,605),(590,607),(592,611),(593,612),(594,613),(595,614),(596,615),(598,619),(599,620),(600,621),(601,622),(604,623),(605,625),(607,626),(609,629),(610,630),(611,631),(612,632),(613,633),(615,637),(616,638),(617,639),(618,640),(619,641),(621,645),(622,646),(623,649),(625,650),(627,651),(629,652),(631,653),(633,654),(635,655),(637,656),(639,657),(641,658),(643,659),(645,660),(647,661),(649,662),(651,663),(653,664),(655,665),(657,666),(659,667),(661,668),(663,669),(665,676),(666,677),(667,678),(668,679),(670,680),(671,682),(673,685),(675,686),(676,687),(679,689),(680,690),(682,694),(684,695),(685,696),(686,697),(687,698),(688,699),(689,701),(690,702),(691,703),(693,707),(694,708),(695,709),(696,710),(697,711),(699,715),(700,716),(701,717),(703,720),(705,721),(706,722),(707,723),(708,724),(710,726),(712,730),(714,731),(715,732),(716,733),(718,736),(719,737),(720,738),(721,739),(723,740),(724,742),(726,745),(728,746),(730,747),(731,748),(732,749),(733,750),(734,751),(735,753),(736,754),(738,758),(740,759),(742,760),(743,761),(744,762),(745,763),(746,764),(747,766),(748,767),(750,771),(751,772),(753,773),(755,774),(757,775),(761,776),(763,777),(765,778),(767,779),(769,780),(771,781),(773,782),(775,783),(777,784),(779,785),(781,786),(783,787),(785,788),(787,789),(789,790),(791,791),(793,792),(795,793),(797,794),(799,795),(801,796),(803,797),(805,798),(807,799),(810,800),(812,803),(814,804),(816,805),(817,806),(818,807),(819,808),(820,809),(821,810),(822,812),(823,813),(824,814),(825,815),(826,816),(828,819),(830,820),(831,821),(832,822),(834,823),(835,825),(836,826),(837,827),(838,828),(839,830),(840,831),(841,832),(842,833),(843,834),(845,837),(846,838),(847,839),(848,840),(849,841),(850,842),(851,843),(852,845),(854,848),(855,849),(856,850),(857,851),(858,852),(859,853),(860,854),(861,855),(863,856),(864,858),(865,859),(866,860),(867,861),(868,862),(869,865),(870,866),(871,868),(872,869),(873,870),(874,871),(875,873),(876,874),(877,876),(878,877),(879,878),(880,879),(881,880),(882,883),(884,886),(885,887),(886,888),(887,889),(888,890),(889,891),(890,893),(892,894),(893,895),(894,897),(895,898),(896,899),(897,900),(898,901),(899,904),(901,905),(903,908),(904,909),(905,910),(906,911),(907,912),(908,913),(910,917),(911,918),(912,919),(913,920),(914,921),(916,923),(918,927),(919,928),(920,929),(921,930),(922,931),(924,932),(925,934),(927,937),(928,938),(929,939),(930,940),(931,941),(932,942),(935,943),(938,944),(941,945),(944,946),(947,947),(948,948),(949,949),(950,950),(952,951),(953,952),(955,954),(956,956),(957,958),(959,961),(960,962),(961,963),(962,964),(964,968),(965,969),(967,970),(969,971),(971,972),(973,975),(974,976),(976,977),(978,980),(979,981),(981,982),(983,983),(985,984),(987,987),(988,988),(990,989),(992,990),(994,993),(995,994),(997,997),(999,998),(1000,999),(1001,1000),(1003,1001),(1005,1002),(1007,1003),(1009,1004),(1010,1005),(1011,1006),(1012,1007),(1013,1008),(1014,1010),(1015,1012),(1017,1016),(1018,1017),(1019,1018),(1020,1019),(1022,1020),(1023,1022),(1025,1025),(1026,1026),(1027,1027),(1029,1028),(1031,1031),(1033,1032),(1034,1033),(1035,1034),(1036,1035),(1037,1036),(1038,1037),(1039,1039),(1040,1040),(1041,1041),(1042,1042),(1043,1043),(1044,1044),(1045,1045),(1046,1047),(1047,1048),(1048,1049),(1049,1050),(1050,1051),(1051,1052),(1052,1053),(1053,1054),(1055,1057),(1056,1058),(1057,1059),(1058,1060),(1061,1061),(1062,1062),(1063,1063),(1064,1064),(1067,1065),(1068,1066),(1070,1069),(1071,1070),(1072,1071),(1075,1074),(1077,1075),(1080,1078),(1082,1079),(1084,1080),(1085,1081),(1086,1082),(1088,1086),(1090,1087),(1091,1088),(1092,1089),(1093,1090),(1094,1092),(1095,1093),(1097,1096),(1099,1097),(1101,1098),(1102,1099),(1103,1100),(1104,1101),(1105,1102),(1107,1106),(1109,1107),(1110,1108),(1111,1109),(1112,1110),(1113,1111),(1114,1113),(1115,1114),(1116,1115),(1117,1116),(1118,1118),(1119,1119),(1120,1120),(1121,1121),(1122,1123),(1123,1124),(1124,1125),(1125,1126),(1127,1127),(1128,1129),(1129,1130),(1131,1132),(1132,1133),(1133,1134),(1134,1136),(1135,1138),(1137,1142),(1138,1143),(1140,1144),(1141,1145),(1143,1146),(1145,1147),(1147,1152),(1149,1153),(1150,1154),(1152,1155),(1153,1156),(1154,1157),(1155,1159),(1156,1160),(1157,1161),(1158,1162),(1159,1163),(1161,1164),(1162,1165),(1163,1166),(1164,1167),(1165,1169),(1166,1170),(1167,1172),(1168,1173),(1169,1174),(1170,1175),(1171,1176),(1172,1178),(1173,1179),(1174,1180),(1175,1181),(1176,1182),(1177,1183),(1178,1185),(1180,1187),(1181,1188),(1182,1190),(1183,1191),(1184,1192),(1185,1194),(1186,1195),(1188,1196),(1189,1197),(1190,1199),(1191,1200),(1192,1201),(1193,1202),(1194,1203),(1195,1204),(1196,1205),(1197,1206),(1198,1207),(1199,1208),(1200,1210),(1201,1211),(1202,1212),(1203,1213),(1204,1215),(1206,1216),(1207,1217),(1208,1218),(1209,1219),(1210,1220),(1211,1221),(1212,1223),(1213,1224),(1214,1225),(1215,1227),(1218,1229),(1219,1230),(1220,1231),(1221,1232),(1222,1235),(1223,1236),(1224,1237),(1225,1238),(1228,1239),(1229,1240),(1230,1242),(1231,1243),(1232,1244),(1233,1246),(1234,1247),(1235,1248),(1236,1250),(1237,1251),(1238,1253),(1239,1254),(1240,1255),(1241,1256),(1242,1257),(1243,1258),(1244,1259),(1245,1260),(1246,1261),(1247,1262),(1248,1263),(1249,1265),(1250,1266),(1251,1267),(1252,1269),(1253,1270),(1254,1271),(1255,1272),(1256,1273),(1257,1274),(1258,1275),(1259,1276),(1260,1278),(1261,1280),(1262,1281),(1263,1283),(1264,1284),(1265,1285),(1266,1287),(1267,1288),(1269,1291),(1271,1292),(1272,1293),(1274,1294),(1275,1295),(1276,1296),(1277,1298),(1278,1299),(1279,1300),(1280,1301),(1281,1302),(1283,1303),(1284,1305),(1287,1306),(1290,1307),(1295,1308),(1297,1311),(1299,1312),(1300,1313),(1301,1314),(1302,1315),(1303,1316),(1305,1317),(1306,1318),(1307,1319),(1308,1320),(1309,1321),(1310,1322),(1312,1323),(1313,1324),(1314,1325),(1317,1326),(1319,1328),(1320,1329),(1321,1330),(1322,1331),(1323,1333),(1324,1334),(1325,1335),(1326,1336),(1327,1337),(1329,1339),(1330,1342),(1332,1344),(1333,1347),(1334,1348),(1336,1351),(1338,1352),(1339,1353),(1340,1354),(1341,1355),(1342,1356),(1344,1357),(1345,1358),(1346,1359),(1347,1360),(1348,1361),(1349,1362),(1351,1363),(1352,1364),(1353,1365),(1355,1367),(1356,1369),(1358,1371),(1359,1374),(1360,1375),(1362,1378),(1364,1379),(1365,1380),(1366,1381),(1367,1382),(1368,1383),(1370,1384),(1371,1385),(1372,1386),(1373,1387),(1374,1388),(1375,1389),(1377,1390),(1380,1391),(1381,1392),(1382,1393),(1383,1394),(1384,1395),(1386,1396),(1389,1397),(1391,1399),(1392,1402),(1393,1403),(1395,1406),(1397,1407),(1398,1408),(1399,1409),(1400,1410),(1401,1411),(1403,1412),(1404,1413),(1405,1414),(1406,1415),(1409,1416),(1412,1417),(1415,1418),(1419,1419),(1420,1420),(1421,1421),(1422,1422),(1423,1423),(1425,1424),(1427,1425),(1430,1426),(1432,1428),(1434,1429),(1436,1430),(1439,1431),(1440,1433),(1441,1435),(1442,1436),(1444,1439),(1446,1440),(1447,1441),(1448,1442),(1449,1443),(1450,1444),(1452,1445),(1453,1446),(1454,1447),(1455,1448),(1456,1449),(1457,1450),(1458,1451),(1459,1452),(1460,1453),(1461,1454),(1462,1455),(1463,1456),(1465,1458),(1466,1461),(1467,1462),(1469,1465),(1471,1466),(1472,1467),(1473,1468),(1474,1469),(1475,1470),(1477,1471),(1478,1472),(1479,1473),(1480,1474),(1481,1475),(1482,1476),(1483,1477),(1485,1479),(1486,1482),(1487,1483),(1489,1486),(1491,1487),(1492,1488),(1493,1489),(1494,1490),(1495,1491),(1497,1492),(1498,1493),(1499,1494),(1500,1495),(1501,1496),(1503,1498),(1504,1501),(1505,1502),(1507,1505),(1509,1506),(1510,1507),(1511,1508),(1512,1509),(1513,1510),(1515,1511),(1516,1512),(1517,1513),(1518,1514),(1519,1515),(1520,1516),(1521,1517),(1523,1519),(1524,1522),(1525,1523),(1527,1526),(1529,1527),(1530,1528),(1531,1529),(1532,1530),(1533,1531),(1535,1532),(1536,1533),(1537,1534),(1538,1535),(1539,1536),(1540,1537),(1542,1538),(1543,1539),(1544,1540),(1545,1541),(1547,1543),(1548,1546),(1549,1547),(1551,1550),(1553,1551),(1554,1552),(1555,1553),(1556,1554),(1557,1555),(1559,1556),(1560,1557),(1561,1558),(1562,1559),(1563,1560),(1564,1561),(1566,1562),(1567,1563),(1568,1564),(1569,1565),(1571,1567),(1572,1570),(1573,1571),(1575,1574),(1577,1575),(1578,1576),(1579,1577),(1581,1578),(1582,1579),(1583,1580),(1584,1581),(1585,1582),(1587,1583),(1588,1584),(1589,1585),(1590,1586),(1592,1587),(1593,1588),(1594,1589),(1595,1590),(1596,1592),(1597,1593),(1599,1594),(1600,1595),(1601,1596),(1602,1597),(1603,1598),(1604,1600),(1605,1601),(1607,1604),(1609,1605),(1610,1606),(1611,1607),(1612,1609),(1614,1612),(1616,1613),(1617,1614),(1618,1615),(1619,1616),(1620,1617),(1621,1618),(1622,1619),(1623,1620),(1624,1621),(1625,1622),(1626,1623),(1627,1624),(1628,1625),(1629,1626),(1630,1627),(1631,1628),(1632,1629),(1633,1632),(1634,1634),(1635,1635),(1636,1636),(1637,1637),(1638,1638),(1639,1639),(1641,1640),(1642,1641),(1643,1643),(1644,1644),(1645,1645),(1646,1646),(1647,1647),(1650,1648),(1651,1649),(1652,1650),(1654,1651),(1655,1652),(1656,1654),(1657,1655),(1658,1656),(1659,1657),(1660,1658),(1661,1659),(1663,1660),(1664,1661),(1665,1664),(1666,1665),(1667,1666),(1669,1667),(1670,1668),(1671,1670),(1672,1672),(1673,1673),(1674,1674),(1675,1675),(1676,1676),(1678,1677),(1679,1678),(1680,1679),(1682,1681),(1683,1682),(1686,1684),(1687,1686),(1688,1687),(1690,1691),(1692,1692),(1693,1693),(1694,1694),(1695,1695),(1696,1696),(1697,1697),(1698,1698),(1699,1699),(1700,1700),(1701,1701),(1704,1703),(1705,1704),(1708,1706),(1709,1707),(1710,1708),(1711,1709),(1713,1710),(1714,1712),(1715,1713),(1716,1714),(1719,1715),(1721,1717),(1722,1718),(1723,1720),(1724,1722),(1725,1723),(1726,1724),(1729,1725),(1731,1726),(1732,1727),(1733,1728),(1736,1729),(1737,1730),(1738,1731),(1741,1732),(1742,1733),(1743,1734),(1744,1737),(1745,1739),(1748,1740),(1749,1741),(1750,1743),(1751,1744),(1752,1745),(1753,1746),(1754,1747),(1755,1749),(1759,1750),(1763,1751),(1764,1752),(1765,1753),(1766,1754),(1767,1755),(1768,1756),(1769,1757),(1770,1758),(1771,1759),(1772,1760),(1773,1764),(1777,1765),(1778,1766),(1779,1767),(1780,1768),(1782,1771),(1784,1772),(1785,1773),(1786,1774),(1787,1775),(1788,1776),(1789,1777),(1790,1778),(1791,1779),(1792,1780),(1793,1781),(1794,1782),(1795,1783),(1796,1785),(1797,1786),(1798,1787),(1799,1788),(1800,1789),(1801,1790),(1802,1791),(1803,1792),(1804,1793),(1805,1794),(1806,1795),(1807,1797),(1808,1798),(1809,1799),(1810,1800),(1811,1801),(1812,1802),(1814,1803),(1815,1804),(1816,1805),(1817,1806),(1818,1807),(1819,1809),(1820,1810),(1821,1811),(1822,1812),(1823,1813),(1824,1814),(1825,1815),(1826,1816),(1827,1817),(1828,1818),(1831,1820),(1832,1823),(1833,1824),(1834,1825),(1835,1826),(1836,1827),(1837,1829),(1838,1830),(1840,1831),(1841,1832),(1842,1833),(1843,1834),(1844,1835),(1845,1836),(1846,1837),(1848,1839),(1849,1840),(1850,1841),(1851,1842),(1852,1843),(1853,1844),(1854,1845),(1856,1847),(1857,1848),(1858,1849),(1859,1850),(1860,1851),(1861,1852),(1862,1853),(1863,1854),(1866,1856),(1867,1857),(1870,1859),(1871,1860),(1872,1861),(1873,1862),(1875,1863),(1876,1865),(1880,1866),(1882,1867),(1883,1869),(1884,1870),(1885,1871),(1887,1872),(1888,1873),(1889,1874),(1890,1875),(1891,1876),(1892,1877),(1893,1878),(1894,1881),(1895,1883),(1896,1884),(1897,1886),(1899,1887),(1900,1888),(1901,1889),(1903,1893),(1904,1894),(1905,1895),(1906,1896),(1907,1897),(1908,1899),(1909,1900),(1910,1901),(1911,1902),(1912,1903),(1913,1904),(1914,1905),(1915,1906),(1916,1907),(1917,1908),(1918,1909),(1919,1911),(1920,1912),(1921,1913),(1923,1914),(1924,1917),(1925,1918),(1926,1919),(1927,1920),(1929,1921),(1930,1923),(1931,1924),(1932,1925),(1933,1926),(1934,1927),(1935,1929),(1936,1931),(1937,1932),(1938,1933),(1939,1934),(1940,1935),(1941,1937),(1942,1940),(1943,1941),(1944,1942),(1945,1943),(1946,1944),(1947,1945),(1949,1946),(1950,1948),(1951,1949),(1952,1950),(1953,1951),(1956,1952),(1957,1953),(1959,1954),(1960,1955),(1961,1957),(1962,1958),(1963,1960),(1964,1961),(1965,1962),(1966,1963),(1967,1964),(1969,1965),(1971,1966),(1972,1967),(1974,1968),(1975,1969),(1976,1970),(1977,1972),(1978,1973),(1979,1974),(1980,1975),(1981,1976),(1982,1977),(1983,1978),(1984,1979),(1985,1981),(1986,1982),(1987,1983),(1988,1984),(1989,1985),(1990,1986),(1992,1987),(1993,1988),(1994,1989),(1995,1991),(1996,1992),(1997,1994),(1998,1995),(2002,1996),(2005,1997),(2007,1998),(2009,1999),(2013,2000),(2015,2001),(2016,2002),(2017,2003),(2018,2004),(2022,2005),(2025,2006),(2027,2007),(2029,2008),(2030,2009),(2031,2013),(2033,2016),(2034,2017),(2036,2018),(2038,2019),(2040,2020),(2042,2023),(2043,2024),(2045,2025),(2047,2026),(2049,2027),(2051,2028),(2053,2031),(2055,2032),(2056,2033),(2061,2034),(2062,2036),(2063,2037),(2064,2038),(2065,2039),(2066,2040),(2067,2041),(2068,2042),(2069,2043),(2070,2045),(2071,2046),(2074,2047),(2075,2048),(2076,2049),(2077,2050),(2079,2052),(2080,2053),(2081,2054),(2082,2055),(2084,2059),(2086,2060),(2087,2061),(2088,2062),(2089,2063),(2090,2064),(2091,2065),(2093,2068),(2095,2069),(2096,2070),(2099,2071),(2105,2074),(2106,2075),(2108,2076),(2110,2079),(2111,2080),(2113,2081),(2115,2084),(2116,2085),(2118,2086),(2120,2089),(2121,2090),(2122,2091),(2123,2092),(2125,2094),(2127,2098),(2128,2099),(2130,2102),(2132,2103),(2133,2104),(2134,2105),(2135,2106),(2136,2107),(2138,2109),(2139,2111),(2140,2113),(2141,2114),(2142,2115),(2143,2116),(2144,2117),(2145,2118),(2146,2119),(2147,2120),(2148,2121),(2149,2122),(2150,2123),(2151,2125),(2153,2127),(2154,2129),(2155,2131),(2156,2132),(2157,2133),(2158,2134),(2159,2135),(2161,2136),(2163,2137),(2164,2139),(2165,2140),(2166,2141),(2167,2142),(2168,2143),(2169,2144),(2170,2145),(2171,2146),(2172,2147),(2173,2149),(2174,2150),(2175,2152),(2176,2153),(2177,2154),(2178,2156),(2179,2157),(2180,2158),(2181,2160),(2182,2161),(2184,2162),(2185,2164),(2186,2165),(2187,2166),(2188,2167),(2190,2168),(2191,2170),(2193,2171),(2194,2173),(2195,2176),(2196,2179),(2197,2180),(2198,2181),(2199,2182),(2200,2183),(2201,2184),(2202,2185),(2203,2186),(2204,2187),(2205,2188),(2207,2189),(2208,2191),(2209,2192),(2210,2193),(2211,2194),(2212,2195),(2213,2196),(2214,2197),(2216,2198),(2218,2201),(2219,2202),(2220,2203),(2222,2204),(2223,2205),(2225,2206),(2226,2209),(2227,2210),(2228,2211),(2229,2212),(2230,2213),(2231,2214),(2232,2215),(2235,2216),(2238,2217),(2239,2218),(2242,2219),(2243,2221),(2244,2222),(2245,2223),(2246,2224),(2247,2226),(2248,2227),(2249,2228),(2250,2229),(2251,2230),(2252,2231),(2255,2232),(2259,2233),(2262,2234),(2264,2235),(2266,2237),(2267,2239),(2268,2240),(2269,2244),(2270,2245),(2271,2246),(2272,2247),(2273,2248),(2274,2249),(2276,2251),(2277,2252),(2278,2254),(2280,2255),(2282,2256),(2283,2257),(2284,2258),(2285,2259),(2286,2260),(2287,2264),(2288,2265),(2289,2266),(2290,2267),(2291,2268),(2292,2269),(2293,2270),(2294,2271),(2296,2273),(2297,2274),(2298,2276),(2299,2278),(2301,2279),(2302,2280),(2303,2284),(2304,2285),(2305,2286),(2306,2287),(2307,2288),(2308,2289),(2310,2290),(2313,2291),(2314,2292),(2315,2293),(2316,2295),(2317,2296),(2318,2297),(2319,2298),(2320,2299),(2321,2300),(2322,2301),(2323,2302),(2324,2303),(2325,2304),(2328,2305),(2331,2307),(2333,2308),(2334,2309),(2335,2310),(2336,2313),(2339,2314),(2340,2315),(2341,2316),(2342,2319),(2343,2320),(2344,2321),(2345,2322),(2346,2323),(2347,2324),(2348,2325),(2349,2326),(2350,2328),(2351,2329),(2352,2330),(2353,2331),(2354,2332),(2355,2333),(2356,2334),(2357,2335),(2358,2336),(2359,2337),(2360,2338),(2361,2341),(2362,2342),(2363,2343),(2364,2347),(2365,2348),(2367,2349),(2371,2350),(2375,2351),(2379,2352),(2383,2353),(2387,2354),(2391,2355),(2392,2356),(2394,2357),(2398,2358),(2402,2359),(2406,2360),(2410,2361),(2414,2362),(2418,2363),(2422,2364),(2426,2365),(2430,2366),(2434,2367),(2438,2368),(2442,2369),(2446,2370),(2450,2372),(2451,2373),(2452,2374),(2454,2378),(2455,2379),(2456,2380),(2457,2381),(2458,2382),(2459,2383),(2460,2384),(2461,2385),(2462,2386),(2463,2388),(2465,2394),(2466,2395),(2467,2396),(2468,2397),(2470,2398),(2471,2400),(2473,2403),(2475,2404),(2476,2405),(2477,2406),(2478,2407),(2479,2408),(2480,2410),(2481,2411),(2482,2412),(2483,2413),(2485,2416),(2486,2417),(2488,2418),(2490,2419),(2492,2420),(2494,2423),(2495,2424),(2497,2425),(2499,2426),(2501,2429),(2502,2430),(2504,2433),(2505,2434),(2507,2435),(2509,2436),(2511,2439),(2512,2440),(2514,2441),(2516,2442),(2518,2443),(2520,2444),(2522,2445),(2524,2448),(2525,2449),(2526,2450),(2528,2451),(2530,2452),(2532,2453),(2534,2454),(2536,2457),(2537,2458),(2539,2462),(2540,2463),(2542,2464),(2544,2468),(2545,2469),(2546,2470),(2547,2471),(2549,2472),(2550,2473),(2551,2474),(2552,2475),(2553,2476),(2554,2477),(2555,2478),(2557,2479),(2559,2480),(2560,2482),(2561,2483),(2562,2484),(2563,2485),(2564,2486),(2565,2487),(2566,2488),(2568,2489),(2570,2491),(2572,2494),(2573,2495),(2575,2496),(2576,2497),(2577,2498),(2578,2499),(2579,2500),(2580,2501),(2582,2502),(2583,2504),(2585,2505),(2587,2506),(2589,2510),(2590,2511),(2592,2514),(2593,2515),(2595,2518),(2596,2519),(2598,2520),(2599,2521),(2601,2522),(2603,2525),(2604,2526),(2605,2527),(2606,2528),(2608,2529),(2610,2530),(2611,2532),(2613,2533),(2615,2536),(2616,2537),(2618,2538),(2619,2539),(2620,2540),(2622,2541),(2624,2542),(2625,2544),(2627,2545),(2628,2546),(2630,2549),(2631,2550),(2633,2551),(2635,2552),(2637,2555),(2638,2556),(2640,2557),(2642,2558),(2644,2561),(2645,2562),(2647,2563),(2649,2564),(2651,2567),(2652,2568),(2654,2569),(2656,2572),(2657,2573),(2658,2574),(2660,2575),(2662,2576),(2664,2579),(2666,2580),(2667,2581),(2668,2582),(2669,2583),(2671,2585),(2672,2586),(2673,2587),(2675,2591),(2676,2592),(2677,2593),(2678,2594),(2679,2595),(2680,2596),(2681,2597),(2682,2598),(2683,2600),(2685,2604),(2686,2605),(2687,2606),(2688,2607),(2689,2608),(2690,2609),(2691,2610),(2692,2611),(2693,2613),(2695,2617),(2696,2618),(2701,2619),(2704,2620),(2706,2621),(2707,2622),(2708,2623),(2710,2625),(2711,2626),(2712,2627),(2714,2631),(2715,2632),(2718,2633),(2721,2634),(2722,2635),(2723,2636),(2724,2637),(2726,2639),(2727,2640),(2728,2641),(2730,2645),(2731,2646),(2736,2647),(2739,2648),(2741,2649),(2742,2650),(2743,2651),(2745,2653),(2746,2654),(2747,2655),(2749,2659),(2750,2660),(2753,2661),(2756,2662),(2757,2663),(2758,2664),(2759,2665),(2761,2667),(2762,2668),(2763,2669),(2765,2674),(2767,2675),(2768,2676),(2769,2677),(2770,2678),(2774,2679),(2775,2680),(2776,2681),(2782,2682),(2784,2684),(2785,2685),(2786,2686),(2787,2687),(2789,2690),(2790,2691),(2794,2692),(2795,2693),(2796,2694),(2799,2695),(2800,2696),(2801,2697),(2806,2698),(2810,2699),(2812,2701),(2813,2702),(2814,2703),(2815,2704),(2816,2705),(2817,2706),(2818,2707),(2819,2708),(2820,2709),(2822,2714),(2823,2715),(2824,2716),(2825,2717),(2826,2718),(2829,2719),(2830,2720),(2836,2722),(2841,2723),(2842,2724),(2845,2727),(2846,2728),(2849,2729),(2850,2730),(2853,2731),(2854,2732),(2862,2734),(2863,2735),(2868,2736),(2869,2737),(2871,2738),(2873,2739),(2876,2745),(2878,2746),(2879,2747),(2880,2748),(2881,2750),(2882,2751),(2883,2752),(2884,2753),(2886,2756),(2888,2757),(2890,2758),(2891,2759),(2892,2760),(2893,2761),(2895,2762),(2897,2763),(2899,2767),(2901,2768),(2902,2769),(2903,2770),(2904,2772),(2905,2773),(2907,2774),(2908,2775),(2909,2776),(2910,2777),(2911,2778),(2912,2780),(2913,2781),(2914,2782),(2915,2783),(2920,2784),(2921,2786),(2922,2787),(2923,2788),(2924,2789),(2925,2790),(2926,2792),(2927,2793),(2929,2796),(2930,2797),(2931,2798),(2934,2799),(2935,2800),(2936,2802),(2937,2803),(2939,2804),(2940,2805),(2941,2806),(2942,2808),(2943,2809),(2944,2810),(2949,2811),(2950,2813),(2951,2814),(2953,2816),(2955,2821),(2957,2822),(2959,2823),(2960,2824),(2961,2825),(2962,2826),(2963,2827),(2966,2828),(2967,2829),(2969,2830),(2972,2831),(2976,2832),(2978,2833),(2983,2834),(2987,2835),(2988,2836),(2991,2837),(2992,2838),(2994,2839),(2997,2840),(3001,2841),(3003,2842),(3008,2843),(3012,2844),(3013,2845),(3016,2846),(3017,2847),(3019,2848),(3022,2849),(3026,2850),(3028,2851),(3033,2852),(3036,2853),(3041,2855),(3044,2856),(3045,2857),(3048,2858),(3052,2859),(3054,2860),(3059,2861),(3060,2863),(3061,2864),(3062,2865),(3063,2866),(3064,2867),(3065,2868),(3066,2869),(3067,2870),(3069,2871),(3070,2872),(3071,2873),(3073,2878),(3075,2879),(3077,2880),(3078,2881),(3079,2882),(3080,2883),(3081,2885),(3082,2886),(3083,2887),(3084,2890),(3085,2891),(3086,2892),(3087,2893),(3090,2894),(3091,2896),(3092,2897),(3093,2898),(3094,2899),(3097,2900),(3098,2904),(3099,2905),(3100,2906),(3104,2907),(3105,2908),(3106,2909),(3113,2911),(3115,2912),(3118,2913),(3120,2914),(3126,2915),(3128,2918),(3132,2920),(3133,2923),(3134,2924),(3135,2925),(3136,2926),(3137,2927),(3141,2928),(3142,2929),(3145,2930),(3149,2931),(3152,2933),(3156,2935),(3157,2936),(3158,2937),(3162,2938),(3163,2939),(3166,2940),(3170,2941),(3173,2943),(3177,2945),(3178,2946),(3179,2947),(3183,2948),(3184,2949),(3187,2950),(3191,2951),(3194,2953),(3198,2955),(3199,2956),(3205,2957),(3211,2958),(3217,2959),(3218,2960),(3219,2961),(3225,2962),(3226,2963),(3227,2964),(3228,2965),(3237,2966),(3238,2967),(3239,2968),(3243,2969),(3244,2970),(3248,2971),(3252,2972),(3255,2974),(3259,2976),(3260,2977),(3261,2978),(3270,2979),(3271,2980),(3272,2981),(3276,2982),(3277,2983),(3281,2984),(3285,2985),(3288,2987),(3292,2989),(3293,2990),(3297,2991),(3298,2992),(3303,2994),(3307,2996),(3308,2999),(3309,3000),(3310,3001),(3312,3002),(3313,3003),(3315,3006),(3316,3007),(3317,3008),(3318,3009),(3319,3010),(3320,3013),(3321,3014),(3322,3015),(3324,3016),(3329,3017),(3332,3018),(3333,3020),(3334,3021),(3337,3022),(3341,3023),(3343,3024),(3344,3025),(3345,3026),(3346,3027),(3347,3029),(3348,3030),(3349,3031),(3350,3032),(3351,3033),(3352,3034),(3353,3035),(3354,3036),(3356,3037),(3357,3038),(3358,3039),(3360,3042),(3362,3043),(3363,3044),(3364,3045),(3365,3046),(3366,3047),(3367,3048),(3368,3049),(3369,3050),(3370,3051),(3371,3052),(3372,3053),(3373,3054),(3374,3055),(3375,3056),(3376,3057),(3377,3058),(3378,3059),(3379,3061),(3382,3062),(3384,3063),(3386,3064),(3388,3065),(3391,3066),(3394,3067),(3397,3068),(3400,3069),(3401,3070),(3402,3071),(3403,3072),(3404,3073),(3405,3074),(3406,3075),(3407,3076),(3408,3078),(3409,3080),(3411,3081),(3412,3082),(3413,3083),(3414,3084),(3415,3086),(3416,3087),(3417,3088),(3418,3089),(3419,3090),(3420,3091),(3421,3092),(3422,3093),(3423,3094),(3424,3095),(3425,3096),(3426,3097),(3427,3098),(3428,3099),(3429,3100),(3430,3101),(3431,3103),(3432,3105),(3434,3106),(3436,3107),(3438,3108),(3440,3111),(3442,3112),(3443,3113),(3444,3114),(3445,3115),(3446,3116),(3447,3117),(3449,3121),(3450,3122),(3451,3123),(3452,3124),(3456,3125),(3460,3126),(3466,3127),(3470,3130),(3471,3131),(3472,3132),(3473,3133),(3475,3134),(3477,3135),(3480,3136),(3482,3140),(3483,3141),(3484,3142),(3485,3143),(3487,3144),(3488,3146),(3490,3149),(3491,3150),(3492,3151),(3493,3152),(3495,3153),(3496,3155),(3498,3158),(3499,3159),(3500,3160),(3501,3161),(3503,3162),(3504,3164),(3506,3167),(3508,3168),(3510,3169),(3511,3170),(3512,3171),(3513,3173),(3515,3176),(3519,3177),(3520,3178),(3521,3179),(3522,3180),(3523,3181),(3524,3182),(3525,3183),(3526,3184),(3529,3185),(3532,3186),(3533,3187),(3534,3188),(3535,3189),(3536,3190),(3537,3191),(3538,3193),(3539,3194),(3543,3197),(3547,3198),(3548,3199),(3549,3200),(3550,3201),(3551,3202),(3552,3203),(3553,3204),(3554,3205),(3557,3206),(3560,3207),(3561,3208),(3562,3209),(3563,3210),(3564,3211),(3565,3212),(3566,3214),(3567,3215),(3571,3218),(3573,3219),(3574,3220),(3575,3221),(3576,3223),(3578,3226),(3579,3227),(3580,3228),(3584,3231),(3587,3232),(3590,3233),(3593,3234),(3595,3235),(3598,3236),(3604,3239),(3605,3240),(3606,3241),(3610,3244),(3611,3245),(3612,3246),(3616,3249),(3617,3250),(3618,3251),(3619,3252),(3621,3253),(3623,3254),(3626,3255),(3628,3258),(3630,3259),(3631,3260),(3632,3261),(3633,3262),(3635,3263),(3637,3264),(3639,3265),(3641,3266),(3643,3268),(3644,3269),(3645,3270),(3646,3271),(3647,3272),(3648,3273),(3649,3274),(3650,3275),(3651,3276),(3652,3277),(3653,3278),(3654,3279),(3655,3280),(3656,3282),(3657,3283),(3658,3284),(3659,3285),(3660,3286),(3661,3287),(3662,3288),(3663,3289),(3664,3290),(3665,3291),(3666,3292),(3668,3294),(3669,3295),(3670,3296),(3671,3298),(3672,3299),(3675,3302),(3676,3303),(3678,3306),(3679,3307),(3680,3308),(3681,3309),(3683,3310),(3684,3312),(3686,3315),(3687,3316),(3688,3317),(3689,3318),(3691,3319),(3692,3321),(3694,3324),(3696,3325),(3697,3326),(3698,3327),(3699,3328),(3700,3329),(3701,3330),(3702,3331),(3704,3332),(3705,3334),(3706,3335),(3707,3336),(3709,3337),(3711,3338),(3712,3340),(3713,3341),(3714,3342),(3715,3343),(3716,3344),(3719,3345),(3720,3347),(3722,3348),(3723,3349),(3724,3351),(3725,3352),(3726,3353),(3727,3354),(3728,3355),(3729,3356),(3731,3357),(3732,3358),(3733,3359),(3734,3360),(3735,3361),(3736,3362),(3737,3363),(3738,3364),(3739,3365),(3740,3366),(3741,3368),(3742,3369),(3743,3370),(3745,3371),(3746,3372),(3747,3373),(3748,3374),(3749,3375),(3750,3376),(3751,3377),(3752,3379),(3754,3382),(3755,3384),(3756,3385),(3757,3386),(3758,3389),(3762,3390),(3763,3391),(3764,3392),(3765,3394),(3767,3395),(3769,3399),(3770,3400),(3771,3401),(3772,3402),(3774,3404),(3775,3405),(3777,3406),(3779,3409),(3780,3410),(3781,3411),(3782,3412),(3783,3413),(3785,3415),(3786,3416),(3788,3417),(3789,3418),(3791,3419),(3793,3422),(3794,3423),(3795,3424),(3797,3425),(3798,3426),(3800,3427),(3802,3430),(3804,3431),(3805,3432),(3806,3433),(3807,3434),(3808,3435),(3809,3436),(3810,3437),(3811,3438),(3812,3439),(3813,3440),(3814,3441),(3815,3442),(3816,3444),(3817,3445),(3818,3446),(3819,3447),(3820,3448),(3821,3449),(3822,3451),(3823,3452),(3824,3453),(3825,3454),(3826,3455),(3827,3456),(3828,3457),(3830,3460),(3831,3461),(3832,3462),(3833,3463),(3834,3465),(3835,3466),(3837,3467),(3838,3468),(3839,3469),(3841,3471),(3842,3473),(3844,3476),(3846,3477),(3847,3478),(3848,3479),(3849,3480),(3850,3481),(3853,3482),(3854,3483),(3855,3484),(3856,3485),(3857,3486),(3858,3487),(3859,3488),(3860,3489),(3861,3490),(3862,3491),(3863,3492),(3864,3493),(3865,3494),(3866,3495),(3867,3496),(3868,3497),(3869,3498),(3870,3499),(3871,3500),(3872,3501),(3873,3502),(3874,3503),(3875,3504),(3876,3506),(3877,3507),(3878,3508),(3879,3509),(3880,3510),(3881,3512),(3882,3513),(3884,3514),(3885,3515),(3886,3516),(3887,3518),(3888,3519),(3890,3520),(3891,3521),(3892,3522),(3893,3524),(3894,3525),(3897,3526),(3898,3527),(3899,3528),(3900,3530),(3901,3531),(3903,3532),(3904,3533),(3905,3534),(3906,3536),(3907,3537),(3908,3538),(3911,3539),(3912,3541),(3913,3542),(3914,3543),(3915,3545),(3916,3546),(3918,3547),(3921,3548),(3922,3549),(3923,3550),(3924,3551),(3926,3552),(3927,3553),(3929,3554),(3931,3555),(3932,3558),(3933,3560),(3934,3561),(3935,3562),(3936,3563),(3937,3564),(3938,3565),(3939,3566),(3940,3567),(3941,3568),(3942,3570),(3943,3571),(3944,3574),(3945,3575),(3946,3576),(3947,3578),(3948,3579),(3949,3580),(3950,3582),(3951,3583),(3952,3584),(3953,3585),(3954,3586),(3955,3587),(3956,3588),(3957,3589),(3958,3590),(3959,3591),(3960,3592),(3961,3594),(3962,3595),(3963,3596),(3964,3597),(3965,3598),(3966,3600),(3968,3603),(3969,3604),(3970,3605),(3971,3606),(3972,3607),(3973,3608),(3976,3609),(3977,3611),(3978,3612),(3979,3613),(3980,3614),(3981,3615),(3983,3617),(3985,3621),(3986,3622),(3987,3623),(3988,3625),(3989,3626),(3990,3628),(3992,3631),(3993,3632),(3994,3633),(3995,3634),(3997,3635),(3998,3637),(4000,3641),(4001,3642),(4002,3643),(4005,3644),(4007,3645),(4008,3646),(4009,3647),(4011,3648),(4013,3650),(4015,3651),(4017,3655),(4018,3656),(4020,3657),(4021,3658),(4022,3659),(4023,3662),(4025,3665),(4026,3666),(4027,3667),(4028,3668),(4030,3669),(4031,3671),(4033,3677),(4035,3678),(4036,3679),(4037,3680),(4038,3681),(4039,3682),(4040,3683),(4041,3684),(4042,3685),(4043,3686),(4044,3687),(4045,3688),(4046,3689),(4047,3690),(4048,3691),(4049,3692),(4050,3694),(4051,3695),(4052,3696),(4053,3697),(4054,3698),(4055,3699),(4056,3700),(4057,3701),(4058,3702),(4059,3703),(4060,3704),(4061,3705),(4062,3706),(4063,3707),(4064,3708),(4065,3709),(4066,3710),(4067,3712),(4068,3713),(4069,3714),(4070,3715),(4071,3716),(4072,3718),(4073,3719),(4074,3720),(4075,3721),(4076,3722),(4077,3724),(4078,3725),(4079,3726),(4080,3727),(4081,3728),(4082,3729),(4083,3730),(4084,3731),(4085,3732),(4086,3733),(4088,3734),(4090,3736),(4091,3737),(4093,3739),(4094,3740),(4095,3741),(4096,3742),(4098,3743),(4099,3744),(4101,3745),(4103,3746),(4104,3749),(4105,3751),(4106,3752),(4107,3753),(4108,3754),(4109,3755),(4110,3756),(4112,3757),(4113,3759),(4114,3760),(4115,3761),(4116,3762),(4121,3764),(4122,3767),(4123,3768),(4124,3769),(4125,3770),(4127,3771),(4128,3772),(4129,3773),(4130,3774),(4131,3775),(4132,3776),(4133,3777),(4134,3778),(4135,3779),(4136,3780),(4137,3781),(4138,3782),(4139,3783),(4140,3785),(4141,3786),(4142,3787),(4144,3788),(4146,3789),(4152,3790),(4153,3791),(4156,3793),(4159,3796),(4161,3798),(4163,3799),(4164,3800),(4166,3801),(4168,3802),(4170,3803),(4173,3804),(4176,3805),(4178,3809),(4179,3810),(4180,3811),(4181,3812),(4182,3813),(4183,3814),(4184,3815),(4185,3816),(4186,3817),(4187,3818),(4188,3819),(4189,3820),(4190,3821),(4191,3822),(4192,3824),(4193,3825),(4194,3826),(4196,3827),(4198,3828),(4204,3829),(4205,3830),(4207,3832),(4208,3834),(4209,3835),(4212,3836),(4213,3837),(4214,3838),(4215,3839),(4216,3841),(4217,3842),(4218,3843),(4219,3844),(4220,3846),(4221,3847),(4222,3848),(4223,3849),(4224,3850),(4225,3851),(4226,3852),(4227,3853),(4228,3854),(4229,3855),(4233,3856),(4234,3857),(4235,3858),(4237,3860),(4239,3861),(4241,3865),(4242,3866),(4243,3867),(4244,3869),(4245,3870),(4246,3873),(4247,3874),(4248,3875),(4249,3876),(4250,3877),(4251,3878),(4252,3880),(4253,3882),(4254,3883),(4255,3884),(4256,3885),(4257,3887),(4258,3889),(4259,3891),(4260,3892),(4263,3893),(4267,3894),(4274,3897),(4275,3898),(4276,3899),(4277,3900),(4278,3901),(4280,3902),(4281,3904),(4283,3907),(4285,3908),(4286,3909),(4287,3910),(4288,3911),(4289,3912),(4290,3913),(4291,3914),(4292,3915),(4293,3916),(4294,3917),(4295,3918),(4296,3919),(4297,3920),(4299,3922),(4300,3923),(4301,3924),(4302,3925),(4303,3927),(4304,3928),(4305,3930),(4306,3932),(4307,3933),(4308,3934),(4309,3935),(4310,3936),(4311,3937),(4312,3938),(4313,3939),(4314,3940),(4315,3941),(4316,3942),(4317,3943),(4318,3944),(4319,3945),(4320,3946),(4321,3947),(4322,3948),(4323,3949),(4324,3950),(4325,3951),(4326,3952),(4327,3953),(4328,3954),(4329,3955),(4330,3956),(4331,3957),(4332,3958),(4333,3959),(4334,3960),(4335,3961),(4340,3964),(4341,3965),(4344,3966),(4345,3967),(4346,3968),(4347,3969),(4348,3970),(4349,3971),(4350,3972),(4351,3973),(4352,3974),(4353,3975),(4354,3976),(4355,3977),(4356,3978),(4357,3979),(4358,3980),(4359,3981),(4360,3982),(4361,3983),(4362,3984),(4363,3985),(4364,3986),(4366,3989),(4367,3990),(4369,3991),(4371,3992),(4373,3993),(4375,3994),(4377,3995),(4379,3996),(4380,3997),(4382,3998),(4384,4001),(4385,4002),(4386,4003),(4388,4004),(4390,4007),(4391,4008),(4392,4009),(4393,4010),(4394,4011),(4396,4013),(4397,4014),(4399,4015),(4400,4016),(4402,4017),(4404,4020),(4405,4021),(4406,4022),(4407,4023),(4408,4024),(4410,4026),(4411,4027),(4413,4028),(4415,4031),(4416,4032),(4418,4033),(4420,4034),(4422,4035),(4424,4036),(4426,4037),(4428,4038),(4430,4039),(4432,4040),(4434,4041),(4436,4042),(4438,4043),(4440,4044),(4442,4045),(4444,4046),(4446,4047),(4448,4054),(4450,4055),(4451,4056),(4452,4057),(4455,4058),(4456,4059),(4457,4060),(4458,4061),(4459,4062),(4460,4063),(4461,4064),(4462,4065),(4463,4066),(4464,4067),(4467,4068),(4471,4069),(4472,4070),(4473,4071),(4474,4072),(4475,4073),(4476,4074),(4477,4075),(4478,4076),(4479,4077),(4480,4078),(4483,4079),(4485,4080),(4486,4081),(4489,4082),(4491,4084),(4492,4085),(4493,4086),(4494,4087),(4495,4088),(4496,4090),(4497,4091),(4498,4092),(4499,4093),(4505,4095),(4506,4096),(4509,4098),(4510,4099),(4511,4100),(4512,4101),(4513,4102),(4514,4103),(4516,4104),(4521,4105),(4524,4106),(4525,4107),(4526,4109),(4527,4110),(4528,4111),(4529,4112),(4530,4113),(4531,4114),(4532,4115),(4533,4116),(4535,4117),(4538,4118),(4539,4119),(4540,4121),(4541,4122),(4542,4123),(4543,4124),(4544,4125),(4545,4126),(4546,4127),(4547,4128),(4548,4129),(4549,4130),(4552,4131),(4553,4132),(4554,4133),(4555,4134),(4556,4135),(4557,4136),(4558,4137),(4559,4138),(4560,4139),(4561,4140),(4562,4141),(4568,4143),(4569,4144),(4572,4146),(4573,4147),(4574,4148),(4575,4149),(4576,4150),(4577,4151),(4582,4152),(4585,4153),(4586,4154),(4587,4156),(4588,4157),(4589,4158),(4592,4159),(4595,4160),(4596,4161),(4597,4162),(4598,4163),(4599,4164),(4600,4166),(4601,4167),(4602,4168),(4603,4169),(4604,4170),(4605,4171),(4606,4172),(4607,4173),(4608,4174),(4609,4175),(4610,4176),(4611,4177),(4612,4178),(4613,4179),(4614,4182),(4615,4183),(4616,4185),(4617,4186),(4618,4187),(4619,4188),(4621,4189),(4624,4190),(4626,4191),(4627,4192),(4628,4193),(4629,4194),(4630,4195),(4631,4196),(4632,4197),(4633,4198),(4634,4199),(4635,4200),(4636,4201),(4637,4202),(4638,4203),(4639,4204),(4642,4205),(4644,4206),(4645,4207),(4648,4208),(4650,4210),(4651,4211),(4652,4212),(4653,4213),(4654,4214),(4656,4215),(4657,4216),(4659,4218),(4660,4219),(4661,4220),(4662,4221),(4663,4223),(4664,4224),(4665,4225),(4666,4226),(4667,4227),(4668,4228),(4671,4229),(4676,4230),(4679,4231),(4680,4232),(4681,4233),(4682,4235),(4683,4236),(4684,4237),(4686,4238),(4689,4239),(4691,4240),(4692,4241),(4693,4242),(4694,4243),(4695,4244),(4696,4246),(4697,4247),(4698,4248),(4699,4251),(4700,4252),(4701,4253),(4702,4254),(4703,4255),(4704,4256),(4705,4257),(4706,4258),(4707,4259),(4708,4260),(4709,4261),(4710,4262),(4711,4263),(4712,4264),(4713,4265),(4714,4266),(4715,4267),(4716,4268),(4717,4270),(4718,4271),(4719,4272),(4720,4273),(4721,4274),(4722,4275),(4723,4276),(4724,4277),(4725,4278),(4726,4279),(4727,4280),(4728,4281),(4729,4282),(4730,4283),(4732,4284),(4734,4285),(4737,4286),(4739,4287),(4740,4288),(4741,4289),(4744,4290),(4745,4293),(4746,4294),(4747,4295),(4748,4296),(4749,4298),(4750,4299),(4751,4300),(4752,4301),(4753,4302),(4754,4303),(4755,4304),(4756,4305),(4757,4306),(4758,4307),(4759,4308),(4760,4309),(4761,4310),(4762,4311),(4763,4312),(4766,4313),(4767,4316),(4768,4317),(4769,4318),(4770,4319),(4771,4320),(4772,4321),(4773,4322),(4774,4324),(4775,4325),(4776,4326),(4777,4327),(4778,4328),(4779,4330),(4780,4331),(4781,4332),(4782,4334),(4783,4335),(4784,4336),(4785,4337),(4786,4338),(4787,4340),(4789,4342),(4790,4343),(4791,4344),(4792,4345),(4793,4346),(4794,4347),(4795,4348),(4796,4349),(4797,4350),(4798,4351),(4799,4352),(4800,4353),(4801,4354),(4805,4355),(4808,4356),(4809,4357),(4810,4358),(4811,4359),(4812,4360),(4813,4363),(4814,4364),(4815,4365),(4816,4366),(4817,4367),(4818,4368),(4819,4369),(4820,4370),(4821,4371),(4822,4372),(4823,4373),(4824,4374),(4825,4375),(4826,4376),(4827,4377),(4828,4378),(4829,4379),(4830,4380),(4832,4381),(4833,4383),(4834,4384),(4835,4385),(4836,4386),(4837,4387),(4838,4388),(4839,4389),(4840,4390),(4841,4391),(4842,4393),(4843,4394),(4844,4395),(4845,4396),(4846,4397),(4847,4398),(4849,4399),(4851,4400),(4852,4402),(4853,4403),(4855,4404),(4857,4405),(4859,4407),(4860,4408),(4861,4409),(4862,4410),(4863,4411),(4864,4412),(4865,4413),(4866,4414),(4867,4415),(4868,4416),(4869,4417),(4870,4418),(4871,4419),(4872,4420),(4873,4422),(4874,4423),(4875,4424),(4876,4425),(4877,4426),(4878,4427),(4879,4428),(4880,4429),(4881,4430),(4882,4431),(4883,4432),(4884,4433),(4885,4434),(4886,4435),(4891,4436),(4892,4437),(4893,4438),(4894,4439),(4895,4440),(4896,4441),(4898,4443),(4899,4444),(4900,4445),(4901,4446),(4902,4447),(4903,4448),(4904,4449),(4905,4450),(4906,4451),(4907,4452),(4908,4453),(4909,4455),(4910,4456),(4911,4457),(4912,4458),(4913,4459),(4916,4460),(4917,4461),(4921,4463),(4924,4465),(4925,4466),(4926,4470),(4929,4471),(4932,4472),(4933,4473),(4934,4474),(4935,4475),(4936,4476),(4937,4477),(4938,4478),(4939,4479),(4940,4480),(4941,4481),(4942,4482),(4943,4483),(4944,4484),(4945,4485),(4948,4486),(4949,4487),(4950,4488),(4951,4489),(4952,4490),(4955,4491),(4958,4493),(4959,4494),(4960,4495),(4961,4496),(4962,4497),(4963,4498),(4964,4499),(4965,4500),(4966,4501),(4971,4502),(4972,4505),(4973,4506),(4974,4507),(4975,4508),(4976,4509),(4977,4510),(4978,4511),(4979,4512),(4984,4513),(4985,4515),(4986,4516),(4987,4517),(4988,4518),(4989,4520),(4991,4521),(4992,4522),(4993,4523),(4994,4524),(4995,4525),(4996,4526),(4997,4527),(4999,4528),(5001,4529),(5002,4530),(5003,4531),(5004,4532),(5005,4533),(5006,4536),(5007,4537),(5008,4538),(5009,4539),(5010,4540),(5011,4541),(5012,4542),(5013,4543),(5014,4544),(5017,4546),(5018,4548),(5019,4549),(5020,4550),(5021,4551),(5024,4552),(5025,4553),(5026,4555),(5027,4556),(5030,4557),(5031,4559),(5032,4560),(5033,4561),(5034,4562),(5035,4563),(5036,4564),(5037,4565),(5038,4566),(5040,4567),(5041,4568),(5042,4569),(5045,4570),(5046,4571),(5048,4573),(5051,4575),(5052,4576),(5053,4577),(5054,4578),(5055,4582),(5056,4583),(5057,4584),(5058,4585),(5059,4586),(5060,4587),(5061,4588),(5062,4589),(5063,4590),(5064,4591),(5065,4592),(5066,4593),(5069,4594),(5070,4595),(5071,4596),(5072,4597),(5077,4598),(5079,4599),(5080,4600),(5082,4601),(5084,4602),(5087,4603),(5092,4604),(5093,4605),(5094,4606),(5096,4607),(5097,4608),(5098,4609),(5100,4610),(5103,4611),(5104,4612),(5106,4613),(5107,4614),(5110,4615),(5111,4616),(5113,4617),(5114,4618),(5116,4619),(5117,4620),(5118,4621),(5122,4622),(5123,4623),(5124,4624),(5127,4625),(5128,4626),(5132,4627),(5134,4628),(5137,4629),(5139,4631),(5141,4632),(5142,4633),(5143,4634),(5144,4635),(5147,4636),(5148,4637),(5151,4638),(5152,4640),(5153,4641),(5154,4642),(5155,4643),(5156,4644),(5157,4645),(5158,4646),(5159,4647),(5161,4648),(5167,4649),(5168,4650),(5169,4654),(5170,4655),(5171,4656),(5172,4657),(5173,4658),(5174,4659),(5175,4660),(5176,4661),(5177,4662),(5178,4663),(5179,4664),(5180,4665),(5181,4666),(5182,4667),(5186,4668),(5187,4669),(5188,4671),(5189,4674),(5190,4675),(5191,4676),(5192,4677),(5197,4679),(5198,4681),(5199,4683),(5200,4684),(5201,4685),(5202,4686),(5203,4687),(5204,4688),(5205,4689),(5206,4690),(5207,4691),(5208,4692),(5209,4693),(5210,4694),(5211,4695),(5212,4696),(5213,4697),(5214,4698),(5215,4699),(5216,4700),(5218,4701),(5221,4702),(5222,4705),(5223,4706),(5224,4707),(5225,4708),(5226,4709),(5227,4711),(5228,4712),(5229,4713),(5230,4714),(5231,4715),(5232,4716),(5233,4717),(5234,4718),(5235,4719),(5236,4720),(5237,4721),(5238,4722),(5239,4723),(5240,4724),(5242,4725),(5243,4726),(5245,4728),(5246,4729),(5247,4730),(5248,4731),(5249,4732),(5250,4733),(5251,4734),(5252,4735),(5253,4736),(5254,4738),(5256,4740),(5257,4741),(5258,4742),(5260,4743),(5261,4744),(5263,4747),(5264,4748),(5265,4749),(5266,4750),(5267,4752),(5268,4753),(5269,4755),(5270,4756),(5271,4757),(5272,4758),(5273,4759),(5274,4760),(5275,4761),(5276,4762),(5278,4763),(5281,4764),(5282,4765),(5283,4767),(5284,4768),(5287,4769),(5288,4770),(5289,4771),(5290,4772),(5291,4773),(5292,4774),(5294,4775),(5295,4776),(5296,4777),(5297,4781),(5298,4782),(5299,4783),(5300,4784),(5301,4785),(5302,4786),(5303,4787),(5304,4788),(5305,4789),(5306,4790),(5307,4791),(5308,4792),(5309,4793),(5310,4794),(5311,4795),(5314,4796),(5316,4797),(5317,4798),(5318,4799),(5319,4800),(5320,4801),(5321,4803),(5322,4805),(5323,4810),(5324,4811),(5325,4812),(5326,4813),(5327,4814),(5328,4815),(5332,4817),(5333,4819),(5334,4820),(5335,4821),(5336,4822),(5337,4823),(5338,4824),(5339,4825),(5341,4826),(5344,4827),(5345,4828),(5346,4829),(5347,4830),(5349,4831),(5350,4832),(5351,4833),(5354,4834),(5355,4835),(5357,4837),(5360,4839),(5361,4840),(5362,4841),(5363,4844),(5364,4845),(5365,4846),(5366,4847),(5367,4848),(5368,4849),(5370,4852),(5372,4853),(5373,4854),(5374,4855),(5375,4856),(5376,4857),(5377,4858),(5380,4859),(5384,4860),(5385,4861),(5386,4862),(5387,4863),(5388,4864),(5393,4865),(5394,4866),(5397,4867),(5399,4869),(5402,4870),(5409,4871),(5410,4872),(5411,4873),(5412,4874),(5413,4875),(5414,4876),(5416,4879),(5417,4880),(5418,4881),(5419,4882),(5420,4883),(5421,4884),(5422,4886),(5423,4887),(5424,4888),(5425,4889),(5426,4890),(5427,4891),(5429,4892),(5432,4893),(5434,4894),(5435,4895),(5436,4896),(5437,4897),(5438,4898),(5439,4900),(5440,4901),(5441,4902),(5442,4903),(5443,4904),(5444,4905),(5445,4906),(5450,4907),(5451,4908),(5452,4909),(5453,4910),(5454,4911),(5455,4912),(5457,4913),(5460,4914),(5461,4915),(5462,4916),(5463,4917),(5464,4918),(5465,4919),(5466,4920),(5467,4921),(5468,4922),(5470,4923),(5471,4924),(5472,4925),(5474,4927),(5475,4928),(5476,4930),(5477,4931),(5478,4932),(5479,4933),(5482,4934),(5485,4935),(5486,4936),(5487,4937),(5488,4939),(5489,4940),(5490,4941),(5492,4942),(5493,4943),(5494,4944),(5495,4945),(5496,4946),(5501,4947),(5502,4950),(5503,4951),(5504,4952),(5506,4953),(5508,4955),(5509,4956),(5510,4957),(5511,4958),(5513,4960),(5514,4962),(5515,4963),(5516,4964),(5517,4965),(5518,4966),(5520,4967),(5521,4968),(5525,4970),(5526,4972),(5527,4973),(5528,4974),(5529,4975),(5530,4976),(5532,4978),(5533,4979),(5537,4980),(5540,4981),(5543,4982),(5544,4983),(5545,4986),(5546,4987),(5548,4989),(5549,4990),(5550,4991),(5551,4994),(5552,4995),(5553,4996),(5554,4997),(5555,4998),(5556,4999),(5557,5000),(5558,5001),(5559,5002),(5560,5003),(5561,5004),(5562,5005),(5563,5006),(5564,5007),(5566,5008),(5567,5009),(5568,5010),(5569,5011),(5570,5012),(5572,5013),(5576,5014),(5579,5015),(5580,5016),(5581,5017),(5582,5019),(5583,5020),(5584,5021),(5585,5022),(5586,5023),(5587,5024),(5588,5025),(5589,5026),(5590,5027),(5591,5028),(5592,5029),(5593,5030),(5594,5031),(5595,5032),(5596,5033),(5597,5034),(5598,5038),(5599,5039),(5600,5040),(5601,5041),(5602,5042),(5606,5043),(5609,5044),(5610,5045),(5611,5046),(5612,5048),(5613,5049),(5614,5050),(5615,5051),(5616,5052),(5620,5053),(5623,5054),(5624,5056),(5625,5057),(5626,5058),(5627,5060),(5628,5061),(5629,5062),(5630,5063),(5631,5064),(5632,5065),(5633,5066),(5634,5067),(5636,5068),(5639,5069),(5640,5070),(5641,5071),(5642,5073),(5644,5074),(5645,5075),(5647,5076),(5650,5077),(5651,5078),(5658,5079),(5665,5080),(5666,5081),(5668,5082),(5673,5083),(5677,5085),(5678,5086),(5679,5087),(5680,5088),(5682,5089),(5687,5090),(5690,5092),(5691,5093),(5692,5094),(5693,5095),(5694,5096),(5695,5097),(5696,5098),(5697,5099),(5698,5100),(5699,5102),(5700,5103),(5701,5104),(5702,5105),(5703,5106),(5704,5107),(5705,5109),(5706,5110),(5707,5111),(5708,5112),(5709,5113),(5710,5114),(5711,5115),(5712,5116),(5713,5117),(5714,5118),(5715,5119),(5716,5120),(5717,5121),(5718,5122),(5719,5123),(5720,5124),(5721,5125),(5722,5126),(5725,5127),(5727,5128),(5728,5129),(5729,5131),(5730,5132),(5731,5133),(5732,5134),(5733,5135),(5734,5136),(5735,5137),(5736,5138),(5737,5139),(5738,5140),(5739,5141),(5740,5142),(5741,5143),(5742,5144),(5743,5145),(5744,5146),(5745,5147),(5746,5148),(5747,5149),(5748,5150),(5751,5151),(5752,5152),(5753,5154),(5754,5155),(5755,5156),(5756,5157),(5757,5158),(5758,5159),(5759,5160),(5760,5161),(5761,5162),(5764,5163),(5765,5164),(5766,5165),(5767,5166),(5768,5167),(5769,5168),(5770,5169),(5771,5170),(5773,5171),(5774,5172),(5775,5173),(5776,5175),(5777,5176),(5778,5177),(5779,5179),(5780,5180),(5781,5181),(5782,5182),(5783,5183),(5784,5185),(5785,5186),(5786,5187),(5787,5188),(5788,5189),(5789,5190),(5790,5191),(5791,5192),(5792,5195),(5793,5196),(5794,5197),(5795,5198),(5796,5199),(5797,5200),(5798,5201),(5799,5202),(5800,5203),(5803,5204),(5804,5207),(5807,5209),(5808,5210),(5809,5211),(5810,5213),(5811,5214),(5812,5215),(5813,5216),(5814,5217),(5815,5218),(5818,5219),(5819,5221),(5820,5222),(5821,5223),(5822,5224),(5823,5225),(5824,5226),(5825,5227),(5828,5228),(5829,5229),(5830,5230),(5831,5231),(5832,5232),(5833,5233),(5834,5234),(5835,5235),(5838,5236),(5843,5237),(5844,5238),(5845,5239),(5846,5240),(5847,5241),(5848,5242),(5850,5243),(5853,5244),(5854,5245),(5856,5246),(5857,5247),(5858,5248),(5859,5249),(5860,5250),(5861,5251),(5865,5252),(5866,5253),(5867,5254),(5870,5255),(5871,5256),(5875,5257),(5878,5259),(5879,5260),(5880,5261),(5881,5262),(5882,5263),(5885,5264),(5886,5265),(5887,5267),(5888,5268),(5889,5269),(5890,5270),(5891,5271),(5892,5272),(5893,5273),(5894,5274),(5896,5275),(5902,5276),(5903,5277),(5904,5279),(5906,5283),(5908,5284),(5909,5285),(5911,5286),(5912,5287),(5913,5288),(5914,5289),(5915,5291),(5916,5293),(5917,5294),(5918,5295),(5919,5296),(5920,5298),(5921,5299),(5923,5302),(5925,5303),(5926,5304),(5927,5305),(5928,5306),(5929,5307),(5930,5308),(5931,5309),(5933,5310),(5936,5311),(5938,5312),(5939,5313),(5940,5314),(5941,5315),(5942,5316),(5943,5317),(5944,5318),(5945,5319),(5947,5320),(5950,5321),(5952,5322),(5953,5323),(5954,5324),(5955,5327),(5956,5328),(5958,5329),(5959,5330),(5963,5331),(5969,5333),(5970,5334),(5974,5335),(5981,5338),(5982,5339),(5986,5340),(5992,5342),(5993,5343),(5997,5344),(6003,5349),(6006,5350),(6007,5351),(6008,5352),(6010,5353),(6012,5354),(6019,5355),(6026,5356),(6028,5358),(6029,5359),(6030,5360),(6033,5361),(6034,5362),(6038,5365),(6039,5366),(6040,5367),(6041,5368),(6042,5369),(6043,5370),(6046,5374),(6047,5375),(6049,5376),(6050,5377),(6051,5378),(6054,5379),(6055,5380),(6056,5381),(6059,5383),(6062,5385),(6063,5386),(6067,5387),(6068,5388),(6071,5389),(6075,5390),(6078,5392),(6081,5393),(6082,5395),(6083,5396),(6084,5397),(6088,5398),(6089,5400),(6090,5401),(6093,5402),(6094,5403),(6096,5404),(6099,5405),(6100,5406),(6101,5407),(6102,5408),(6106,5409),(6107,5411),(6109,5413),(6110,5414),(6113,5415),(6114,5416),(6116,5417),(6119,5418),(6120,5419),(6121,5420),(6122,5422),(6123,5423),(6124,5424),(6125,5425),(6126,5426),(6127,5427),(6130,5428),(6132,5429),(6133,5430),(6135,5431),(6136,5433),(6137,5434),(6138,5435),(6139,5436),(6140,5437),(6141,5438),(6143,5439),(6146,5440),(6148,5441),(6150,5444),(6152,5445),(6153,5446),(6154,5447),(6155,5448),(6156,5449),(6157,5450),(6158,5451),(6160,5452),(6163,5453),(6165,5454),(6166,5455),(6167,5456),(6168,5457),(6169,5458),(6170,5459),(6171,5460),(6172,5461),(6173,5462),(6176,5463),(6178,5464),(6179,5465),(6183,5466),(6184,5467),(6185,5468),(6186,5469),(6188,5470),(6192,5471),(6193,5472),(6194,5473),(6195,5474),(6196,5475),(6197,5476),(6198,5477),(6199,5478),(6200,5479),(6202,5480),(6207,5481),(6208,5482),(6212,5483),(6213,5484),(6214,5485),(6215,5486),(6217,5487),(6218,5488),(6219,5489),(6220,5490),(6221,5491),(6222,5492),(6223,5493),(6224,5494),(6225,5495),(6226,5496),(6228,5497),(6233,5498),(6234,5499),(6235,5500),(6236,5501),(6237,5502),(6244,5503),(6250,5504),(6251,5505),(6256,5506),(6258,5507),(6262,5508),(6264,5509),(6268,5510),(6270,5511),(6274,5512),(6276,5513),(6278,5514),(6279,5515),(6280,5516),(6281,5517),(6282,5518),(6283,5519),(6284,5520),(6285,5521),(6287,5522),(6293,5524),(6294,5525),(6295,5526),(6296,5527),(6298,5528),(6299,5529),(6303,5530),(6309,5532),(6310,5533),(6314,5534),(6320,5536),(6323,5537),(6324,5538),(6325,5539),(6328,5540),(6329,5541),(6332,5544),(6333,5545),(6335,5546),(6336,5547),(6341,5548),(6342,5549),(6343,5550),(6346,5552),(6349,5554),(6350,5555),(6354,5556),(6355,5557),(6360,5558),(6364,5559),(6367,5561),(6372,5562),(6373,5564),(6374,5565),(6375,5566),(6376,5567),(6377,5568),(6378,5569),(6381,5570),(6383,5571),(6384,5572),(6386,5573),(6387,5576),(6388,5577),(6389,5578),(6390,5579),(6391,5580),(6392,5581),(6394,5582),(6397,5583),(6399,5584),(6401,5587),(6403,5588),(6404,5589),(6405,5590),(6406,5591),(6407,5592),(6408,5593),(6409,5594),(6411,5595),(6414,5596),(6416,5597),(6417,5598),(6418,5599),(6419,5600),(6420,5602),(6421,5603),(6422,5604),(6424,5605),(6425,5606),(6426,5607),(6427,5609),(6428,5610),(6429,5611),(6433,5612),(6439,5614),(6442,5615),(6443,5616),(6444,5617),(6445,5618),(6449,5621),(6452,5624),(6453,5625),(6455,5626),(6456,5627),(6457,5628),(6458,5629),(6461,5630),(6462,5631),(6469,5633),(6472,5634),(6473,5635),(6482,5638),(6485,5639),(6486,5640),(6494,5642),(6495,5643),(6500,5645),(6501,5646),(6504,5647),(6505,5648),(6506,5649),(6507,5650),(6508,5651),(6512,5652),(6515,5653),(6516,5654),(6519,5657),(6520,5658),(6521,5659),(6522,5660),(6523,5661),(6524,5662),(6527,5663),(6529,5664),(6530,5665),(6532,5666),(6533,5668),(6534,5669),(6535,5670),(6536,5671),(6537,5672),(6538,5673),(6540,5674),(6543,5675),(6545,5676),(6547,5679),(6549,5680),(6550,5681),(6551,5682),(6552,5683),(6553,5684),(6554,5685),(6555,5686),(6557,5687),(6560,5688),(6562,5689),(6563,5690),(6564,5691),(6565,5692),(6566,5693),(6567,5694),(6568,5695),(6569,5696),(6570,5698),(6575,5699),(6579,5700),(6580,5701),(6581,5702),(6582,5703),(6583,5704),(6584,5705),(6585,5706),(6586,5707),(6587,5708),(6588,5711),(6589,5712),(6590,5713),(6591,5714),(6592,5715),(6594,5717),(6595,5719),(6597,5720),(6599,5721),(6602,5722),(6603,5723),(6604,5724),(6605,5725),(6606,5726),(6608,5728),(6609,5730),(6610,5731),(6611,5732),(6612,5733),(6613,5734),(6614,5735),(6615,5736),(6618,5737),(6623,5739),(6624,5740),(6625,5741),(6626,5742),(6627,5743),(6628,5744),(6630,5745),(6633,5746),(6635,5747),(6638,5748),(6640,5751),(6642,5752),(6643,5753),(6644,5754),(6645,5755),(6646,5756),(6647,5757),(6648,5758),(6650,5759),(6653,5760),(6655,5761),(6656,5762),(6657,5763),(6658,5764),(6659,5765),(6660,5766),(6661,5767),(6662,5768),(6663,5769),(6668,5770),(6672,5771),(6673,5772),(6674,5773),(6675,5774),(6676,5775),(6677,5776),(6678,5777),(6679,5778),(6680,5779),(6681,5782),(6682,5783),(6683,5784),(6684,5785),(6685,5786),(6687,5788),(6688,5790),(6691,5791),(6692,5792),(6693,5793),(6694,5794),(6695,5795),(6697,5797),(6698,5799),(6699,5800),(6700,5801),(6701,5802),(6702,5803),(6703,5804),(6704,5805),(6707,5806),(6712,5808),(6713,5809),(6714,5810),(6715,5811),(6716,5812),(6717,5813),(6719,5814),(6722,5815),(6724,5816),(6727,5817),(6729,5820),(6731,5821),(6732,5822),(6733,5823),(6734,5824),(6735,5825),(6736,5826),(6737,5827),(6739,5828),(6742,5829),(6744,5830),(6745,5831),(6746,5832),(6747,5833),(6748,5834),(6749,5835),(6750,5836),(6752,5837),(6755,5838),(6757,5839),(6758,5840),(6759,5842),(6760,5843),(6761,5844),(6764,5845),(6765,5846),(6769,5848),(6770,5849),(6774,5851),(6775,5852),(6778,5853),(6779,5854),(6780,5855),(6783,5856),(6784,5857),(6785,5858),(6788,5859),(6790,5860),(6791,5861),(6796,5862),(6797,5863),(6803,5865),(6804,5866),(6805,5867),(6806,5868),(6807,5869),(6810,5870),(6811,5871),(6814,5872),(6815,5873),(6818,5874),(6819,5875),(6822,5879),(6823,5880),(6824,5881),(6825,5882),(6826,5883),(6827,5884),(6830,5885),(6832,5886),(6833,5887),(6835,5888),(6836,5890),(6837,5891),(6838,5892),(6839,5893),(6840,5894),(6841,5895),(6843,5896),(6846,5897),(6848,5898),(6850,5901),(6852,5902),(6853,5903),(6854,5904),(6855,5905),(6856,5906),(6857,5907),(6858,5908),(6860,5909),(6863,5910),(6865,5911),(6866,5912),(6867,5913),(6868,5914),(6869,5915),(6870,5916),(6871,5917),(6874,5918),(6876,5919),(6877,5920),(6878,5921),(6881,5922),(6882,5923),(6886,5925),(6887,5926),(6891,5928),(6892,5929),(6895,5930),(6896,5931),(6897,5932),(6900,5933),(6901,5934),(6902,5935),(6903,5936),(6904,5937),(6907,5938),(6908,5939),(6909,5940),(6910,5941),(6913,5942),(6914,5943),(6917,5946),(6918,5947),(6919,5948),(6920,5949),(6921,5950),(6922,5951),(6925,5952),(6927,5953),(6928,5954),(6930,5955),(6931,5957),(6932,5958),(6933,5959),(6934,5960),(6935,5961),(6936,5962),(6938,5963),(6941,5964),(6943,5965),(6945,5968),(6947,5969),(6948,5970),(6949,5971),(6950,5972),(6951,5973),(6952,5974),(6953,5975),(6955,5976),(6958,5977),(6960,5978),(6961,5979),(6962,5980),(6963,5981),(6964,5982),(6965,5983),(6966,5984),(6969,5985),(6971,5986),(6972,5987),(6973,5988),(6976,5989),(6977,5990),(6981,5992),(6982,5993),(6986,5995),(6987,5996),(6990,5997),(6991,5998),(6992,5999),(6995,6000),(6996,6001),(6997,6002),(6998,6003),(6999,6004),(7002,6005),(7003,6006),(7004,6007),(7005,6008),(7008,6009),(7009,6010),(7012,6013),(7013,6014),(7014,6015),(7015,6016),(7016,6017),(7017,6018),(7020,6019),(7022,6020),(7023,6021),(7025,6022),(7026,6024),(7027,6025),(7028,6026),(7029,6027),(7030,6028),(7031,6029),(7033,6030),(7036,6031),(7038,6032),(7040,6035),(7042,6036),(7043,6037),(7044,6038),(7045,6039),(7046,6040),(7047,6041),(7048,6042),(7050,6043),(7053,6044),(7055,6045),(7056,6046),(7061,6047),(7062,6048),(7063,6049),(7064,6050),(7065,6051),(7066,6052),(7067,6053),(7068,6054),(7069,6055),(7070,6056),(7071,6057),(7072,6058),(7073,6059),(7074,6060),(7075,6061),(7076,6062),(7077,6063),(7078,6064),(7079,6065),(7082,6066),(7087,6067),(7088,6069),(7089,6070),(7090,6071),(7091,6072),(7092,6073),(7093,6074),(7095,6075),(7098,6076),(7100,6077),(7102,6080),(7104,6081),(7105,6082),(7106,6083),(7107,6084),(7108,6085),(7109,6086),(7110,6087),(7112,6088),(7115,6089),(7117,6090),(7118,6091),(7123,6092),(7124,6093),(7125,6094),(7126,6095),(7127,6096),(7128,6097),(7129,6098),(7130,6099),(7131,6100),(7132,6101),(7133,6102),(7134,6103),(7135,6104),(7136,6105),(7137,6106),(7138,6107),(7139,6108),(7140,6109),(7141,6110),(7144,6111),(7149,6112),(7150,6114),(7151,6115),(7152,6116),(7153,6117),(7154,6118),(7155,6119),(7157,6120),(7160,6121),(7162,6122),(7164,6125),(7166,6126),(7167,6127),(7168,6128),(7169,6129),(7170,6130),(7171,6131),(7172,6132),(7174,6133),(7177,6134),(7179,6135),(7180,6136),(7185,6137),(7186,6138),(7187,6139),(7188,6140),(7189,6141),(7190,6142),(7191,6143),(7192,6144),(7193,6145),(7196,6146),(7197,6147),(7198,6148),(7199,6149),(7200,6150),(7201,6151),(7202,6152),(7203,6153),(7206,6154),(7207,6155),(7208,6156),(7209,6157),(7212,6158),(7213,6159),(7214,6160),(7215,6161),(7216,6162),(7219,6163),(7220,6164),(7221,6165),(7222,6166),(7223,6167),(7224,6168),(7225,6169),(7227,6170),(7228,6171),(7229,6172),(7230,6173),(7231,6174),(7232,6175),(7234,6177),(7237,6179),(7238,6180),(7239,6181),(7240,6182),(7241,6184),(7242,6185),(7243,6186),(7244,6187),(7245,6188),(7246,6189),(7248,6190),(7251,6191),(7253,6192),(7255,6195),(7257,6196),(7258,6197),(7259,6198),(7260,6199),(7261,6200),(7262,6201),(7263,6202),(7264,6203),(7265,6204),(7266,6205),(7267,6206),(7268,6207),(7270,6208),(7273,6209),(7274,6210),(7275,6211),(7277,6212),(7278,6214),(7279,6215),(7280,6216),(7281,6217),(7282,6218),(7283,6219),(7284,6220),(7285,6221),(7286,6222),(7287,6223),(7288,6224),(7289,6225),(7290,6226),(7291,6227),(7292,6228),(7295,6229),(7296,6230),(7297,6231),(7298,6233),(7299,6234),(7300,6236),(7301,6237),(7302,6238),(7303,6239),(7304,6240),(7307,6241),(7308,6242),(7309,6243),(7310,6244),(7311,6245),(7312,6246),(7313,6247),(7314,6248),(7315,6249),(7316,6250),(7318,6251),(7320,6252),(7321,6254),(7322,6255),(7323,6256),(7324,6257),(7325,6258),(7326,6259),(7327,6260),(7328,6261),(7329,6262),(7330,6263),(7332,6264),(7335,6265),(7336,6266),(7337,6267),(7339,6268),(7340,6270),(7341,6271),(7342,6272),(7343,6273),(7351,6274),(7352,6275),(7353,6276),(7354,6277),(7355,6278),(7356,6279),(7357,6280),(7360,6281),(7361,6282),(7362,6283),(7363,6286),(7364,6287),(7365,6289),(7366,6290),(7367,6291),(7368,6292),(7369,6293),(7370,6294),(7371,6295),(7372,6296),(7374,6297),(7376,6298),(7377,6300),(7378,6301),(7379,6302),(7380,6303),(7381,6304),(7383,6305),(7385,6306),(7386,6308),(7387,6309),(7388,6310),(7389,6311),(7390,6312),(7392,6313),(7393,6314),(7394,6315),(7395,6316),(7396,6317),(7398,6318),(7399,6319),(7400,6320),(7401,6321),(7402,6322),(7404,6323),(7407,6324),(7408,6325),(7410,6326),(7412,6327),(7413,6328),(7415,6329),(7417,6331),(7418,6332),(7420,6333),(7421,6335),(7422,6336),(7423,6337),(7424,6338),(7432,6339),(7433,6340),(7434,6341),(7435,6342),(7436,6343),(7437,6344),(7438,6345),(7441,6346),(7442,6347),(7443,6348),(7444,6351),(7445,6352),(7446,6354),(7447,6355),(7448,6356),(7449,6357),(7450,6360),(7451,6361),(7452,6362),(7453,6363),(7454,6364),(7455,6365),(7456,6366),(7457,6367),(7458,6368),(7459,6370),(7461,6371),(7462,6372),(7463,6373),(7466,6374),(7467,6375),(7471,6376),(7472,6377),(7473,6378),(7474,6379),(7475,6380),(7476,6381),(7477,6382),(7478,6383),(7479,6384),(7480,6385),(7481,6386),(7482,6387),(7483,6388),(7484,6389),(7485,6390),(7486,6391),(7487,6392),(7490,6393),(7493,6394),(7495,6395),(7496,6396),(7499,6397),(7502,6398),(7504,6399),(7505,6400),(7508,6401),(7511,6402),(7513,6403),(7514,6404),(7517,6405),(7523,6406),(7525,6407),(7526,6408),(7532,6409),(7533,6410),(7534,6411),(7536,6412),(7542,6414),(7546,6416),(7547,6417),(7548,6418),(7550,6419),(7556,6421),(7560,6423),(7561,6424),(7564,6425),(7565,6426),(7569,6428),(7572,6430),(7574,6432),(7575,6433),(7576,6434),(7577,6435),(7578,6436),(7579,6437),(7580,6438),(7581,6439),(7583,6440),(7584,6441),(7585,6442),(7586,6443),(7587,6444),(7589,6446),(7590,6447),(7591,6449),(7592,6450),(7593,6451),(7600,6453),(7603,6454),(7606,6455),(7608,6457),(7609,6458),(7610,6459),(7617,6461),(7620,6462),(7623,6463),(7625,6465),(7626,6466),(7629,6467),(7632,6468),(7634,6469),(7635,6470),(7638,6471),(7644,6472),(7646,6473),(7647,6474),(7653,6475),(7654,6476),(7655,6477),(7657,6478),(7663,6480),(7666,6482),(7667,6483),(7668,6484),(7677,6485),(7678,6486),(7682,6487),(7683,6488),(7687,6489),(7691,6490),(7693,6492),(7696,6494),(7697,6495),(7700,6496),(7701,6497),(7709,6498),(7713,6500),(7721,6501),(7724,6503),(7725,6505),(7726,6506),(7727,6507),(7728,6508),(7729,6509),(7730,6510),(7731,6511),(7734,6512),(7740,6513),(7741,6514),(7742,6518),(7743,6519),(7744,6520),(7745,6521),(7746,6522),(7747,6523),(7749,6524),(7751,6525),(7752,6527),(7753,6528),(7754,6529),(7755,6530),(7756,6531),(7757,6532),(7758,6533),(7759,6534),(7760,6535),(7761,6536),(7762,6537),(7763,6538),(7765,6539),(7768,6540),(7769,6541),(7770,6542),(7771,6543),(7772,6544),(7773,6545),(7779,6546),(7780,6547),(7781,6548),(7783,6549),(7786,6550),(7787,6551),(7789,6552),(7792,6553),(7794,6555),(7795,6556),(7797,6557),(7798,6559),(7799,6560),(7800,6561),(7802,6563),(7803,6565),(7804,6566),(7805,6567),(7806,6568),(7808,6569),(7809,6570),(7811,6571),(7812,6572),(7819,6574),(7820,6576),(7821,6577),(7822,6578),(7823,6579),(7824,6580),(7827,6581),(7831,6582),(7835,6583),(7836,6585),(7837,6586),(7838,6587),(7839,6588),(7840,6589),(7841,6590),(7844,6591),(7845,6592),(7846,6593),(7847,6598),(7848,6600),(7850,6603),(7852,6604),(7853,6605),(7855,6606),(7856,6607),(7857,6608),(7858,6609),(7859,6610),(7860,6611),(7861,6612),(7862,6613),(7863,6614),(7864,6615),(7865,6616),(7868,6617),(7869,6619),(7870,6620),(7871,6621),(7872,6622),(7873,6623),(7876,6624),(7877,6625),(7878,6627),(7879,6628),(7880,6629),(7881,6630),(7882,6631),(7883,6632),(7885,6633),(7886,6634),(7888,6638),(7890,6639),(7891,6640),(7892,6641),(7893,6642),(7894,6643),(7895,6644),(7896,6645),(7897,6646),(7898,6647),(7899,6648),(7900,6649),(7902,6650),(7905,6651),(7906,6652),(7911,6653),(7912,6654),(7913,6655),(7914,6656),(7915,6658),(7916,6659),(7917,6661),(7918,6662),(7919,6663),(7920,6664),(7921,6665),(7924,6666),(7925,6667),(7926,6668),(7927,6669),(7928,6670),(7929,6671),(7930,6672),(7931,6673),(7932,6674),(7934,6675),(7936,6676),(7937,6678),(7938,6679),(7939,6680),(7940,6681),(7941,6682),(7942,6683),(7943,6684),(7944,6685),(7945,6686),(7946,6687),(7948,6688),(7951,6689),(7952,6690),(7953,6691),(7958,6692),(7959,6693),(7960,6694),(7961,6696),(7966,6697),(7967,6698),(7970,6699),(7971,6700),(7972,6703),(7973,6704),(7974,6706),(7975,6707),(7976,6708),(7977,6709),(7978,6712),(7979,6713),(7980,6714),(7983,6716),(7984,6717),(7986,6719),(7987,6721),(7988,6722),(7989,6723),(7990,6724),(7992,6725),(7994,6726),(7995,6728),(7996,6729),(7997,6730),(7998,6731),(7999,6732),(8000,6733),(8001,6734),(8002,6735),(8003,6736),(8004,6737),(8005,6738),(8006,6739),(8007,6740),(8010,6741),(8013,6742),(8014,6744),(8015,6745),(8017,6746),(8018,6747),(8019,6748),(8020,6750),(8023,6751),(8024,6754),(8025,6755),(8027,6756),(8028,6762),(8029,6763),(8030,6764),(8031,6765),(8032,6766),(8033,6767),(8034,6768),(8035,6769),(8036,6770),(8037,6771),(8038,6772),(8039,6773),(8041,6774),(8042,6775),(8043,6776),(8044,6777),(8046,6778),(8049,6779),(8050,6780),(8051,6781),(8052,6782),(8053,6783),(8055,6784),(8058,6785),(8059,6786),(8060,6787),(8061,6788),(8064,6789),(8065,6790),(8066,6791),(8068,6792),(8071,6793),(8072,6794),(8075,6795),(8077,6797),(8080,6798),(8081,6800),(8082,6805),(8083,6806),(8084,6807),(8085,6808),(8086,6809),(8087,6810),(8088,6811),(8089,6812),(8090,6813),(8091,6815),(8093,6816),(8096,6817),(8097,6818),(8101,6819),(8102,6820),(8103,6821),(8105,6822),(8106,6823),(8107,6824),(8108,6825),(8109,6826),(8110,6827),(8111,6828),(8112,6829),(8113,6830),(8118,6831),(8119,6832),(8120,6833),(8121,6835),(8122,6836),(8123,6837),(8124,6838),(8125,6839),(8126,6840),(8127,6841),(8128,6842),(8129,6843),(8130,6844),(8132,6846),(8134,6850),(8136,6853),(8137,6854),(8145,6855),(8159,6856),(8177,6857),(8192,6858),(8194,6860),(8195,6861),(8203,6862),(8217,6863),(8235,6864),(8250,6865),(8252,6867),(8253,6868),(8267,6869),(8285,6870),(8300,6871),(8302,6873),(8303,6874),(8310,6875),(8316,6876),(8321,6878),(8322,6879),(8329,6881),(8330,6882),(8340,6883),(8354,6884),(8369,6885),(8371,6887),(8372,6888),(8382,6889),(8397,6890),(8399,6892),(8400,6893),(8402,6895),(8403,6896),(8417,6897),(8436,6898),(8439,6901),(8453,6902),(8472,6903),(8474,6905),(8475,6909),(8476,6910),(8477,6911),(8478,6912),(8479,6913),(8481,6914),(8483,6915),(8484,6917),(8485,6918),(8486,6919),(8487,6920),(8488,6921),(8489,6922),(8490,6923),(8491,6924),(8492,6925),(8493,6926),(8494,6927),(8495,6928),(8497,6929),(8500,6930),(8501,6931),(8502,6932),(8503,6933),(8504,6934),(8505,6935),(8506,6936),(8512,6937),(8513,6938),(8514,6939),(8515,6940),(8520,6941),(8521,6942),(8522,6943),(8523,6945),(8528,6946),(8529,6947),(8532,6948),(8533,6949),(8534,6951),(8535,6952),(8536,6953),(8537,6954),(8538,6955),(8539,6956),(8540,6957),(8541,6958),(8542,6959),(8549,6960),(8551,6962),(8552,6964),(8553,6965),(8554,6967),(8555,6968),(8556,6969),(8557,6970),(8558,6971),(8559,6972),(8560,6973),(8561,6974),(8562,6975),(8563,6976),(8564,6977),(8565,6978),(8567,6980),(8568,6981),(8569,6982),(8570,6983),(8571,6984),(8573,6987),(8574,6989),(8575,6990),(8576,6991),(8577,6992),(8584,6993),(8586,6995),(8587,6997),(8588,7002),(8589,7005),(8590,7006),(8591,7007),(8593,7010),(8595,7011),(8596,7012),(8597,7013),(8598,7014),(8599,7015),(8600,7016),(8601,7017),(8602,7018),(8603,7019),(8605,7021),(8606,7022),(8607,7024),(8608,7025),(8609,7026),(8610,7027),(8611,7028),(8612,7029),(8613,7031),(8614,7033),(8615,7034),(8616,7035),(8617,7036),(8618,7037),(8620,7039),(8622,7047),(8623,7048),(8624,7049),(8625,7050),(8626,7051),(8627,7052),(8628,7054),(8630,7055),(8631,7056),(8632,7057),(8634,7060),(8635,7061),(8638,7062),(8641,7063),(8644,7064),(8647,7065),(8649,7068),(8650,7069),(8651,7070),(8652,7071),(8654,7072),(8655,7073),(8657,7074),(8659,7076),(8661,7079),(8662,7080),(8663,7081),(8664,7082),(8666,7083),(8667,7084),(8668,7086),(8670,7089),(8671,7090),(8672,7091),(8673,7092),(8675,7093),(8676,7094),(8677,7096),(8679,7099),(8680,7100),(8681,7101),(8682,7102),(8684,7103),(8685,7104),(8687,7105),(8690,7106),(8691,7108),(8693,7112),(8694,7113),(8695,7114),(8696,7115),(8697,7116),(8698,7117),(8699,7118),(8704,7119),(8706,7120),(8707,7121),(8708,7122),(8709,7123),(8710,7124),(8712,7125),(8713,7126),(8714,7128),(8715,7129),(8718,7130),(8719,7132),(8721,7135),(8722,7136),(8723,7137),(8724,7138),(8725,7139),(8727,7140),(8729,7141),(8731,7145),(8733,7146),(8734,7147),(8735,7148),(8736,7149),(8737,7150),(8738,7151),(8739,7152),(8740,7153),(8745,7154),(8747,7155),(8748,7156),(8749,7157),(8750,7158),(8751,7159),(8752,7160),(8753,7161),(8756,7162),(8757,7164),(8758,7165),(8759,7166),(8760,7167),(8761,7168),(8762,7169),(8765,7170),(8766,7171),(8767,7172),(8769,7173),(8770,7175),(8771,7176),(8772,7177),(8773,7178),(8774,7179),(8775,7180),(8776,7181),(8777,7182),(8778,7183),(8779,7184),(8780,7185),(8781,7186),(8782,7187),(8783,7188),(8784,7189),(8785,7190),(8786,7191),(8787,7192),(8788,7193),(8789,7194),(8791,7195),(8796,7196),(8797,7197),(8798,7198),(8802,7199),(8803,7200),(8805,7201),(8807,7202),(8808,7204),(8809,7205),(8810,7206),(8811,7207),(8814,7208),(8815,7209),(8816,7210),(8819,7211),(8820,7212),(8823,7213),(8824,7214),(8829,7215),(8830,7217),(8831,7218),(8833,7219),(8838,7220),(8843,7221),(8844,7222),(8845,7223),(8849,7224),(8851,7225),(8852,7227),(8854,7230),(8856,7231),(8861,7232),(8867,7235),(8868,7236),(8869,7237),(8870,7238),(8871,7239),(8872,7240),(8873,7241),(8874,7242),(8875,7243),(8877,7244),(8880,7245),(8881,7246),(8882,7247),(8883,7248),(8884,7249),(8885,7250),(8888,7251),(8889,7254),(8890,7255),(8891,7256),(8892,7257),(8893,7258),(8894,7259),(8895,7261),(8896,7262),(8897,7263),(8898,7264),(8899,7265),(8901,7267),(8902,7270),(8903,7271),(8906,7272),(8909,7273),(8910,7274),(8911,7275),(8912,7276),(8913,7277),(8916,7278),(8919,7280),(8923,7283),(8924,7286),(8925,7287),(8928,7288),(8929,7290),(8930,7291),(8931,7292),(8932,7293),(8933,7294),(8934,7295),(8935,7296),(8936,7297),(8937,7298),(8939,7299),(8943,7300),(8948,7301),(8949,7302),(8950,7303),(8951,7304),(8952,7305),(8957,7306),(8958,7307),(8960,7308),(8962,7309),(8963,7311),(8964,7312),(8965,7313),(8966,7314),(8969,7315),(8970,7316),(8971,7317),(8974,7318),(8975,7319),(8978,7320),(8979,7321),(8984,7322),(8985,7324),(8986,7325),(8988,7326),(8989,7327),(8991,7328),(8996,7330),(9000,7331),(9005,7332),(9006,7334),(9007,7335),(9008,7336),(9009,7337),(9014,7338),(9016,7339),(9017,7341),(9019,7344),(9021,7345),(9022,7346),(9024,7347),(9025,7348),(9026,7349),(9027,7350),(9029,7353),(9032,7354),(9033,7355),(9034,7356),(9035,7357),(9036,7358),(9038,7360),(9039,7363),(9040,7365),(9041,7366),(9042,7367),(9043,7368),(9044,7369),(9046,7370),(9049,7371),(9050,7372),(9051,7373),(9052,7374),(9053,7375),(9054,7376),(9055,7377),(9056,7378),(9057,7379),(9059,7381),(9060,7383),(9062,7385),(9063,7386),(9064,7387),(9065,7388),(9066,7389),(9067,7390),(9069,7392),(9070,7394),(9071,7396),(9072,7397),(9073,7398),(9074,7399),(9075,7400),(9077,7401),(9080,7402),(9081,7403),(9082,7404),(9083,7405),(9084,7406),(9085,7407),(9086,7408),(9087,7409),(9088,7410),(9089,7411),(9090,7412),(9091,7413),(9092,7414),(9093,7415),(9094,7416),(9095,7417),(9098,7418),(9099,7419),(9103,7421),(9105,7425),(9106,7426),(9107,7427),(9109,7430),(9110,7431),(9111,7433),(9112,7434),(9115,7435),(9116,7437),(9118,7438),(9120,7441),(9122,7442),(9123,7443),(9124,7444),(9125,7445),(9126,7446),(9127,7447),(9128,7448),(9131,7449),(9132,7450),(9135,7451),(9138,7452),(9139,7453),(9141,7455),(9142,7456),(9143,7457),(9144,7458),(9145,7460),(9146,7461),(9147,7462),(9148,7463),(9150,7466),(9151,7467),(9153,7468),(9155,7469),(9156,7470),(9157,7471),(9158,7472),(9159,7473),(9161,7474),(9163,7475),(9165,7476),(9166,7478),(9168,7481),(9169,7482),(9170,7483),(9171,7484),(9172,7485),(9173,7486),(9175,7487),(9177,7488),(9178,7490),(9179,7492),(9181,7493),(9182,7494),(9183,7495),(9184,7496),(9185,7497),(9187,7498),(9189,7499),(9191,7500),(9193,7501),(9194,7503),(9196,7506),(9197,7507),(9198,7508),(9199,7509),(9200,7510),(9201,7511),(9202,7512),(9203,7513),(9204,7514),(9205,7515),(9207,7516),(9208,7517),(9209,7518),(9210,7520),(9211,7521),(9212,7522),(9213,7524),(9214,7525),(9215,7526),(9216,7527),(9218,7528),(9219,7529),(9220,7530),(9222,7533),(9223,7534),(9224,7535),(9225,7537),(9226,7538),(9227,7540),(9229,7543),(9230,7544),(9231,7545),(9232,7546),(9233,7547),(9234,7548),(9235,7549),(9236,7550),(9242,7551),(9248,7552),(9252,7553),(9253,7554),(9254,7555),(9255,7556),(9256,7557),(9257,7559),(9258,7560),(9259,7561),(9260,7563),(9261,7564),(9262,7565),(9263,7566),(9264,7567),(9265,7569),(9266,7570),(9267,7571),(9268,7572),(9269,7573),(9270,7574),(9271,7575),(9274,7576),(9277,7577),(9278,7579),(9280,7581),(9281,7583),(9284,7585),(9285,7587),(9287,7590),(9288,7591),(9290,7592),(9291,7593),(9292,7594),(9293,7595),(9295,7596),(9297,7597),(9299,7601),(9300,7602),(9301,7603),(9302,7604),(9303,7605),(9304,7606),(9306,7607),(9308,7608),(9309,7610),(9310,7612),(9313,7613),(9314,7614),(9317,7615),(9320,7616),(9321,7618),(9322,7619),(9325,7620),(9326,7622),(9327,7623),(9329,7624),(9332,7625),(9334,7626),(9335,7628),(9337,7629),(9340,7632),(9342,7633),(9343,7634),(9344,7635),(9345,7636),(9346,7637),(9347,7638),(9350,7640),(9351,7641),(9352,7642),(9353,7643),(9354,7644),(9356,7645),(9358,7650),(9360,7651),(9361,7652),(9362,7653),(9365,7654),(9368,7655),(9369,7657),(9370,7658),(9371,7659),(9372,7660),(9373,7661),(9374,7662),(9375,7663),(9376,7664),(9377,7665),(9378,7666),(9379,7667),(9381,7668),(9382,7669),(9383,7670),(9384,7671),(9385,7672),(9386,7673),(9387,7674),(9388,7675),(9389,7676),(9390,7677),(9391,7678),(9392,7679),(9393,7680),(9394,7681),(9395,7682),(9396,7683),(9397,7684),(9398,7685),(9399,7686),(9401,7687),(9402,7688),(9403,7689),(9404,7690),(9406,7692),(9407,7693),(9409,7694),(9410,7695),(9411,7696),(9412,7697),(9413,7700),(9414,7703),(9415,7704),(9416,7705),(9417,7706),(9418,7707),(9419,7708),(9420,7709),(9421,7710),(9422,7711),(9423,7712),(9424,7713),(9426,7714),(9427,7715),(9428,7716),(9430,7717),(9431,7718),(9432,7719),(9433,7720),(9434,7721),(9435,7722),(9436,7723),(9437,7724),(9438,7725),(9439,7728),(9440,7729),(9441,7730),(9442,7731),(9443,7732),(9444,7733),(9445,7736),(9446,7737),(9447,7738),(9448,7739),(9449,7740),(9452,7741),(9453,7742),(9454,7743),(9455,7744),(9456,7745),(9459,7747),(9461,7749),(9463,7750),(9464,7751),(9468,7752),(9471,7753),(9472,7754),(9475,7755),(9480,7756),(9481,7758),(9485,7759),(9489,7760),(9493,7761),(9496,7762),(9497,7763),(9500,7764),(9505,7765),(9506,7767),(9510,7768),(9511,7769),(9512,7770),(9513,7771),(9517,7772),(9518,7773),(9519,7774),(9521,7775),(9522,7776),(9523,7777),(9527,7778),(9528,7779),(9529,7780),(9533,7781),(9537,7782),(9542,7783),(9544,7784),(9545,7786),(9549,7787),(9550,7788),(9551,7789),(9553,7790),(9555,7791),(9556,7792),(9558,7793),(9560,7796),(9561,7797),(9563,7798),(9564,7799),(9565,7800),(9566,7801),(9567,7802),(9568,7803),(9569,7804),(9572,7805),(9574,7807),(9577,7808),(9578,7809),(9579,7810),(9582,7811),(9583,7813),(9585,7814),(9586,7815),(9588,7816),(9589,7817),(9590,7818),(9591,7819),(9592,7820),(9593,7821),(9594,7822),(9595,7823),(9596,7824),(9597,7825),(9598,7826),(9599,7828),(9600,7830),(9601,7831),(9602,7832),(9603,7833),(9604,7834),(9605,7835),(9607,7837),(9608,7840),(9609,7841),(9610,7842),(9611,7843),(9612,7844),(9613,7845),(9614,7846),(9615,7847),(9616,7849),(9617,7852),(9618,7853),(9619,7854),(9621,7856),(9622,7857),(9623,7858),(9624,7859),(9627,7860),(9628,7862),(9629,7865),(9630,7866),(9631,7867),(9632,7868),(9633,7869),(9634,7870),(9636,7871),(9638,7872),(9639,7874),(9640,7876),(9641,7877),(9642,7878),(9643,7879),(9644,7880),(9645,7881),(9649,7882),(9650,7883),(9652,7884),(9653,7885),(9654,7886),(9658,7887),(9659,7888),(9660,7889),(9664,7890),(9665,7891),(9666,7892),(9668,7893),(9669,7895),(9670,7896),(9671,7897),(9672,7898),(9673,7899),(9674,7900),(9675,7901),(9676,7902),(9677,7903),(9678,7904),(9679,7905),(9680,7906),(9681,7907),(9684,7908),(9686,7910),(9687,7911),(9689,7912),(9690,7913),(9691,7914),(9692,7915),(9693,7916),(9694,7917),(9695,7918),(9696,7919),(9697,7920),(9698,7921),(9699,7922),(9700,7923),(9701,7924),(9702,7925),(9705,7926),(9708,7928),(9710,7930),(9711,7931),(9713,7932),(9714,7933),(9715,7934),(9716,7935),(9717,7936),(9718,7937),(9719,7938),(9720,7940),(9721,7941),(9722,7942),(9723,7943),(9724,7944),(9725,7945),(9726,7946),(9728,7948),(9729,7949),(9730,7950),(9731,7951),(9732,7952),(9733,7953),(9736,7954),(9739,7956),(9741,7958),(9742,7959),(9744,7960),(9745,7961),(9746,7962),(9747,7963),(9748,7964),(9749,7965),(9750,7966),(9751,7967),(9752,7969),(9753,7970),(9754,7971),(9755,7972),(9756,7975),(9757,7976),(9758,7977),(9759,7978),(9760,7979),(9761,7980),(9762,7981),(9765,7983),(9766,7984),(9768,7985),(9771,7986),(9772,7987),(9773,7988),(9774,7989),(9775,7990),(9776,7992),(9779,7993),(9780,7994),(9783,7995),(9784,7996),(9787,7998),(9788,7999),(9793,8000),(9798,8002),(9800,8005),(9801,8006),(9802,8007),(9803,8009),(9804,8011),(9805,8012),(9806,8015),(9807,8016),(9808,8017),(9809,8018),(9810,8019),(9811,8020),(9812,8021),(9813,8022),(9814,8023),(9815,8024),(9816,8025),(9817,8026),(9818,8027),(9819,8028),(9820,8029),(9821,8030),(9822,8031),(9826,8032),(9827,8033),(9830,8034),(9831,8035),(9833,8036),(9834,8037),(9835,8038),(9836,8039),(9840,8040),(9841,8041),(9843,8042),(9844,8043),(9845,8044),(9846,8045),(9847,8046),(9848,8047),(9849,8048),(9850,8049),(9851,8050),(9852,8051),(9853,8054),(9854,8055),(9855,8056),(9856,8057),(9857,8060),(9858,8061),(9859,8062),(9860,8063),(9861,8064),(9862,8065),(9863,8066),(9864,8067),(9865,8068),(9866,8069),(9867,8070),(9868,8071),(9871,8072),(9873,8073),(9874,8074),(9875,8075),(9876,8076),(9877,8079),(9878,8080),(9879,8081),(9880,8082),(9881,8083),(9882,8084),(9883,8085),(9884,8086),(9885,8087),(9886,8088),(9887,8089),(9888,8090),(9891,8091),(9892,8092),(9893,8094),(9894,8095),(9895,8096),(9896,8097),(9897,8099),(9898,8100),(9899,8101),(9900,8102),(9901,8104),(9902,8105),(9903,8106),(9904,8107),(9905,8108),(9906,8109),(9907,8110),(9908,8111),(9909,8112),(9912,8113),(9914,8114),(9915,8116),(9916,8117),(9917,8119),(9918,8121),(9919,8122),(9920,8123),(9921,8124),(9922,8125),(9923,8126),(9926,8127),(9927,8128),(9928,8129),(9929,8130),(9930,8132),(9931,8134),(9932,8135),(9933,8137),(9937,8138),(9942,8139),(9944,8140),(9945,8142),(9946,8144),(9947,8145),(9948,8146),(9949,8147),(9950,8148),(9951,8149),(9955,8150),(9956,8151),(9957,8152),(9958,8155),(9959,8156),(9962,8157),(9965,8158),(9968,8160),(9969,8163),(9970,8164),(9971,8165),(9975,8166),(9976,8167),(9977,8168),(9981,8170),(9982,8171),(9984,8172),(9985,8173),(9986,8174),(9987,8175),(9988,8176),(9989,8177),(9990,8178),(9991,8179),(9992,8180),(9993,8181),(9994,8182),(9995,8183),(9996,8184),(9997,8185),(10000,8186),(10002,8188),(10003,8189),(10004,8190),(10005,8193),(10006,8194),(10007,8195),(10008,8197),(10009,8198),(10010,8199),(10011,8200),(10012,8201),(10013,8202),(10018,8203),(10020,8204),(10021,8206),(10022,8207),(10024,8209),(10025,8210),(10029,8211),(10031,8212),(10032,8213),(10033,8214),(10034,8215),(10035,8216),(10036,8217),(10037,8218),(10042,8219),(10045,8220),(10046,8222),(10048,8224),(10049,8225),(10050,8226),(10051,8227),(10052,8228),(10053,8229),(10054,8230),(10059,8231),(10060,8232),(10062,8233),(10063,8234),(10064,8236),(10065,8238),(10067,8242),(10068,8243),(10072,8244),(10074,8245),(10075,8246),(10079,8248),(10080,8249),(10081,8250),(10082,8251),(10084,8252),(10085,8253),(10086,8255),(10087,8258),(10088,8259),(10089,8260),(10090,8261),(10091,8262),(10095,8263),(10096,8264),(10099,8265),(10100,8266),(10103,8267),(10106,8268),(10107,8270),(10108,8271),(10109,8273),(10110,8274),(10112,8275),(10113,8276),(10114,8277),(10115,8278),(10118,8279),(10119,8280),(10123,8282),(10124,8284),(10125,8287),(10126,8288),(10127,8289),(10128,8290),(10129,8291),(10130,8292),(10131,8293),(10132,8294),(10133,8297),(10134,8298),(10135,8299),(10136,8300),(10137,8301),(10138,8302),(10140,8303),(10141,8306),(10142,8307),(10143,8308),(10144,8309),(10145,8310),(10146,8311),(10147,8312),(10152,8314),(10154,8316),(10155,8319),(10156,8320),(10158,8324),(10159,8325),(10160,8326),(10161,8327),(10162,8328),(10163,8329),(10164,8330),(10165,8331),(10167,8332),(10168,8334),(10169,8335),(10170,8336),(10171,8337),(10172,8338),(10174,8340),(10175,8342),(10176,8344),(10177,8346),(10180,8349),(10182,8350),(10183,8351),(10186,8352),(10187,8353),(10188,8354),(10189,8356),(10190,8357),(10191,8358),(10192,8359),(10193,8360),(10195,8361),(10197,8362),(10199,8363),(10200,8365),(10201,8366),(10202,8367),(10203,8368),(10204,8369),(10205,8370),(10206,8371),(10207,8373),(10208,8374),(10210,8376),(10211,8377),(10212,8378),(10213,8379),(10214,8380),(10215,8382),(10216,8383),(10221,8384),(10223,8385),(10224,8386),(10225,8388),(10226,8389),(10227,8390),(10228,8391),(10229,8392),(10230,8393),(10231,8394),(10232,8395),(10233,8396),(10234,8397),(10235,8398),(10236,8399),(10237,8400),(10238,8402),(10243,8403),(10244,8404),(10245,8405),(10246,8406),(10247,8407),(10248,8408),(10250,8409),(10251,8410),(10252,8412),(10253,8413),(10254,8414),(10255,8415),(10256,8416),(10257,8418),(10258,8419),(10259,8420),(10260,8421),(10261,8423),(10264,8424),(10265,8427),(10266,8430),(10267,8431),(10268,8432),(10269,8433),(10270,8434),(10271,8435),(10276,8436),(10278,8437),(10279,8438),(10280,8439),(10281,8440),(10282,8441),(10284,8442),(10285,8443),(10286,8445),(10287,8446),(10288,8447),(10289,8448),(10290,8449),(10291,8450),(10292,8451),(10293,8453),(10294,8455),(10297,8456),(10298,8458),(10299,8462),(10300,8463),(10301,8464),(10302,8465),(10303,8466),(10304,8467),(10305,8468),(10306,8469),(10307,8470),(10308,8471),(10309,8472),(10310,8473),(10311,8474),(10312,8475),(10315,8476),(10317,8478),(10318,8480),(10319,8481),(10320,8482),(10321,8483),(10323,8484),(10324,8485),(10325,8486),(10330,8487),(10332,8488),(10333,8489),(10334,8490),(10335,8491),(10336,8492),(10337,8493),(10338,8494),(10339,8495),(10340,8496),(10343,8497),(10346,8498),(10351,8500),(10353,8503),(10356,8504),(10357,8505),(10358,8506),(10361,8507),(10362,8508),(10363,8509),(10365,8510),(10366,8512),(10368,8513),(10369,8514),(10370,8515),(10371,8516),(10372,8517),(10373,8518),(10374,8519),(10375,8520),(10376,8521),(10377,8522),(10378,8523),(10379,8524),(10380,8525),(10381,8526),(10382,8528),(10383,8529),(10386,8530),(10390,8531),(10393,8532),(10394,8533),(10395,8534),(10396,8535),(10397,8536),(10398,8537),(10403,8538),(10409,8539),(10410,8540),(10415,8542),(10417,8546),(10420,8547),(10421,8549),(10422,8550),(10423,8553),(10424,8554),(10425,8555),(10426,8556),(10427,8557),(10429,8558),(10431,8559),(10432,8560),(10433,8561),(10434,8562),(10435,8563),(10436,8564),(10437,8565),(10440,8566),(10443,8567),(10444,8568),(10445,8569),(10446,8570),(10449,8571),(10452,8573),(10453,8574),(10454,8575),(10455,8576),(10458,8577),(10459,8579),(10460,8581),(10461,8582),(10462,8583),(10464,8584),(10465,8586),(10466,8587),(10467,8588),(10468,8590),(10469,8591),(10470,8592),(10471,8593),(10476,8594),(10477,8595),(10478,8596),(10480,8597),(10481,8599),(10482,8600),(10483,8601),(10484,8602),(10485,8603),(10486,8604),(10487,8605),(10488,8606),(10489,8607),(10490,8608),(10491,8609),(10492,8610),(10493,8612),(10494,8613),(10495,8614),(10496,8615),(10497,8616),(10498,8617),(10499,8618),(10500,8619),(10501,8621),(10502,8622),(10503,8623),(10504,8624),(10505,8625),(10506,8626),(10507,8627),(10508,8628),(10509,8630),(10510,8631),(10511,8632),(10512,8633),(10513,8634),(10514,8636),(10515,8637),(10516,8638),(10517,8639),(10518,8640),(10519,8643),(10520,8644),(10521,8645),(10522,8646),(10524,8648),(10528,8650),(10529,8651),(10530,8652),(10531,8653),(10532,8654),(10533,8655),(10534,8656),(10535,8657),(10536,8658),(10538,8659),(10539,8660),(10540,8661),(10541,8662),(10542,8664),(10544,8665),(10545,8666),(10546,8667),(10547,8668),(10548,8669),(10552,8670),(10556,8671),(10557,8672),(10559,8673),(10560,8675),(10561,8676),(10562,8677),(10563,8678),(10564,8679),(10565,8680),(10566,8681),(10567,8682),(10568,8683),(10569,8684),(10570,8685),(10571,8686),(10572,8687),(10573,8688),(10574,8689),(10575,8690),(10577,8692),(10578,8693),(10579,8694),(10580,8695),(10581,8696),(10582,8697),(10583,8698),(10584,8699),(10585,8701),(10586,8703),(10587,8705),(10588,8706),(10589,8707),(10590,8708),(10591,8709),(10592,8710),(10593,8711),(10594,8712),(10595,8713),(10596,8714),(10597,8715),(10598,8716),(10599,8717),(10600,8718),(10603,8720),(10605,8723),(10606,8726),(10607,8727),(10608,8728),(10609,8729),(10613,8730),(10614,8731),(10615,8732),(10616,8733),(10617,8734),(10618,8735),(10619,8737),(10620,8738),(10621,8739),(10624,8740),(10627,8742),(10628,8743),(10629,8744),(10630,8745),(10632,8746),(10633,8747),(10637,8748),(10641,8749),(10642,8751),(10643,8752),(10644,8753),(10645,8754),(10646,8755),(10649,8756),(10650,8757),(10651,8759),(10653,8760),(10655,8763),(10656,8764),(10657,8765),(10658,8766),(10659,8767),(10664,8768),(10666,8769),(10667,8770),(10668,8772),(10669,8773),(10670,8774),(10671,8775),(10672,8776),(10673,8777),(10674,8778),(10675,8779),(10678,8780),(10681,8781),(10686,8783),(10687,8785),(10690,8786),(10691,8788),(10692,8789),(10693,8790),(10694,8791),(10695,8792),(10696,8793),(10699,8794),(10700,8795),(10701,8796),(10703,8797),(10704,8799),(10705,8800),(10706,8801),(10709,8802),(10713,8803),(10716,8804),(10717,8805),(10718,8806),(10719,8807),(10720,8808),(10721,8809),(10722,8810),(10723,8811),(10724,8812),(10725,8813),(10726,8814),(10729,8815),(10730,8816),(10733,8817),(10734,8818),(10739,8819),(10740,8821),(10741,8822),(10743,8823),(10744,8824),(10745,8825),(10746,8826),(10748,8827),(10750,8829),(10751,8830),(10752,8831),(10753,8832),(10756,8833),(10757,8836),(10759,8837),(10760,8838),(10761,8839),(10762,8840),(10763,8841),(10764,8842),(10765,8843),(10766,8844),(10767,8845),(10770,8846),(10771,8847),(10772,8848),(10773,8849),(10774,8850),(10775,8851),(10776,8852),(10777,8853),(10778,8854),(10779,8855),(10780,8856),(10781,8857),(10783,8859),(10784,8860),(10785,8861),(10786,8862),(10787,8863),(10788,8864),(10789,8865),(10790,8866),(10791,8867),(10792,8868),(10793,8869),(10794,8870),(10795,8871),(10796,8873),(10797,8874),(10800,8875),(10801,8876),(10802,8877),(10803,8878),(10804,8879),(10805,8880),(10806,8881),(10807,8882),(10808,8883),(10809,8884),(10810,8885),(10811,8886),(10812,8887),(10813,8888),(10817,8890),(10820,8891),(10821,8892),(10823,8894),(10824,8895),(10825,8896),(10826,8897),(10830,8898),(10831,8899),(10833,8900),(10835,8901),(10836,8903),(10837,8904),(10838,8905),(10839,8906),(10843,8907),(10845,8908),(10846,8911),(10847,8912),(10850,8913),(10851,8914),(10853,8916),(10854,8918),(10857,8920),(10858,8921),(10859,8922),(10860,8923),(10861,8924),(10863,8926),(10864,8927),(10865,8929),(10866,8933),(10868,8934),(10871,8935),(10872,8937),(10874,8942),(10875,8943),(10876,8944),(10877,8945),(10878,8946),(10879,8947),(10880,8948),(10881,8949),(10882,8950),(10883,8951),(10884,8952),(10885,8953),(10886,8954),(10887,8955),(10888,8956),(10889,8957),(10890,8958),(10891,8959),(10892,8960),(10893,8961),(10894,8962),(10895,8964),(10896,8965),(10897,8967),(10898,8968),(10899,8970),(10900,8971),(10901,8972),(10903,8974),(10904,8977),(10905,8978),(10906,8979),(10907,8980),(10908,8981),(10909,8982),(10910,8983),(10911,8984),(10912,8985),(10913,8986),(10914,8987),(10915,8988),(10916,8989),(10917,8990),(10918,8991),(10919,8992),(10920,8994),(10921,8995),(10922,8996),(10923,8997),(10924,8999),(10925,9000),(10926,9001),(10927,9002),(10929,9004),(10930,9005),(10931,9006),(10932,9007),(10933,9010),(10934,9011),(10935,9012),(10936,9013),(10937,9016),(10938,9017),(10939,9018),(10940,9019),(10941,9020),(10942,9021),(10943,9022),(10944,9023),(10945,9024),(10946,9025),(10947,9026),(10948,9027),(10949,9028),(10950,9030),(10951,9032),(10952,9033),(10953,9034),(10954,9035),(10955,9036),(10956,9037),(10957,9038),(10958,9039),(10959,9040),(10960,9042),(10961,9043),(10962,9045),(10963,9046),(10964,9048),(10965,9049),(10966,9050),(10967,9051),(10968,9053),(10969,9054),(10970,9055),(10971,9056),(10972,9057),(10973,9058),(10974,9059),(10975,9060),(10976,9061),(10977,9063),(10978,9064),(10979,9065),(10980,9066),(10981,9067),(10982,9068),(10983,9069),(10984,9070),(10985,9071),(10986,9072),(10987,9073),(10988,9074),(10989,9075),(10990,9076),(10991,9077),(10992,9078),(10993,9079),(10994,9080),(10995,9081),(10996,9082),(10997,9083),(10998,9084),(10999,9085),(11000,9086),(11001,9087),(11002,9088),(11003,9089),(11004,9090),(11005,9091),(11006,9092),(11007,9094),(11008,9095),(11009,9096),(11010,9097),(11011,9098),(11012,9100),(11013,9101),(11014,9102),(11015,9103),(11016,9104),(11017,9106),(11018,9107),(11019,9108),(11020,9109),(11021,9111),(11022,9112),(11023,9114),(11024,9115),(11025,9116),(11026,9117),(11027,9119),(11028,9121),(11029,9122),(11030,9124),(11031,9125),(11032,9127),(11033,9128),(11034,9129),(11035,9130),(11036,9132),(11037,9133),(11038,9134),(11039,9136),(11040,9137),(11041,9138),(11042,9139),(11043,9141),(11044,9142),(11045,9143),(11046,9145),(11047,9146),(11048,9147),(11049,9148),(11050,9150),(11051,9151),(11052,9152),(11053,9154),(11054,9155),(11055,9156),(11056,9157),(11057,9159),(11058,9160),(11059,9161),(11060,9163),(11061,9164),(11062,9165),(11063,9166),(11064,9168),(11065,9169),(11066,9170),(11067,9172),(11068,9173),(11069,9174),(11070,9175),(11071,9177),(11072,9178),(11073,9179),(11074,9181),(11075,9182),(11076,9183),(11077,9184),(11078,9186),(11079,9187),(11080,9188),(11081,9190),(11082,9191),(11083,9192),(11084,9193),(11085,9195),(11086,9196),(11087,9197),(11088,9199),(11089,9200),(11090,9202),(11091,9203),(11092,9204),(11093,9205),(11094,9207),(11095,9208),(11096,9209),(11097,9210),(11098,9211),(11099,9212),(11100,9213),(11101,9215),(11102,9216),(11103,9218),(11104,9219),(11105,9220),(11106,9221),(11107,9222),(11108,9223),(11109,9224),(11110,9225),(11111,9226),(11112,9227),(11113,9228),(11114,9229),(11115,9230),(11116,9231),(11117,9232),(11118,9233),(11119,9234),(11120,9235),(11121,9236),(11122,9237),(11123,9239),(11124,9240),(11125,9241),(11126,9242),(11127,9243),(11128,9244),(11129,9245),(11130,9246),(11131,9247),(11133,9249),(11134,9250),(11135,9252),(11136,9253),(11137,9255),(11138,9256),(11139,9259),(11140,9260),(11141,9261),(11142,9262),(11143,9263),(11144,9264),(11145,9265),(11146,9266),(11147,9267),(11148,9268),(11149,9270),(11150,9271),(11151,9272),(11152,9273),(11153,9274),(11154,9275),(11155,9276),(11156,9277),(11157,9279),(11158,9280),(11159,9281),(11160,9282),(11161,9283),(11162,9284),(11163,9285),(11164,9286),(11165,9288),(11166,9289),(11167,9290),(11168,9291),(11169,9292),(11170,9293),(11171,9295),(11172,9296),(11173,9297),(11174,9298),(11175,9299),(11176,9300),(11177,9301),(11178,9302),(11179,9303),(11180,9304),(11181,9305),(11182,9306),(11183,9307),(11184,9308),(11185,9310),(11186,9311),(11187,9312),(11188,9313),(11189,9314),(11190,9315),(11191,9316),(11192,9317),(11193,9318),(11194,9319),(11195,9320),(11196,9322),(11197,9323),(11198,9324),(11199,9325),(11200,9326),(11201,9327),(11202,9328),(11203,9329),(11204,9330),(11205,9331),(11206,9333),(11207,9334),(11208,9335),(11209,9337),(11210,9338),(11211,9340),(11212,9341),(11213,9342),(11214,9344),(11215,9345),(11216,9346),(11217,9347),(11218,9348),(11219,9349),(11220,9350),(11221,9351),(11222,9352),(11223,9353),(11224,9354),(11225,9355),(11226,9356),(11227,9357),(11228,9358),(11229,9359),(11230,9361),(11231,9362),(11232,9363),(11233,9364),(11234,9365),(11235,9366),(11236,9368),(11237,9369),(11238,9370),(11239,9371),(11240,9372),(11241,9373),(11242,9374),(11243,9375),(11244,9376),(11245,9378),(11246,9379),(11247,9380),(11248,9381),(11249,9382),(11250,9383),(11251,9384),(11252,9385),(11253,9386),(11254,9387),(11255,9388),(11256,9389),(11257,9390),(11258,9391),(11259,9392),(11260,9393),(11261,9394),(11262,9395),(11263,9396),(11264,9397),(11265,9398),(11266,9399),(11267,9400),(11268,9401),(11269,9402),(11270,9403),(11271,9404),(11272,9405),(11273,9406),(11274,9407),(11275,9408),(11276,9409),(11277,9410),(11278,9411),(11279,9412),(11280,9413),(11281,9414),(11282,9415),(11283,9416),(11284,9417),(11285,9418),(11286,9419),(11287,9421),(11288,9422),(11289,9423),(11290,9424),(11291,9425),(11292,9426),(11293,9428),(11294,9429),(11295,9430),(11296,9431),(11297,9432),(11298,9433),(11299,9434),(11300,9435),(11301,9436),(11302,9437),(11303,9439),(11304,9440),(11305,9441),(11306,9442),(11307,9443),(11308,9445),(11309,9447),(11310,9448),(11311,9449),(11312,9450),(11313,9451),(11314,9452),(11315,9454),(11316,9455),(11317,9456),(11318,9457),(11319,9458),(11320,9459),(11321,9460),(11322,9461),(11323,9462),(11324,9463),(11325,9464),(11326,9465),(11327,9466),(11328,9467),(11329,9468),(11330,9469),(11331,9470),(11332,9471),(11333,9472),(11334,9473),(11335,9474),(11336,9475),(11337,9476),(11338,9477),(11339,9478),(11340,9479),(11341,9480),(11342,9481),(11343,9482),(11344,9483),(11345,9484),(11346,9485),(11347,9486),(11348,9487),(11349,9488),(11350,9489),(11351,9490),(11352,9491),(11353,9492),(11354,9493),(11355,9494),(11356,9495),(11357,9496),(11358,9497),(11359,9498),(11360,9499),(11361,9500),(11362,9501),(11363,9502),(11364,9503),(11365,9504),(11366,9505),(11367,9506),(11368,9507),(11370,9509),(11371,9510),(11373,9517),(11375,9518),(11377,9519),(11378,9520),(11379,9521),(11382,9522),(11383,9523),(11384,9524),(11385,9525),(11386,9526),(11389,9528),(11390,9530),(11392,9533),(11393,9534),(11395,9535),(11397,9536),(11399,9539),(11400,9540),(11401,9541),(11403,9542),(11404,9543),(11405,9544),(11406,9545),(11409,9546),(11410,9547),(11411,9548),(11413,9549),(11415,9550),(11416,9551),(11417,9552),(11418,9553),(11421,9554),(11422,9556),(11424,9559),(11425,9561),(11427,9564),(11428,9565),(11429,9566),(11430,9567),(11431,9568),(11434,9569),(11435,9570),(11437,9574),(11439,9575),(11440,9576),(11443,9577),(11444,9578),(11445,9579),(11446,9580),(11449,9582),(11451,9584),(11452,9586),(11453,9587),(11454,9588),(11455,9589),(11456,9590),(11457,9591),(11458,9592),(11459,9593),(11460,9594),(11461,9595),(11462,9597),(11463,9600),(11467,9603),(11468,9604),(11469,9605),(11470,9606),(11471,9607),(11472,9608),(11473,9609),(11474,9610),(11475,9611),(11476,9612),(11477,9613),(11478,9614),(11479,9615),(11480,9616),(11481,9617),(11482,9618),(11483,9619),(11484,9620),(11485,9621),(11486,9622),(11487,9623),(11488,9624),(11489,9625),(11490,9626),(11491,9627),(11492,9628),(11493,9629),(11494,9630),(11495,9631),(11496,9632),(11497,9633),(11498,9634),(11499,9635),(11500,9636),(11501,9637),(11502,9638),(11503,9639),(11504,9640),(11505,9641),(11506,9643),(11507,9644),(11508,9645),(11509,9646),(11510,9647),(11511,9648),(11512,9649),(11513,9651),(11515,9652),(11517,9653),(11519,9654),(11522,9655),(11525,9656),(11529,9657),(11531,9658),(11533,9659),(11535,9661),(11536,9662),(11539,9663),(11540,9664),(11541,9665),(11542,9666),(11543,9667),(11544,9668),(11545,9670),(11547,9671),(11549,9672),(11551,9673),(11553,9674),(11555,9675),(11557,9676),(11559,9677),(11561,9678),(11562,9679),(11563,9680),(11564,9682),(11565,9683),(11566,9685),(11567,9686),(11568,9688),(11570,9689),(11572,9690),(11574,9691),(11576,9692),(11578,9693),(11580,9694),(11582,9695),(11584,9696),(11586,9697),(11588,9698),(11590,9699),(11592,9700),(11594,9701),(11596,9702),(11598,9703),(11600,9704),(11602,9705),(11604,9706),(11606,9707),(11607,9708),(11608,9710),(11610,9711),(11612,9712),(11614,9713),(11615,9714),(11616,9716),(11617,9717),(11618,9718),(11620,9719),(11621,9721),(11623,9722),(11625,9723),(11627,9724),(11629,9725),(11631,9726),(11633,9727),(11634,9728),(11635,9730),(11637,9731),(11639,9732),(11641,9733),(11643,9736),(11645,9737),(11646,9738),(11647,9739),(11648,9740),(11649,9741),(11650,9742),(11651,9743),(11652,9744),(11653,9745),(11654,9746),(11655,9747),(11656,9748),(11657,9749),(11658,9751),(11659,9752),(11660,9753),(11661,9754),(11662,9755),(11663,9756),(11664,9757),(11665,9758),(11666,9759),(11667,9760),(11669,9761),(11670,9763),(11671,9764),(11672,9767),(11673,9768),(11674,9769),(11675,9770),(11676,9771),(11677,9772),(11678,9773),(11679,9774),(11680,9775),(11681,9776),(11682,9777),(11683,9778),(11684,9779),(11685,9780),(11686,9781),(11687,9782),(11688,9783),(11689,9784),(11690,9785),(11691,9786),(11692,9787),(11693,9788),(11694,9789),(11695,9790),(11696,9791),(11697,9792),(11698,9793),(11699,9794),(11700,9795),(11701,9796),(11703,9797),(11704,9798),(11705,9799),(11706,9800),(11707,9801),(11708,9802),(11709,9803),(11710,9804),(11716,9805),(11718,9806),(11719,9807),(11720,9808),(11721,9809),(11722,9810),(11723,9811),(11725,9812),(11729,9813),(11732,9814),(11736,9815),(11737,9816),(11741,9817),(11742,9819),(11743,9820),(11744,9821),(11746,9822),(11748,9823),(11751,9824),(11752,9825),(11753,9828),(11754,9829),(11755,9830),(11756,9831),(11757,9832),(11758,9833),(11759,9834),(11760,9835),(11761,9836),(11762,9837),(11764,9838),(11765,9839),(11766,9840),(11767,9841),(11768,9842),(11769,9843),(11770,9844),(11771,9845),(11772,9846),(11773,9847),(11774,9848),(11775,9849),(11776,9850),(11777,9851),(11778,9852),(11779,9853),(11780,9854),(11781,9855),(11782,9856),(11783,9857),(11784,9858),(11785,9859),(11786,9860),(11787,9861),(11789,9862),(11790,9863),(11791,9864),(11792,9865),(11793,9866),(11794,9867),(11795,9868),(11796,9869),(11797,9870),(11798,9871),(11799,9872),(11800,9873),(11801,9874),(11802,9875),(11803,9876),(11804,9877),(11805,9878),(11806,9879),(11807,9880),(11808,9881),(11809,9882),(11810,9883),(11811,9884),(11812,9885),(11813,9886),(11814,9887),(11815,9888),(11816,9889),(11817,9890),(11818,9891),(11819,9892),(11820,9893),(11821,9894),(11822,9895),(11823,9896),(11824,9897),(11825,9898),(11826,9899),(11827,9900),(11828,9901),(11829,9902),(11830,9903),(11831,9904),(11832,9905),(11833,9906),(11834,9907),(11835,9908),(11836,9909),(11837,9910),(11838,9911),(11839,9912),(11840,9913),(11841,9914),(11842,9915),(11843,9916),(11844,9917),(11845,9918),(11846,9919),(11847,9920),(11848,9921),(11849,9922),(11850,9923),(11851,9924),(11852,9925),(11853,9926),(11854,9927),(11855,9928),(11856,9929),(11857,9930),(11858,9931),(11859,9932),(11860,9933),(11861,9934),(11862,9935),(11863,9936),(11864,9937),(11865,9938),(11866,9939),(11867,9940),(11868,9941),(11869,9942),(11870,9943),(11871,9944),(11872,9945),(11873,9946),(11874,9947),(11875,9948),(11876,9949),(11877,9950),(11878,9951),(11879,9952),(11880,9953),(11881,9954),(11882,9955),(11883,9956),(11884,9957),(11885,9958),(11886,9959),(11887,9960),(11888,9961),(11889,9962),(11890,9965),(11891,9966),(11892,9967),(11893,9968),(11894,9970),(11895,9971),(11896,9972),(11897,9973),(11898,9974),(11899,9975),(11900,9976),(11901,9977),(11902,9978),(11905,9979),(11906,9980),(11907,9981),(11908,9982),(11911,9983),(11912,9984),(11913,9985),(11914,9986),(11915,9987),(11916,9988),(11917,9989),(11918,9990),(11919,9991),(11920,9992),(11921,9993),(11922,9994),(11923,9995),(11924,9996),(11925,9997),(11926,9998),(11927,9999),(11928,10000),(11929,10001),(11930,10002),(11931,10003),(11932,10004),(11933,10006),(11934,10007),(11935,10008),(11936,10010),(11937,10011),(11938,10012),(11939,10014),(11941,10016),(11942,10017),(11943,10019),(11944,10020),(11945,10021),(11946,10022),(11947,10023),(11948,10024),(11949,10025),(11950,10026),(11951,10027),(11952,10029),(11953,10030),(11954,10031),(11955,10033),(11956,10034),(11957,10035),(11958,10036),(11959,10038),(11960,10039),(11962,10040),(11963,10041),(11964,10042),(11965,10043),(11966,10044),(11968,10045),(11969,10046),(11971,10048),(11972,10049),(11973,10050),(11974,10051),(11975,10052),(11976,10053),(11978,10054),(11980,10055),(11981,10056),(11982,10057),(11983,10059),(11984,10060),(11985,10061),(11986,10062),(11987,10064),(11988,10065),(11989,10066),(11990,10067),(11991,10068),(11992,10069),(11993,10070),(11994,10071),(11996,10074),(11997,10075),(11998,10077),(11999,10078),(12001,10081),(12002,10082),(12004,10085),(12005,10087),(12006,10090),(12007,10091),(12008,10092),(12009,10093),(12010,10094),(12011,10096),(12012,10100),(12013,10101),(12014,10102),(12015,10103),(12017,10104),(12018,10105),(12019,10106),(12020,10107),(12022,10108),(12023,10109),(12024,10110),(12025,10111),(12027,10112),(12031,10114),(12034,10115),(12037,10116),(12039,10121),(12040,10122),(12041,10123),(12042,10124),(12043,10125),(12044,10126),(12045,10128),(12046,10129),(12047,10130),(12049,10131),(12052,10132),(12053,10134),(12055,10136),(12056,10137),(12057,10138),(12059,10139),(12062,10140),(12063,10143),(12064,10144),(12065,10145),(12066,10146),(12067,10149),(12068,10150),(12069,10151),(12070,10152),(12071,10153),(12072,10154),(12073,10155),(12074,10156),(12075,10157),(12076,10158),(12077,10159),(12078,10160),(12079,10161),(12080,10162),(12081,10163),(12087,10165),(12088,10166),(12090,10168),(12091,10169),(12092,10170),(12093,10171),(12094,10172),(12095,10174),(12096,10175),(12097,10176),(12098,10177),(12099,10179),(12100,10180),(12101,10182),(12102,10183),(12103,10184),(12104,10187),(12105,10188),(12106,10189),(12107,10190),(12108,10191),(12109,10192),(12110,10193),(12111,10194),(12112,10196),(12113,10199),(12114,10200),(12115,10201),(12116,10202),(12117,10203),(12120,10204),(12121,10206),(12122,10207),(12123,10208),(12124,10209),(12125,10213),(12126,10214),(12127,10215),(12128,10216),(12129,10217),(12130,10218),(12132,10220),(12133,10221),(12134,10223),(12135,10224),(12136,10225),(12137,10226),(12138,10227),(12139,10228),(12140,10229),(12141,10230),(12142,10231),(12143,10232),(12145,10233),(12148,10234),(12149,10236),(12150,10238),(12151,10239),(12152,10240),(12153,10241),(12155,10242),(12158,10243),(12159,10245),(12160,10247),(12161,10248),(12163,10250),(12164,10251),(12165,10252),(12167,10253),(12169,10255),(12170,10256),(12173,10257),(12174,10259),(12175,10260),(12178,10261),(12179,10262),(12182,10263),(12183,10264),(12185,10268),(12186,10269),(12187,10270),(12188,10271),(12189,10272),(12191,10273),(12192,10274),(12193,10276),(12194,10279),(12195,10280),(12196,10281),(12197,10282),(12198,10283),(12199,10284),(12200,10285),(12202,10286),(12205,10287),(12206,10289),(12207,10291),(12208,10292),(12209,10293),(12210,10294),(12212,10295),(12215,10296),(12216,10298),(12217,10300),(12218,10303),(12219,10304),(12220,10305),(12222,10306),(12223,10310),(12226,10311),(12233,10312),(12237,10313),(12244,10314),(12249,10315),(12253,10316),(12261,10317),(12272,10318),(12283,10319),(12285,10320),(12293,10321),(12296,10322),(12302,10323),(12306,10324),(12309,10325),(12315,10326),(12318,10327),(12322,10328),(12334,10329),(12336,10330),(12341,10331),(12343,10332),(12347,10333),(12354,10334),(12359,10335),(12365,10336),(12367,10337)]
if __name__ == '__main__':
    _run_main(main, 2)
