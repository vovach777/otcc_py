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
    nb = _cast(_malloc(new_cap * 4, 342), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 344)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 353), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 355)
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
    if_raw = _cast(_malloc(rcap * 4, 1674), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1725), _I32)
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
    _free(if_raw, 1746)
    _free(if_exp_buf, 1747)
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
                fname = _cast(_malloc(256, 1885), 'B')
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
                pbuf = _cast(_malloc(512, 1922), 'B')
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
                _free(pbuf, 1953)
                _free(fname, 1954)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 1963), _I32)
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
                _free(hbuf, 1989)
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
    global loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, n_loc, loc_cap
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
        loc_has_rng = grow_i32(loc_has_rng, n_loc, loc_cap)
        loc_rlo = grow_i32(loc_rlo, n_loc, loc_cap)
        loc_rhi = grow_i32(loc_rhi, n_loc, loc_cap)
    loc_name[n_loc if n_loc >= 0 else _neg(loc_name, n_loc)] = name_off
    loc_ptr[n_loc if n_loc >= 0 else _neg(loc_ptr, n_loc)] = is_ptr
    loc_bt[n_loc if n_loc >= 0 else _neg(loc_bt, n_loc)] = bt
    loc_arr[n_loc if n_loc >= 0 else _neg(loc_arr, n_loc)] = arr_n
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
    global esc_name, n_esc, esc_cap, fn_has_stack
    n_esc = 0
    fn_has_stack = 0
    gi = 0
    while gi < n_glb:
        glb_written[gi] = 0
        gi += 1
    floc_cap = 256
    floc = _cast(_malloc(floc_cap * 4, 3461), _I32)
    n_floc = 0
    k = 1
    k_end = fn_end_pos
    prev_t = 123
    in_decl_stmt = 0
    in_decl_init = 0
    paren_d = 0
    saw_static = 0
    while k < k_end:
        t = ft_tok[k]
        if 1 if (1 if t == 123 or t == 125 else 0) or t == 59 else 0:
            in_decl_stmt = 0
            in_decl_init = 0
            saw_static = 0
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
            prev_t = t
            k += 1
            continue
        if t == 91:
            if 1 if (1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and (0 if saw_static else 1) else 0) and paren_d == 0 else 0:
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
                in_decl_stmt = 1
                in_decl_init = 0
                prev_t = 3
                k += 1
                continue
            if 1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and paren_d == 0 else 0:
                if 1 if k + 1 >= k_end or ft_tok[k + 1] != 41 else 0:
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
    _free(floc, 3590)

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
    nm = _cast(_malloc(cap * 4, 3643), _I32)
    hnext = _cast(_malloc(cap * 4, 3644), _I32)
    nn_seen = _cast(_malloc(cap * 4, 3645), _I32)
    cok = _cast(_malloc(cap * 4, 3646), _I32)
    ssa_seen = _cast(_malloc(cap * 4, 3647), _I32)
    wcnt = _cast(_malloc(cap * 4, 3648), _I32)
    wpos = _cast(_malloc(cap * 4, 3649), _I32)
    wstmt = _cast(_malloc(cap * 4, 3650), _I32)
    fpos = _cast(_malloc(cap * 4, 3651), _I32)
    bad = _cast(_malloc(cap * 4, 3652), _I32)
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
    _free(nm, 3855)
    _free(hnext, 3855)
    _free(nn_seen, 3855)
    _free(cok, 3855)
    _free(ssa_seen, 3856)
    _free(wcnt, 3856)
    _free(wpos, 3856)
    _free(wstmt, 3856)
    _free(fpos, 3856)
    _free(bad, 3856)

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
        expr_dirty = 0
        expr_dmul = 0
        if 1 if expr_is_const and rng_safe(expr_cval) else 0:
            expr_has_rng = 1
            expr_lo = expr_cval
            expr_hi = expr_cval
        else:
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
        expr_is_var = 0
        next_tok()
        return s
    if tok == 2:
        _L1_s = epos
        e_py_string()
        eend()
        expr_is_ptr = 2
        expr_bt = 2
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        expr_has_rng = 0
        expr_lo = 0
        expr_hi = 0
        expr_sz = str_len + 1
        expr_prec = 100
        expr_nonneg = 0
        expr_is_var = 0
        next_tok()
        return _L1_s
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
        ihr = expr_has_rng
        ilo = expr_lo
        ihi = expr_hi
        idir = expr_dirty
        idm = expr_dmul
        isz = expr_sz
        iprec = expr_prec
        inn = expr_nonneg
        ivar = expr_is_var
        expect(41)
        while tok == 91:
            next_tok()
            idx = parse_expr()
            idx = e_mat_cur(idx)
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
            idir = 0
            idm = 0
            if 1 if ip > 0 and bt_has_safe_rng(ip) else 0:
                ihr = 1
                ilo = bt_rng_lo(ip)
                ihi = bt_rng_hi(ip)
            else:
                ihr = 0
                ilo = 0
                ihi = 0
            inn = 1 if (1 if ip > 0 and bt_is_uns(ip) else 0) else 0
            ivar = 0
            ip = 0
        expr_is_ptr = ip
        expr_bt = ibt
        expr_is_const = ic
        expr_cval = icv
        expr_has_rng = ihr
        expr_lo = ilo
        expr_hi = ihi
        expr_dirty = idir
        expr_dmul = idm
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
                _L2_s = epos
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
                return _L2_s
            inl_fi = find_fn(name)
            if 1 if (1 if (1 if (1 if (1 if (1 if (0 if opt_no_inline else 1) and (0 if in_sizeof else 1) else 0) and inl_fi >= 0 else 0) and fn_is_inl[inl_fi if inl_fi >= 0 else _neg(fn_is_inl, inl_fi)] else 0) and (0 if fn_inl_busy[inl_fi if inl_fi >= 0 else _neg(fn_inl_busy, inl_fi)] else 1) else 0) and nargs == fn_inl_np[inl_fi if inl_fi >= 0 else _neg(fn_inl_np, inl_fi)] else 0) and inl_sp < 16 else 0:
                pbase = fn_inl_pbase[inl_fi if inl_fi >= 0 else _neg(fn_inl_pbase, inl_fi)]
                ipos = fn_inl_pos[inl_fi if inl_fi >= 0 else _neg(fn_inl_pos, inl_fi)]
                iend = fn_inl_end[inl_fi if inl_fi >= 0 else _neg(fn_inl_end, inl_fi)]
                sbase = sub_len
                bind_names = _cast(_malloc(32 * 4, 4239), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 4240), _I32)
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
                        _L3_tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        bind_names[nbind] = _L3_tname
                        bind_exprs[nbind] = ae
                        nbind += 1
                        sub_ebuf[sub_len if sub_len >= 0 else _neg(sub_ebuf, sub_len)] = _L3_tname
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
                _free(bind_names, 4390)
                _free(bind_exprs, 4390)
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
            _L4_s = epos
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
            return _L4_s
        if 1 if tok == 28 or tok == 29 else 0:
            _L5_is_inc = tok == 28
            eu_note_mod(name)
            next_tok()
            vpk = is_sym_ptr(name)
            vbt = get_sym_bt(name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            do_t = 1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) else 0
            _L6_s = epos
            if is_loc_esc(name):
                na = epos
                e_py_ident(name)
                eend()
                return e_mem_inc(na, -1, vbt, _L5_is_inc, 0)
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
                if _L5_is_inc:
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
                if _L5_is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                e_s4(41, 32, 38, 32)
                e_mask(vn)
                ech(41)
                if _L5_is_inc:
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
                if _L5_is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                if vn != 32:
                    ech(44)
                    ech(32)
                    e_int(vn)
                ech(41)
                ech(41)
                if _L5_is_inc:
                    e_s6(32, 45, 32, 49, 41, 0)
                else:
                    e_s6(32, 43, 32, 49, 41, 0)
            else:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                e_py_ident(name)
                if _L5_is_inc:
                    e_s6(32, 43, 32, 49, 41, 32)
                else:
                    e_s6(32, 45, 32, 49, 41, 32)
                if _L5_is_inc:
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
            return _L6_s
        if tok == 91:
            apk = is_sym_ptr(name)
            _L7_cur = -1
            if inl_sp > 0:
                sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
                snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
                si = 0
                while si < snp:
                    if sub_name[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_name, _i0)] == name:
                        sk = sb + si
                        apk = sub_ptr[sk if sk >= 0 else _neg(sub_ptr, sk)]
                        if sub_first[sk if sk >= 0 else _neg(sub_first, sk)] >= 0:
                            _L7_cur = sub_first[sk if sk >= 0 else _neg(sub_first, sk)]
                            sub_first[sk if sk >= 0 else _neg(sub_first, sk)] = -1
                        else:
                            _L7_cur = sub_ebuf[sk if sk >= 0 else _neg(sub_ebuf, sk)]
                        break
                    si += 1
            if _L7_cur < 0:
                _L7_cur = epos
                e_py_ident(name)
                eend()
            depth = 0
            while tok == 91:
                next_tok()
                _L8_idx = parse_expr()
                _L8_idx = e_mat_cur(_L8_idx)
                _L9_idx_nn = expr_nonneg
                idx_var = expr_is_var
                expect(93)
                depth += 1
                if 1 if tok == 28 or tok == 29 else 0:
                    _L10_is_inc = tok == 28
                    next_tok()
                    ebt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
                    return e_mem_inc(_L7_cur, _L8_idx, ebt, _L10_is_inc, 0)
                _L11_nxt = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if _L9_idx_nn else 1) else 0:
                    if 1 if depth == 1 and (0 if opt_no_inline else 1) else 0:
                        ecopy(_L7_cur)
                        ech(91)
                        if idx_var:
                            ecopy(_L8_idx)
                            e_s6(32, 105, 102, 32, 0, 0)
                            ecopy(_L8_idx)
                            e_s6(32, 62, 61, 32, 48, 32)
                            e_s6(101, 108, 115, 101, 32, 95)
                            e_s4(110, 101, 103, 40)
                            ecopy(_L7_cur)
                            ech(44)
                            ech(32)
                            ecopy(_L8_idx)
                            ech(41)
                        else:
                            e_s6(95, 105, 48, 32, 105, 102)
                            e_s6(32, 40, 95, 105, 48, 32)
                            e_s4(58, 61, 32, 0)
                            ecopy(_L8_idx)
                            e_s6(41, 32, 62, 61, 32, 48)
                            e_s6(32, 101, 108, 115, 101, 32)
                            e_s6(95, 110, 101, 103, 40, 0)
                            ecopy(_L7_cur)
                            e_s6(44, 32, 95, 105, 48, 41)
                        ech(93)
                    else:
                        e_s4(95, 114, 100, 40)
                        ecopy(_L7_cur)
                        ech(44)
                        ech(32)
                        ecopy(_L8_idx)
                        ech(41)
                else:
                    ecopy(_L7_cur)
                    ech(91)
                    ecopy(_L8_idx)
                    ech(93)
                eend()
                _L7_cur = _L11_nxt
            expr_is_ptr = 0
            expr_bt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
            expr_sz = bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            set_expr_bt_rng(expr_bt)
            expr_is_var = 0
            return _L7_cur
        if inl_sp > 0:
            _L12_sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
            _L13_snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
            _L14_si = 0
            while _L14_si < _L13_snp:
                if sub_name[_i0 if (_i0 := _L12_sb + _L14_si) >= 0 else _neg(sub_name, _i0)] == name:
                    _L15_k = _L12_sb + _L14_si
                    expr_is_ptr = sub_ptr[_L15_k if _L15_k >= 0 else _neg(sub_ptr, _L15_k)]
                    expr_bt = sub_bt[_L15_k if _L15_k >= 0 else _neg(sub_bt, _L15_k)]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = sub_prec[_L15_k if _L15_k >= 0 else _neg(sub_prec, _L15_k)]
                    expr_nonneg = sub_nn[_L15_k if _L15_k >= 0 else _neg(sub_nn, _L15_k)]
                    expr_is_const = sub_c[_L15_k if _L15_k >= 0 else _neg(sub_c, _L15_k)]
                    expr_cval = sub_cv[_L15_k if _L15_k >= 0 else _neg(sub_cv, _L15_k)]
                    expr_has_rng = sub_hr[_L15_k if _L15_k >= 0 else _neg(sub_hr, _L15_k)]
                    expr_lo = sub_rlo[_L15_k if _L15_k >= 0 else _neg(sub_rlo, _L15_k)]
                    expr_hi = sub_rhi[_L15_k if _L15_k >= 0 else _neg(sub_rhi, _L15_k)]
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_is_var = 0
                    if sub_first[_L15_k if _L15_k >= 0 else _neg(sub_first, _L15_k)] >= 0:
                        _L16_fe = sub_first[_L15_k if _L15_k >= 0 else _neg(sub_first, _L15_k)]
                        sub_first[_L15_k if _L15_k >= 0 else _neg(sub_first, _L15_k)] = -1
                        return _L16_fe
                    return sub_ebuf[_L15_k if _L15_k >= 0 else _neg(sub_ebuf, _L15_k)]
                _L14_si += 1
        eu_note_read(name)
        _L17_s = epos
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
        return _L17_s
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
        elif 1 if (1 if lp and rp else 0) and op == 45 else 0:
            _L1_s = epos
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
            a = _L1_s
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
            _L2_s = epos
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
            a = _L2_s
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
    if 1 if tok == 3 and (1 if ft_mode or inl_sp > 0 else 0) else 0:
        _L1_saved_ft = cur_tok_pos()
        name = tok_id
        next_tok()
        if is_assign_op(tok):
            _L2_op = tok
            next_tok()
            _L3_rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            if 1 if n_eu_mod < 120 and (0 if eu_has(eu_mod, n_eu_mod, name) else 1) else 0:
                eu_mod[_i0 if (_i0 := ((n_eu_mod := n_eu_mod + 1) - 1)) >= 0 else _neg(eu_mod, _i0)] = name
            _L4_rbt = expr_bt
            _L5_rprec = expr_prec
            _L6_rhr = expr_has_rng
            _L7_rlo = expr_lo
            _L8_rhi = expr_hi
            _L9_rdir = expr_dirty
            if _L2_op != 61:
                _L3_rhs = e_mat(_L3_rhs, _L5_rprec, _L4_rbt, _L9_rdir)
                _L5_rprec = expr_prec
                _L9_rdir = 0
            lpk = is_sym_ptr(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            lesc = is_loc_esc(name)
            do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            _L10_s = epos
            if lesc:
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                e_s4(44, 32, 48, 44)
                ech(32)
                if _L2_op == 61:
                    cv_e = e_conv_to(_L3_rhs, _L5_rprec, _L4_rbt, _L9_rdir, _L6_rhr, _L7_rlo, _L8_rhi, lbt) if lpk == 0 else e_mat(_L3_rhs, _L5_rprec, _L4_rbt, _L9_rdir)
                    ecopy(cv_e)
                elif _L2_op == 30:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 43, 32)
                    ecopy_p(_L3_rhs, _L5_rprec, 11)
                    if do_t:
                        ech(41)
                elif _L2_op == 31:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 45, 32)
                    ecopy_p(_L3_rhs, _L5_rprec, 11)
                    if do_t:
                        ech(41)
                elif _L2_op == 32:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 42, 32)
                    ecopy_p(_L3_rhs, _L5_rprec, 12)
                    if do_t:
                        ech(41)
                elif _L2_op == 33:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_s6(95, 99, 100, 105, 118, 40)
                    e_py_ident(name)
                    e_s4(91, 48, 93, 44)
                    ech(32)
                    ecopy(_L3_rhs)
                    ech(41)
                    if do_t:
                        ech(41)
                elif _L2_op == 34:
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    e_s4(91, 48, 93, 44)
                    ech(32)
                    ecopy(_L3_rhs)
                    ech(41)
                elif _L2_op == 35:
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 44)
                        ech(32)
                        ecopy(_L3_rhs)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(60, 60, 32, 0)
                        ecopy_p(_L3_rhs, _L5_rprec, 10)
                elif _L2_op == 36:
                    if do_t:
                        e_s6(95, 115, 104, 114, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        e_s4(91, 48, 93, 44)
                        ech(32)
                        ecopy(_L3_rhs)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(91, 48, 93, 32)
                        e_s4(62, 62, 32, 0)
                        ecopy_p(_L3_rhs, _L5_rprec, 10)
                elif _L2_op == 141:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 38, 32)
                    ecopy_p(_L3_rhs, _L5_rprec, 8)
                elif _L2_op == 142:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 124, 32)
                    ecopy_p(_L3_rhs, _L5_rprec, 6)
                else:
                    e_py_ident(name)
                    e_s6(91, 48, 93, 32, 94, 32)
                    ecopy_p(_L3_rhs, _L5_rprec, 7)
                ech(41)
            else:
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                if _L2_op == 61:
                    if 1 if (1 if lpk != 0 and lpk != 7 else 0) and expr_is_ptr != lpk else 0:
                        e_s6(95, 99, 97, 115, 116, 40)
                        ecopy(_L3_rhs)
                        ech(44)
                        ech(32)
                        e_fmt_tok(lpk)
                        ech(41)
                    elif lpk == 0:
                        _L11_cv_e = e_conv_to(_L3_rhs, _L5_rprec, _L4_rbt, _L9_rdir, _L6_rhr, _L7_rlo, _L8_rhi, lbt)
                        ecopy(_L11_cv_e)
                    else:
                        _L12_cv_e = e_mat(_L3_rhs, _L5_rprec, _L4_rbt, _L9_rdir)
                        ecopy(_L12_cv_e)
                elif _L2_op == 30:
                    if lpk != 0:
                        e_s6(95, 112, 97, 100, 100, 40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(_L3_rhs)
                        ech(41)
                    else:
                        if do_t:
                            e_s6(95, 99, 104, 107, 51, 50)
                            ech(40)
                        e_py_ident(name)
                        e_s4(32, 43, 32, 0)
                        ecopy_p(_L3_rhs, _L5_rprec, 11)
                        if do_t:
                            ech(41)
                elif _L2_op == 31:
                    if lpk != 0:
                        e_s6(95, 112, 97, 100, 100, 40)
                        e_py_ident(name)
                        e_s4(44, 32, 45, 40)
                        ecopy(_L3_rhs)
                        ech(41)
                        ech(41)
                    else:
                        if do_t:
                            e_s6(95, 99, 104, 107, 51, 50)
                            ech(40)
                        e_py_ident(name)
                        e_s4(32, 45, 32, 0)
                        ecopy_p(_L3_rhs, _L5_rprec, 11)
                        if do_t:
                            ech(41)
                elif _L2_op == 32:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(_L3_rhs, _L5_rprec, 12)
                    if do_t:
                        ech(41)
                elif _L2_op == 33:
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_s6(95, 99, 100, 105, 118, 40)
                    e_py_ident(name)
                    ech(44)
                    ech(32)
                    ecopy(_L3_rhs)
                    ech(41)
                    if do_t:
                        ech(41)
                elif _L2_op == 34:
                    e_s6(95, 99, 109, 111, 100, 40)
                    e_py_ident(name)
                    ech(44)
                    ech(32)
                    ecopy(_L3_rhs)
                    ech(41)
                elif _L2_op == 35:
                    if do_t:
                        e_s6(95, 115, 104, 108, 51, 50)
                        ech(40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(_L3_rhs)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(32, 60, 60, 32)
                        ecopy_p(_L3_rhs, _L5_rprec, 10)
                elif _L2_op == 36:
                    if 1 if lu and opt_trap else 0:
                        e_s6(95, 115, 104, 114, 117, 40)
                        e_py_ident(name)
                        ech(44)
                        ech(32)
                        ecopy(_L3_rhs)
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
                        ecopy(_L3_rhs)
                        if ln != 32:
                            ech(44)
                            ech(32)
                            e_int(ln)
                        ech(41)
                    else:
                        e_py_ident(name)
                        e_s4(32, 62, 62, 32)
                        ecopy_p(_L3_rhs, _L5_rprec, 10)
                elif _L2_op == 141:
                    e_py_ident(name)
                    e_s4(32, 38, 32, 0)
                    ecopy_p(_L3_rhs, _L5_rprec, 8)
                elif _L2_op == 142:
                    if lu:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(_L3_rhs, _L5_rprec, 6)
                        e_s4(41, 32, 38, 32)
                        e_mask(ln)
                    else:
                        e_py_ident(name)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(_L3_rhs, _L5_rprec, 6)
                else:
                    if lu:
                        ech(40)
                        e_py_ident(name)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(_L3_rhs, _L5_rprec, 7)
                        e_s4(41, 32, 38, 32)
                        e_mask(ln)
                    else:
                        e_py_ident(name)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(_L3_rhs, _L5_rprec, 7)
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
            return _L10_s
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
                idx = e_mat_cur(idx)
                idx_nn = expr_nonneg
                idx_var = 1 if (1 if expr_is_var or expr_is_const else 0) else 0
                expect(93)
                _L13_op = tok
                next_tok()
                _L14_rhs = parse_assign()
                _L15_rbt = expr_bt
                _L16_rprec = expr_prec
                _L17_rhr = expr_has_rng
                _L18_rlo = expr_lo
                _L19_rhi = expr_hi
                _L20_rdir = expr_dirty
                apk = is_sym_ptr(name)
                if _L13_op != 61:
                    _L14_rhs = e_mat(_L14_rhs, _L16_rprec, _L15_rbt, _L20_rdir)
                    _L16_rprec = expr_prec
                    arr_e = epos
                    e_py_ident(name)
                    eend()
                    return e_mem_aug(arr_e, 1, idx, idx_var, idx_nn, apk, _L13_op, _L14_rhs, _L15_rbt, _L16_rprec)
                _L21_cv_rhs = e_conv_to(_L14_rhs, _L16_rprec, _L15_rbt, _L20_rdir, _L17_rhr, _L18_rlo, _L19_rhi, apk)
                _L22_s = epos
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(idx)
                ech(44)
                ech(32)
                ecopy(_L21_cv_rhs)
                ech(41)
                eend()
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
                return _L22_s
        tok_restore(_L1_saved_ft)
    return parse_ternary()

def parse_expr():
    return parse_assign()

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
    if tok == 3:
        _L1_saved_ft = ft_pos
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
                if 1 if p_scan < n_ft and (1 if ft_tok[p_scan if p_scan >= 0 else _neg(ft_tok, p_scan)] == 59 or ft_tok[p_scan if p_scan >= 0 else _neg(ft_tok, p_scan)] == 41 else 0) else 0:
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
            _L2_rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            _L3_rbt = expr_bt
            _L4_rprec = expr_prec
            _L5_rhr = expr_has_rng
            _L6_rlo = expr_lo
            _L7_rhi = expr_hi
            _L8_rdir = expr_dirty
            if op != 61:
                _L2_rhs = e_mat(_L2_rhs, _L4_rprec, _L3_rbt, _L8_rdir)
                _L4_rprec = expr_prec
                _L8_rdir = 0
            _L9_lesc = is_loc_esc(name)
            print_py_ident(name)
            if _L9_lesc:
                o_str(_str(b"[0]"))
            lpk = is_sym_ptr(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            _L10_do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            snr = 1 if (1 if (1 if (0 if lu else 1) and lpk == 0 else 0) and needs_conv(bt_uac(lbt, _L3_rbt), lbt) else 0) else 0
            if op == 61:
                if 1 if (1 if lpk != 0 and lpk != 7 else 0) and expr_is_ptr != lpk else 0:
                    o_str(_str(b" = _cast("))
                    print_ebuf(_L2_rhs)
                    o_str(_str(b", "))
                    print_fmt_tok(lpk)
                    o_ch(41)
                elif lpk == 0:
                    o_str(_str(b" = "))
                    o_conv_to(_L2_rhs, _L4_rprec, _L3_rbt, _L8_rdir, _L5_rhr, _L6_rlo, _L7_rhi, lbt)
                    s_li = find_loc(name)
                    if 1 if (1 if s_li >= 0 and (0 if _L9_lesc else 1) else 0) and is_ssa_loc(name) else 0:
                        if 1 if (1 if _L5_rhr and (0 if _L8_rdir else 1) else 0) and (1 if (0 if needs_conv(_L3_rbt, lbt) else 1) or rng_fits_bt(_L6_rlo, _L7_rhi, lbt) else 0) else 0:
                            loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                            loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = _L6_rlo if _L6_rlo < 0 else 0
                            loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = _L7_rhi if _L7_rhi > 0 else 0
                        elif bt_has_safe_rng(lbt):
                            loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                            loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = bt_rng_lo(lbt)
                            loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = bt_rng_hi(lbt)
                        else:
                            loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 0
                else:
                    o_str(_str(b" = "))
                    print_ebuf(_L2_rhs)
            elif op == 30:
                if lpk != 0:
                    o_str(_str(b" = _padd("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L2_rhs)
                    o_ch(41)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    if _L4_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    if _L4_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L10_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" + "))
                    print_ebuf(_L2_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" += "))
                    print_ebuf(_L2_rhs)
            elif op == 31:
                if lpk != 0:
                    o_str(_str(b" = _padd("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", -("))
                    print_ebuf(_L2_rhs)
                    o_str(_str(b"))"))
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    if _L4_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    if _L4_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L10_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" - "))
                    print_ebuf(_L2_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" -= "))
                    print_ebuf(_L2_rhs)
            elif op == 32:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    if _L4_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    if _L4_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L10_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" * "))
                    print_ebuf(_L2_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" *= "))
                    print_ebuf(_L2_rhs)
            elif op == 33:
                if _L10_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32(_cdiv("))
                    else:
                        o_str(_str(b" = _chks(_cdiv("))
                else:
                    o_str(_str(b" = _cdiv("))
                print_py_ident(name)
                if _L9_lesc:
                    o_str(_str(b"[0]"))
                o_str(_str(b", "))
                print_ebuf(_L2_rhs)
                o_ch(41)
                if _L10_do_t:
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
            elif op == 34:
                o_str(_str(b" = _cmod("))
                print_py_ident(name)
                if _L9_lesc:
                    o_str(_str(b"[0]"))
                o_str(_str(b", "))
                print_ebuf(_L2_rhs)
                o_ch(41)
            elif op == 35:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shlu("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L2_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" << "))
                    if _L4_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif _L10_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shl32("))
                    else:
                        o_str(_str(b" = _shls("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L2_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" <<= "))
                    print_ebuf(_L2_rhs)
            elif op == 36:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shru("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L2_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif _L10_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shr32("))
                    else:
                        o_str(_str(b" = _shrs("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b", "))
                    print_ebuf(_L2_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" >>= "))
                    print_ebuf(_L2_rhs)
            elif op == 141:
                o_str(_str(b" &= "))
                print_ebuf(_L2_rhs)
            elif op == 142:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" | "))
                    if _L4_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" | "))
                    if _L4_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" |= "))
                    print_ebuf(_L2_rhs)
            else:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" ^ "))
                    if _L4_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L9_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" ^ "))
                    if _L4_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L2_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L2_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" ^= "))
                    print_ebuf(_L2_rhs)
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
                idx = e_mat_cur(idx)
                idx_nn = expr_nonneg
                idx_var = expr_is_var
                expect(93)
                expect(61)
                _L11_rhs = parse_assign()
                _L12_rbt = expr_bt
                _L13_rprec = expr_prec
                _L14_rhr = expr_has_rng
                _L15_rlo = expr_lo
                _L16_rhi = expr_hi
                _L17_rdir = expr_dirty
                apk = is_sym_ptr(name)
                if 1 if (1 if opt_no_inline and (0 if opt_no_asan else 1) else 0) and (0 if idx_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(idx)
                    o_str(_str(b", "))
                    o_conv_to(_L11_rhs, _L13_rprec, _L12_rbt, _L17_rdir, _L14_rhr, _L15_rlo, _L16_rhi, apk)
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
                o_conv_to(_L11_rhs, _L13_rprec, _L12_rbt, _L17_rdir, _L14_rhr, _L15_rlo, _L16_rhi, apk)
                return
        ft_restore(_L1_saved_ft)
    e = parse_expr()
    e = e_mat_cur(e)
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

def parse_local_decl():
    global epos, err_count
    decl_line = src_line
    bt = parse_base_type()
    is_stat = last_decl_stat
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
        arr_n = 0
        unsized_arr = 0
        if tok == 91:
            next_tok()
            if tok == 93:
                unsized_arr = 1
            else:
                arr_n = pc_bor()
            expect(93)
            pk = bt
        check_unsigned_scalar(name, bt, pk, arr_n)
        is_esc = 1 if (1 if (1 if pk == 0 and arr_n == 0 else 0) and is_esc_name(name) else 0) else 0
        add_loc(name, pk, bt, arr_n, is_esc)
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
                    if tok == 2:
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
                        iv_e = _cast(_malloc(256 * 4, 6718), _I32)
                        iv_cap = 256
                        niv = 0
                        while 1 if tok != 125 and tok != 0 else 0:
                            ae = parse_assign()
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
                        _free(iv_e, 6736)
                else:
                    if arr_n <= 0:
                        arr_n = 1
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
                if tok == 2:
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
                    _L5_iv_e = _cast(_malloc(256 * 4, 6824), _I32)
                    _L6_iv_cap = 256
                    _L7_niv = 0
                    while 1 if tok != 125 and tok != 0 else 0:
                        _L8_ae = parse_assign()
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
                    _free(_L5_iv_e, 6845)
            else:
                if arr_n <= 0:
                    arr_n = 1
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
    global epos, n_loc, n_td, stmt_elided, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, loop_depth, outer_loop_start, indent, for_id, out_len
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
                indent += 1
                parse_stmt_or_block()
                indent -= 1
                loop_depth -= 1
                outer_loop_start = _L2_saved_ols
                n_loc = saved_loc
                n_td = saved_td
                return
            ft_restore(sp_ft)
        if is_type_start():
            parse_local_decl()
        elif tok != 59:
            rec_line(src_line)
            saved_ol = out_len
            stmt_elided = 0
            emit_indent()
            emit_expr_stmt_body()
            if stmt_elided:
                out_len = saved_ol
            else:
                nl()
            stmt_elided = 0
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
            cond_off = e_mat_cur(cond_off)
        expect(59)
        clen = 0
        if has_cond:
            while ebuf[_i0 if (_i0 := cond_off + clen) >= 0 else _neg(ebuf, _i0)] != 0:
                clen += 1
        cond_save = _cast(_malloc((clen + 1) * 4, 7311), _I32)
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
            stmt_elided = 0
            emit_indent()
            emit_expr_stmt_body()
            if stmt_elided:
                o_str(_str(b"pass"))
            stmt_elided = 0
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
            indent += 1
            parse_stmt_or_block()
            loop_depth -= 1
            outer_loop_start = saved_ols2
            _L4_after_ft = ft_pos
            ft_restore(step_ft)
            rec_line(step_line)
            eu_reset()
            _L5_saved_ol = out_len
            stmt_elided = 0
            emit_indent()
            emit_expr_stmt_body()
            if stmt_elided:
                out_len = _L5_saved_ol
            else:
                nl()
            stmt_elided = 0
            epos = 0
            ft_restore(_L4_after_ft)
            indent -= 1
        else:
            rec_line(cond_line)
            emit_indent()
            if has_cond:
                o_str(_str(b"while "))
                _L6_k = 0
                while _L6_k < clen:
                    o_ch(cond_save[_L6_k])
                    _L6_k += 1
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
        _free(cond_save, 7431)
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
    saved_ol = out_len
    stmt_elided = 0
    rec_line(st_line)
    emit_indent()
    emit_expr_stmt_body()
    if stmt_elided:
        out_len = saved_ol
    else:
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, n_seen_loc, loc_uid, block_depth, sl_len, glb_name, glb_hnext, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, glb_esc, n_glb, glb_cap, n_td, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, n_esc, n_nn_loc, fn_has_stack, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_ret_bt, cur_fn_ret_ptr, cur_fn_idx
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
            pnames = _cast(_malloc(32 * 4, 7576), _I32)
            pptr = _cast(_malloc(32 * 4, 7577), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 7578), _I32)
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
                _free(pnames, 7665)
                _free(pptr, 7666)
                _free(pbt_arr, 7667)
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
            _free(pnames, 7843)
            _free(pptr, 7844)
            _free(pbt_arr, 7845)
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
                emit_indent()
                o_str(_str(b"for _v in _stk: _v.release()"))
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
                arr_n = 0
                unsized_arr = 0
                if tok == 91:
                    next_tok()
                    if tok == 93:
                        unsized_arr = 1
                    else:
                        arr_n = pc_bor()
                    expect(93)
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
                        g_iv = _cast(_malloc(g_cap * 4, 7911), _I32)
                        while 1 if tok != 125 and tok != 0 else 0:
                            ae = parse_assign()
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
                    elif 1 if (1 if arr_n > 0 or unsized_arr else 0) and tok == 2 else 0:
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
                            glb_file = grow_i32(glb_file, n_glb, glb_cap)
                            glb_line = grow_i32(glb_line, n_glb, glb_cap)
                            glb_stat = grow_i32(glb_stat, n_glb, glb_cap)
                            glb_written = grow_i32(glb_written, n_glb, glb_cap)
                            glb_esc = grow_i32(glb_esc, n_glb, glb_cap)
                        glb_name[n_glb if n_glb >= 0 else _neg(glb_name, n_glb)] = name
                        gh = id_bucket(name)
                        glb_hnext[n_glb if n_glb >= 0 else _neg(glb_hnext, n_glb)] = glb_hhead[gh]
                        glb_hhead[gh] = n_glb
                        glb_ptr[n_glb if n_glb >= 0 else _neg(glb_ptr, n_glb)] = is_ptr
                        glb_bt[n_glb if n_glb >= 0 else _neg(glb_bt, n_glb)] = bt
                        glb_arr[n_glb if n_glb >= 0 else _neg(glb_arr, n_glb)] = arr_n
                        glb_file[n_glb if n_glb >= 0 else _neg(glb_file, n_glb)] = cur_file
                        glb_line[n_glb if n_glb >= 0 else _neg(glb_line, n_glb)] = decl_line
                        glb_stat[n_glb if n_glb >= 0 else _neg(glb_stat, n_glb)] = is_stat
                        is_gesc = 1 if (1 if (1 if (1 if arr_n == 0 and is_ptr == 0 else 0) and bt != 7 else 0) and is_gesc_name(name) else 0) else 0
                        glb_esc[n_glb if n_glb >= 0 else _neg(glb_esc, n_glb)] = is_gesc
                        n_glb += 1
                        print_py_ident(name)
                        if arr_n > 0:
                            o_str(_str(b" = _arr("))
                            o_int(arr_n)
                            o_str(_str(b", "))
                            print_fmt_tok(bt)
                            o_ch(41)
                            nl()
                            if g_str_init:
                                _L2_si = 0
                                while _L2_si < str_len:
                                    print_py_ident(name)
                                    o_ch(91)
                                    o_int(_L2_si)
                                    o_str(_str(b"] = "))
                                    cv = str_buf[_L2_si] & 255
                                    if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and cv >= 128 else 0:
                                        cv = cv - 256
                                    o_int(cv)
                                    nl()
                                    _L2_si += 1
                            elif g_iv:
                                _L3_si = 0
                                while 1 if _L3_si < g_niv and _L3_si < arr_n else 0:
                                    print_py_ident(name)
                                    o_ch(91)
                                    o_int(_L3_si)
                                    o_str(_str(b"] = "))
                                    print_ebuf(g_iv[_L3_si])
                                    nl()
                                    _L3_si += 1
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
                    _free(g_iv, 8026)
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
        _free(dead_to, 8611)
    dead_to = _cast(_malloc((out_len + 1) * 4, 8612), _I32)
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
        _free(dead_to, 8693)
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, stat_loc_uid, last_decl_stat, block_depth, sl_buf, sl_len, sl_cap, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_len, id_tok, id_mac, ch_cls, scan_hhead, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, glb_esc, gesc_name, n_gesc, gesc_cap, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, td_name, td_bt, td_ptr, n_td, td_cap, last_td_ptr, stmt_elided, fn_cap, opt_no_inline, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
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
    src = _cast(_malloc(src_cap * 4, 8861), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 8863), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 8865), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 8867), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 8869), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 8870), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 8871), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 8872), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 8873), _I32)
    loc_py = _cast(_malloc(loc_cap * 4, 8874), _I32)
    loc_has_rng = _cast(_malloc(loc_cap * 4, 8875), _I32)
    loc_rlo = _cast(_malloc(loc_cap * 4, 8876), _I32)
    loc_rhi = _cast(_malloc(loc_cap * 4, 8877), _I32)
    ssa_loc_cap = 128
    ssa_loc_name = _cast(_malloc(ssa_loc_cap * 4, 8879), _I32)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _cast(_malloc(seen_loc_cap * 4, 8882), _I32)
    n_seen_loc = 0
    loc_uid = 0
    stat_loc_uid = 0
    last_decl_stat = 0
    block_depth = 0
    sl_cap = 1024
    sl_len = 0
    sl_buf = _cast(_malloc(sl_cap, 8889), 'B')
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 8891), _I32)
    glb_hnext = _cast(_malloc(glb_cap * 4, 8892), _I32)
    glb_hhead = _cast(_malloc(4096 * 4, 8893), _I32)
    fn_hhead = _cast(_malloc(4096 * 4, 8894), _I32)
    id_hhead = _cast(_malloc(4096 * 4, 8895), _I32)
    hi = 0
    while hi < 4096:
        glb_hhead[hi] = -1
        fn_hhead[hi] = -1
        id_hhead[hi] = -1
        hi += 1
    id_cap = 1024
    n_id = 0
    id_hnext = _cast(_malloc(id_cap * 4, 8898), _I32)
    id_off = _cast(_malloc(id_cap * 4, 8899), _I32)
    id_len = _cast(_malloc(id_cap * 4, 8900), _I32)
    id_tok = _cast(_malloc(id_cap * 4, 8901), _I32)
    id_mac = _cast(_malloc(id_cap * 4, 8902), _I32)
    ca_cap = 512
    ca_sp = 0
    ca_e = _cast(_malloc(ca_cap * 4, 8904), _I32)
    ca_prec = _cast(_malloc(ca_cap * 4, 8904), _I32)
    ca_bt = _cast(_malloc(ca_cap * 4, 8904), _I32)
    ca_ptr = _cast(_malloc(ca_cap * 4, 8904), _I32)
    ca_c = _cast(_malloc(ca_cap * 4, 8905), _I32)
    ca_cv = _cast(_malloc(ca_cap * 4, 8905), _I32)
    ca_hr = _cast(_malloc(ca_cap * 4, 8905), _I32)
    ca_rlo = _cast(_malloc(ca_cap * 4, 8906), _I32)
    ca_rhi = _cast(_malloc(ca_cap * 4, 8906), _I32)
    ca_nn = _cast(_malloc(ca_cap * 4, 8906), _I32)
    ca_var = _cast(_malloc(ca_cap * 4, 8906), _I32)
    scan_hhead = _cast(_malloc(256 * 4, 8907), _I32)
    _L1_hi = 0
    while _L1_hi < 256:
        scan_hhead[_L1_hi] = -1
        _L1_hi += 1
    ch_cls = _cast(_malloc(256 * 4, 8909), _I32)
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
    glb_ptr = _cast(_malloc(glb_cap * 4, 8920), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 8921), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 8922), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 8923), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 8924), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 8925), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 8926), _I32)
    glb_esc = _cast(_malloc(glb_cap * 4, 8927), _I32)
    gesc_cap = 64
    n_gesc = 0
    gesc_name = _cast(_malloc(gesc_cap * 4, 8929), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 8931), _I32)
    fn_hnext = _cast(_malloc(fn_cap * 4, 8932), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 8933), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 8934), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 8935), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 8936), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 8937), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 8938), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 8939), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 8940), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 8941), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 8942), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 8943), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 8944), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 8945), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 8946), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 8947), _I32)
    fn_has_rng = _cast(_malloc(fn_cap * 4, 8948), _I32)
    fn_rlo = _cast(_malloc(fn_cap * 4, 8949), _I32)
    fn_rhi = _cast(_malloc(fn_cap * 4, 8950), _I32)
    fn_is_empty = _cast(_malloc(fn_cap * 4, 8951), _I32)
    td_cap = 128
    n_td = 0
    td_name = _cast(_malloc(td_cap * 4, 8953), _I32)
    td_bt = _cast(_malloc(td_cap * 4, 8954), _I32)
    td_ptr = _cast(_malloc(td_cap * 4, 8955), _I32)
    last_td_ptr = 0
    stmt_elided = 0
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 8961), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 8962), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 8963), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 8964), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 8965), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 8966), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 8969), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 8970), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 8971), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 8974), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 8975), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 8976), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 8977), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 8980), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 8981), _I32)
    sub_first = _cast(_malloc(sub_cap * 4, 8982), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 8983), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 8984), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 8985), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 8986), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 8987), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 8988), _I32)
    sub_hr = _cast(_malloc(sub_cap * 4, 8989), _I32)
    sub_rlo = _cast(_malloc(sub_cap * 4, 8990), _I32)
    sub_rhi = _cast(_malloc(sub_cap * 4, 8991), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 8993), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 8996), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 8999), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 9000), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 9001), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 9002), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 9003), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 9005), _I32)
    pp_taken = _cast(_malloc(64 * 4, 9006), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 9010), _I32)
    in_pos = _cast(_malloc(32 * 4, 9011), _I32)
    in_end = _cast(_malloc(32 * 4, 9012), _I32)
    in_mac = _cast(_malloc(32 * 4, 9013), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 9017), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 9018), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 9019), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 9020), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 9021), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 9022), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 9024), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 9032), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 9033), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 9034), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 9035), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 9037), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 9040), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 9041), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 9043), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 9045), _I32)
    eu_mod = _cast(_malloc(128 * 4, 9046), _I32)
    eu_read = _cast(_malloc(128 * 4, 9047), _I32)
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"903"))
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
        out_buf = _cast(_malloc(out_cap, 9241), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 9242), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 9243), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 9244), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 9246), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 9247), _I32)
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
        _free(dead_to, 9396)
        dead_ready = 0
    if opt_compact:
        _free(out_buf, 9397)
        _free(fn_out_s, 9397)
        _free(fn_out_e, 9397)
        _free(fn_live, 9397)
        _free(cg_from, 9397)
        _free(cg_to, 9397)
    _free(src, 9398)
    _free(pool, 9398)
    _free(ebuf, 9398)
    _free(str_buf, 9398)
    _free(loc_name, 9399)
    _free(loc_ptr, 9399)
    _free(loc_bt, 9399)
    _free(loc_arr, 9399)
    _free(loc_esc, 9399)
    _free(loc_py, 9399)
    _free(loc_has_rng, 9400)
    _free(loc_rlo, 9400)
    _free(loc_rhi, 9400)
    _free(ssa_loc_name, 9400)
    _free(seen_loc, 9400)
    _free(glb_name, 9401)
    _free(glb_hnext, 9401)
    _free(glb_hhead, 9401)
    _free(fn_hhead, 9401)
    _free(id_hhead, 9402)
    _free(id_hnext, 9402)
    _free(id_off, 9402)
    _free(id_len, 9402)
    _free(id_tok, 9402)
    _free(id_mac, 9402)
    _free(ch_cls, 9402)
    _free(scan_hhead, 9402)
    _free(ca_e, 9403)
    _free(ca_prec, 9403)
    _free(ca_bt, 9403)
    _free(ca_ptr, 9403)
    _free(ca_c, 9403)
    _free(ca_cv, 9403)
    _free(ca_hr, 9403)
    _free(ca_rlo, 9403)
    _free(ca_rhi, 9403)
    _free(ca_nn, 9403)
    _free(ca_var, 9403)
    _free(sl_buf, 9404)
    _free(glb_ptr, 9404)
    _free(glb_bt, 9404)
    _free(glb_arr, 9404)
    _free(glb_file, 9404)
    _free(glb_line, 9404)
    _free(glb_stat, 9404)
    _free(glb_written, 9404)
    _free(glb_esc, 9404)
    _free(gesc_name, 9404)
    _free(fn_name, 9405)
    _free(fn_hnext, 9405)
    _free(fn_ret, 9405)
    _free(fn_ret_bt, 9405)
    _free(fn_def, 9405)
    _free(fn_file, 9405)
    _free(fn_line, 9405)
    _free(fn_stat, 9405)
    _free(fn_called, 9406)
    _free(fn_cfile, 9406)
    _free(fn_cline, 9406)
    _free(fn_is_inl, 9407)
    _free(fn_inl_pos, 9407)
    _free(fn_inl_end, 9407)
    _free(fn_inl_np, 9407)
    _free(fn_inl_pbase, 9407)
    _free(fn_inl_busy, 9407)
    _free(fn_has_rng, 9408)
    _free(fn_rlo, 9408)
    _free(fn_rhi, 9408)
    _free(fn_is_empty, 9408)
    _free(td_name, 9409)
    _free(td_bt, 9409)
    _free(td_ptr, 9409)
    _free(inl_tok, 9410)
    _free(inl_num, 9410)
    _free(inl_id, 9410)
    _free(inl_uns, 9410)
    _free(inl_nstr, 9410)
    _free(inl_line, 9410)
    _free(inl_pname, 9411)
    _free(inl_pptr, 9411)
    _free(inl_pbt, 9411)
    _free(inl_pos_st, 9412)
    _free(inl_end_st, 9412)
    _free(inl_sbase_st, 9412)
    _free(inl_np_st, 9412)
    _free(sub_name, 9413)
    _free(sub_ebuf, 9413)
    _free(sub_first, 9413)
    _free(sub_prec, 9413)
    _free(sub_bt, 9413)
    _free(sub_ptr, 9413)
    _free(sub_nn, 9413)
    _free(sub_c, 9413)
    _free(sub_cv, 9413)
    _free(sub_hr, 9413)
    _free(sub_rlo, 9413)
    _free(sub_rhi, 9413)
    _free(esc_name, 9414)
    _free(nn_loc_name, 9414)
    _free(mac_name, 9415)
    _free(mac_body, 9415)
    _free(mac_blen, 9415)
    _free(mac_def, 9415)
    _free(mac_busy, 9415)
    _free(pp_active, 9416)
    _free(pp_taken, 9416)
    _free(in_is_pool, 9417)
    _free(in_pos, 9417)
    _free(in_end, 9417)
    _free(in_mac, 9417)
    _free(ft_tok, 9418)
    _free(ft_num, 9418)
    _free(ft_id, 9418)
    _free(ft_uns, 9418)
    _free(ft_nstr, 9418)
    _free(ft_line, 9418)
    _free(ft_sbuf, 9418)
    _free(ext_name, 9419)
    _free(ext_mod, 9419)
    _free(ext_ptr, 9419)
    _free(ext_bt, 9419)
    _free(imp_mod, 9419)
    _free(lmap_py, 9420)
    _free(lmap_c, 9420)
    _free(inc_dirs, 9420)
    _free(eu_calls, 9420)
    _free(eu_mod, 9420)
    _free(eu_read, 9420)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(266,337),(267,338),(268,339),(269,340),(270,342),(271,343),(273,344),(274,345),(276,348),(277,349),(278,350),(279,351),(280,353),(281,354),(283,355),(284,356),(286,359),(288,360),(289,361),(290,362),(291,364),(293,367),(295,368),(296,369),(297,370),(298,372),(300,375),(302,376),(303,377),(304,378),(305,380),(307,384),(308,385),(310,386),(311,387),(312,388),(314,389),(316,390),(317,392),(319,395),(320,396),(322,399),(323,400),(325,401),(327,402),(329,403),(331,404),(333,405),(335,406),(337,407),(339,408),(341,409),(343,410),(345,411),(347,412),(349,413),(351,414),(353,415),(355,416),(357,417),(359,420),(360,421),(361,422),(362,423),(364,424),(366,425),(368,426),(369,428),(370,429),(372,430),(374,431),(375,433),(376,434),(378,435),(380,436),(382,437),(383,439),(384,440),(386,441),(388,442),(390,443),(392,444),(393,446),(397,447),(401,448),(405,449),(409,450),(413,451),(417,452),(421,453),(425,454),(429,455),(431,458),(433,459),(434,460),(435,461),(436,462),(437,463),(438,464),(439,466),(440,468),(441,469),(442,470),(443,471),(444,472),(445,473),(446,474),(447,476),(448,477),(449,478),(450,479),(451,480),(452,481),(453,482),(454,483),(456,486),(458,487),(459,488),(460,489),(461,490),(462,491),(463,493),(464,494),(465,495),(466,496),(468,497),(469,499),(470,500),(471,501),(472,502),(473,503),(474,504),(475,505),(476,507),(477,508),(478,509),(479,510),(480,511),(481,512),(482,513),(483,514),(485,517),(487,518),(488,519),(489,520),(490,522),(491,523),(493,526),(494,527),(496,530),(498,531),(499,532),(500,533),(503,534),(504,535),(506,539),(508,540),(509,541),(510,542),(513,543),(514,544),(516,548),(517,549),(518,550),(519,551),(520,552),(525,553),(530,554),(531,556),(532,558),(534,559),(536,562),(537,563),(538,564),(541,567),(542,568),(543,569),(545,570),(547,571),(550,574),(551,575),(552,576),(554,577),(556,578),(558,579),(560,580),(563,583),(565,584),(566,585),(567,586),(568,587),(569,589),(570,590),(572,592),(574,596),(575,597),(576,598),(577,599),(578,600),(580,604),(581,605),(582,606),(583,607),(586,608),(587,610),(589,611),(591,614),(592,615),(593,616),(594,617),(595,618),(597,622),(598,623),(599,624),(600,625),(601,626),(603,630),(604,631),(605,634),(607,635),(609,636),(611,637),(613,638),(615,639),(617,640),(619,641),(621,642),(623,643),(625,644),(627,645),(629,646),(631,647),(633,648),(635,649),(637,650),(639,651),(641,652),(643,653),(645,654),(647,661),(648,662),(649,663),(650,664),(652,665),(653,667),(655,670),(657,671),(658,672),(661,674),(662,675),(664,679),(666,680),(667,681),(668,682),(669,683),(670,684),(671,686),(672,687),(673,688),(675,692),(676,693),(677,694),(678,695),(679,696),(681,700),(682,701),(683,702),(685,705),(687,706),(688,707),(689,708),(690,709),(692,711),(694,715),(696,716),(697,717),(698,718),(700,721),(701,722),(702,723),(703,724),(705,725),(706,727),(708,730),(710,731),(712,732),(713,733),(714,734),(715,735),(716,736),(717,738),(718,739),(720,743),(722,744),(724,745),(725,746),(726,747),(727,748),(728,749),(729,751),(730,752),(732,756),(733,757),(735,758),(737,759),(739,760),(743,761),(745,762),(747,763),(749,764),(751,765),(753,766),(755,767),(757,768),(759,769),(761,770),(763,771),(765,772),(767,773),(769,774),(771,775),(773,776),(775,777),(777,778),(779,779),(781,780),(784,781),(786,784),(788,785),(790,786),(791,787),(792,788),(793,789),(794,790),(795,791),(796,793),(797,794),(798,795),(799,796),(800,797),(802,800),(804,801),(805,802),(806,803),(808,804),(809,806),(810,807),(811,808),(812,809),(813,811),(814,812),(815,813),(816,814),(817,815),(819,818),(820,819),(821,820),(822,821),(823,822),(824,823),(825,824),(826,826),(828,829),(829,830),(830,831),(831,832),(832,833),(833,834),(834,835),(835,836),(837,837),(838,839),(839,840),(840,841),(841,842),(842,843),(843,846),(844,847),(845,849),(846,850),(847,851),(848,852),(849,854),(850,855),(851,857),(852,858),(853,859),(854,860),(855,861),(856,864),(858,867),(859,868),(860,869),(861,870),(862,871),(863,872),(864,874),(866,875),(867,876),(868,878),(869,879),(870,880),(871,881),(872,882),(873,885),(875,886),(877,889),(878,890),(879,891),(880,892),(881,893),(882,894),(884,898),(885,899),(886,900),(887,901),(888,902),(890,904),(892,908),(893,909),(894,910),(895,911),(896,912),(898,913),(899,915),(901,918),(902,919),(903,920),(904,921),(905,922),(906,923),(909,924),(912,925),(915,926),(918,927),(921,928),(922,929),(923,930),(924,931),(926,932),(927,933),(929,935),(930,937),(931,939),(933,942),(934,943),(935,944),(936,945),(938,949),(939,950),(941,951),(943,952),(945,953),(947,956),(948,957),(950,958),(952,961),(953,962),(955,963),(957,964),(959,965),(961,968),(962,969),(964,970),(966,971),(968,974),(969,975),(971,978),(973,979),(974,980),(975,981),(977,982),(979,983),(981,984),(983,985),(984,986),(985,987),(986,988),(987,989),(988,991),(989,993),(991,997),(992,998),(993,999),(994,1000),(996,1001),(997,1003),(999,1006),(1000,1007),(1001,1008),(1003,1009),(1005,1012),(1007,1013),(1008,1014),(1009,1015),(1010,1016),(1011,1017),(1012,1018),(1013,1020),(1014,1021),(1015,1022),(1016,1023),(1017,1024),(1018,1025),(1019,1026),(1020,1028),(1021,1029),(1022,1030),(1023,1031),(1024,1032),(1025,1033),(1026,1034),(1027,1035),(1029,1038),(1030,1039),(1031,1040),(1032,1041),(1035,1042),(1036,1043),(1037,1044),(1038,1045),(1041,1046),(1042,1047),(1044,1050),(1045,1051),(1046,1052),(1049,1055),(1051,1056),(1054,1059),(1056,1060),(1058,1061),(1059,1062),(1060,1063),(1062,1067),(1064,1068),(1065,1069),(1066,1070),(1067,1071),(1068,1073),(1069,1074),(1071,1077),(1073,1078),(1075,1079),(1076,1080),(1077,1081),(1078,1082),(1079,1083),(1081,1087),(1083,1088),(1084,1089),(1085,1090),(1086,1091),(1087,1092),(1088,1094),(1089,1095),(1090,1096),(1091,1097),(1092,1099),(1093,1100),(1094,1101),(1095,1102),(1096,1104),(1097,1105),(1098,1106),(1099,1107),(1101,1108),(1102,1110),(1103,1111),(1105,1113),(1106,1114),(1107,1115),(1108,1117),(1109,1119),(1111,1123),(1112,1124),(1114,1125),(1115,1126),(1117,1127),(1119,1128),(1121,1133),(1123,1134),(1124,1135),(1126,1136),(1127,1137),(1128,1138),(1129,1140),(1130,1141),(1131,1142),(1132,1143),(1133,1144),(1135,1145),(1136,1146),(1137,1147),(1138,1148),(1139,1150),(1140,1151),(1141,1153),(1142,1154),(1143,1155),(1144,1156),(1145,1157),(1146,1159),(1147,1160),(1148,1161),(1149,1162),(1150,1163),(1151,1164),(1152,1166),(1154,1168),(1155,1169),(1156,1171),(1157,1172),(1158,1173),(1159,1175),(1160,1176),(1162,1177),(1163,1178),(1164,1180),(1165,1181),(1166,1182),(1167,1183),(1168,1184),(1169,1185),(1170,1186),(1171,1187),(1172,1188),(1173,1189),(1174,1191),(1175,1192),(1176,1193),(1177,1194),(1178,1196),(1180,1197),(1181,1198),(1182,1199),(1183,1200),(1184,1201),(1185,1202),(1186,1204),(1187,1205),(1188,1206),(1189,1208),(1192,1210),(1193,1211),(1194,1212),(1195,1213),(1196,1216),(1197,1217),(1198,1218),(1199,1219),(1202,1220),(1203,1221),(1204,1223),(1205,1224),(1206,1225),(1207,1227),(1208,1228),(1209,1229),(1210,1231),(1211,1232),(1212,1234),(1213,1235),(1214,1236),(1215,1237),(1216,1238),(1217,1239),(1218,1240),(1219,1241),(1220,1242),(1221,1243),(1222,1244),(1223,1246),(1224,1247),(1225,1248),(1226,1250),(1227,1251),(1228,1252),(1229,1253),(1230,1254),(1231,1255),(1232,1256),(1233,1257),(1234,1259),(1235,1261),(1236,1262),(1237,1264),(1238,1265),(1239,1266),(1240,1268),(1241,1269),(1243,1272),(1245,1273),(1246,1274),(1248,1275),(1249,1276),(1250,1277),(1251,1279),(1252,1280),(1253,1281),(1254,1282),(1255,1283),(1257,1284),(1258,1286),(1261,1287),(1264,1288),(1269,1289),(1271,1292),(1273,1293),(1274,1294),(1275,1295),(1276,1296),(1277,1297),(1279,1298),(1280,1299),(1281,1300),(1282,1301),(1283,1302),(1284,1303),(1286,1304),(1287,1305),(1288,1306),(1291,1307),(1293,1309),(1294,1310),(1295,1311),(1296,1312),(1297,1314),(1298,1315),(1299,1316),(1300,1317),(1301,1318),(1303,1320),(1304,1323),(1306,1325),(1307,1328),(1308,1329),(1310,1332),(1312,1333),(1313,1334),(1314,1335),(1315,1336),(1316,1337),(1318,1338),(1319,1339),(1320,1340),(1321,1341),(1322,1342),(1323,1343),(1325,1344),(1326,1345),(1327,1346),(1329,1348),(1330,1350),(1332,1352),(1333,1355),(1334,1356),(1336,1359),(1338,1360),(1339,1361),(1340,1362),(1341,1363),(1342,1364),(1344,1365),(1345,1366),(1346,1367),(1347,1368),(1348,1369),(1349,1370),(1351,1371),(1354,1372),(1355,1373),(1356,1374),(1357,1375),(1358,1376),(1360,1377),(1363,1378),(1365,1380),(1366,1383),(1367,1384),(1369,1387),(1371,1388),(1372,1389),(1373,1390),(1374,1391),(1375,1392),(1377,1393),(1378,1394),(1379,1395),(1380,1396),(1383,1397),(1386,1398),(1389,1399),(1393,1400),(1394,1401),(1395,1402),(1396,1403),(1397,1404),(1399,1405),(1401,1406),(1404,1407),(1406,1409),(1408,1410),(1410,1411),(1413,1412),(1414,1414),(1415,1416),(1416,1417),(1418,1420),(1420,1421),(1421,1422),(1422,1423),(1423,1424),(1424,1425),(1426,1426),(1427,1427),(1428,1428),(1429,1429),(1430,1430),(1431,1431),(1432,1432),(1433,1433),(1434,1434),(1435,1435),(1436,1436),(1437,1437),(1439,1439),(1440,1442),(1441,1443),(1443,1446),(1445,1447),(1446,1448),(1447,1449),(1448,1450),(1449,1451),(1451,1452),(1452,1453),(1453,1454),(1454,1455),(1455,1456),(1456,1457),(1457,1458),(1459,1460),(1460,1463),(1461,1464),(1463,1467),(1465,1468),(1466,1469),(1467,1470),(1468,1471),(1469,1472),(1471,1473),(1472,1474),(1473,1475),(1474,1476),(1475,1477),(1477,1479),(1478,1482),(1479,1483),(1481,1486),(1483,1487),(1484,1488),(1485,1489),(1486,1490),(1487,1491),(1489,1492),(1490,1493),(1491,1494),(1492,1495),(1493,1496),(1494,1497),(1495,1498),(1497,1500),(1498,1503),(1499,1504),(1501,1507),(1503,1508),(1504,1509),(1505,1510),(1506,1511),(1507,1512),(1509,1513),(1510,1514),(1511,1515),(1512,1516),(1513,1517),(1514,1518),(1516,1519),(1517,1520),(1518,1521),(1519,1522),(1521,1524),(1522,1527),(1523,1528),(1525,1531),(1527,1532),(1528,1533),(1529,1534),(1530,1535),(1531,1536),(1533,1537),(1534,1538),(1535,1539),(1536,1540),(1537,1541),(1538,1542),(1540,1543),(1541,1544),(1542,1545),(1543,1546),(1545,1548),(1546,1551),(1547,1552),(1549,1555),(1551,1556),(1552,1557),(1553,1558),(1555,1559),(1556,1560),(1557,1561),(1558,1562),(1559,1563),(1561,1564),(1562,1565),(1563,1566),(1564,1567),(1566,1568),(1567,1569),(1568,1570),(1569,1571),(1570,1573),(1571,1574),(1573,1575),(1574,1576),(1575,1577),(1576,1578),(1577,1579),(1578,1581),(1579,1582),(1581,1585),(1583,1586),(1584,1587),(1585,1588),(1586,1590),(1588,1593),(1590,1594),(1591,1595),(1592,1596),(1593,1597),(1594,1598),(1595,1599),(1596,1600),(1597,1601),(1598,1602),(1599,1603),(1600,1604),(1601,1605),(1602,1606),(1603,1607),(1604,1608),(1605,1609),(1606,1610),(1607,1613),(1608,1615),(1609,1616),(1610,1617),(1611,1618),(1612,1619),(1613,1620),(1615,1621),(1616,1622),(1617,1624),(1618,1625),(1619,1626),(1620,1627),(1621,1628),(1624,1629),(1625,1630),(1626,1631),(1628,1632),(1629,1633),(1630,1635),(1631,1636),(1632,1637),(1633,1638),(1634,1639),(1635,1640),(1637,1641),(1638,1642),(1639,1645),(1640,1646),(1641,1647),(1643,1648),(1644,1649),(1645,1651),(1646,1653),(1647,1654),(1648,1655),(1649,1656),(1650,1657),(1652,1658),(1653,1659),(1654,1660),(1656,1662),(1657,1663),(1660,1665),(1661,1667),(1662,1668),(1664,1672),(1666,1673),(1667,1674),(1668,1675),(1669,1676),(1670,1677),(1671,1678),(1672,1679),(1673,1680),(1674,1681),(1675,1682),(1678,1684),(1679,1685),(1682,1687),(1683,1688),(1684,1689),(1685,1690),(1687,1691),(1688,1693),(1689,1694),(1690,1695),(1693,1696),(1695,1698),(1696,1699),(1697,1701),(1698,1703),(1699,1704),(1700,1705),(1703,1706),(1705,1707),(1706,1708),(1707,1709),(1710,1710),(1711,1711),(1712,1712),(1715,1713),(1716,1714),(1717,1715),(1718,1718),(1719,1720),(1722,1721),(1723,1722),(1724,1724),(1725,1725),(1726,1726),(1727,1727),(1728,1728),(1729,1730),(1733,1731),(1737,1732),(1738,1733),(1739,1734),(1740,1735),(1741,1736),(1742,1737),(1743,1738),(1744,1739),(1745,1740),(1746,1741),(1747,1745),(1751,1746),(1752,1747),(1753,1748),(1754,1749),(1756,1752),(1758,1753),(1759,1754),(1760,1755),(1761,1756),(1762,1757),(1763,1758),(1764,1759),(1765,1760),(1766,1761),(1767,1762),(1768,1763),(1769,1764),(1770,1766),(1771,1767),(1772,1768),(1773,1769),(1774,1770),(1775,1771),(1776,1772),(1777,1773),(1778,1774),(1779,1775),(1780,1776),(1781,1778),(1782,1779),(1783,1780),(1784,1781),(1785,1782),(1786,1783),(1788,1784),(1789,1785),(1790,1786),(1791,1787),(1792,1788),(1793,1790),(1794,1791),(1795,1792),(1796,1793),(1797,1794),(1798,1795),(1799,1796),(1800,1797),(1801,1798),(1802,1799),(1805,1801),(1806,1804),(1807,1805),(1808,1806),(1809,1807),(1810,1808),(1811,1810),(1812,1811),(1814,1812),(1815,1813),(1816,1814),(1817,1815),(1818,1816),(1819,1817),(1820,1818),(1822,1820),(1823,1821),(1824,1822),(1825,1823),(1826,1824),(1827,1825),(1828,1826),(1830,1828),(1831,1829),(1832,1830),(1833,1831),(1834,1832),(1835,1833),(1836,1834),(1837,1835),(1840,1837),(1841,1838),(1844,1840),(1845,1841),(1846,1842),(1847,1843),(1849,1844),(1850,1846),(1854,1847),(1856,1848),(1857,1850),(1858,1851),(1859,1852),(1861,1853),(1862,1854),(1863,1855),(1864,1856),(1865,1857),(1866,1858),(1867,1859),(1868,1862),(1869,1864),(1870,1865),(1871,1867),(1873,1868),(1874,1869),(1875,1870),(1877,1874),(1878,1875),(1879,1876),(1880,1877),(1881,1878),(1882,1880),(1883,1881),(1884,1882),(1885,1883),(1886,1884),(1887,1885),(1888,1886),(1889,1887),(1890,1888),(1891,1889),(1892,1890),(1893,1892),(1894,1893),(1895,1894),(1897,1895),(1898,1898),(1899,1899),(1900,1900),(1901,1901),(1903,1902),(1904,1904),(1905,1905),(1906,1906),(1907,1907),(1908,1908),(1909,1910),(1910,1912),(1911,1913),(1912,1914),(1913,1915),(1914,1916),(1915,1918),(1916,1921),(1917,1922),(1918,1923),(1919,1924),(1920,1925),(1921,1926),(1923,1927),(1924,1929),(1925,1930),(1926,1931),(1927,1932),(1930,1933),(1931,1934),(1933,1935),(1934,1936),(1935,1938),(1936,1939),(1937,1941),(1938,1942),(1939,1943),(1940,1944),(1941,1945),(1943,1946),(1945,1947),(1946,1948),(1948,1949),(1949,1950),(1950,1951),(1951,1953),(1952,1954),(1953,1955),(1954,1956),(1955,1957),(1956,1958),(1957,1959),(1958,1960),(1959,1962),(1960,1963),(1961,1964),(1962,1965),(1963,1966),(1964,1967),(1966,1968),(1967,1969),(1968,1970),(1969,1972),(1970,1973),(1971,1975),(1972,1976),(1976,1977),(1979,1978),(1981,1979),(1983,1980),(1987,1981),(1989,1982),(1990,1983),(1991,1984),(1992,1985),(1996,1986),(1999,1987),(2001,1988),(2003,1989),(2004,1990),(2005,1994),(2007,1997),(2008,1998),(2010,1999),(2012,2000),(2014,2001),(2016,2004),(2017,2005),(2019,2006),(2021,2007),(2023,2008),(2025,2009),(2027,2012),(2029,2013),(2030,2014),(2035,2015),(2036,2017),(2037,2018),(2038,2019),(2039,2020),(2040,2021),(2041,2022),(2042,2023),(2043,2024),(2044,2026),(2045,2027),(2048,2028),(2049,2029),(2050,2030),(2051,2031),(2053,2033),(2054,2034),(2055,2035),(2056,2036),(2058,2040),(2060,2041),(2061,2042),(2062,2043),(2063,2044),(2064,2045),(2065,2046),(2067,2049),(2069,2050),(2070,2051),(2073,2052),(2079,2055),(2080,2056),(2082,2057),(2084,2060),(2085,2061),(2087,2062),(2089,2065),(2090,2066),(2092,2067),(2094,2070),(2095,2071),(2096,2072),(2097,2073),(2099,2075),(2101,2079),(2102,2080),(2104,2083),(2106,2084),(2107,2085),(2108,2086),(2109,2087),(2110,2088),(2112,2090),(2113,2092),(2114,2094),(2115,2095),(2116,2096),(2117,2097),(2118,2098),(2119,2099),(2120,2100),(2121,2101),(2122,2102),(2123,2103),(2124,2104),(2125,2106),(2127,2108),(2128,2110),(2129,2112),(2130,2113),(2131,2114),(2132,2115),(2133,2116),(2135,2117),(2137,2118),(2138,2120),(2139,2121),(2140,2122),(2141,2123),(2142,2124),(2143,2125),(2144,2126),(2145,2127),(2146,2128),(2147,2130),(2148,2131),(2149,2133),(2150,2134),(2151,2135),(2152,2137),(2153,2138),(2154,2139),(2155,2141),(2156,2142),(2158,2143),(2159,2145),(2160,2146),(2161,2147),(2162,2148),(2164,2149),(2165,2151),(2167,2152),(2168,2154),(2169,2157),(2170,2160),(2171,2161),(2172,2162),(2173,2163),(2174,2164),(2175,2165),(2176,2166),(2177,2167),(2178,2168),(2179,2169),(2181,2170),(2182,2172),(2183,2173),(2184,2174),(2185,2175),(2186,2176),(2187,2177),(2188,2178),(2190,2179),(2192,2182),(2193,2183),(2194,2184),(2196,2185),(2197,2186),(2199,2187),(2200,2190),(2201,2191),(2202,2192),(2203,2193),(2204,2194),(2205,2195),(2206,2196),(2209,2197),(2212,2198),(2213,2199),(2216,2200),(2217,2202),(2218,2203),(2219,2204),(2220,2205),(2221,2207),(2222,2208),(2223,2209),(2224,2210),(2225,2211),(2226,2212),(2229,2213),(2233,2214),(2236,2215),(2238,2216),(2240,2218),(2241,2220),(2242,2221),(2243,2225),(2244,2226),(2245,2227),(2246,2228),(2247,2229),(2248,2230),(2250,2232),(2251,2233),(2252,2235),(2254,2236),(2256,2237),(2257,2238),(2258,2239),(2259,2240),(2260,2241),(2261,2245),(2262,2246),(2263,2247),(2264,2248),(2265,2249),(2266,2250),(2267,2251),(2268,2252),(2270,2254),(2271,2255),(2272,2257),(2273,2259),(2275,2260),(2276,2261),(2277,2265),(2278,2266),(2279,2267),(2280,2268),(2281,2269),(2282,2270),(2284,2271),(2287,2272),(2288,2273),(2289,2274),(2290,2276),(2291,2277),(2292,2278),(2293,2279),(2294,2280),(2295,2281),(2296,2282),(2297,2283),(2298,2284),(2299,2285),(2302,2286),(2305,2288),(2307,2289),(2308,2290),(2309,2291),(2310,2294),(2313,2295),(2314,2296),(2315,2297),(2316,2300),(2317,2301),(2318,2302),(2319,2303),(2320,2304),(2321,2305),(2322,2306),(2323,2307),(2324,2309),(2325,2310),(2326,2311),(2327,2312),(2328,2313),(2329,2314),(2330,2315),(2331,2316),(2332,2317),(2333,2318),(2334,2319),(2335,2322),(2336,2323),(2337,2324),(2338,2328),(2339,2329),(2341,2330),(2345,2331),(2349,2332),(2353,2333),(2357,2334),(2361,2335),(2365,2336),(2366,2337),(2368,2338),(2372,2339),(2376,2340),(2380,2341),(2384,2342),(2388,2343),(2392,2344),(2396,2345),(2400,2346),(2404,2347),(2408,2348),(2412,2349),(2416,2350),(2420,2351),(2424,2353),(2425,2354),(2426,2355),(2428,2359),(2429,2360),(2430,2361),(2431,2362),(2432,2363),(2433,2364),(2434,2365),(2435,2366),(2436,2367),(2437,2369),(2439,2375),(2440,2376),(2441,2377),(2442,2378),(2444,2379),(2445,2381),(2447,2384),(2449,2385),(2450,2386),(2451,2387),(2452,2388),(2453,2389),(2454,2391),(2455,2392),(2456,2393),(2457,2394),(2459,2397),(2460,2398),(2462,2399),(2464,2400),(2466,2401),(2468,2404),(2469,2405),(2471,2406),(2473,2407),(2475,2410),(2476,2411),(2478,2414),(2479,2415),(2481,2416),(2483,2417),(2485,2420),(2486,2421),(2488,2422),(2490,2423),(2492,2424),(2494,2425),(2496,2426),(2498,2429),(2499,2430),(2500,2431),(2502,2432),(2504,2433),(2506,2434),(2508,2435),(2510,2438),(2511,2439),(2513,2443),(2514,2444),(2516,2445),(2518,2449),(2519,2450),(2520,2451),(2521,2452),(2523,2453),(2524,2454),(2525,2455),(2526,2456),(2527,2457),(2528,2458),(2529,2459),(2531,2460),(2533,2461),(2534,2463),(2535,2464),(2536,2465),(2537,2466),(2538,2467),(2539,2468),(2540,2469),(2542,2470),(2544,2472),(2546,2475),(2547,2476),(2549,2477),(2550,2478),(2551,2479),(2552,2480),(2553,2481),(2554,2482),(2556,2483),(2557,2485),(2559,2486),(2561,2487),(2563,2491),(2564,2492),(2566,2495),(2567,2496),(2569,2499),(2570,2500),(2572,2501),(2573,2502),(2575,2503),(2577,2506),(2578,2507),(2579,2508),(2580,2509),(2582,2510),(2584,2511),(2585,2513),(2587,2514),(2589,2517),(2590,2518),(2592,2519),(2593,2520),(2594,2521),(2596,2522),(2598,2523),(2599,2525),(2601,2526),(2602,2527),(2604,2530),(2605,2531),(2607,2532),(2609,2533),(2611,2536),(2612,2537),(2614,2538),(2616,2539),(2618,2542),(2619,2543),(2621,2544),(2623,2545),(2625,2548),(2626,2549),(2628,2550),(2630,2553),(2631,2554),(2632,2555),(2634,2556),(2636,2557),(2638,2560),(2640,2561),(2641,2562),(2642,2563),(2643,2564),(2645,2566),(2646,2567),(2647,2568),(2649,2572),(2650,2573),(2651,2574),(2652,2575),(2653,2576),(2654,2577),(2655,2578),(2656,2579),(2657,2581),(2659,2585),(2660,2586),(2661,2587),(2662,2588),(2663,2589),(2664,2590),(2665,2591),(2666,2592),(2667,2594),(2669,2598),(2670,2599),(2675,2600),(2678,2601),(2680,2602),(2681,2603),(2682,2604),(2684,2606),(2685,2607),(2686,2608),(2688,2612),(2689,2613),(2692,2614),(2695,2615),(2696,2616),(2697,2617),(2698,2618),(2700,2620),(2701,2621),(2702,2622),(2704,2626),(2705,2627),(2710,2628),(2713,2629),(2715,2630),(2716,2631),(2717,2632),(2719,2634),(2720,2635),(2721,2636),(2723,2640),(2724,2641),(2727,2642),(2730,2643),(2731,2644),(2732,2645),(2733,2646),(2735,2648),(2736,2649),(2737,2650),(2739,2655),(2741,2656),(2742,2657),(2743,2658),(2744,2659),(2748,2660),(2749,2661),(2750,2662),(2756,2663),(2758,2665),(2759,2666),(2760,2667),(2761,2668),(2763,2671),(2764,2672),(2768,2673),(2769,2674),(2770,2675),(2773,2676),(2774,2677),(2775,2678),(2780,2679),(2784,2680),(2786,2682),(2787,2683),(2788,2684),(2789,2685),(2790,2686),(2791,2687),(2792,2688),(2793,2689),(2794,2690),(2796,2695),(2797,2696),(2798,2697),(2799,2698),(2800,2699),(2803,2700),(2804,2701),(2810,2703),(2815,2704),(2816,2705),(2819,2708),(2820,2709),(2823,2710),(2824,2711),(2827,2712),(2828,2713),(2836,2715),(2837,2716),(2842,2717),(2843,2718),(2845,2719),(2847,2720),(2850,2726),(2852,2727),(2853,2728),(2854,2729),(2855,2731),(2856,2732),(2857,2733),(2858,2734),(2860,2737),(2862,2738),(2864,2739),(2865,2740),(2866,2741),(2867,2742),(2869,2743),(2871,2744),(2873,2748),(2875,2749),(2876,2750),(2877,2751),(2878,2753),(2879,2754),(2881,2755),(2882,2756),(2883,2757),(2884,2758),(2885,2759),(2886,2761),(2887,2762),(2888,2763),(2889,2764),(2894,2765),(2895,2767),(2896,2768),(2897,2769),(2898,2770),(2899,2771),(2900,2773),(2901,2774),(2903,2777),(2904,2778),(2905,2779),(2908,2780),(2909,2781),(2910,2783),(2911,2784),(2913,2785),(2914,2786),(2915,2787),(2916,2789),(2917,2790),(2918,2791),(2923,2792),(2924,2794),(2925,2795),(2927,2797),(2929,2802),(2931,2803),(2933,2804),(2934,2805),(2935,2806),(2936,2807),(2937,2808),(2940,2809),(2941,2810),(2943,2811),(2946,2812),(2950,2813),(2952,2814),(2957,2815),(2961,2816),(2962,2817),(2965,2818),(2966,2819),(2968,2820),(2971,2821),(2975,2822),(2977,2823),(2982,2824),(2986,2825),(2987,2826),(2990,2827),(2991,2828),(2993,2829),(2996,2830),(3000,2831),(3002,2832),(3007,2833),(3010,2834),(3015,2836),(3018,2837),(3019,2838),(3022,2839),(3026,2840),(3028,2841),(3033,2842),(3034,2844),(3035,2845),(3036,2846),(3037,2847),(3038,2848),(3039,2849),(3040,2850),(3041,2851),(3043,2852),(3044,2853),(3045,2854),(3047,2859),(3049,2860),(3051,2861),(3052,2862),(3053,2863),(3054,2864),(3055,2866),(3056,2867),(3057,2868),(3058,2871),(3059,2872),(3060,2873),(3061,2874),(3064,2875),(3065,2877),(3066,2878),(3067,2879),(3068,2880),(3071,2881),(3072,2885),(3073,2886),(3074,2887),(3078,2888),(3079,2889),(3080,2890),(3087,2892),(3089,2893),(3092,2894),(3094,2895),(3100,2896),(3102,2899),(3106,2901),(3107,2904),(3108,2905),(3109,2906),(3110,2907),(3111,2908),(3115,2909),(3116,2910),(3119,2911),(3123,2912),(3126,2914),(3130,2916),(3131,2917),(3132,2918),(3136,2919),(3137,2920),(3140,2921),(3144,2922),(3147,2924),(3151,2926),(3152,2927),(3153,2928),(3157,2929),(3158,2930),(3161,2931),(3165,2932),(3168,2934),(3172,2936),(3173,2937),(3179,2938),(3185,2939),(3191,2940),(3192,2941),(3193,2942),(3199,2943),(3200,2944),(3201,2945),(3202,2946),(3211,2947),(3212,2948),(3213,2949),(3217,2950),(3218,2951),(3222,2952),(3226,2953),(3229,2955),(3233,2957),(3234,2958),(3235,2959),(3244,2960),(3245,2961),(3246,2962),(3250,2963),(3251,2964),(3255,2965),(3259,2966),(3262,2968),(3266,2970),(3267,2971),(3271,2972),(3272,2973),(3277,2975),(3281,2977),(3282,2980),(3283,2981),(3284,2982),(3286,2983),(3287,2984),(3289,2987),(3290,2988),(3291,2989),(3292,2990),(3293,2991),(3294,2994),(3295,2995),(3296,2996),(3298,2997),(3303,2998),(3306,2999),(3307,3001),(3308,3002),(3311,3003),(3315,3004),(3317,3005),(3318,3006),(3319,3007),(3320,3008),(3321,3010),(3322,3011),(3323,3012),(3324,3013),(3325,3014),(3326,3015),(3327,3016),(3328,3017),(3330,3018),(3331,3019),(3332,3020),(3334,3023),(3336,3024),(3337,3025),(3338,3026),(3339,3027),(3340,3028),(3341,3029),(3342,3030),(3343,3031),(3344,3032),(3345,3033),(3346,3034),(3347,3035),(3348,3036),(3349,3037),(3350,3038),(3351,3039),(3352,3040),(3353,3042),(3356,3043),(3358,3044),(3360,3045),(3362,3046),(3365,3047),(3368,3048),(3371,3049),(3374,3050),(3375,3051),(3376,3052),(3377,3053),(3378,3054),(3379,3055),(3380,3056),(3381,3057),(3382,3059),(3383,3061),(3385,3062),(3386,3063),(3387,3064),(3388,3065),(3389,3067),(3390,3068),(3391,3069),(3392,3070),(3393,3071),(3394,3072),(3395,3073),(3396,3074),(3397,3075),(3398,3076),(3399,3077),(3400,3078),(3401,3079),(3402,3080),(3403,3081),(3404,3082),(3405,3084),(3406,3086),(3408,3087),(3410,3088),(3412,3089),(3414,3092),(3416,3093),(3417,3094),(3418,3095),(3419,3096),(3420,3097),(3421,3098),(3423,3102),(3424,3103),(3425,3104),(3426,3105),(3430,3106),(3434,3107),(3440,3108),(3444,3111),(3445,3112),(3446,3113),(3447,3114),(3449,3115),(3451,3116),(3454,3117),(3456,3121),(3457,3122),(3458,3123),(3459,3124),(3461,3125),(3462,3127),(3464,3130),(3465,3131),(3466,3132),(3467,3133),(3469,3134),(3470,3136),(3472,3139),(3473,3140),(3474,3141),(3475,3142),(3477,3143),(3478,3145),(3480,3148),(3482,3149),(3484,3150),(3485,3151),(3486,3152),(3487,3154),(3489,3157),(3493,3158),(3494,3159),(3495,3160),(3496,3161),(3497,3162),(3498,3163),(3499,3164),(3500,3165),(3503,3166),(3506,3167),(3507,3168),(3508,3169),(3509,3170),(3510,3171),(3511,3172),(3512,3174),(3513,3175),(3517,3178),(3521,3179),(3522,3180),(3523,3181),(3524,3182),(3525,3183),(3526,3184),(3527,3185),(3528,3186),(3531,3187),(3534,3188),(3535,3189),(3536,3190),(3537,3191),(3538,3192),(3539,3193),(3540,3195),(3541,3196),(3545,3199),(3547,3200),(3548,3201),(3549,3202),(3550,3204),(3552,3207),(3553,3208),(3554,3209),(3558,3212),(3561,3213),(3564,3214),(3567,3215),(3569,3216),(3572,3217),(3578,3220),(3579,3221),(3580,3222),(3584,3225),(3585,3226),(3586,3227),(3590,3230),(3591,3231),(3592,3232),(3593,3233),(3595,3234),(3597,3235),(3600,3236),(3602,3239),(3604,3240),(3605,3241),(3606,3242),(3607,3243),(3609,3244),(3611,3245),(3613,3246),(3615,3247),(3617,3249),(3618,3250),(3619,3251),(3620,3252),(3621,3253),(3622,3254),(3623,3255),(3624,3256),(3625,3257),(3626,3258),(3627,3259),(3628,3260),(3629,3262),(3630,3263),(3631,3264),(3632,3265),(3633,3266),(3634,3267),(3635,3268),(3636,3269),(3637,3270),(3638,3271),(3640,3273),(3641,3274),(3642,3275),(3643,3277),(3644,3278),(3647,3281),(3648,3282),(3650,3285),(3651,3286),(3652,3287),(3653,3288),(3655,3289),(3656,3291),(3658,3294),(3659,3295),(3660,3296),(3661,3297),(3663,3298),(3664,3300),(3666,3303),(3668,3304),(3669,3305),(3670,3306),(3671,3307),(3672,3308),(3673,3309),(3674,3310),(3676,3311),(3677,3313),(3678,3314),(3679,3315),(3681,3316),(3683,3317),(3684,3319),(3685,3320),(3686,3321),(3687,3322),(3688,3323),(3691,3324),(3692,3326),(3694,3327),(3695,3328),(3696,3330),(3697,3331),(3698,3332),(3699,3333),(3700,3334),(3701,3335),(3703,3336),(3704,3337),(3705,3338),(3706,3339),(3707,3340),(3708,3341),(3709,3342),(3710,3343),(3711,3344),(3712,3345),(3713,3347),(3714,3348),(3715,3349),(3717,3350),(3718,3351),(3719,3352),(3720,3353),(3721,3354),(3722,3355),(3723,3356),(3724,3358),(3726,3361),(3727,3363),(3728,3364),(3729,3365),(3730,3368),(3734,3369),(3735,3370),(3736,3371),(3737,3373),(3739,3374),(3741,3378),(3742,3379),(3743,3380),(3744,3381),(3746,3383),(3747,3384),(3749,3385),(3751,3388),(3752,3389),(3753,3390),(3754,3391),(3755,3392),(3757,3394),(3758,3395),(3760,3396),(3761,3397),(3763,3398),(3765,3401),(3766,3402),(3767,3403),(3769,3404),(3770,3405),(3772,3406),(3774,3409),(3776,3410),(3777,3411),(3778,3412),(3779,3413),(3780,3414),(3781,3415),(3782,3416),(3783,3417),(3784,3418),(3785,3419),(3786,3420),(3787,3421),(3788,3423),(3789,3424),(3790,3425),(3791,3426),(3792,3427),(3793,3428),(3794,3430),(3795,3431),(3796,3432),(3797,3433),(3798,3434),(3799,3435),(3800,3436),(3802,3439),(3803,3440),(3804,3441),(3805,3442),(3806,3444),(3807,3445),(3809,3446),(3810,3447),(3811,3448),(3813,3450),(3814,3452),(3816,3455),(3818,3456),(3819,3457),(3820,3458),(3821,3459),(3824,3460),(3825,3461),(3826,3462),(3827,3463),(3828,3464),(3829,3465),(3830,3466),(3831,3467),(3832,3468),(3833,3469),(3834,3470),(3835,3471),(3836,3472),(3837,3473),(3838,3474),(3839,3475),(3840,3476),(3841,3477),(3842,3478),(3843,3480),(3844,3481),(3845,3482),(3846,3483),(3847,3484),(3848,3486),(3849,3487),(3851,3488),(3852,3489),(3853,3490),(3854,3492),(3855,3493),(3857,3494),(3858,3495),(3859,3496),(3860,3498),(3861,3499),(3863,3500),(3864,3501),(3865,3502),(3866,3504),(3867,3505),(3869,3506),(3870,3507),(3871,3508),(3872,3510),(3873,3511),(3875,3512),(3878,3513),(3879,3514),(3880,3515),(3881,3516),(3883,3517),(3884,3518),(3886,3519),(3888,3520),(3889,3523),(3890,3525),(3891,3526),(3892,3527),(3893,3528),(3894,3529),(3895,3530),(3896,3531),(3897,3532),(3898,3533),(3899,3535),(3900,3536),(3901,3539),(3902,3540),(3903,3541),(3904,3543),(3905,3544),(3906,3545),(3907,3547),(3908,3548),(3909,3549),(3910,3550),(3911,3551),(3912,3552),(3913,3553),(3914,3554),(3915,3556),(3916,3557),(3917,3558),(3918,3559),(3919,3560),(3920,3562),(3922,3565),(3923,3566),(3924,3567),(3925,3568),(3926,3569),(3927,3570),(3930,3571),(3931,3573),(3932,3574),(3933,3575),(3934,3576),(3935,3577),(3937,3579),(3939,3583),(3940,3584),(3941,3585),(3942,3587),(3943,3588),(3944,3590),(3946,3593),(3947,3594),(3948,3595),(3949,3596),(3951,3597),(3952,3599),(3954,3603),(3955,3604),(3956,3605),(3959,3606),(3961,3607),(3962,3608),(3963,3609),(3965,3610),(3967,3612),(3969,3613),(3971,3617),(3972,3618),(3974,3619),(3975,3620),(3976,3621),(3977,3624),(3979,3627),(3980,3628),(3981,3629),(3982,3630),(3984,3631),(3985,3633),(3987,3639),(3989,3640),(3990,3641),(3991,3642),(3992,3643),(3993,3644),(3994,3645),(3995,3646),(3996,3647),(3997,3648),(3998,3649),(3999,3650),(4000,3651),(4001,3652),(4002,3653),(4003,3654),(4004,3656),(4005,3657),(4006,3658),(4007,3659),(4008,3660),(4009,3661),(4010,3662),(4011,3663),(4012,3664),(4013,3665),(4014,3666),(4015,3667),(4016,3668),(4017,3669),(4018,3670),(4019,3671),(4020,3672),(4021,3674),(4022,3675),(4023,3676),(4024,3677),(4025,3678),(4026,3680),(4027,3681),(4028,3682),(4029,3683),(4030,3684),(4031,3686),(4032,3687),(4033,3688),(4034,3689),(4035,3690),(4036,3691),(4037,3692),(4038,3693),(4039,3694),(4040,3695),(4042,3696),(4044,3698),(4045,3699),(4047,3701),(4048,3702),(4049,3703),(4050,3704),(4052,3705),(4053,3706),(4055,3707),(4057,3708),(4058,3711),(4059,3713),(4060,3714),(4061,3715),(4062,3716),(4063,3717),(4064,3718),(4066,3719),(4067,3721),(4068,3722),(4069,3723),(4070,3724),(4075,3726),(4076,3729),(4077,3730),(4078,3731),(4079,3732),(4081,3733),(4082,3734),(4083,3735),(4084,3736),(4085,3737),(4086,3738),(4087,3739),(4088,3740),(4089,3741),(4090,3742),(4091,3743),(4092,3744),(4093,3745),(4094,3747),(4095,3748),(4096,3749),(4098,3750),(4100,3751),(4106,3752),(4107,3753),(4110,3755),(4113,3758),(4115,3760),(4117,3761),(4118,3762),(4120,3763),(4122,3764),(4124,3765),(4127,3766),(4130,3767),(4132,3771),(4133,3772),(4134,3773),(4135,3774),(4136,3775),(4137,3776),(4138,3777),(4139,3778),(4140,3779),(4141,3780),(4142,3781),(4143,3782),(4144,3783),(4145,3784),(4146,3786),(4147,3787),(4148,3788),(4150,3789),(4152,3790),(4158,3791),(4159,3792),(4161,3794),(4162,3796),(4163,3797),(4166,3798),(4167,3799),(4168,3800),(4169,3801),(4170,3803),(4171,3804),(4172,3805),(4173,3806),(4174,3808),(4175,3809),(4176,3810),(4177,3811),(4178,3812),(4179,3813),(4180,3814),(4181,3815),(4182,3816),(4183,3817),(4187,3818),(4188,3819),(4189,3820),(4191,3822),(4193,3823),(4195,3827),(4196,3828),(4197,3829),(4198,3831),(4199,3832),(4200,3835),(4201,3836),(4202,3837),(4203,3838),(4204,3839),(4205,3840),(4206,3842),(4207,3844),(4208,3845),(4209,3846),(4210,3847),(4211,3849),(4212,3851),(4213,3853),(4214,3854),(4217,3855),(4221,3856),(4228,3859),(4229,3860),(4230,3861),(4231,3862),(4232,3863),(4234,3864),(4235,3866),(4237,3869),(4239,3870),(4240,3871),(4241,3872),(4242,3873),(4243,3874),(4244,3875),(4245,3876),(4246,3877),(4247,3878),(4248,3879),(4249,3880),(4250,3881),(4251,3882),(4253,3884),(4254,3885),(4255,3886),(4256,3887),(4257,3889),(4258,3890),(4259,3892),(4260,3894),(4261,3895),(4262,3896),(4263,3897),(4264,3898),(4265,3899),(4266,3900),(4267,3901),(4268,3902),(4269,3903),(4270,3904),(4271,3905),(4272,3906),(4273,3907),(4274,3908),(4275,3909),(4276,3910),(4277,3911),(4278,3912),(4279,3913),(4280,3914),(4281,3915),(4282,3916),(4283,3917),(4284,3918),(4285,3919),(4286,3920),(4287,3921),(4288,3922),(4289,3923),(4294,3926),(4295,3927),(4298,3928),(4299,3929),(4300,3930),(4301,3931),(4302,3932),(4303,3933),(4304,3934),(4305,3935),(4306,3936),(4307,3937),(4308,3938),(4309,3939),(4310,3940),(4311,3941),(4312,3942),(4313,3943),(4314,3944),(4315,3945),(4316,3946),(4317,3947),(4318,3948),(4320,3951),(4321,3952),(4323,3953),(4325,3954),(4327,3955),(4329,3956),(4331,3957),(4333,3958),(4334,3959),(4336,3960),(4338,3963),(4339,3964),(4340,3965),(4342,3966),(4344,3969),(4345,3970),(4346,3971),(4347,3972),(4348,3973),(4350,3975),(4351,3976),(4353,3977),(4354,3978),(4356,3979),(4358,3982),(4359,3983),(4361,3984),(4363,3985),(4365,3986),(4367,3987),(4369,3988),(4371,3989),(4373,3990),(4375,3991),(4377,3992),(4379,3993),(4381,3994),(4383,3995),(4385,3996),(4387,3997),(4389,3998),(4391,4005),(4393,4006),(4394,4007),(4395,4008),(4398,4009),(4399,4010),(4400,4011),(4401,4012),(4404,4013),(4405,4014),(4406,4015),(4407,4016),(4408,4017),(4409,4018),(4410,4019),(4412,4020),(4413,4021),(4417,4023),(4420,4025),(4421,4026),(4422,4027),(4423,4029),(4424,4030),(4425,4031),(4426,4032),(4427,4033),(4428,4034),(4429,4035),(4432,4036),(4435,4037),(4436,4038),(4437,4039),(4438,4040),(4439,4041),(4440,4042),(4441,4044),(4442,4045),(4443,4046),(4444,4047),(4445,4048),(4446,4049),(4447,4050),(4448,4051),(4449,4052),(4450,4053),(4451,4054),(4452,4055),(4453,4056),(4454,4057),(4455,4060),(4456,4061),(4457,4063),(4458,4064),(4459,4065),(4460,4066),(4462,4067),(4465,4068),(4467,4069),(4468,4070),(4469,4071),(4470,4072),(4471,4073),(4472,4074),(4473,4075),(4474,4076),(4475,4077),(4476,4078),(4477,4079),(4478,4080),(4479,4081),(4480,4082),(4481,4083),(4482,4084),(4484,4085),(4485,4086),(4487,4088),(4488,4089),(4489,4090),(4490,4091),(4491,4093),(4492,4094),(4493,4095),(4494,4096),(4495,4097),(4496,4098),(4499,4099),(4504,4100),(4507,4101),(4508,4102),(4509,4103),(4510,4105),(4511,4106),(4512,4107),(4514,4108),(4517,4109),(4519,4110),(4520,4111),(4521,4112),(4522,4113),(4523,4114),(4524,4116),(4525,4117),(4526,4118),(4527,4121),(4528,4122),(4529,4123),(4530,4124),(4531,4125),(4532,4126),(4533,4127),(4534,4128),(4535,4129),(4536,4130),(4537,4131),(4538,4132),(4539,4133),(4540,4134),(4541,4135),(4542,4136),(4543,4137),(4544,4138),(4545,4140),(4546,4141),(4547,4142),(4548,4143),(4549,4144),(4550,4145),(4551,4146),(4552,4147),(4553,4148),(4554,4149),(4555,4150),(4556,4151),(4557,4152),(4558,4153),(4560,4154),(4562,4155),(4565,4156),(4567,4157),(4568,4158),(4569,4159),(4572,4160),(4573,4163),(4574,4164),(4575,4165),(4576,4166),(4577,4168),(4578,4169),(4579,4170),(4580,4171),(4581,4172),(4582,4173),(4583,4174),(4584,4175),(4585,4176),(4586,4177),(4587,4178),(4588,4179),(4589,4180),(4590,4181),(4591,4182),(4594,4183),(4595,4186),(4596,4187),(4597,4188),(4598,4189),(4599,4190),(4600,4191),(4601,4192),(4602,4194),(4603,4195),(4604,4196),(4605,4197),(4606,4198),(4607,4200),(4608,4201),(4609,4202),(4610,4204),(4611,4205),(4612,4206),(4613,4207),(4614,4208),(4615,4210),(4617,4212),(4618,4213),(4619,4214),(4620,4215),(4621,4216),(4622,4217),(4623,4218),(4624,4219),(4625,4220),(4626,4221),(4627,4222),(4628,4223),(4629,4224),(4633,4225),(4636,4226),(4637,4227),(4638,4228),(4639,4229),(4640,4230),(4641,4233),(4642,4234),(4643,4235),(4644,4236),(4645,4237),(4646,4238),(4647,4239),(4648,4240),(4649,4241),(4650,4242),(4651,4243),(4652,4244),(4653,4245),(4654,4246),(4655,4247),(4656,4248),(4657,4249),(4658,4250),(4660,4251),(4661,4253),(4662,4254),(4663,4255),(4664,4256),(4665,4257),(4666,4258),(4667,4259),(4668,4260),(4669,4261),(4670,4263),(4671,4264),(4672,4265),(4673,4266),(4674,4267),(4675,4268),(4677,4269),(4679,4270),(4680,4272),(4681,4273),(4683,4274),(4685,4275),(4687,4277),(4688,4278),(4689,4279),(4690,4280),(4691,4281),(4692,4282),(4693,4283),(4694,4284),(4695,4285),(4696,4286),(4697,4287),(4698,4288),(4699,4289),(4700,4290),(4701,4292),(4702,4293),(4703,4294),(4704,4295),(4705,4296),(4706,4297),(4707,4298),(4708,4299),(4709,4300),(4710,4301),(4711,4302),(4712,4303),(4713,4304),(4714,4305),(4719,4306),(4720,4307),(4721,4308),(4722,4309),(4723,4310),(4724,4311),(4726,4313),(4727,4314),(4728,4315),(4729,4316),(4730,4317),(4731,4318),(4732,4319),(4733,4320),(4734,4321),(4735,4322),(4736,4323),(4737,4325),(4738,4326),(4739,4327),(4740,4328),(4741,4329),(4744,4330),(4745,4331),(4749,4333),(4752,4335),(4753,4336),(4754,4340),(4757,4341),(4760,4342),(4761,4343),(4762,4344),(4763,4345),(4764,4346),(4765,4347),(4766,4348),(4767,4349),(4768,4350),(4769,4351),(4770,4352),(4771,4353),(4772,4354),(4773,4355),(4776,4356),(4777,4357),(4778,4358),(4779,4359),(4780,4360),(4783,4361),(4786,4363),(4787,4364),(4788,4365),(4789,4366),(4790,4367),(4791,4368),(4792,4369),(4793,4370),(4794,4371),(4799,4372),(4800,4375),(4801,4376),(4802,4377),(4803,4378),(4804,4379),(4805,4380),(4806,4381),(4807,4382),(4812,4383),(4813,4385),(4814,4386),(4815,4387),(4816,4388),(4817,4390),(4819,4391),(4820,4392),(4821,4393),(4822,4394),(4823,4395),(4824,4396),(4825,4397),(4827,4398),(4829,4399),(4830,4400),(4831,4401),(4832,4402),(4833,4403),(4834,4406),(4835,4407),(4836,4408),(4837,4409),(4838,4410),(4839,4411),(4840,4412),(4841,4413),(4842,4414),(4845,4416),(4846,4418),(4847,4419),(4848,4420),(4849,4421),(4852,4422),(4853,4423),(4854,4425),(4855,4426),(4858,4427),(4859,4429),(4860,4430),(4861,4431),(4862,4432),(4863,4433),(4864,4434),(4865,4435),(4866,4436),(4868,4437),(4869,4438),(4870,4439),(4873,4440),(4874,4441),(4876,4443),(4879,4445),(4880,4446),(4881,4447),(4882,4448),(4883,4452),(4884,4453),(4885,4454),(4886,4455),(4887,4456),(4888,4457),(4889,4458),(4890,4459),(4891,4460),(4892,4461),(4893,4462),(4894,4463),(4897,4464),(4898,4465),(4899,4466),(4900,4467),(4905,4468),(4907,4469),(4908,4470),(4910,4471),(4912,4472),(4915,4473),(4920,4474),(4921,4475),(4922,4476),(4924,4477),(4925,4478),(4926,4479),(4928,4480),(4931,4481),(4932,4482),(4934,4483),(4935,4484),(4938,4485),(4939,4486),(4941,4487),(4942,4488),(4944,4489),(4945,4490),(4946,4491),(4950,4492),(4951,4493),(4952,4494),(4955,4495),(4956,4496),(4960,4497),(4962,4498),(4965,4499),(4967,4501),(4969,4502),(4970,4503),(4971,4504),(4972,4505),(4975,4506),(4976,4507),(4979,4508),(4980,4510),(4981,4511),(4982,4512),(4983,4513),(4984,4514),(4985,4515),(4986,4516),(4987,4517),(4989,4518),(4995,4519),(4996,4520),(4997,4524),(4998,4525),(4999,4526),(5000,4527),(5001,4528),(5002,4529),(5003,4530),(5004,4531),(5005,4532),(5006,4533),(5007,4534),(5008,4535),(5012,4536),(5013,4537),(5014,4539),(5015,4542),(5016,4543),(5017,4544),(5018,4545),(5019,4547),(5020,4548),(5021,4549),(5022,4550),(5023,4551),(5024,4552),(5025,4553),(5026,4554),(5027,4555),(5028,4557),(5029,4558),(5030,4559),(5031,4560),(5032,4561),(5033,4563),(5034,4564),(5035,4565),(5036,4566),(5037,4567),(5038,4568),(5039,4569),(5040,4570),(5041,4571),(5042,4572),(5043,4573),(5044,4574),(5045,4575),(5046,4576),(5048,4577),(5049,4578),(5051,4580),(5052,4581),(5053,4582),(5054,4583),(5055,4584),(5056,4585),(5057,4586),(5058,4587),(5059,4588),(5060,4590),(5062,4592),(5063,4593),(5064,4594),(5066,4595),(5067,4596),(5069,4599),(5070,4600),(5071,4601),(5072,4602),(5073,4604),(5074,4605),(5075,4607),(5076,4608),(5077,4609),(5078,4610),(5079,4611),(5080,4612),(5081,4613),(5083,4614),(5084,4615),(5085,4616),(5086,4620),(5087,4621),(5088,4622),(5089,4623),(5090,4624),(5091,4625),(5092,4626),(5093,4627),(5094,4628),(5095,4629),(5096,4630),(5097,4631),(5098,4632),(5099,4633),(5100,4634),(5103,4635),(5105,4636),(5106,4637),(5107,4638),(5108,4639),(5109,4640),(5110,4642),(5111,4644),(5112,4649),(5113,4650),(5114,4651),(5115,4652),(5116,4653),(5117,4654),(5121,4656),(5122,4658),(5123,4659),(5124,4660),(5125,4661),(5126,4662),(5127,4663),(5128,4664),(5130,4665),(5133,4666),(5134,4667),(5135,4668),(5136,4669),(5138,4670),(5139,4671),(5140,4672),(5143,4673),(5144,4674),(5146,4676),(5149,4678),(5150,4679),(5151,4680),(5152,4683),(5153,4684),(5154,4685),(5155,4686),(5156,4687),(5157,4688),(5159,4691),(5161,4692),(5162,4693),(5163,4694),(5164,4695),(5165,4696),(5166,4697),(5169,4698),(5173,4699),(5174,4700),(5175,4701),(5176,4702),(5177,4703),(5182,4704),(5183,4705),(5186,4706),(5188,4708),(5191,4709),(5198,4710),(5199,4711),(5200,4712),(5201,4713),(5202,4714),(5203,4715),(5205,4718),(5206,4719),(5207,4720),(5208,4721),(5209,4722),(5210,4723),(5211,4725),(5212,4726),(5213,4727),(5214,4728),(5215,4729),(5216,4730),(5218,4731),(5221,4732),(5223,4733),(5224,4734),(5225,4735),(5226,4736),(5227,4737),(5228,4739),(5229,4740),(5230,4741),(5231,4742),(5232,4743),(5233,4744),(5234,4745),(5239,4746),(5240,4747),(5241,4748),(5242,4749),(5243,4750),(5244,4751),(5246,4752),(5249,4753),(5250,4754),(5251,4755),(5252,4756),(5253,4757),(5254,4758),(5255,4759),(5256,4760),(5257,4761),(5259,4762),(5260,4763),(5261,4764),(5263,4766),(5264,4767),(5265,4769),(5266,4770),(5267,4771),(5268,4772),(5271,4773),(5274,4774),(5275,4775),(5276,4776),(5277,4778),(5278,4779),(5279,4780),(5281,4781),(5282,4782),(5283,4783),(5284,4784),(5285,4785),(5290,4786),(5291,4789),(5292,4790),(5293,4791),(5295,4792),(5297,4794),(5298,4795),(5299,4796),(5300,4797),(5302,4799),(5303,4801),(5304,4802),(5305,4803),(5306,4804),(5307,4805),(5309,4806),(5310,4807),(5314,4809),(5315,4811),(5316,4812),(5317,4813),(5318,4814),(5319,4815),(5321,4817),(5322,4818),(5326,4819),(5329,4820),(5332,4821),(5333,4822),(5334,4825),(5335,4826),(5337,4828),(5338,4829),(5339,4830),(5340,4833),(5341,4834),(5342,4835),(5343,4836),(5344,4837),(5345,4838),(5346,4839),(5347,4840),(5348,4841),(5349,4842),(5350,4843),(5351,4844),(5352,4845),(5353,4846),(5355,4847),(5356,4848),(5357,4849),(5358,4850),(5359,4851),(5361,4852),(5365,4853),(5368,4854),(5369,4855),(5370,4856),(5371,4858),(5372,4859),(5373,4860),(5374,4861),(5375,4862),(5376,4863),(5377,4864),(5378,4865),(5379,4866),(5380,4867),(5381,4868),(5382,4869),(5383,4870),(5384,4871),(5385,4872),(5386,4873),(5387,4877),(5388,4878),(5389,4879),(5390,4880),(5391,4881),(5395,4882),(5398,4883),(5399,4884),(5400,4885),(5401,4887),(5402,4888),(5403,4889),(5404,4890),(5405,4891),(5409,4892),(5412,4893),(5413,4895),(5414,4896),(5415,4897),(5416,4899),(5417,4900),(5418,4901),(5419,4902),(5420,4903),(5421,4904),(5422,4905),(5423,4906),(5425,4907),(5428,4908),(5429,4909),(5430,4910),(5431,4912),(5433,4913),(5434,4914),(5436,4915),(5439,4916),(5440,4917),(5447,4918),(5454,4919),(5455,4920),(5457,4921),(5462,4922),(5466,4924),(5467,4925),(5468,4926),(5469,4927),(5471,4928),(5476,4929),(5479,4931),(5480,4932),(5481,4933),(5482,4934),(5483,4935),(5484,4936),(5485,4937),(5486,4938),(5487,4939),(5488,4941),(5489,4942),(5490,4943),(5491,4944),(5492,4945),(5493,4946),(5494,4948),(5495,4949),(5496,4950),(5497,4951),(5498,4952),(5499,4953),(5500,4954),(5501,4955),(5502,4956),(5503,4957),(5504,4958),(5505,4959),(5506,4960),(5507,4961),(5508,4962),(5509,4963),(5510,4964),(5511,4965),(5514,4966),(5516,4967),(5517,4968),(5518,4970),(5519,4971),(5520,4972),(5521,4973),(5522,4974),(5523,4975),(5524,4976),(5525,4977),(5526,4978),(5527,4979),(5528,4980),(5529,4981),(5530,4982),(5531,4983),(5532,4984),(5533,4985),(5534,4986),(5535,4987),(5536,4988),(5537,4989),(5540,4990),(5541,4991),(5542,4993),(5543,4994),(5544,4995),(5545,4996),(5546,4997),(5547,4998),(5548,4999),(5549,5000),(5550,5001),(5553,5002),(5554,5003),(5555,5004),(5556,5005),(5557,5006),(5558,5007),(5559,5008),(5560,5009),(5562,5010),(5563,5011),(5564,5012),(5565,5014),(5566,5015),(5567,5016),(5568,5018),(5569,5019),(5570,5020),(5571,5021),(5572,5022),(5573,5024),(5574,5025),(5575,5026),(5576,5027),(5577,5028),(5578,5029),(5579,5030),(5580,5031),(5581,5034),(5582,5035),(5583,5036),(5584,5037),(5585,5038),(5586,5039),(5587,5040),(5588,5041),(5589,5042),(5592,5043),(5593,5046),(5596,5048),(5597,5049),(5598,5050),(5599,5052),(5600,5053),(5601,5054),(5602,5055),(5603,5056),(5604,5057),(5607,5058),(5608,5060),(5609,5061),(5610,5062),(5611,5063),(5612,5064),(5613,5065),(5614,5066),(5617,5067),(5618,5068),(5619,5069),(5620,5070),(5621,5071),(5622,5072),(5623,5073),(5624,5074),(5627,5075),(5632,5076),(5633,5077),(5634,5078),(5635,5079),(5636,5080),(5637,5081),(5639,5082),(5642,5083),(5643,5084),(5645,5085),(5646,5086),(5647,5087),(5648,5088),(5649,5089),(5650,5090),(5654,5091),(5655,5092),(5656,5093),(5659,5094),(5660,5095),(5664,5096),(5667,5098),(5668,5099),(5669,5100),(5670,5101),(5671,5102),(5674,5103),(5675,5104),(5676,5106),(5677,5107),(5678,5108),(5679,5109),(5680,5110),(5681,5111),(5682,5112),(5683,5113),(5685,5114),(5691,5115),(5692,5116),(5693,5118),(5695,5122),(5697,5123),(5698,5124),(5700,5125),(5701,5126),(5702,5127),(5703,5128),(5704,5130),(5705,5132),(5706,5133),(5707,5134),(5708,5135),(5709,5137),(5710,5138),(5712,5141),(5714,5142),(5715,5143),(5716,5144),(5717,5145),(5718,5146),(5719,5147),(5720,5148),(5722,5149),(5725,5150),(5727,5151),(5728,5152),(5729,5153),(5730,5154),(5731,5155),(5732,5156),(5733,5157),(5734,5158),(5736,5159),(5739,5160),(5741,5161),(5742,5162),(5743,5163),(5744,5166),(5745,5167),(5747,5168),(5748,5169),(5752,5170),(5758,5172),(5759,5173),(5763,5174),(5770,5177),(5771,5178),(5775,5179),(5781,5181),(5782,5182),(5786,5183),(5792,5188),(5795,5189),(5796,5190),(5797,5191),(5799,5192),(5801,5193),(5808,5194),(5815,5195),(5817,5197),(5818,5198),(5819,5199),(5822,5200),(5823,5201),(5827,5204),(5828,5205),(5829,5206),(5830,5207),(5831,5208),(5832,5209),(5835,5213),(5836,5214),(5838,5215),(5839,5216),(5840,5217),(5843,5218),(5844,5219),(5845,5220),(5848,5222),(5851,5224),(5852,5225),(5856,5226),(5857,5227),(5860,5228),(5864,5229),(5867,5231),(5870,5232),(5871,5234),(5872,5235),(5873,5236),(5877,5237),(5878,5239),(5879,5240),(5882,5241),(5883,5242),(5885,5243),(5888,5244),(5889,5245),(5890,5246),(5891,5247),(5895,5248),(5896,5250),(5898,5252),(5899,5253),(5902,5254),(5903,5255),(5905,5256),(5908,5257),(5909,5258),(5910,5259),(5911,5261),(5912,5262),(5913,5263),(5914,5264),(5915,5265),(5916,5266),(5919,5267),(5921,5268),(5922,5269),(5924,5270),(5925,5272),(5926,5273),(5927,5274),(5928,5275),(5929,5276),(5930,5277),(5932,5278),(5935,5279),(5937,5280),(5939,5283),(5941,5284),(5942,5285),(5943,5286),(5944,5287),(5945,5288),(5946,5289),(5947,5290),(5949,5291),(5952,5292),(5954,5293),(5955,5294),(5956,5295),(5957,5296),(5958,5297),(5959,5298),(5960,5299),(5961,5300),(5962,5301),(5965,5302),(5967,5303),(5968,5304),(5972,5305),(5973,5306),(5974,5307),(5975,5308),(5977,5309),(5981,5310),(5982,5311),(5983,5312),(5984,5313),(5985,5314),(5986,5315),(5987,5316),(5988,5317),(5989,5318),(5991,5319),(5996,5320),(5997,5321),(5998,5322),(5999,5323),(6000,5324),(6007,5325),(6013,5326),(6014,5327),(6019,5328),(6021,5329),(6025,5330),(6027,5331),(6031,5332),(6033,5333),(6037,5334),(6039,5335),(6041,5336),(6042,5337),(6043,5338),(6044,5339),(6045,5340),(6046,5341),(6047,5342),(6048,5343),(6050,5344),(6056,5346),(6057,5347),(6058,5348),(6059,5349),(6061,5350),(6062,5351),(6066,5352),(6072,5354),(6073,5355),(6077,5356),(6083,5358),(6086,5359),(6087,5360),(6088,5361),(6091,5362),(6092,5363),(6095,5366),(6096,5367),(6098,5368),(6099,5369),(6104,5370),(6105,5371),(6106,5372),(6109,5374),(6112,5376),(6113,5377),(6117,5378),(6118,5379),(6123,5380),(6127,5381),(6130,5383),(6135,5384),(6136,5386),(6137,5387),(6138,5388),(6139,5389),(6140,5390),(6141,5391),(6144,5392),(6146,5393),(6147,5394),(6149,5395),(6150,5398),(6151,5399),(6152,5400),(6153,5401),(6154,5402),(6155,5403),(6157,5404),(6160,5405),(6162,5406),(6164,5409),(6166,5410),(6167,5411),(6168,5412),(6169,5413),(6170,5414),(6171,5415),(6172,5416),(6174,5417),(6177,5418),(6179,5419),(6180,5420),(6181,5421),(6182,5422),(6183,5424),(6184,5425),(6185,5426),(6187,5427),(6188,5428),(6189,5429),(6190,5431),(6191,5432),(6192,5433),(6196,5434),(6202,5436),(6205,5437),(6206,5438),(6207,5439),(6208,5440),(6212,5443),(6215,5446),(6216,5447),(6218,5448),(6219,5449),(6220,5450),(6221,5451),(6224,5452),(6225,5453),(6232,5455),(6235,5456),(6236,5457),(6245,5460),(6248,5461),(6249,5462),(6257,5464),(6258,5465),(6263,5467),(6264,5468),(6267,5469),(6268,5470),(6269,5471),(6270,5472),(6271,5473),(6275,5474),(6278,5475),(6279,5476),(6282,5479),(6283,5480),(6284,5481),(6285,5482),(6286,5483),(6287,5484),(6290,5485),(6292,5486),(6293,5487),(6295,5488),(6296,5490),(6297,5491),(6298,5492),(6299,5493),(6300,5494),(6301,5495),(6303,5496),(6306,5497),(6308,5498),(6310,5501),(6312,5502),(6313,5503),(6314,5504),(6315,5505),(6316,5506),(6317,5507),(6318,5508),(6320,5509),(6323,5510),(6325,5511),(6326,5512),(6327,5513),(6328,5514),(6329,5515),(6330,5516),(6331,5517),(6332,5518),(6333,5520),(6338,5521),(6342,5522),(6343,5523),(6344,5524),(6345,5525),(6346,5526),(6347,5527),(6348,5528),(6349,5529),(6350,5530),(6351,5533),(6352,5534),(6353,5535),(6354,5536),(6355,5537),(6357,5539),(6358,5541),(6360,5542),(6362,5543),(6365,5544),(6366,5545),(6367,5546),(6368,5547),(6369,5548),(6371,5550),(6372,5552),(6373,5553),(6374,5554),(6375,5555),(6376,5556),(6377,5557),(6378,5558),(6381,5559),(6386,5561),(6387,5562),(6388,5563),(6389,5564),(6390,5565),(6391,5566),(6393,5567),(6396,5568),(6398,5569),(6401,5570),(6403,5573),(6405,5574),(6406,5575),(6407,5576),(6408,5577),(6409,5578),(6410,5579),(6411,5580),(6413,5581),(6416,5582),(6418,5583),(6419,5584),(6420,5585),(6421,5586),(6422,5587),(6423,5588),(6424,5589),(6425,5590),(6426,5591),(6431,5592),(6435,5593),(6436,5594),(6437,5595),(6438,5596),(6439,5597),(6440,5598),(6441,5599),(6442,5600),(6443,5601),(6444,5604),(6445,5605),(6446,5606),(6447,5607),(6448,5608),(6450,5610),(6451,5612),(6454,5613),(6455,5614),(6456,5615),(6457,5616),(6458,5617),(6460,5619),(6461,5621),(6462,5622),(6463,5623),(6464,5624),(6465,5625),(6466,5626),(6467,5627),(6470,5628),(6475,5630),(6476,5631),(6477,5632),(6478,5633),(6479,5634),(6480,5635),(6482,5636),(6485,5637),(6487,5638),(6490,5639),(6492,5642),(6494,5643),(6495,5644),(6496,5645),(6497,5646),(6498,5647),(6499,5648),(6500,5649),(6502,5650),(6505,5651),(6507,5652),(6508,5653),(6509,5654),(6510,5655),(6511,5656),(6512,5657),(6513,5658),(6515,5659),(6518,5660),(6520,5661),(6521,5662),(6522,5664),(6523,5665),(6524,5666),(6527,5667),(6528,5668),(6532,5670),(6533,5671),(6537,5673),(6538,5674),(6541,5675),(6542,5676),(6543,5677),(6546,5678),(6547,5679),(6548,5680),(6551,5681),(6553,5682),(6554,5683),(6559,5684),(6560,5685),(6566,5687),(6567,5688),(6568,5689),(6569,5690),(6570,5691),(6573,5692),(6574,5693),(6577,5694),(6578,5695),(6581,5696),(6582,5697),(6585,5701),(6586,5702),(6587,5703),(6588,5704),(6589,5705),(6590,5706),(6593,5707),(6595,5708),(6596,5709),(6598,5710),(6599,5712),(6600,5713),(6601,5714),(6602,5715),(6603,5716),(6604,5717),(6606,5718),(6609,5719),(6611,5720),(6613,5723),(6615,5724),(6616,5725),(6617,5726),(6618,5727),(6619,5728),(6620,5729),(6621,5730),(6623,5731),(6626,5732),(6628,5733),(6629,5734),(6630,5735),(6631,5736),(6632,5737),(6633,5738),(6634,5739),(6637,5740),(6639,5741),(6640,5742),(6641,5743),(6644,5744),(6645,5745),(6649,5747),(6650,5748),(6654,5750),(6655,5751),(6658,5752),(6659,5753),(6660,5754),(6663,5755),(6664,5756),(6665,5757),(6666,5758),(6667,5759),(6670,5760),(6671,5761),(6672,5762),(6673,5763),(6676,5764),(6677,5765),(6680,5768),(6681,5769),(6682,5770),(6683,5771),(6684,5772),(6685,5773),(6688,5774),(6690,5775),(6691,5776),(6693,5777),(6694,5779),(6695,5780),(6696,5781),(6697,5782),(6698,5783),(6699,5784),(6701,5785),(6704,5786),(6706,5787),(6708,5790),(6710,5791),(6711,5792),(6712,5793),(6713,5794),(6714,5795),(6715,5796),(6716,5797),(6718,5798),(6721,5799),(6723,5800),(6724,5801),(6725,5802),(6726,5803),(6727,5804),(6728,5805),(6729,5806),(6732,5807),(6734,5808),(6735,5809),(6736,5810),(6739,5811),(6740,5812),(6744,5814),(6745,5815),(6749,5817),(6750,5818),(6753,5819),(6754,5820),(6755,5821),(6758,5822),(6759,5823),(6760,5824),(6761,5825),(6762,5826),(6765,5827),(6766,5828),(6767,5829),(6768,5830),(6771,5831),(6772,5832),(6775,5835),(6776,5836),(6777,5837),(6778,5838),(6779,5839),(6780,5840),(6783,5841),(6785,5842),(6786,5843),(6788,5844),(6789,5846),(6790,5847),(6791,5848),(6792,5849),(6793,5850),(6794,5851),(6796,5852),(6799,5853),(6801,5854),(6803,5857),(6805,5858),(6806,5859),(6807,5860),(6808,5861),(6809,5862),(6810,5863),(6811,5864),(6813,5865),(6816,5866),(6818,5867),(6819,5868),(6824,5869),(6825,5870),(6826,5871),(6827,5872),(6828,5873),(6829,5874),(6830,5875),(6831,5876),(6832,5877),(6833,5878),(6834,5879),(6835,5880),(6836,5881),(6837,5882),(6838,5883),(6839,5884),(6840,5885),(6841,5886),(6842,5887),(6845,5888),(6850,5889),(6851,5891),(6852,5892),(6853,5893),(6854,5894),(6855,5895),(6856,5896),(6858,5897),(6861,5898),(6863,5899),(6865,5902),(6867,5903),(6868,5904),(6869,5905),(6870,5906),(6871,5907),(6872,5908),(6873,5909),(6875,5910),(6878,5911),(6880,5912),(6881,5913),(6886,5914),(6887,5915),(6888,5916),(6889,5917),(6890,5918),(6891,5919),(6892,5920),(6893,5921),(6894,5922),(6895,5923),(6896,5924),(6897,5925),(6898,5926),(6899,5927),(6900,5928),(6901,5929),(6902,5930),(6903,5931),(6904,5932),(6907,5933),(6912,5934),(6913,5936),(6914,5937),(6915,5938),(6916,5939),(6917,5940),(6918,5941),(6920,5942),(6923,5943),(6925,5944),(6927,5947),(6929,5948),(6930,5949),(6931,5950),(6932,5951),(6933,5952),(6934,5953),(6935,5954),(6937,5955),(6940,5956),(6942,5957),(6943,5958),(6948,5959),(6949,5960),(6950,5961),(6951,5962),(6952,5963),(6953,5964),(6954,5965),(6955,5966),(6956,5967),(6959,5968),(6960,5969),(6961,5970),(6962,5971),(6963,5972),(6964,5973),(6965,5974),(6966,5975),(6969,5976),(6970,5977),(6971,5978),(6972,5979),(6975,5980),(6976,5981),(6977,5982),(6978,5983),(6979,5984),(6982,5985),(6983,5986),(6984,5987),(6985,5988),(6986,5989),(6987,5990),(6988,5991),(6990,5992),(6991,5993),(6992,5994),(6993,5995),(6994,5996),(6995,5997),(6997,5999),(7000,6001),(7001,6002),(7002,6003),(7003,6004),(7004,6006),(7005,6007),(7006,6008),(7007,6009),(7008,6010),(7009,6011),(7011,6012),(7014,6013),(7016,6014),(7018,6017),(7020,6018),(7021,6019),(7022,6020),(7023,6021),(7024,6022),(7025,6023),(7026,6024),(7027,6025),(7028,6026),(7029,6027),(7030,6028),(7031,6029),(7033,6030),(7036,6031),(7037,6032),(7038,6033),(7040,6034),(7041,6036),(7042,6037),(7043,6038),(7044,6039),(7045,6040),(7046,6041),(7047,6042),(7048,6043),(7049,6044),(7050,6045),(7051,6046),(7052,6047),(7053,6048),(7054,6049),(7055,6050),(7058,6051),(7059,6052),(7060,6053),(7061,6055),(7062,6056),(7063,6058),(7064,6059),(7065,6060),(7066,6061),(7067,6064),(7068,6065),(7069,6066),(7070,6067),(7071,6068),(7072,6069),(7073,6070),(7074,6071),(7075,6072),(7076,6074),(7078,6075),(7079,6076),(7080,6077),(7083,6078),(7084,6079),(7088,6080),(7089,6081),(7090,6082),(7091,6083),(7092,6084),(7093,6085),(7094,6086),(7095,6087),(7096,6088),(7097,6089),(7098,6090),(7099,6091),(7100,6092),(7101,6093),(7102,6094),(7103,6095),(7104,6096),(7107,6097),(7110,6098),(7112,6099),(7113,6100),(7116,6101),(7119,6102),(7121,6103),(7122,6104),(7125,6105),(7128,6106),(7130,6107),(7131,6108),(7134,6109),(7140,6110),(7142,6111),(7143,6112),(7149,6113),(7150,6114),(7151,6115),(7153,6116),(7159,6118),(7163,6120),(7164,6121),(7165,6122),(7167,6123),(7173,6125),(7177,6127),(7178,6128),(7181,6129),(7182,6130),(7186,6132),(7189,6134),(7191,6136),(7192,6137),(7193,6138),(7194,6139),(7195,6140),(7196,6141),(7197,6142),(7198,6143),(7200,6144),(7201,6145),(7202,6146),(7203,6147),(7204,6148),(7206,6150),(7207,6151),(7208,6153),(7209,6154),(7210,6155),(7217,6157),(7220,6158),(7223,6159),(7225,6161),(7226,6162),(7227,6163),(7234,6165),(7237,6166),(7240,6167),(7242,6169),(7243,6170),(7246,6171),(7249,6172),(7251,6173),(7252,6174),(7255,6175),(7261,6176),(7263,6177),(7264,6178),(7270,6179),(7271,6180),(7272,6181),(7274,6182),(7280,6184),(7283,6186),(7284,6187),(7285,6188),(7294,6189),(7295,6190),(7299,6191),(7300,6192),(7304,6193),(7308,6194),(7310,6196),(7313,6198),(7314,6199),(7317,6200),(7318,6201),(7326,6202),(7330,6204),(7338,6205),(7341,6207),(7342,6209),(7343,6210),(7344,6211),(7345,6212),(7346,6213),(7347,6214),(7348,6215),(7351,6216),(7357,6217),(7358,6218),(7359,6222),(7360,6223),(7361,6224),(7362,6225),(7363,6226),(7364,6227),(7366,6228),(7368,6229),(7369,6231),(7370,6232),(7371,6233),(7372,6234),(7373,6235),(7374,6236),(7375,6237),(7376,6238),(7377,6239),(7378,6240),(7379,6241),(7381,6242),(7384,6243),(7385,6244),(7386,6245),(7387,6246),(7389,6247),(7392,6248),(7393,6250),(7394,6251),(7395,6252),(7396,6253),(7397,6254),(7399,6255),(7400,6256),(7402,6257),(7403,6258),(7404,6259),(7405,6260),(7406,6261),(7407,6262),(7408,6263),(7409,6264),(7410,6265),(7413,6266),(7414,6267),(7415,6268),(7416,6273),(7417,6275),(7419,6278),(7420,6279),(7422,6283),(7424,6284),(7425,6285),(7426,6286),(7427,6287),(7428,6288),(7429,6289),(7430,6290),(7431,6291),(7432,6292),(7433,6293),(7434,6294),(7436,6295),(7439,6296),(7440,6297),(7445,6298),(7446,6299),(7447,6300),(7448,6301),(7449,6303),(7450,6304),(7451,6306),(7452,6307),(7453,6308),(7454,6309),(7455,6312),(7456,6313),(7457,6314),(7460,6316),(7461,6317),(7463,6319),(7464,6321),(7465,6322),(7466,6323),(7467,6324),(7469,6325),(7471,6326),(7472,6328),(7473,6329),(7474,6330),(7475,6331),(7476,6332),(7477,6333),(7478,6334),(7479,6335),(7480,6336),(7481,6337),(7482,6338),(7483,6339),(7484,6340),(7487,6341),(7490,6342),(7491,6344),(7492,6345),(7494,6346),(7495,6347),(7496,6348),(7497,6350),(7500,6351),(7501,6354),(7502,6355),(7504,6356),(7505,6362),(7506,6363),(7507,6364),(7508,6365),(7509,6366),(7510,6367),(7511,6368),(7512,6369),(7513,6370),(7514,6371),(7515,6372),(7516,6373),(7518,6374),(7519,6375),(7520,6376),(7521,6377),(7523,6378),(7526,6379),(7527,6380),(7528,6381),(7529,6382),(7530,6383),(7532,6384),(7535,6385),(7536,6386),(7537,6387),(7538,6388),(7541,6389),(7542,6390),(7543,6391),(7545,6392),(7548,6393),(7549,6394),(7552,6395),(7554,6397),(7557,6398),(7558,6400),(7559,6405),(7560,6406),(7561,6407),(7562,6408),(7563,6409),(7564,6410),(7565,6411),(7566,6412),(7567,6413),(7568,6415),(7570,6416),(7573,6417),(7574,6418),(7578,6419),(7579,6420),(7580,6421),(7582,6422),(7583,6423),(7584,6424),(7585,6425),(7586,6426),(7587,6427),(7588,6428),(7589,6429),(7590,6430),(7595,6431),(7596,6432),(7597,6433),(7598,6435),(7599,6436),(7600,6437),(7601,6438),(7602,6439),(7603,6440),(7604,6441),(7605,6442),(7606,6443),(7607,6444),(7609,6446),(7611,6450),(7613,6453),(7614,6454),(7622,6455),(7636,6456),(7654,6457),(7669,6458),(7671,6460),(7672,6461),(7680,6462),(7694,6463),(7712,6464),(7727,6465),(7729,6467),(7730,6468),(7744,6469),(7762,6470),(7777,6471),(7779,6473),(7780,6474),(7787,6475),(7793,6476),(7798,6478),(7799,6479),(7806,6481),(7807,6482),(7817,6483),(7831,6484),(7846,6485),(7848,6487),(7849,6488),(7859,6489),(7874,6490),(7876,6492),(7877,6493),(7879,6495),(7880,6496),(7894,6497),(7913,6498),(7916,6501),(7930,6502),(7949,6503),(7951,6505),(7952,6509),(7953,6510),(7954,6511),(7955,6512),(7956,6513),(7958,6514),(7960,6515),(7961,6517),(7962,6518),(7963,6519),(7964,6520),(7965,6521),(7966,6522),(7967,6523),(7968,6524),(7969,6525),(7970,6526),(7972,6527),(7975,6528),(7976,6529),(7977,6530),(7978,6531),(7979,6532),(7980,6533),(7981,6534),(7982,6535),(7983,6536),(7984,6537),(7985,6538),(7986,6540),(7987,6541),(7988,6542),(7989,6543),(7990,6544),(7991,6545),(7992,6546),(7993,6547),(7994,6548),(7995,6549),(7996,6550),(7997,6551),(7999,6553),(8000,6554),(8001,6555),(8002,6556),(8003,6557),(8005,6560),(8006,6562),(8007,6563),(8008,6564),(8009,6569),(8010,6572),(8011,6573),(8012,6574),(8014,6580),(8015,6581),(8016,6582),(8017,6583),(8018,6584),(8019,6585),(8020,6587),(8022,6588),(8023,6589),(8024,6590),(8026,6593),(8027,6594),(8030,6595),(8033,6596),(8036,6597),(8039,6598),(8041,6601),(8042,6602),(8043,6603),(8044,6604),(8046,6605),(8047,6606),(8049,6607),(8051,6609),(8053,6612),(8054,6613),(8055,6614),(8056,6615),(8058,6616),(8059,6617),(8060,6619),(8062,6622),(8063,6623),(8064,6624),(8065,6625),(8067,6626),(8068,6627),(8069,6629),(8071,6632),(8072,6633),(8073,6634),(8074,6635),(8076,6636),(8077,6637),(8079,6638),(8082,6639),(8083,6641),(8085,6645),(8086,6646),(8087,6647),(8088,6648),(8089,6649),(8090,6650),(8091,6651),(8096,6652),(8098,6653),(8099,6654),(8100,6655),(8101,6656),(8102,6657),(8104,6658),(8105,6659),(8106,6661),(8107,6662),(8110,6663),(8111,6665),(8113,6668),(8115,6669),(8116,6670),(8117,6671),(8118,6672),(8119,6673),(8120,6674),(8121,6675),(8126,6676),(8128,6677),(8129,6678),(8130,6679),(8131,6680),(8132,6681),(8133,6682),(8134,6683),(8137,6684),(8138,6685),(8139,6686),(8140,6688),(8141,6689),(8142,6690),(8143,6691),(8144,6692),(8145,6693),(8146,6694),(8147,6695),(8148,6696),(8149,6697),(8150,6698),(8151,6699),(8152,6700),(8153,6701),(8154,6702),(8155,6703),(8156,6704),(8157,6705),(8159,6706),(8164,6707),(8165,6708),(8166,6709),(8170,6710),(8171,6711),(8173,6712),(8175,6713),(8176,6715),(8177,6716),(8178,6717),(8179,6718),(8182,6719),(8183,6720),(8184,6721),(8185,6722),(8188,6723),(8189,6724),(8194,6725),(8195,6727),(8196,6728),(8198,6729),(8203,6730),(8204,6731),(8205,6732),(8209,6733),(8211,6734),(8212,6736),(8214,6739),(8216,6740),(8219,6741),(8220,6742),(8222,6745),(8223,6746),(8224,6747),(8225,6748),(8226,6749),(8227,6750),(8228,6751),(8229,6752),(8230,6753),(8232,6754),(8235,6755),(8236,6756),(8237,6757),(8238,6758),(8239,6759),(8240,6760),(8243,6761),(8244,6764),(8245,6765),(8246,6766),(8247,6767),(8248,6768),(8249,6769),(8250,6771),(8251,6772),(8252,6773),(8253,6774),(8254,6775),(8256,6777),(8257,6780),(8258,6781),(8261,6782),(8264,6783),(8265,6784),(8266,6785),(8267,6786),(8268,6787),(8271,6788),(8274,6790),(8278,6793),(8279,6796),(8280,6797),(8283,6798),(8284,6800),(8285,6801),(8286,6802),(8287,6803),(8288,6804),(8289,6805),(8290,6806),(8291,6807),(8292,6808),(8294,6809),(8298,6810),(8303,6811),(8304,6812),(8305,6813),(8306,6814),(8307,6815),(8312,6816),(8313,6817),(8315,6818),(8317,6819),(8318,6821),(8319,6822),(8320,6823),(8321,6824),(8324,6825),(8325,6826),(8326,6827),(8327,6828),(8330,6829),(8331,6830),(8336,6831),(8337,6833),(8338,6834),(8340,6835),(8344,6836),(8349,6837),(8350,6838),(8351,6839),(8352,6840),(8353,6841),(8358,6842),(8360,6843),(8361,6845),(8363,6848),(8365,6849),(8368,6850),(8369,6851),(8370,6852),(8371,6853),(8372,6854),(8374,6856),(8375,6858),(8376,6860),(8377,6861),(8378,6862),(8379,6863),(8380,6864),(8382,6865),(8385,6866),(8386,6867),(8387,6868),(8388,6869),(8389,6870),(8390,6871),(8391,6872),(8392,6873),(8393,6874),(8395,6876),(8396,6878),(8398,6880),(8399,6881),(8400,6882),(8401,6883),(8402,6884),(8403,6885),(8405,6887),(8406,6889),(8407,6891),(8408,6892),(8409,6893),(8410,6894),(8411,6895),(8413,6896),(8416,6897),(8417,6898),(8418,6899),(8419,6900),(8420,6901),(8421,6902),(8422,6903),(8423,6904),(8424,6905),(8425,6906),(8426,6907),(8427,6908),(8428,6909),(8429,6910),(8430,6911),(8431,6912),(8434,6913),(8435,6914),(8439,6916),(8441,6920),(8442,6921),(8443,6922),(8445,6925),(8446,6926),(8447,6928),(8448,6929),(8451,6930),(8452,6932),(8454,6935),(8456,6936),(8457,6937),(8458,6938),(8459,6939),(8460,6940),(8461,6941),(8462,6942),(8465,6943),(8466,6944),(8469,6945),(8472,6946),(8473,6947),(8475,6949),(8476,6950),(8477,6951),(8478,6952),(8479,6954),(8480,6955),(8481,6956),(8482,6957),(8484,6960),(8485,6961),(8487,6962),(8489,6963),(8490,6964),(8491,6965),(8492,6966),(8493,6967),(8495,6968),(8497,6969),(8499,6970),(8500,6972),(8502,6975),(8503,6976),(8504,6977),(8505,6978),(8506,6979),(8507,6980),(8509,6981),(8511,6982),(8512,6984),(8513,6986),(8515,6987),(8516,6988),(8517,6989),(8518,6990),(8519,6991),(8521,6992),(8523,6993),(8525,6994),(8527,6995),(8528,6997),(8530,7000),(8531,7001),(8532,7002),(8533,7003),(8534,7004),(8535,7005),(8536,7006),(8537,7007),(8538,7008),(8539,7009),(8541,7010),(8542,7011),(8543,7012),(8544,7014),(8545,7015),(8546,7016),(8547,7018),(8548,7019),(8549,7020),(8550,7021),(8552,7022),(8553,7023),(8554,7024),(8556,7027),(8557,7028),(8558,7029),(8559,7031),(8560,7032),(8561,7034),(8563,7037),(8564,7038),(8565,7039),(8566,7040),(8567,7041),(8568,7042),(8569,7043),(8570,7044),(8576,7045),(8582,7046),(8586,7047),(8587,7048),(8588,7049),(8589,7050),(8590,7051),(8591,7053),(8592,7054),(8593,7055),(8594,7057),(8595,7058),(8596,7059),(8597,7060),(8598,7061),(8599,7063),(8600,7064),(8601,7065),(8602,7066),(8603,7067),(8604,7068),(8605,7069),(8608,7070),(8611,7071),(8612,7073),(8614,7075),(8615,7077),(8618,7079),(8619,7081),(8621,7084),(8623,7085),(8624,7086),(8625,7087),(8626,7088),(8627,7089),(8628,7090),(8631,7092),(8632,7093),(8633,7094),(8634,7095),(8635,7096),(8637,7097),(8639,7102),(8641,7103),(8642,7104),(8643,7105),(8646,7106),(8649,7107),(8650,7109),(8651,7110),(8652,7111),(8653,7112),(8654,7113),(8655,7114),(8656,7115),(8657,7116),(8658,7117),(8659,7118),(8660,7119),(8662,7120),(8663,7121),(8664,7122),(8665,7123),(8666,7124),(8667,7125),(8668,7126),(8669,7127),(8670,7128),(8671,7129),(8672,7130),(8673,7131),(8674,7132),(8675,7133),(8676,7134),(8677,7135),(8678,7136),(8679,7137),(8680,7138),(8682,7139),(8683,7140),(8684,7141),(8685,7142),(8687,7144),(8688,7145),(8690,7146),(8691,7147),(8692,7148),(8693,7149),(8694,7152),(8695,7155),(8696,7156),(8697,7157),(8698,7158),(8699,7159),(8700,7160),(8701,7161),(8702,7162),(8703,7163),(8704,7164),(8705,7165),(8707,7166),(8708,7167),(8709,7168),(8711,7169),(8712,7170),(8713,7171),(8714,7172),(8715,7173),(8716,7174),(8717,7175),(8718,7178),(8719,7179),(8720,7180),(8721,7181),(8722,7182),(8723,7183),(8724,7186),(8725,7187),(8726,7188),(8727,7189),(8728,7190),(8731,7191),(8732,7192),(8733,7193),(8734,7194),(8735,7195),(8738,7197),(8740,7199),(8742,7200),(8743,7201),(8747,7202),(8750,7203),(8751,7204),(8754,7205),(8759,7206),(8760,7208),(8764,7209),(8768,7210),(8772,7211),(8775,7212),(8776,7213),(8779,7214),(8784,7215),(8785,7217),(8789,7218),(8790,7219),(8791,7220),(8792,7221),(8796,7222),(8797,7223),(8798,7224),(8800,7225),(8801,7226),(8802,7227),(8806,7228),(8807,7229),(8808,7230),(8812,7231),(8816,7232),(8821,7233),(8823,7234),(8824,7236),(8828,7237),(8829,7238),(8830,7239),(8832,7240),(8834,7241),(8835,7242),(8837,7243),(8839,7246),(8840,7247),(8842,7248),(8843,7249),(8844,7250),(8845,7251),(8846,7252),(8847,7253),(8848,7254),(8851,7255),(8853,7257),(8856,7258),(8857,7259),(8858,7260),(8861,7261),(8862,7263),(8864,7264),(8865,7265),(8867,7266),(8868,7267),(8869,7268),(8870,7269),(8871,7270),(8872,7271),(8873,7272),(8874,7273),(8875,7274),(8876,7276),(8877,7278),(8878,7279),(8879,7280),(8880,7281),(8881,7282),(8882,7283),(8883,7284),(8884,7285),(8885,7286),(8888,7287),(8889,7288),(8890,7289),(8891,7290),(8893,7292),(8894,7295),(8895,7296),(8896,7297),(8897,7298),(8898,7299),(8899,7300),(8900,7301),(8901,7302),(8902,7304),(8903,7307),(8904,7308),(8905,7309),(8907,7311),(8908,7312),(8909,7313),(8910,7314),(8913,7315),(8914,7317),(8915,7320),(8916,7321),(8917,7322),(8918,7323),(8919,7324),(8920,7325),(8922,7326),(8924,7327),(8925,7329),(8926,7331),(8927,7332),(8928,7333),(8929,7334),(8930,7335),(8931,7336),(8935,7337),(8936,7338),(8938,7339),(8939,7340),(8940,7341),(8944,7342),(8945,7343),(8946,7344),(8950,7345),(8951,7346),(8952,7347),(8954,7348),(8955,7350),(8956,7351),(8957,7352),(8958,7353),(8959,7354),(8960,7355),(8961,7356),(8962,7357),(8964,7358),(8965,7359),(8966,7360),(8967,7361),(8968,7362),(8969,7363),(8970,7364),(8971,7365),(8972,7366),(8973,7367),(8974,7368),(8977,7369),(8979,7371),(8980,7372),(8982,7373),(8983,7374),(8984,7375),(8985,7376),(8986,7377),(8987,7378),(8988,7379),(8989,7380),(8990,7381),(8991,7382),(8992,7383),(8993,7384),(8996,7385),(8999,7387),(9001,7389),(9002,7390),(9004,7391),(9005,7392),(9006,7393),(9007,7394),(9008,7395),(9009,7397),(9010,7398),(9011,7399),(9012,7400),(9013,7401),(9014,7402),(9015,7403),(9016,7404),(9017,7405),(9020,7406),(9021,7407),(9022,7408),(9023,7409),(9024,7410),(9026,7412),(9027,7413),(9028,7414),(9029,7415),(9030,7416),(9031,7417),(9034,7418),(9037,7420),(9039,7422),(9040,7423),(9042,7424),(9043,7425),(9044,7426),(9045,7427),(9046,7428),(9047,7429),(9048,7431),(9049,7432),(9050,7433),(9051,7434),(9052,7437),(9053,7438),(9054,7439),(9055,7440),(9056,7441),(9057,7442),(9058,7443),(9061,7445),(9062,7446),(9064,7447),(9067,7448),(9068,7449),(9069,7450),(9070,7451),(9071,7452),(9072,7454),(9075,7455),(9076,7456),(9079,7457),(9080,7458),(9083,7460),(9084,7461),(9089,7462),(9094,7464),(9096,7467),(9097,7468),(9098,7469),(9099,7471),(9100,7473),(9101,7474),(9102,7477),(9103,7478),(9104,7479),(9105,7480),(9106,7481),(9107,7482),(9109,7483),(9110,7486),(9111,7487),(9112,7488),(9113,7489),(9114,7490),(9115,7491),(9117,7492),(9118,7495),(9119,7496),(9120,7497),(9121,7498),(9122,7499),(9123,7500),(9124,7501),(9126,7503),(9127,7505),(9128,7506),(9130,7510),(9131,7511),(9132,7512),(9133,7513),(9134,7514),(9135,7515),(9136,7516),(9137,7517),(9139,7518),(9140,7520),(9141,7521),(9142,7522),(9143,7523),(9144,7524),(9146,7526),(9147,7528),(9148,7530),(9149,7532),(9152,7535),(9154,7536),(9155,7537),(9158,7538),(9159,7539),(9160,7540),(9161,7542),(9162,7543),(9163,7544),(9164,7545),(9165,7546),(9167,7547),(9169,7548),(9171,7549),(9172,7551),(9173,7552),(9174,7553),(9175,7554),(9176,7555),(9177,7556),(9178,7557),(9179,7559),(9180,7560),(9182,7562),(9183,7563),(9184,7564),(9185,7565),(9186,7566),(9187,7568),(9188,7569),(9193,7570),(9195,7571),(9196,7572),(9197,7574),(9198,7575),(9199,7576),(9200,7577),(9201,7578),(9202,7579),(9203,7580),(9204,7581),(9205,7582),(9206,7583),(9207,7584),(9208,7585),(9209,7586),(9210,7588),(9215,7589),(9216,7590),(9217,7591),(9218,7592),(9219,7593),(9220,7594),(9222,7595),(9223,7596),(9224,7598),(9225,7599),(9226,7600),(9227,7601),(9228,7602),(9229,7604),(9230,7605),(9231,7606),(9232,7607),(9233,7609),(9236,7610),(9237,7613),(9238,7616),(9239,7617),(9240,7618),(9241,7619),(9242,7620),(9243,7621),(9248,7622),(9250,7623),(9251,7624),(9252,7625),(9253,7626),(9254,7627),(9256,7628),(9257,7629),(9258,7631),(9259,7632),(9260,7633),(9261,7634),(9262,7635),(9263,7636),(9264,7637),(9265,7639),(9266,7641),(9269,7642),(9270,7644),(9271,7648),(9272,7649),(9273,7650),(9274,7651),(9275,7652),(9276,7653),(9277,7654),(9278,7655),(9279,7656),(9280,7657),(9281,7658),(9282,7659),(9283,7660),(9286,7661),(9288,7663),(9289,7665),(9290,7666),(9291,7667),(9292,7668),(9293,7671),(9294,7672),(9295,7673),(9296,7674),(9297,7675),(9299,7676),(9301,7677),(9302,7678),(9303,7679),(9304,7680),(9305,7681),(9306,7682),(9307,7683),(9310,7684),(9313,7685),(9314,7686),(9315,7687),(9316,7688),(9319,7689),(9322,7691),(9323,7692),(9324,7693),(9325,7694),(9328,7695),(9329,7697),(9330,7699),(9331,7700),(9332,7701),(9334,7702),(9335,7704),(9336,7705),(9337,7706),(9338,7708),(9339,7709),(9340,7710),(9341,7711),(9346,7712),(9347,7713),(9348,7714),(9350,7715),(9351,7717),(9352,7718),(9353,7719),(9354,7720),(9355,7721),(9356,7722),(9357,7723),(9358,7724),(9359,7725),(9360,7726),(9361,7727),(9362,7728),(9363,7730),(9364,7731),(9365,7732),(9366,7733),(9367,7734),(9368,7735),(9369,7736),(9370,7737),(9371,7739),(9372,7740),(9373,7741),(9374,7742),(9375,7743),(9376,7744),(9377,7745),(9378,7746),(9379,7748),(9380,7749),(9381,7750),(9382,7751),(9383,7752),(9384,7754),(9385,7755),(9386,7756),(9387,7757),(9388,7758),(9389,7761),(9390,7762),(9391,7763),(9392,7764),(9394,7766),(9397,7768),(9398,7769),(9399,7770),(9400,7771),(9401,7772),(9402,7773),(9403,7774),(9404,7775),(9406,7776),(9407,7777),(9408,7778),(9409,7779),(9410,7781),(9412,7782),(9413,7783),(9414,7784),(9415,7785),(9416,7786),(9417,7787),(9419,7788),(9420,7789),(9422,7790),(9423,7792),(9424,7793),(9425,7794),(9426,7795),(9427,7796),(9428,7797),(9429,7798),(9430,7799),(9431,7800),(9432,7801),(9433,7802),(9434,7803),(9435,7804),(9436,7805),(9437,7806),(9438,7807),(9440,7809),(9441,7810),(9442,7811),(9443,7812),(9444,7813),(9445,7814),(9446,7815),(9447,7816),(9448,7818),(9449,7820),(9450,7822),(9451,7823),(9452,7824),(9453,7825),(9454,7826),(9455,7827),(9456,7828),(9457,7829),(9458,7830),(9459,7831),(9460,7832),(9461,7833),(9462,7834),(9463,7835),(9466,7837),(9468,7840),(9469,7843),(9470,7844),(9471,7845),(9472,7846),(9476,7847),(9477,7848),(9478,7849),(9479,7850),(9480,7851),(9481,7852),(9482,7854),(9483,7855),(9484,7856),(9487,7857),(9490,7859),(9491,7860),(9492,7861),(9493,7862),(9495,7863),(9496,7864),(9497,7865),(9499,7866),(9500,7868),(9501,7869),(9502,7870),(9503,7871),(9504,7872),(9507,7873),(9508,7874),(9509,7876),(9511,7877),(9513,7880),(9514,7881),(9515,7882),(9516,7883),(9517,7884),(9522,7885),(9524,7886),(9525,7887),(9526,7889),(9527,7890),(9528,7891),(9529,7892),(9530,7893),(9531,7894),(9534,7895),(9535,7896),(9536,7897),(9537,7899),(9538,7900),(9539,7901),(9542,7902),(9546,7903),(9549,7904),(9550,7905),(9551,7906),(9552,7907),(9553,7908),(9554,7909),(9555,7910),(9556,7911),(9557,7912),(9558,7913),(9559,7914),(9560,7915),(9563,7916),(9564,7917),(9569,7918),(9570,7920),(9571,7921),(9573,7922),(9574,7923),(9575,7924),(9576,7925),(9578,7926),(9580,7928),(9581,7929),(9582,7930),(9583,7931),(9586,7932),(9587,7935),(9589,7936),(9590,7937),(9591,7938),(9592,7939),(9593,7940),(9594,7941),(9595,7942),(9596,7943),(9597,7944),(9600,7945),(9601,7946),(9602,7947),(9603,7948),(9604,7949),(9605,7950),(9606,7951),(9607,7952),(9608,7953),(9609,7954),(9610,7955),(9611,7956),(9613,7958),(9614,7959),(9615,7960),(9616,7961),(9617,7962),(9618,7963),(9619,7964),(9620,7965),(9621,7966),(9622,7967),(9623,7968),(9624,7969),(9625,7971),(9626,7972),(9629,7973),(9630,7974),(9631,7975),(9632,7976),(9633,7977),(9634,7978),(9635,7979),(9636,7980),(9637,7981),(9638,7982),(9639,7983),(9640,7984),(9643,7985),(9644,7986),(9646,7987),(9647,7988),(9648,7989),(9649,7990),(9653,7991),(9654,7992),(9656,7993),(9658,7994),(9659,7996),(9660,7997),(9661,7998),(9662,7999),(9666,8000),(9668,8001),(9669,8004),(9670,8005),(9673,8006),(9674,8007),(9676,8009),(9677,8011),(9680,8013),(9681,8014),(9682,8015),(9683,8016),(9684,8017),(9686,8019),(9687,8020),(9688,8022),(9689,8026),(9691,8027),(9694,8028),(9695,8030),(9697,8035),(9698,8036),(9699,8037),(9700,8038),(9701,8039),(9702,8040),(9703,8041),(9704,8042),(9705,8043),(9706,8044),(9707,8045),(9708,8046),(9709,8047),(9710,8048),(9711,8049),(9712,8050),(9713,8051),(9714,8052),(9715,8053),(9716,8054),(9717,8055),(9718,8057),(9719,8058),(9720,8060),(9721,8061),(9722,8063),(9723,8064),(9724,8065),(9726,8067),(9727,8070),(9728,8071),(9729,8072),(9730,8073),(9731,8074),(9732,8075),(9733,8076),(9734,8077),(9735,8078),(9736,8079),(9737,8080),(9738,8081),(9739,8082),(9740,8083),(9741,8084),(9742,8085),(9743,8087),(9744,8088),(9745,8089),(9746,8090),(9747,8092),(9748,8093),(9749,8094),(9750,8095),(9752,8097),(9753,8098),(9754,8099),(9755,8100),(9756,8103),(9757,8104),(9758,8105),(9759,8106),(9760,8109),(9761,8110),(9762,8111),(9763,8112),(9764,8113),(9765,8114),(9766,8115),(9767,8116),(9768,8117),(9769,8118),(9770,8119),(9771,8120),(9772,8121),(9773,8123),(9774,8125),(9775,8126),(9776,8127),(9777,8128),(9778,8129),(9779,8130),(9780,8131),(9781,8132),(9782,8133),(9783,8135),(9784,8136),(9785,8138),(9786,8139),(9787,8141),(9788,8142),(9789,8143),(9790,8144),(9791,8146),(9792,8147),(9793,8148),(9794,8149),(9795,8150),(9796,8151),(9797,8152),(9798,8153),(9799,8154),(9800,8156),(9801,8157),(9802,8158),(9803,8159),(9804,8160),(9805,8161),(9806,8162),(9807,8163),(9808,8164),(9809,8165),(9810,8166),(9811,8167),(9812,8168),(9813,8169),(9814,8170),(9815,8171),(9816,8172),(9817,8173),(9818,8174),(9819,8175),(9820,8176),(9821,8177),(9822,8178),(9823,8179),(9824,8180),(9825,8181),(9826,8182),(9827,8183),(9828,8184),(9829,8185),(9830,8187),(9831,8188),(9832,8189),(9833,8190),(9834,8191),(9835,8193),(9836,8194),(9837,8195),(9838,8196),(9839,8197),(9840,8199),(9841,8200),(9842,8201),(9843,8202),(9844,8204),(9845,8205),(9846,8207),(9847,8208),(9848,8209),(9849,8210),(9850,8212),(9851,8214),(9852,8215),(9853,8217),(9854,8218),(9855,8220),(9856,8221),(9857,8222),(9858,8223),(9859,8225),(9860,8226),(9861,8227),(9862,8229),(9863,8230),(9864,8231),(9865,8232),(9866,8234),(9867,8235),(9868,8236),(9869,8238),(9870,8239),(9871,8240),(9872,8241),(9873,8243),(9874,8244),(9875,8245),(9876,8247),(9877,8248),(9878,8249),(9879,8250),(9880,8252),(9881,8253),(9882,8254),(9883,8256),(9884,8257),(9885,8258),(9886,8259),(9887,8261),(9888,8262),(9889,8263),(9890,8265),(9891,8266),(9892,8267),(9893,8268),(9894,8270),(9895,8271),(9896,8272),(9897,8274),(9898,8275),(9899,8276),(9900,8277),(9901,8279),(9902,8280),(9903,8281),(9904,8283),(9905,8284),(9906,8285),(9907,8286),(9908,8288),(9909,8289),(9910,8290),(9911,8292),(9912,8293),(9913,8295),(9914,8296),(9915,8297),(9916,8298),(9917,8300),(9918,8301),(9919,8302),(9920,8303),(9921,8304),(9922,8305),(9923,8306),(9924,8308),(9925,8309),(9926,8311),(9927,8312),(9928,8313),(9929,8314),(9930,8315),(9931,8316),(9932,8317),(9933,8318),(9934,8319),(9935,8320),(9936,8321),(9937,8322),(9938,8323),(9939,8324),(9940,8325),(9941,8326),(9942,8327),(9943,8328),(9944,8329),(9945,8330),(9946,8332),(9947,8333),(9948,8334),(9949,8335),(9950,8336),(9951,8337),(9952,8338),(9953,8339),(9954,8340),(9956,8342),(9957,8343),(9958,8345),(9959,8346),(9960,8348),(9961,8349),(9962,8352),(9963,8353),(9964,8354),(9965,8355),(9966,8356),(9967,8357),(9968,8358),(9969,8359),(9970,8360),(9971,8361),(9972,8363),(9973,8364),(9974,8365),(9975,8366),(9976,8367),(9977,8368),(9978,8369),(9979,8370),(9980,8372),(9981,8373),(9982,8374),(9983,8375),(9984,8376),(9985,8377),(9986,8378),(9987,8379),(9988,8381),(9989,8382),(9990,8383),(9991,8384),(9992,8385),(9993,8386),(9994,8388),(9995,8389),(9996,8390),(9997,8391),(9998,8392),(9999,8393),(10000,8394),(10001,8395),(10002,8396),(10003,8397),(10004,8398),(10005,8399),(10006,8400),(10007,8401),(10008,8403),(10009,8404),(10010,8405),(10011,8406),(10012,8407),(10013,8408),(10014,8409),(10015,8410),(10016,8411),(10017,8412),(10018,8413),(10019,8415),(10020,8416),(10021,8417),(10022,8418),(10023,8419),(10024,8420),(10025,8421),(10026,8422),(10027,8423),(10028,8424),(10029,8426),(10030,8427),(10031,8428),(10032,8430),(10033,8431),(10034,8433),(10035,8434),(10036,8435),(10037,8437),(10038,8438),(10039,8439),(10040,8440),(10041,8441),(10042,8442),(10043,8443),(10044,8444),(10045,8445),(10046,8446),(10047,8447),(10048,8448),(10049,8449),(10050,8450),(10051,8451),(10052,8452),(10053,8454),(10054,8455),(10055,8456),(10056,8457),(10057,8458),(10058,8459),(10059,8461),(10060,8462),(10061,8463),(10062,8464),(10063,8465),(10064,8466),(10065,8467),(10066,8468),(10067,8469),(10068,8471),(10069,8472),(10070,8473),(10071,8474),(10072,8475),(10073,8476),(10074,8477),(10075,8478),(10076,8479),(10077,8480),(10078,8481),(10079,8482),(10080,8483),(10081,8484),(10082,8485),(10083,8486),(10084,8487),(10085,8488),(10086,8489),(10087,8490),(10088,8491),(10089,8492),(10090,8493),(10091,8494),(10092,8495),(10093,8496),(10094,8497),(10095,8498),(10096,8499),(10097,8500),(10098,8501),(10099,8502),(10100,8503),(10101,8504),(10102,8505),(10103,8506),(10104,8507),(10105,8508),(10106,8509),(10107,8510),(10108,8511),(10109,8512),(10110,8514),(10111,8515),(10112,8516),(10113,8517),(10114,8518),(10115,8519),(10116,8521),(10117,8522),(10118,8523),(10119,8524),(10120,8525),(10121,8526),(10122,8527),(10123,8528),(10124,8529),(10125,8530),(10126,8532),(10127,8533),(10128,8534),(10129,8535),(10130,8536),(10131,8538),(10132,8540),(10133,8541),(10134,8542),(10135,8543),(10136,8544),(10137,8545),(10138,8547),(10139,8548),(10140,8549),(10141,8550),(10142,8551),(10143,8552),(10144,8553),(10145,8554),(10146,8555),(10147,8556),(10148,8557),(10149,8558),(10150,8559),(10151,8560),(10152,8561),(10153,8562),(10154,8563),(10155,8564),(10156,8565),(10157,8566),(10158,8567),(10159,8568),(10160,8569),(10161,8570),(10162,8571),(10163,8572),(10164,8573),(10165,8574),(10166,8575),(10167,8576),(10168,8577),(10169,8578),(10170,8579),(10171,8580),(10172,8581),(10173,8582),(10174,8583),(10175,8584),(10176,8585),(10177,8586),(10178,8587),(10179,8588),(10180,8589),(10181,8590),(10182,8591),(10183,8592),(10184,8593),(10185,8594),(10186,8595),(10187,8596),(10188,8597),(10189,8598),(10190,8599),(10191,8600),(10193,8602),(10194,8603),(10196,8610),(10198,8611),(10200,8612),(10201,8613),(10202,8614),(10205,8615),(10206,8616),(10207,8617),(10208,8618),(10209,8619),(10212,8621),(10213,8623),(10215,8626),(10216,8627),(10218,8628),(10220,8629),(10222,8632),(10223,8633),(10224,8634),(10226,8635),(10227,8636),(10228,8637),(10229,8638),(10232,8639),(10233,8640),(10234,8641),(10236,8642),(10238,8643),(10239,8644),(10240,8645),(10241,8646),(10244,8647),(10245,8649),(10247,8652),(10248,8654),(10250,8657),(10251,8658),(10252,8659),(10253,8660),(10254,8661),(10257,8662),(10258,8663),(10260,8667),(10262,8668),(10263,8669),(10266,8670),(10267,8671),(10268,8672),(10269,8673),(10272,8675),(10274,8677),(10275,8679),(10276,8680),(10277,8681),(10278,8682),(10279,8683),(10280,8684),(10281,8685),(10282,8686),(10283,8687),(10284,8688),(10285,8690),(10286,8693),(10290,8696),(10291,8697),(10292,8698),(10293,8699),(10294,8700),(10295,8701),(10296,8702),(10297,8703),(10298,8704),(10299,8705),(10300,8706),(10301,8707),(10302,8708),(10303,8709),(10304,8710),(10305,8711),(10306,8712),(10307,8713),(10308,8714),(10309,8715),(10310,8716),(10311,8717),(10312,8718),(10313,8719),(10314,8720),(10315,8721),(10316,8722),(10317,8723),(10318,8724),(10319,8725),(10320,8726),(10321,8727),(10322,8728),(10323,8729),(10324,8730),(10325,8731),(10326,8732),(10327,8733),(10328,8734),(10329,8736),(10330,8737),(10331,8738),(10332,8739),(10333,8740),(10334,8741),(10335,8742),(10336,8744),(10338,8745),(10340,8746),(10342,8747),(10345,8748),(10348,8749),(10352,8750),(10354,8751),(10356,8752),(10358,8754),(10359,8755),(10362,8756),(10363,8757),(10364,8758),(10365,8759),(10366,8760),(10367,8761),(10368,8763),(10370,8764),(10372,8765),(10374,8766),(10376,8767),(10378,8768),(10380,8769),(10382,8770),(10384,8771),(10385,8772),(10386,8773),(10387,8775),(10388,8776),(10389,8778),(10390,8779),(10391,8781),(10393,8782),(10395,8783),(10397,8784),(10399,8785),(10401,8786),(10403,8787),(10405,8788),(10407,8789),(10409,8790),(10411,8791),(10413,8792),(10415,8793),(10417,8794),(10419,8795),(10421,8796),(10423,8797),(10425,8798),(10427,8799),(10429,8800),(10430,8801),(10431,8803),(10433,8804),(10435,8805),(10437,8806),(10438,8807),(10439,8809),(10440,8810),(10441,8811),(10443,8812),(10444,8814),(10446,8815),(10448,8816),(10450,8817),(10452,8818),(10454,8819),(10456,8820),(10457,8821),(10458,8823),(10460,8824),(10462,8825),(10464,8826),(10466,8829),(10468,8830),(10469,8831),(10470,8832),(10471,8833),(10472,8834),(10473,8835),(10474,8836),(10475,8837),(10476,8838),(10477,8839),(10478,8840),(10479,8841),(10480,8842),(10481,8844),(10482,8845),(10483,8846),(10484,8847),(10485,8848),(10486,8849),(10487,8850),(10488,8851),(10489,8852),(10490,8853),(10492,8854),(10493,8856),(10494,8857),(10495,8860),(10496,8861),(10497,8862),(10498,8863),(10499,8864),(10500,8865),(10501,8866),(10502,8867),(10503,8868),(10504,8869),(10505,8870),(10506,8871),(10507,8872),(10508,8873),(10509,8874),(10510,8875),(10511,8876),(10512,8877),(10513,8878),(10514,8879),(10515,8880),(10516,8881),(10517,8882),(10518,8883),(10519,8884),(10520,8885),(10521,8886),(10522,8887),(10523,8888),(10525,8889),(10526,8890),(10527,8891),(10528,8892),(10529,8893),(10530,8894),(10531,8895),(10532,8896),(10538,8897),(10540,8898),(10541,8899),(10542,8900),(10543,8901),(10544,8902),(10545,8903),(10547,8904),(10551,8905),(10554,8906),(10558,8907),(10559,8908),(10563,8909),(10564,8911),(10565,8912),(10566,8913),(10568,8914),(10570,8915),(10573,8916),(10574,8917),(10575,8920),(10576,8921),(10577,8922),(10578,8923),(10579,8924),(10580,8925),(10581,8926),(10582,8927),(10583,8928),(10585,8929),(10586,8930),(10587,8931),(10588,8932),(10589,8933),(10590,8934),(10591,8935),(10592,8936),(10593,8937),(10594,8938),(10595,8939),(10596,8940),(10597,8941),(10598,8942),(10599,8943),(10600,8944),(10601,8945),(10602,8946),(10603,8947),(10604,8948),(10605,8949),(10606,8950),(10607,8951),(10608,8952),(10610,8953),(10611,8954),(10612,8955),(10613,8956),(10614,8957),(10615,8958),(10616,8959),(10617,8960),(10618,8961),(10619,8962),(10620,8963),(10621,8964),(10622,8965),(10623,8966),(10624,8967),(10625,8968),(10626,8969),(10627,8970),(10628,8971),(10629,8972),(10630,8973),(10631,8974),(10632,8975),(10633,8976),(10634,8977),(10635,8978),(10636,8979),(10637,8980),(10638,8981),(10639,8982),(10640,8983),(10641,8984),(10642,8985),(10643,8986),(10644,8987),(10645,8988),(10646,8989),(10647,8990),(10648,8991),(10649,8992),(10650,8993),(10651,8994),(10652,8995),(10653,8996),(10654,8997),(10655,8998),(10656,8999),(10657,9000),(10658,9001),(10659,9002),(10660,9003),(10661,9004),(10662,9005),(10663,9006),(10664,9007),(10665,9008),(10666,9009),(10667,9010),(10668,9011),(10669,9012),(10670,9013),(10671,9014),(10672,9015),(10673,9016),(10674,9017),(10675,9018),(10676,9019),(10677,9020),(10678,9021),(10679,9022),(10680,9023),(10681,9024),(10682,9025),(10683,9026),(10684,9027),(10685,9028),(10686,9029),(10687,9030),(10688,9031),(10689,9032),(10690,9033),(10691,9034),(10692,9035),(10693,9036),(10694,9037),(10695,9038),(10696,9039),(10697,9040),(10698,9041),(10699,9042),(10700,9043),(10701,9044),(10702,9045),(10703,9046),(10704,9047),(10705,9048),(10706,9051),(10707,9052),(10708,9053),(10709,9054),(10710,9056),(10711,9057),(10712,9058),(10713,9059),(10714,9060),(10715,9061),(10716,9062),(10717,9063),(10718,9064),(10721,9065),(10722,9066),(10723,9067),(10724,9068),(10727,9069),(10728,9070),(10729,9071),(10730,9072),(10731,9073),(10732,9074),(10733,9075),(10734,9076),(10735,9077),(10736,9078),(10737,9079),(10738,9080),(10739,9081),(10740,9082),(10741,9083),(10742,9084),(10743,9085),(10744,9086),(10745,9087),(10746,9088),(10747,9089),(10748,9090),(10749,9092),(10750,9093),(10751,9094),(10752,9096),(10753,9097),(10754,9098),(10755,9100),(10757,9102),(10758,9103),(10759,9105),(10760,9106),(10761,9107),(10762,9108),(10763,9109),(10764,9110),(10765,9111),(10766,9112),(10767,9113),(10768,9115),(10769,9116),(10770,9117),(10771,9119),(10772,9120),(10773,9121),(10774,9122),(10775,9124),(10776,9125),(10778,9126),(10779,9127),(10780,9128),(10781,9129),(10782,9130),(10784,9131),(10785,9132),(10787,9134),(10788,9135),(10789,9136),(10790,9137),(10791,9138),(10792,9139),(10794,9140),(10796,9141),(10797,9142),(10798,9143),(10799,9145),(10800,9146),(10801,9147),(10802,9148),(10803,9150),(10804,9151),(10805,9152),(10806,9153),(10807,9154),(10808,9155),(10809,9156),(10810,9157),(10812,9160),(10813,9161),(10814,9163),(10815,9164),(10817,9167),(10818,9168),(10820,9171),(10821,9173),(10822,9176),(10823,9177),(10824,9178),(10825,9179),(10826,9180),(10827,9182),(10828,9186),(10829,9187),(10830,9188),(10831,9189),(10833,9190),(10834,9191),(10835,9192),(10836,9193),(10838,9194),(10839,9195),(10840,9196),(10841,9197),(10843,9198),(10847,9200),(10850,9201),(10853,9202),(10855,9207),(10856,9208),(10857,9209),(10858,9210),(10859,9211),(10860,9212),(10861,9214),(10862,9215),(10863,9216),(10865,9217),(10868,9218),(10869,9220),(10871,9222),(10872,9223),(10873,9224),(10875,9225),(10878,9226),(10879,9229),(10880,9230),(10881,9231),(10882,9232),(10883,9235),(10884,9236),(10885,9237),(10886,9238),(10887,9239),(10888,9240),(10889,9241),(10890,9242),(10891,9243),(10892,9244),(10893,9245),(10894,9246),(10895,9247),(10896,9248),(10897,9249),(10903,9251),(10904,9252),(10906,9254),(10907,9255),(10908,9256),(10909,9257),(10910,9258),(10911,9260),(10912,9261),(10913,9262),(10914,9263),(10915,9265),(10916,9266),(10917,9268),(10918,9269),(10919,9270),(10920,9273),(10921,9274),(10922,9275),(10923,9276),(10924,9277),(10925,9278),(10926,9279),(10927,9280),(10928,9282),(10929,9285),(10930,9286),(10931,9287),(10932,9288),(10933,9289),(10936,9290),(10937,9292),(10938,9293),(10939,9294),(10940,9295),(10941,9299),(10942,9300),(10943,9301),(10944,9302),(10945,9303),(10946,9304),(10948,9306),(10949,9307),(10950,9309),(10951,9310),(10952,9311),(10953,9312),(10954,9313),(10955,9314),(10956,9315),(10957,9316),(10958,9317),(10959,9318),(10961,9319),(10964,9320),(10965,9322),(10966,9324),(10967,9325),(10968,9326),(10969,9327),(10971,9328),(10974,9329),(10975,9331),(10976,9333),(10977,9334),(10979,9336),(10980,9337),(10981,9338),(10983,9339),(10985,9341),(10986,9342),(10989,9343),(10990,9345),(10991,9346),(10994,9347),(10995,9348),(10998,9349),(10999,9350),(11001,9354),(11002,9355),(11003,9356),(11004,9357),(11005,9358),(11007,9359),(11008,9360),(11009,9362),(11010,9365),(11011,9366),(11012,9367),(11013,9368),(11014,9369),(11015,9370),(11016,9371),(11018,9372),(11021,9373),(11022,9375),(11023,9377),(11024,9378),(11025,9379),(11026,9380),(11028,9381),(11031,9382),(11032,9384),(11033,9386),(11034,9389),(11035,9390),(11036,9391),(11038,9392),(11039,9396),(11042,9397),(11049,9398),(11053,9399),(11059,9400),(11064,9401),(11068,9402),(11076,9403),(11087,9404),(11097,9405),(11105,9406),(11108,9407),(11114,9408),(11118,9409),(11121,9410),(11127,9411),(11130,9412),(11134,9413),(11146,9414),(11148,9415),(11153,9416),(11155,9417),(11159,9418),(11166,9419),(11171,9420),(11177,9421),(11179,9422)]
if __name__ == '__main__':
    _run_main(main, 2)
