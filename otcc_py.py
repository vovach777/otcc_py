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
    nb = _cast(_malloc(new_cap * 4, 338), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 340)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 349), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 351)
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
    if_raw = _cast(_malloc(rcap * 4, 1670), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1721), _I32)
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
    _free(if_raw, 1742)
    _free(if_exp_buf, 1743)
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
                fname = _cast(_malloc(256, 1881), 'B')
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
                pbuf = _cast(_malloc(512, 1918), 'B')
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
                _free(pbuf, 1949)
                _free(fname, 1950)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 1959), _I32)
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
                _free(hbuf, 1985)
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
            return i
        i -= 1
    return -1

def add_td(name_off, bt, ptr):
    global td_name, td_bt, td_ptr, n_td, td_cap
    i = find_td(name_off)
    if i >= 0:
        td_bt[i if i >= 0 else _neg(td_bt, i)] = bt
        td_ptr[i if i >= 0 else _neg(td_ptr, i)] = ptr
        return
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
    kind = 0
    l_cnt = 0
    bi_w = 0
    td_res_bt = 1
    while 1 if is_type_tok(tok) or (1 if (1 if (1 if (1 if kind == 0 and (0 if is_uns else 1) else 0) and l_cnt == 0 else 0) and tok == 3 else 0) and find_td(tok_id) >= 0 else 0) else 0:
        if tok == 3:
            tdi = find_td(tok_id)
            td_res_bt = td_bt[tdi if tdi >= 0 else _neg(td_bt, tdi)]
            last_td_ptr = td_ptr[tdi if tdi >= 0 else _neg(td_ptr, tdi)]
            kind = 5
            next_tok()
            continue
        if tok == 132:
            is_uns = 1
        elif tok == 136:
            last_decl_stat = 1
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

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    add_loc_ex(name_off, is_ptr, bt, arr_n, is_esc, 0)

def is_esc_name(name_off):
    i = 0
    while i < n_esc:
        if esc_name[i] == name_off:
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
    floc = _cast(_malloc(floc_cap * 4, 3370), _I32)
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
    _free(floc, 3499)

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
    nm = _cast(_malloc(cap * 4, 3552), _I32)
    hnext = _cast(_malloc(cap * 4, 3553), _I32)
    nn_seen = _cast(_malloc(cap * 4, 3554), _I32)
    cok = _cast(_malloc(cap * 4, 3555), _I32)
    ssa_seen = _cast(_malloc(cap * 4, 3556), _I32)
    wcnt = _cast(_malloc(cap * 4, 3557), _I32)
    wpos = _cast(_malloc(cap * 4, 3558), _I32)
    wstmt = _cast(_malloc(cap * 4, 3559), _I32)
    fpos = _cast(_malloc(cap * 4, 3560), _I32)
    bad = _cast(_malloc(cap * 4, 3561), _I32)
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
    _free(nm, 3764)
    _free(hnext, 3764)
    _free(nn_seen, 3764)
    _free(cok, 3764)
    _free(ssa_seen, 3765)
    _free(wcnt, 3765)
    _free(wpos, 3765)
    _free(wstmt, 3765)
    _free(fpos, 3765)
    _free(bad, 3765)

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
                bind_names = _cast(_malloc(32 * 4, 4148), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 4149), _I32)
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
                _free(bind_names, 4299)
                _free(bind_exprs, 4299)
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
    global src_pos, src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, in_sizeof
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
    global expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
            _L1_s = epos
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
            a = _L1_s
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
                    if do_t:
                        e_s6(95, 99, 104, 107, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    e_s4(32, 43, 32, 0)
                    ecopy_p(_L3_rhs, _L5_rprec, 11)
                    if do_t:
                        ech(41)
                elif _L2_op == 31:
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
                if lu:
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
                if lu:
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
                        iv_e = _cast(_malloc(256 * 4, 6548), _I32)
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
                        _free(iv_e, 6566)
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
                    _L5_iv_e = _cast(_malloc(256 * 4, 6654), _I32)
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
                    _free(_L5_iv_e, 6675)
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
    global n_loc, block_depth, stmt_elided
    expect(123)
    block_depth += 1
    saved_loc = n_loc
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
    global epos, n_loc, stmt_elided, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, loop_depth, outer_loop_start, indent, for_id, out_len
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
        cond_save = _cast(_malloc((clen + 1) * 4, 7137), _I32)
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
        _free(cond_save, 7257)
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, n_seen_loc, loc_uid, block_depth, sl_len, glb_name, glb_hnext, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, n_glb, glb_cap, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, n_esc, n_nn_loc, fn_has_stack, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_ret_bt, cur_fn_ret_ptr, cur_fn_idx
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
            pnames = _cast(_malloc(32 * 4, 7401), _I32)
            pptr = _cast(_malloc(32 * 4, 7402), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 7403), _I32)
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
                _free(pnames, 7490)
                _free(pptr, 7491)
                _free(pbt_arr, 7492)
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
                is_emp = 1
                ei = 1
                while ei < fn_end_pos:
                    if ft_tok[ei] != 59:
                        is_emp = 0
                        break
                    ei += 1
                fn_is_empty[this_fi if this_fi >= 0 else _neg(fn_is_empty, this_fi)] = is_emp
                scan_fn_body()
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
            _free(pnames, 7661)
            _free(pptr, 7662)
            _free(pbt_arr, 7663)
            cur_fn_ret_seen = 0
            cur_fn_ret_ok = 1
            cur_fn_rlo = 0
            cur_fn_rhi = 0
            parse_block()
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
                        g_iv = _cast(_malloc(g_cap * 4, 7728), _I32)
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
                    _free(g_iv, 7832)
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
        _free(dead_to, 8416)
    dead_to = _cast(_malloc((out_len + 1) * 4, 8417), _I32)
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
        _free(dead_to, 8498)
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, stat_loc_uid, last_decl_stat, block_depth, sl_buf, sl_len, sl_cap, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_len, id_tok, id_mac, ch_cls, scan_hhead, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, td_name, td_bt, td_ptr, n_td, td_cap, last_td_ptr, stmt_elided, fn_cap, opt_no_inline, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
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
    src = _cast(_malloc(src_cap * 4, 8665), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 8667), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 8669), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 8671), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 8673), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 8674), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 8675), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 8676), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 8677), _I32)
    loc_py = _cast(_malloc(loc_cap * 4, 8678), _I32)
    loc_has_rng = _cast(_malloc(loc_cap * 4, 8679), _I32)
    loc_rlo = _cast(_malloc(loc_cap * 4, 8680), _I32)
    loc_rhi = _cast(_malloc(loc_cap * 4, 8681), _I32)
    ssa_loc_cap = 128
    ssa_loc_name = _cast(_malloc(ssa_loc_cap * 4, 8683), _I32)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _cast(_malloc(seen_loc_cap * 4, 8686), _I32)
    n_seen_loc = 0
    loc_uid = 0
    stat_loc_uid = 0
    last_decl_stat = 0
    block_depth = 0
    sl_cap = 1024
    sl_len = 0
    sl_buf = _cast(_malloc(sl_cap, 8693), 'B')
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 8695), _I32)
    glb_hnext = _cast(_malloc(glb_cap * 4, 8696), _I32)
    glb_hhead = _cast(_malloc(4096 * 4, 8697), _I32)
    fn_hhead = _cast(_malloc(4096 * 4, 8698), _I32)
    id_hhead = _cast(_malloc(4096 * 4, 8699), _I32)
    hi = 0
    while hi < 4096:
        glb_hhead[hi] = -1
        fn_hhead[hi] = -1
        id_hhead[hi] = -1
        hi += 1
    id_cap = 1024
    n_id = 0
    id_hnext = _cast(_malloc(id_cap * 4, 8702), _I32)
    id_off = _cast(_malloc(id_cap * 4, 8703), _I32)
    id_len = _cast(_malloc(id_cap * 4, 8704), _I32)
    id_tok = _cast(_malloc(id_cap * 4, 8705), _I32)
    id_mac = _cast(_malloc(id_cap * 4, 8706), _I32)
    ca_cap = 512
    ca_sp = 0
    ca_e = _cast(_malloc(ca_cap * 4, 8708), _I32)
    ca_prec = _cast(_malloc(ca_cap * 4, 8708), _I32)
    ca_bt = _cast(_malloc(ca_cap * 4, 8708), _I32)
    ca_ptr = _cast(_malloc(ca_cap * 4, 8708), _I32)
    ca_c = _cast(_malloc(ca_cap * 4, 8709), _I32)
    ca_cv = _cast(_malloc(ca_cap * 4, 8709), _I32)
    ca_hr = _cast(_malloc(ca_cap * 4, 8709), _I32)
    ca_rlo = _cast(_malloc(ca_cap * 4, 8710), _I32)
    ca_rhi = _cast(_malloc(ca_cap * 4, 8710), _I32)
    ca_nn = _cast(_malloc(ca_cap * 4, 8710), _I32)
    ca_var = _cast(_malloc(ca_cap * 4, 8710), _I32)
    scan_hhead = _cast(_malloc(256 * 4, 8711), _I32)
    _L1_hi = 0
    while _L1_hi < 256:
        scan_hhead[_L1_hi] = -1
        _L1_hi += 1
    ch_cls = _cast(_malloc(256 * 4, 8713), _I32)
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
    glb_ptr = _cast(_malloc(glb_cap * 4, 8724), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 8725), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 8726), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 8727), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 8728), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 8729), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 8730), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 8732), _I32)
    fn_hnext = _cast(_malloc(fn_cap * 4, 8733), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 8734), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 8735), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 8736), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 8737), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 8738), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 8739), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 8740), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 8741), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 8742), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 8743), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 8744), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 8745), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 8746), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 8747), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 8748), _I32)
    fn_has_rng = _cast(_malloc(fn_cap * 4, 8749), _I32)
    fn_rlo = _cast(_malloc(fn_cap * 4, 8750), _I32)
    fn_rhi = _cast(_malloc(fn_cap * 4, 8751), _I32)
    fn_is_empty = _cast(_malloc(fn_cap * 4, 8752), _I32)
    td_cap = 128
    n_td = 0
    td_name = _cast(_malloc(td_cap * 4, 8754), _I32)
    td_bt = _cast(_malloc(td_cap * 4, 8755), _I32)
    td_ptr = _cast(_malloc(td_cap * 4, 8756), _I32)
    last_td_ptr = 0
    stmt_elided = 0
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 8762), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 8763), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 8764), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 8765), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 8766), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 8767), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 8770), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 8771), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 8772), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 8775), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 8776), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 8777), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 8778), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 8781), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 8782), _I32)
    sub_first = _cast(_malloc(sub_cap * 4, 8783), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 8784), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 8785), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 8786), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 8787), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 8788), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 8789), _I32)
    sub_hr = _cast(_malloc(sub_cap * 4, 8790), _I32)
    sub_rlo = _cast(_malloc(sub_cap * 4, 8791), _I32)
    sub_rhi = _cast(_malloc(sub_cap * 4, 8792), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 8794), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 8797), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 8800), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 8801), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 8802), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 8803), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 8804), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 8806), _I32)
    pp_taken = _cast(_malloc(64 * 4, 8807), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 8811), _I32)
    in_pos = _cast(_malloc(32 * 4, 8812), _I32)
    in_end = _cast(_malloc(32 * 4, 8813), _I32)
    in_mac = _cast(_malloc(32 * 4, 8814), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 8818), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 8819), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 8820), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 8821), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 8822), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 8823), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 8825), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 8833), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 8834), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 8835), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 8836), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 8838), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 8841), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 8842), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 8844), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 8846), _I32)
    eu_mod = _cast(_malloc(128 * 4, 8847), _I32)
    eu_read = _cast(_malloc(128 * 4, 8848), _I32)
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"902"))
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
        out_buf = _cast(_malloc(out_cap, 9042), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 9043), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 9044), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 9045), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 9047), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 9048), _I32)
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
        _free(dead_to, 9196)
        dead_ready = 0
    if opt_compact:
        _free(out_buf, 9197)
        _free(fn_out_s, 9197)
        _free(fn_out_e, 9197)
        _free(fn_live, 9197)
        _free(cg_from, 9197)
        _free(cg_to, 9197)
    _free(src, 9198)
    _free(pool, 9198)
    _free(ebuf, 9198)
    _free(str_buf, 9198)
    _free(loc_name, 9199)
    _free(loc_ptr, 9199)
    _free(loc_bt, 9199)
    _free(loc_arr, 9199)
    _free(loc_esc, 9199)
    _free(loc_py, 9199)
    _free(loc_has_rng, 9200)
    _free(loc_rlo, 9200)
    _free(loc_rhi, 9200)
    _free(ssa_loc_name, 9200)
    _free(seen_loc, 9200)
    _free(glb_name, 9201)
    _free(glb_hnext, 9201)
    _free(glb_hhead, 9201)
    _free(fn_hhead, 9201)
    _free(id_hhead, 9202)
    _free(id_hnext, 9202)
    _free(id_off, 9202)
    _free(id_len, 9202)
    _free(id_tok, 9202)
    _free(id_mac, 9202)
    _free(ch_cls, 9202)
    _free(scan_hhead, 9202)
    _free(ca_e, 9203)
    _free(ca_prec, 9203)
    _free(ca_bt, 9203)
    _free(ca_ptr, 9203)
    _free(ca_c, 9203)
    _free(ca_cv, 9203)
    _free(ca_hr, 9203)
    _free(ca_rlo, 9203)
    _free(ca_rhi, 9203)
    _free(ca_nn, 9203)
    _free(ca_var, 9203)
    _free(sl_buf, 9204)
    _free(glb_ptr, 9204)
    _free(glb_bt, 9204)
    _free(glb_arr, 9204)
    _free(glb_file, 9204)
    _free(glb_line, 9204)
    _free(glb_stat, 9204)
    _free(glb_written, 9204)
    _free(fn_name, 9205)
    _free(fn_hnext, 9205)
    _free(fn_ret, 9205)
    _free(fn_ret_bt, 9205)
    _free(fn_def, 9205)
    _free(fn_file, 9205)
    _free(fn_line, 9205)
    _free(fn_stat, 9205)
    _free(fn_called, 9206)
    _free(fn_cfile, 9206)
    _free(fn_cline, 9206)
    _free(fn_is_inl, 9207)
    _free(fn_inl_pos, 9207)
    _free(fn_inl_end, 9207)
    _free(fn_inl_np, 9207)
    _free(fn_inl_pbase, 9207)
    _free(fn_inl_busy, 9207)
    _free(fn_has_rng, 9208)
    _free(fn_rlo, 9208)
    _free(fn_rhi, 9208)
    _free(fn_is_empty, 9208)
    _free(td_name, 9209)
    _free(td_bt, 9209)
    _free(td_ptr, 9209)
    _free(inl_tok, 9210)
    _free(inl_num, 9210)
    _free(inl_id, 9210)
    _free(inl_uns, 9210)
    _free(inl_nstr, 9210)
    _free(inl_line, 9210)
    _free(inl_pname, 9211)
    _free(inl_pptr, 9211)
    _free(inl_pbt, 9211)
    _free(inl_pos_st, 9212)
    _free(inl_end_st, 9212)
    _free(inl_sbase_st, 9212)
    _free(inl_np_st, 9212)
    _free(sub_name, 9213)
    _free(sub_ebuf, 9213)
    _free(sub_first, 9213)
    _free(sub_prec, 9213)
    _free(sub_bt, 9213)
    _free(sub_ptr, 9213)
    _free(sub_nn, 9213)
    _free(sub_c, 9213)
    _free(sub_cv, 9213)
    _free(sub_hr, 9213)
    _free(sub_rlo, 9213)
    _free(sub_rhi, 9213)
    _free(esc_name, 9214)
    _free(nn_loc_name, 9214)
    _free(mac_name, 9215)
    _free(mac_body, 9215)
    _free(mac_blen, 9215)
    _free(mac_def, 9215)
    _free(mac_busy, 9215)
    _free(pp_active, 9216)
    _free(pp_taken, 9216)
    _free(in_is_pool, 9217)
    _free(in_pos, 9217)
    _free(in_end, 9217)
    _free(in_mac, 9217)
    _free(ft_tok, 9218)
    _free(ft_num, 9218)
    _free(ft_id, 9218)
    _free(ft_uns, 9218)
    _free(ft_nstr, 9218)
    _free(ft_line, 9218)
    _free(ft_sbuf, 9218)
    _free(ext_name, 9219)
    _free(ext_mod, 9219)
    _free(ext_ptr, 9219)
    _free(ext_bt, 9219)
    _free(imp_mod, 9219)
    _free(lmap_py, 9220)
    _free(lmap_c, 9220)
    _free(inc_dirs, 9220)
    _free(eu_calls, 9220)
    _free(eu_mod, 9220)
    _free(eu_read, 9220)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(262,333),(263,334),(264,335),(265,336),(266,338),(267,339),(269,340),(270,341),(272,344),(273,345),(274,346),(275,347),(276,349),(277,350),(279,351),(280,352),(282,355),(284,356),(285,357),(286,358),(287,360),(289,363),(291,364),(292,365),(293,366),(294,368),(296,371),(298,372),(299,373),(300,374),(301,376),(303,380),(304,381),(306,382),(307,383),(308,384),(310,385),(312,386),(313,388),(315,391),(316,392),(318,395),(319,396),(321,397),(323,398),(325,399),(327,400),(329,401),(331,402),(333,403),(335,404),(337,405),(339,406),(341,407),(343,408),(345,409),(347,410),(349,411),(351,412),(353,413),(355,416),(356,417),(357,418),(358,419),(360,420),(362,421),(364,422),(365,424),(366,425),(368,426),(370,427),(371,429),(372,430),(374,431),(376,432),(378,433),(379,435),(380,436),(382,437),(384,438),(386,439),(388,440),(389,442),(393,443),(397,444),(401,445),(405,446),(409,447),(413,448),(417,449),(421,450),(425,451),(427,454),(429,455),(430,456),(431,457),(432,458),(433,459),(434,460),(435,462),(436,464),(437,465),(438,466),(439,467),(440,468),(441,469),(442,470),(443,472),(444,473),(445,474),(446,475),(447,476),(448,477),(449,478),(450,479),(452,482),(454,483),(455,484),(456,485),(457,486),(458,487),(459,489),(460,490),(461,491),(462,492),(464,493),(465,495),(466,496),(467,497),(468,498),(469,499),(470,500),(471,501),(472,503),(473,504),(474,505),(475,506),(476,507),(477,508),(478,509),(479,510),(481,513),(483,514),(484,515),(485,516),(486,518),(487,519),(489,522),(490,523),(492,526),(494,527),(495,528),(496,529),(499,530),(500,531),(502,535),(504,536),(505,537),(506,538),(509,539),(510,540),(512,544),(513,545),(514,546),(515,547),(516,548),(521,549),(526,550),(527,552),(528,554),(530,555),(532,558),(533,559),(534,560),(537,563),(538,564),(539,565),(541,566),(543,567),(546,570),(547,571),(548,572),(550,573),(552,574),(554,575),(556,576),(559,579),(561,580),(562,581),(563,582),(564,583),(565,585),(566,586),(568,588),(570,592),(571,593),(572,594),(573,595),(574,596),(576,600),(577,601),(578,602),(579,603),(582,604),(583,606),(585,607),(587,610),(588,611),(589,612),(590,613),(591,614),(593,618),(594,619),(595,620),(596,621),(597,622),(599,626),(600,627),(601,630),(603,631),(605,632),(607,633),(609,634),(611,635),(613,636),(615,637),(617,638),(619,639),(621,640),(623,641),(625,642),(627,643),(629,644),(631,645),(633,646),(635,647),(637,648),(639,649),(641,650),(643,657),(644,658),(645,659),(646,660),(648,661),(649,663),(651,666),(653,667),(654,668),(657,670),(658,671),(660,675),(662,676),(663,677),(664,678),(665,679),(666,680),(667,682),(668,683),(669,684),(671,688),(672,689),(673,690),(674,691),(675,692),(677,696),(678,697),(679,698),(681,701),(683,702),(684,703),(685,704),(686,705),(688,707),(690,711),(692,712),(693,713),(694,714),(696,717),(697,718),(698,719),(699,720),(701,721),(702,723),(704,726),(706,727),(708,728),(709,729),(710,730),(711,731),(712,732),(713,734),(714,735),(716,739),(718,740),(720,741),(721,742),(722,743),(723,744),(724,745),(725,747),(726,748),(728,752),(729,753),(731,754),(733,755),(735,756),(739,757),(741,758),(743,759),(745,760),(747,761),(749,762),(751,763),(753,764),(755,765),(757,766),(759,767),(761,768),(763,769),(765,770),(767,771),(769,772),(771,773),(773,774),(775,775),(777,776),(780,777),(782,780),(784,781),(786,782),(787,783),(788,784),(789,785),(790,786),(791,787),(792,789),(793,790),(794,791),(795,792),(796,793),(798,796),(800,797),(801,798),(802,799),(804,800),(805,802),(806,803),(807,804),(808,805),(809,807),(810,808),(811,809),(812,810),(813,811),(815,814),(816,815),(817,816),(818,817),(819,818),(820,819),(821,820),(822,822),(824,825),(825,826),(826,827),(827,828),(828,829),(829,830),(830,831),(831,832),(833,833),(834,835),(835,836),(836,837),(837,838),(838,839),(839,842),(840,843),(841,845),(842,846),(843,847),(844,848),(845,850),(846,851),(847,853),(848,854),(849,855),(850,856),(851,857),(852,860),(854,863),(855,864),(856,865),(857,866),(858,867),(859,868),(860,870),(862,871),(863,872),(864,874),(865,875),(866,876),(867,877),(868,878),(869,881),(871,882),(873,885),(874,886),(875,887),(876,888),(877,889),(878,890),(880,894),(881,895),(882,896),(883,897),(884,898),(886,900),(888,904),(889,905),(890,906),(891,907),(892,908),(894,909),(895,911),(897,914),(898,915),(899,916),(900,917),(901,918),(902,919),(905,920),(908,921),(911,922),(914,923),(917,924),(918,925),(919,926),(920,927),(922,928),(923,929),(925,931),(926,933),(927,935),(929,938),(930,939),(931,940),(932,941),(934,945),(935,946),(937,947),(939,948),(941,949),(943,952),(944,953),(946,954),(948,957),(949,958),(951,959),(953,960),(955,961),(957,964),(958,965),(960,966),(962,967),(964,970),(965,971),(967,974),(969,975),(970,976),(971,977),(973,978),(975,979),(977,980),(979,981),(980,982),(981,983),(982,984),(983,985),(984,987),(985,989),(987,993),(988,994),(989,995),(990,996),(992,997),(993,999),(995,1002),(996,1003),(997,1004),(999,1005),(1001,1008),(1003,1009),(1004,1010),(1005,1011),(1006,1012),(1007,1013),(1008,1014),(1009,1016),(1010,1017),(1011,1018),(1012,1019),(1013,1020),(1014,1021),(1015,1022),(1016,1024),(1017,1025),(1018,1026),(1019,1027),(1020,1028),(1021,1029),(1022,1030),(1023,1031),(1025,1034),(1026,1035),(1027,1036),(1028,1037),(1031,1038),(1032,1039),(1033,1040),(1034,1041),(1037,1042),(1038,1043),(1040,1046),(1041,1047),(1042,1048),(1045,1051),(1047,1052),(1050,1055),(1052,1056),(1054,1057),(1055,1058),(1056,1059),(1058,1063),(1060,1064),(1061,1065),(1062,1066),(1063,1067),(1064,1069),(1065,1070),(1067,1073),(1069,1074),(1071,1075),(1072,1076),(1073,1077),(1074,1078),(1075,1079),(1077,1083),(1079,1084),(1080,1085),(1081,1086),(1082,1087),(1083,1088),(1084,1090),(1085,1091),(1086,1092),(1087,1093),(1088,1095),(1089,1096),(1090,1097),(1091,1098),(1092,1100),(1093,1101),(1094,1102),(1095,1103),(1097,1104),(1098,1106),(1099,1107),(1101,1109),(1102,1110),(1103,1111),(1104,1113),(1105,1115),(1107,1119),(1108,1120),(1110,1121),(1111,1122),(1113,1123),(1115,1124),(1117,1129),(1119,1130),(1120,1131),(1122,1132),(1123,1133),(1124,1134),(1125,1136),(1126,1137),(1127,1138),(1128,1139),(1129,1140),(1131,1141),(1132,1142),(1133,1143),(1134,1144),(1135,1146),(1136,1147),(1137,1149),(1138,1150),(1139,1151),(1140,1152),(1141,1153),(1142,1155),(1143,1156),(1144,1157),(1145,1158),(1146,1159),(1147,1160),(1148,1162),(1150,1164),(1151,1165),(1152,1167),(1153,1168),(1154,1169),(1155,1171),(1156,1172),(1158,1173),(1159,1174),(1160,1176),(1161,1177),(1162,1178),(1163,1179),(1164,1180),(1165,1181),(1166,1182),(1167,1183),(1168,1184),(1169,1185),(1170,1187),(1171,1188),(1172,1189),(1173,1190),(1174,1192),(1176,1193),(1177,1194),(1178,1195),(1179,1196),(1180,1197),(1181,1198),(1182,1200),(1183,1201),(1184,1202),(1185,1204),(1188,1206),(1189,1207),(1190,1208),(1191,1209),(1192,1212),(1193,1213),(1194,1214),(1195,1215),(1198,1216),(1199,1217),(1200,1219),(1201,1220),(1202,1221),(1203,1223),(1204,1224),(1205,1225),(1206,1227),(1207,1228),(1208,1230),(1209,1231),(1210,1232),(1211,1233),(1212,1234),(1213,1235),(1214,1236),(1215,1237),(1216,1238),(1217,1239),(1218,1240),(1219,1242),(1220,1243),(1221,1244),(1222,1246),(1223,1247),(1224,1248),(1225,1249),(1226,1250),(1227,1251),(1228,1252),(1229,1253),(1230,1255),(1231,1257),(1232,1258),(1233,1260),(1234,1261),(1235,1262),(1236,1264),(1237,1265),(1239,1268),(1241,1269),(1242,1270),(1244,1271),(1245,1272),(1246,1273),(1247,1275),(1248,1276),(1249,1277),(1250,1278),(1251,1279),(1253,1280),(1254,1282),(1257,1283),(1260,1284),(1265,1285),(1267,1288),(1269,1289),(1270,1290),(1271,1291),(1272,1292),(1273,1293),(1275,1294),(1276,1295),(1277,1296),(1278,1297),(1279,1298),(1280,1299),(1282,1300),(1283,1301),(1284,1302),(1287,1303),(1289,1305),(1290,1306),(1291,1307),(1292,1308),(1293,1310),(1294,1311),(1295,1312),(1296,1313),(1297,1314),(1299,1316),(1300,1319),(1302,1321),(1303,1324),(1304,1325),(1306,1328),(1308,1329),(1309,1330),(1310,1331),(1311,1332),(1312,1333),(1314,1334),(1315,1335),(1316,1336),(1317,1337),(1318,1338),(1319,1339),(1321,1340),(1322,1341),(1323,1342),(1325,1344),(1326,1346),(1328,1348),(1329,1351),(1330,1352),(1332,1355),(1334,1356),(1335,1357),(1336,1358),(1337,1359),(1338,1360),(1340,1361),(1341,1362),(1342,1363),(1343,1364),(1344,1365),(1345,1366),(1347,1367),(1350,1368),(1351,1369),(1352,1370),(1353,1371),(1354,1372),(1356,1373),(1359,1374),(1361,1376),(1362,1379),(1363,1380),(1365,1383),(1367,1384),(1368,1385),(1369,1386),(1370,1387),(1371,1388),(1373,1389),(1374,1390),(1375,1391),(1376,1392),(1379,1393),(1382,1394),(1385,1395),(1389,1396),(1390,1397),(1391,1398),(1392,1399),(1393,1400),(1395,1401),(1397,1402),(1400,1403),(1402,1405),(1404,1406),(1406,1407),(1409,1408),(1410,1410),(1411,1412),(1412,1413),(1414,1416),(1416,1417),(1417,1418),(1418,1419),(1419,1420),(1420,1421),(1422,1422),(1423,1423),(1424,1424),(1425,1425),(1426,1426),(1427,1427),(1428,1428),(1429,1429),(1430,1430),(1431,1431),(1432,1432),(1433,1433),(1435,1435),(1436,1438),(1437,1439),(1439,1442),(1441,1443),(1442,1444),(1443,1445),(1444,1446),(1445,1447),(1447,1448),(1448,1449),(1449,1450),(1450,1451),(1451,1452),(1452,1453),(1453,1454),(1455,1456),(1456,1459),(1457,1460),(1459,1463),(1461,1464),(1462,1465),(1463,1466),(1464,1467),(1465,1468),(1467,1469),(1468,1470),(1469,1471),(1470,1472),(1471,1473),(1473,1475),(1474,1478),(1475,1479),(1477,1482),(1479,1483),(1480,1484),(1481,1485),(1482,1486),(1483,1487),(1485,1488),(1486,1489),(1487,1490),(1488,1491),(1489,1492),(1490,1493),(1491,1494),(1493,1496),(1494,1499),(1495,1500),(1497,1503),(1499,1504),(1500,1505),(1501,1506),(1502,1507),(1503,1508),(1505,1509),(1506,1510),(1507,1511),(1508,1512),(1509,1513),(1510,1514),(1512,1515),(1513,1516),(1514,1517),(1515,1518),(1517,1520),(1518,1523),(1519,1524),(1521,1527),(1523,1528),(1524,1529),(1525,1530),(1526,1531),(1527,1532),(1529,1533),(1530,1534),(1531,1535),(1532,1536),(1533,1537),(1534,1538),(1536,1539),(1537,1540),(1538,1541),(1539,1542),(1541,1544),(1542,1547),(1543,1548),(1545,1551),(1547,1552),(1548,1553),(1549,1554),(1551,1555),(1552,1556),(1553,1557),(1554,1558),(1555,1559),(1557,1560),(1558,1561),(1559,1562),(1560,1563),(1562,1564),(1563,1565),(1564,1566),(1565,1567),(1566,1569),(1567,1570),(1569,1571),(1570,1572),(1571,1573),(1572,1574),(1573,1575),(1574,1577),(1575,1578),(1577,1581),(1579,1582),(1580,1583),(1581,1584),(1582,1586),(1584,1589),(1586,1590),(1587,1591),(1588,1592),(1589,1593),(1590,1594),(1591,1595),(1592,1596),(1593,1597),(1594,1598),(1595,1599),(1596,1600),(1597,1601),(1598,1602),(1599,1603),(1600,1604),(1601,1605),(1602,1606),(1603,1609),(1604,1611),(1605,1612),(1606,1613),(1607,1614),(1608,1615),(1609,1616),(1611,1617),(1612,1618),(1613,1620),(1614,1621),(1615,1622),(1616,1623),(1617,1624),(1620,1625),(1621,1626),(1622,1627),(1624,1628),(1625,1629),(1626,1631),(1627,1632),(1628,1633),(1629,1634),(1630,1635),(1631,1636),(1633,1637),(1634,1638),(1635,1641),(1636,1642),(1637,1643),(1639,1644),(1640,1645),(1641,1647),(1642,1649),(1643,1650),(1644,1651),(1645,1652),(1646,1653),(1648,1654),(1649,1655),(1650,1656),(1652,1658),(1653,1659),(1656,1661),(1657,1663),(1658,1664),(1660,1668),(1662,1669),(1663,1670),(1664,1671),(1665,1672),(1666,1673),(1667,1674),(1668,1675),(1669,1676),(1670,1677),(1671,1678),(1674,1680),(1675,1681),(1678,1683),(1679,1684),(1680,1685),(1681,1686),(1683,1687),(1684,1689),(1685,1690),(1686,1691),(1689,1692),(1691,1694),(1692,1695),(1693,1697),(1694,1699),(1695,1700),(1696,1701),(1699,1702),(1701,1703),(1702,1704),(1703,1705),(1706,1706),(1707,1707),(1708,1708),(1711,1709),(1712,1710),(1713,1711),(1714,1714),(1715,1716),(1718,1717),(1719,1718),(1720,1720),(1721,1721),(1722,1722),(1723,1723),(1724,1724),(1725,1726),(1729,1727),(1733,1728),(1734,1729),(1735,1730),(1736,1731),(1737,1732),(1738,1733),(1739,1734),(1740,1735),(1741,1736),(1742,1737),(1743,1741),(1747,1742),(1748,1743),(1749,1744),(1750,1745),(1752,1748),(1754,1749),(1755,1750),(1756,1751),(1757,1752),(1758,1753),(1759,1754),(1760,1755),(1761,1756),(1762,1757),(1763,1758),(1764,1759),(1765,1760),(1766,1762),(1767,1763),(1768,1764),(1769,1765),(1770,1766),(1771,1767),(1772,1768),(1773,1769),(1774,1770),(1775,1771),(1776,1772),(1777,1774),(1778,1775),(1779,1776),(1780,1777),(1781,1778),(1782,1779),(1784,1780),(1785,1781),(1786,1782),(1787,1783),(1788,1784),(1789,1786),(1790,1787),(1791,1788),(1792,1789),(1793,1790),(1794,1791),(1795,1792),(1796,1793),(1797,1794),(1798,1795),(1801,1797),(1802,1800),(1803,1801),(1804,1802),(1805,1803),(1806,1804),(1807,1806),(1808,1807),(1810,1808),(1811,1809),(1812,1810),(1813,1811),(1814,1812),(1815,1813),(1816,1814),(1818,1816),(1819,1817),(1820,1818),(1821,1819),(1822,1820),(1823,1821),(1824,1822),(1826,1824),(1827,1825),(1828,1826),(1829,1827),(1830,1828),(1831,1829),(1832,1830),(1833,1831),(1836,1833),(1837,1834),(1840,1836),(1841,1837),(1842,1838),(1843,1839),(1845,1840),(1846,1842),(1850,1843),(1852,1844),(1853,1846),(1854,1847),(1855,1848),(1857,1849),(1858,1850),(1859,1851),(1860,1852),(1861,1853),(1862,1854),(1863,1855),(1864,1858),(1865,1860),(1866,1861),(1867,1863),(1869,1864),(1870,1865),(1871,1866),(1873,1870),(1874,1871),(1875,1872),(1876,1873),(1877,1874),(1878,1876),(1879,1877),(1880,1878),(1881,1879),(1882,1880),(1883,1881),(1884,1882),(1885,1883),(1886,1884),(1887,1885),(1888,1886),(1889,1888),(1890,1889),(1891,1890),(1893,1891),(1894,1894),(1895,1895),(1896,1896),(1897,1897),(1899,1898),(1900,1900),(1901,1901),(1902,1902),(1903,1903),(1904,1904),(1905,1906),(1906,1908),(1907,1909),(1908,1910),(1909,1911),(1910,1912),(1911,1914),(1912,1917),(1913,1918),(1914,1919),(1915,1920),(1916,1921),(1917,1922),(1919,1923),(1920,1925),(1921,1926),(1922,1927),(1923,1928),(1926,1929),(1927,1930),(1929,1931),(1930,1932),(1931,1934),(1932,1935),(1933,1937),(1934,1938),(1935,1939),(1936,1940),(1937,1941),(1939,1942),(1941,1943),(1942,1944),(1944,1945),(1945,1946),(1946,1947),(1947,1949),(1948,1950),(1949,1951),(1950,1952),(1951,1953),(1952,1954),(1953,1955),(1954,1956),(1955,1958),(1956,1959),(1957,1960),(1958,1961),(1959,1962),(1960,1963),(1962,1964),(1963,1965),(1964,1966),(1965,1968),(1966,1969),(1967,1971),(1968,1972),(1972,1973),(1975,1974),(1977,1975),(1979,1976),(1983,1977),(1985,1978),(1986,1979),(1987,1980),(1988,1981),(1992,1982),(1995,1983),(1997,1984),(1999,1985),(2000,1986),(2001,1990),(2003,1993),(2004,1994),(2006,1995),(2008,1996),(2010,1997),(2012,2000),(2013,2001),(2015,2002),(2017,2003),(2019,2004),(2021,2005),(2023,2008),(2025,2009),(2026,2010),(2031,2011),(2032,2013),(2033,2014),(2034,2015),(2035,2016),(2036,2017),(2037,2018),(2038,2019),(2039,2020),(2040,2022),(2041,2023),(2044,2024),(2045,2025),(2046,2026),(2047,2027),(2049,2029),(2050,2030),(2051,2031),(2052,2032),(2054,2036),(2056,2037),(2057,2038),(2058,2039),(2059,2040),(2060,2041),(2061,2042),(2063,2045),(2065,2046),(2066,2047),(2069,2048),(2075,2051),(2076,2052),(2078,2053),(2080,2056),(2081,2057),(2083,2058),(2085,2061),(2086,2062),(2088,2063),(2090,2066),(2091,2067),(2092,2068),(2093,2069),(2095,2071),(2097,2075),(2098,2076),(2100,2079),(2102,2080),(2103,2081),(2104,2082),(2105,2083),(2106,2084),(2108,2086),(2109,2088),(2110,2090),(2111,2091),(2112,2092),(2113,2093),(2114,2094),(2115,2095),(2116,2096),(2117,2097),(2118,2098),(2119,2099),(2120,2100),(2121,2102),(2123,2104),(2124,2106),(2125,2108),(2126,2109),(2127,2110),(2128,2111),(2129,2112),(2131,2113),(2133,2114),(2134,2116),(2135,2117),(2136,2118),(2137,2119),(2138,2120),(2139,2121),(2140,2122),(2141,2123),(2142,2124),(2143,2126),(2144,2127),(2145,2129),(2146,2130),(2147,2131),(2148,2133),(2149,2134),(2150,2135),(2151,2137),(2152,2138),(2154,2139),(2155,2141),(2156,2142),(2157,2143),(2158,2144),(2160,2145),(2161,2147),(2163,2148),(2164,2150),(2165,2153),(2166,2156),(2167,2157),(2168,2158),(2169,2159),(2170,2160),(2171,2161),(2172,2162),(2173,2163),(2174,2164),(2175,2165),(2177,2166),(2178,2168),(2179,2169),(2180,2170),(2181,2171),(2182,2172),(2183,2173),(2184,2174),(2186,2175),(2188,2178),(2189,2179),(2190,2180),(2192,2181),(2193,2182),(2195,2183),(2196,2186),(2197,2187),(2198,2188),(2199,2189),(2200,2190),(2201,2191),(2202,2192),(2205,2193),(2208,2194),(2209,2195),(2212,2196),(2213,2198),(2214,2199),(2215,2200),(2216,2201),(2217,2203),(2218,2204),(2219,2205),(2220,2206),(2221,2207),(2222,2208),(2225,2209),(2229,2210),(2232,2211),(2234,2212),(2236,2214),(2237,2216),(2238,2217),(2239,2221),(2240,2222),(2241,2223),(2242,2224),(2243,2225),(2244,2226),(2246,2228),(2247,2229),(2248,2231),(2250,2232),(2252,2233),(2253,2234),(2254,2235),(2255,2236),(2256,2237),(2257,2241),(2258,2242),(2259,2243),(2260,2244),(2261,2245),(2262,2246),(2263,2247),(2264,2248),(2266,2250),(2267,2251),(2268,2253),(2269,2255),(2271,2256),(2272,2257),(2273,2261),(2274,2262),(2275,2263),(2276,2264),(2277,2265),(2278,2266),(2280,2267),(2283,2268),(2284,2269),(2285,2270),(2286,2272),(2287,2273),(2288,2274),(2289,2275),(2290,2276),(2291,2277),(2292,2278),(2293,2279),(2294,2280),(2295,2281),(2298,2282),(2301,2284),(2303,2285),(2304,2286),(2305,2287),(2306,2290),(2309,2291),(2310,2292),(2311,2293),(2312,2296),(2313,2297),(2314,2298),(2315,2299),(2316,2300),(2317,2301),(2318,2302),(2319,2303),(2320,2305),(2321,2306),(2322,2307),(2323,2308),(2324,2309),(2325,2310),(2326,2311),(2327,2312),(2328,2313),(2329,2314),(2330,2315),(2331,2318),(2332,2319),(2333,2320),(2334,2324),(2335,2325),(2337,2326),(2341,2327),(2345,2328),(2349,2329),(2353,2330),(2357,2331),(2361,2332),(2362,2333),(2364,2334),(2368,2335),(2372,2336),(2376,2337),(2380,2338),(2384,2339),(2388,2340),(2392,2341),(2396,2342),(2400,2343),(2404,2344),(2408,2345),(2412,2346),(2416,2347),(2420,2349),(2421,2350),(2422,2351),(2424,2355),(2425,2356),(2426,2357),(2427,2358),(2428,2359),(2429,2360),(2430,2361),(2431,2362),(2432,2363),(2433,2365),(2435,2371),(2436,2372),(2437,2373),(2438,2374),(2440,2375),(2441,2377),(2443,2380),(2445,2381),(2446,2382),(2447,2383),(2448,2384),(2449,2385),(2450,2387),(2451,2388),(2452,2389),(2453,2390),(2454,2391),(2455,2393),(2456,2394),(2457,2395),(2458,2396),(2460,2399),(2461,2400),(2463,2401),(2465,2402),(2467,2403),(2469,2406),(2470,2407),(2472,2408),(2474,2409),(2476,2412),(2477,2413),(2479,2416),(2480,2417),(2482,2418),(2484,2419),(2486,2422),(2487,2423),(2489,2424),(2491,2425),(2493,2426),(2495,2427),(2497,2428),(2499,2431),(2500,2432),(2501,2433),(2503,2434),(2505,2435),(2507,2436),(2509,2437),(2511,2440),(2512,2441),(2514,2445),(2515,2446),(2517,2447),(2519,2451),(2520,2452),(2521,2453),(2522,2454),(2524,2455),(2525,2456),(2526,2457),(2527,2458),(2528,2459),(2529,2460),(2530,2461),(2532,2462),(2534,2463),(2535,2465),(2536,2466),(2537,2467),(2538,2468),(2539,2469),(2540,2470),(2541,2471),(2543,2472),(2545,2474),(2547,2477),(2548,2478),(2550,2479),(2551,2480),(2552,2481),(2553,2482),(2554,2483),(2555,2484),(2557,2485),(2558,2487),(2560,2488),(2562,2489),(2564,2493),(2565,2494),(2567,2497),(2568,2498),(2570,2501),(2571,2502),(2573,2503),(2574,2504),(2576,2505),(2578,2508),(2579,2509),(2580,2510),(2581,2511),(2583,2512),(2585,2513),(2586,2515),(2588,2516),(2590,2519),(2591,2520),(2593,2521),(2594,2522),(2595,2523),(2597,2524),(2599,2525),(2600,2527),(2602,2528),(2603,2529),(2605,2532),(2606,2533),(2608,2534),(2610,2535),(2612,2538),(2613,2539),(2615,2540),(2617,2541),(2619,2544),(2620,2545),(2622,2546),(2624,2547),(2626,2550),(2627,2551),(2629,2552),(2631,2555),(2632,2556),(2633,2557),(2635,2558),(2637,2559),(2639,2562),(2641,2563),(2642,2564),(2643,2565),(2644,2566),(2646,2568),(2647,2569),(2648,2570),(2650,2574),(2651,2575),(2652,2576),(2653,2577),(2654,2578),(2655,2579),(2656,2580),(2657,2581),(2658,2583),(2660,2587),(2661,2588),(2662,2589),(2663,2590),(2664,2591),(2665,2592),(2666,2593),(2667,2594),(2668,2596),(2670,2600),(2671,2601),(2676,2602),(2679,2603),(2681,2604),(2682,2605),(2683,2606),(2685,2608),(2686,2609),(2687,2610),(2689,2614),(2690,2615),(2693,2616),(2696,2617),(2697,2618),(2698,2619),(2699,2620),(2701,2622),(2702,2623),(2703,2624),(2705,2628),(2706,2629),(2711,2630),(2714,2631),(2716,2632),(2717,2633),(2718,2634),(2720,2636),(2721,2637),(2722,2638),(2724,2642),(2725,2643),(2728,2644),(2731,2645),(2732,2646),(2733,2647),(2734,2648),(2736,2650),(2737,2651),(2738,2652),(2740,2657),(2742,2658),(2743,2659),(2744,2660),(2745,2661),(2749,2662),(2750,2663),(2751,2664),(2757,2665),(2759,2667),(2760,2668),(2761,2669),(2762,2670),(2764,2673),(2765,2674),(2769,2675),(2770,2676),(2771,2677),(2774,2678),(2775,2679),(2776,2680),(2781,2681),(2785,2682),(2787,2684),(2788,2685),(2789,2686),(2790,2687),(2791,2688),(2792,2689),(2793,2690),(2794,2691),(2795,2692),(2797,2697),(2798,2698),(2799,2699),(2800,2700),(2801,2701),(2804,2702),(2805,2703),(2811,2705),(2816,2706),(2817,2707),(2820,2710),(2821,2711),(2824,2712),(2825,2713),(2828,2714),(2829,2715),(2837,2717),(2838,2718),(2843,2719),(2844,2720),(2846,2721),(2848,2722),(2851,2728),(2853,2729),(2854,2730),(2855,2731),(2856,2733),(2857,2734),(2858,2735),(2859,2736),(2861,2739),(2863,2740),(2865,2741),(2866,2742),(2867,2743),(2868,2744),(2870,2745),(2872,2746),(2874,2750),(2876,2751),(2877,2752),(2878,2753),(2879,2755),(2880,2756),(2882,2757),(2883,2758),(2884,2759),(2885,2760),(2886,2761),(2887,2763),(2888,2764),(2889,2765),(2890,2766),(2895,2767),(2896,2769),(2897,2770),(2898,2771),(2899,2772),(2900,2773),(2901,2775),(2902,2776),(2904,2779),(2905,2780),(2906,2781),(2909,2782),(2910,2783),(2911,2785),(2912,2786),(2914,2787),(2915,2788),(2916,2789),(2917,2791),(2918,2792),(2919,2793),(2924,2794),(2925,2796),(2926,2797),(2928,2799),(2930,2804),(2932,2805),(2934,2806),(2935,2807),(2936,2808),(2937,2809),(2938,2810),(2941,2811),(2942,2812),(2944,2813),(2947,2814),(2951,2815),(2953,2816),(2958,2817),(2962,2818),(2963,2819),(2966,2820),(2967,2821),(2969,2822),(2972,2823),(2976,2824),(2978,2825),(2983,2826),(2987,2827),(2988,2828),(2991,2829),(2992,2830),(2994,2831),(2997,2832),(3001,2833),(3003,2834),(3008,2835),(3011,2836),(3016,2838),(3019,2839),(3020,2840),(3023,2841),(3027,2842),(3029,2843),(3034,2844),(3035,2846),(3036,2847),(3037,2848),(3038,2849),(3039,2850),(3040,2851),(3041,2852),(3042,2853),(3044,2854),(3045,2855),(3046,2856),(3048,2861),(3050,2862),(3052,2863),(3053,2864),(3054,2865),(3055,2866),(3056,2868),(3057,2869),(3058,2870),(3059,2873),(3060,2874),(3061,2875),(3062,2876),(3065,2877),(3066,2879),(3067,2880),(3068,2881),(3069,2882),(3072,2883),(3073,2887),(3074,2888),(3075,2889),(3079,2890),(3080,2891),(3081,2892),(3088,2894),(3090,2895),(3093,2896),(3095,2897),(3101,2898),(3103,2901),(3107,2903),(3108,2906),(3109,2907),(3110,2908),(3111,2909),(3112,2910),(3116,2911),(3117,2912),(3120,2913),(3124,2914),(3127,2916),(3131,2918),(3132,2919),(3133,2920),(3137,2921),(3138,2922),(3141,2923),(3145,2924),(3148,2926),(3152,2928),(3153,2929),(3154,2930),(3158,2931),(3159,2932),(3162,2933),(3166,2934),(3169,2936),(3173,2938),(3174,2939),(3180,2940),(3186,2941),(3192,2942),(3193,2943),(3194,2944),(3200,2945),(3201,2946),(3202,2947),(3203,2948),(3212,2949),(3213,2950),(3214,2951),(3218,2952),(3219,2953),(3223,2954),(3227,2955),(3230,2957),(3234,2959),(3235,2960),(3236,2961),(3245,2962),(3246,2963),(3247,2964),(3251,2965),(3252,2966),(3256,2967),(3260,2968),(3263,2970),(3267,2972),(3268,2973),(3272,2974),(3273,2975),(3278,2977),(3282,2979),(3283,2982),(3284,2983),(3285,2984),(3287,2985),(3288,2986),(3290,2989),(3291,2990),(3292,2991),(3293,2992),(3294,2993),(3295,2996),(3296,2997),(3297,2998),(3299,2999),(3304,3000),(3307,3001),(3308,3003),(3309,3004),(3312,3005),(3316,3006),(3318,3007),(3319,3008),(3320,3009),(3321,3010),(3322,3012),(3323,3013),(3324,3014),(3325,3015),(3326,3016),(3327,3017),(3328,3018),(3329,3019),(3331,3020),(3332,3021),(3333,3022),(3335,3025),(3337,3026),(3338,3027),(3339,3028),(3340,3029),(3341,3030),(3342,3031),(3343,3032),(3344,3033),(3345,3034),(3346,3035),(3347,3036),(3348,3037),(3349,3038),(3350,3039),(3351,3040),(3352,3042),(3354,3043),(3356,3044),(3358,3045),(3360,3046),(3362,3047),(3364,3048),(3365,3049),(3366,3050),(3367,3051),(3368,3052),(3369,3053),(3370,3054),(3371,3056),(3372,3058),(3374,3059),(3375,3060),(3376,3061),(3377,3062),(3378,3064),(3379,3065),(3380,3066),(3381,3067),(3382,3068),(3383,3069),(3384,3070),(3385,3071),(3386,3072),(3387,3073),(3388,3074),(3389,3075),(3390,3076),(3391,3077),(3392,3078),(3393,3079),(3394,3081),(3395,3083),(3397,3084),(3399,3085),(3401,3086),(3403,3089),(3405,3090),(3406,3091),(3407,3092),(3408,3093),(3409,3094),(3410,3095),(3412,3099),(3413,3100),(3414,3101),(3415,3102),(3419,3103),(3423,3104),(3429,3105),(3433,3108),(3434,3109),(3435,3110),(3436,3111),(3438,3112),(3440,3113),(3443,3114),(3445,3118),(3446,3119),(3447,3120),(3448,3121),(3450,3122),(3451,3124),(3453,3127),(3454,3128),(3455,3129),(3456,3130),(3458,3131),(3459,3133),(3461,3136),(3462,3137),(3463,3138),(3464,3139),(3466,3140),(3467,3142),(3469,3145),(3471,3146),(3473,3147),(3474,3148),(3475,3149),(3476,3151),(3478,3154),(3482,3155),(3483,3156),(3484,3157),(3485,3158),(3486,3159),(3487,3160),(3488,3161),(3489,3162),(3492,3163),(3495,3164),(3496,3165),(3497,3166),(3498,3167),(3499,3168),(3500,3169),(3501,3171),(3502,3172),(3506,3175),(3510,3176),(3511,3177),(3512,3178),(3513,3179),(3514,3180),(3515,3181),(3516,3182),(3517,3183),(3520,3184),(3523,3185),(3524,3186),(3525,3187),(3526,3188),(3527,3189),(3528,3190),(3529,3192),(3530,3193),(3534,3196),(3536,3197),(3537,3198),(3538,3199),(3539,3201),(3541,3204),(3542,3205),(3543,3206),(3547,3209),(3550,3210),(3553,3211),(3556,3212),(3558,3213),(3561,3214),(3567,3217),(3568,3218),(3569,3219),(3573,3222),(3574,3223),(3575,3224),(3579,3227),(3580,3228),(3581,3229),(3582,3230),(3584,3231),(3586,3232),(3589,3233),(3591,3236),(3593,3237),(3594,3238),(3595,3239),(3596,3240),(3598,3241),(3600,3242),(3602,3243),(3604,3244),(3606,3246),(3607,3247),(3608,3248),(3609,3249),(3610,3250),(3611,3251),(3612,3252),(3613,3253),(3614,3254),(3615,3255),(3616,3256),(3617,3257),(3618,3259),(3619,3260),(3620,3261),(3621,3262),(3622,3263),(3623,3264),(3624,3265),(3625,3266),(3626,3267),(3627,3268),(3629,3270),(3630,3271),(3631,3272),(3632,3274),(3634,3277),(3635,3278),(3637,3281),(3638,3282),(3639,3283),(3640,3284),(3642,3285),(3643,3287),(3645,3290),(3646,3291),(3648,3292),(3649,3293),(3651,3294),(3653,3297),(3654,3298),(3655,3299),(3656,3300),(3657,3301),(3659,3303),(3660,3304),(3662,3305),(3663,3306),(3665,3307),(3667,3310),(3668,3311),(3669,3312),(3671,3313),(3672,3314),(3674,3315),(3676,3318),(3678,3319),(3679,3320),(3680,3321),(3681,3322),(3682,3323),(3683,3324),(3684,3325),(3685,3326),(3686,3327),(3687,3328),(3688,3329),(3689,3330),(3690,3332),(3691,3333),(3692,3334),(3693,3335),(3694,3336),(3695,3337),(3696,3339),(3697,3340),(3698,3341),(3699,3342),(3700,3343),(3701,3344),(3702,3345),(3704,3348),(3705,3349),(3706,3350),(3707,3351),(3708,3353),(3709,3354),(3711,3355),(3712,3356),(3713,3357),(3715,3359),(3716,3361),(3718,3364),(3720,3365),(3721,3366),(3722,3367),(3723,3368),(3726,3369),(3727,3370),(3728,3371),(3729,3372),(3730,3373),(3731,3374),(3732,3375),(3733,3376),(3734,3377),(3735,3378),(3736,3379),(3737,3380),(3738,3381),(3739,3382),(3740,3383),(3741,3384),(3742,3385),(3743,3386),(3744,3387),(3745,3389),(3746,3390),(3747,3391),(3748,3392),(3749,3393),(3750,3395),(3751,3396),(3753,3397),(3754,3398),(3755,3399),(3756,3401),(3757,3402),(3759,3403),(3760,3404),(3761,3405),(3762,3407),(3763,3408),(3765,3409),(3766,3410),(3767,3411),(3768,3413),(3769,3414),(3771,3415),(3772,3416),(3773,3417),(3774,3419),(3775,3420),(3777,3421),(3780,3422),(3781,3423),(3782,3424),(3783,3425),(3785,3426),(3786,3427),(3788,3428),(3790,3429),(3791,3432),(3792,3434),(3793,3435),(3794,3436),(3795,3437),(3796,3438),(3797,3439),(3798,3440),(3799,3441),(3800,3442),(3801,3444),(3802,3445),(3803,3448),(3804,3449),(3805,3450),(3806,3452),(3807,3453),(3808,3454),(3809,3456),(3810,3457),(3811,3458),(3812,3459),(3813,3460),(3814,3461),(3815,3462),(3816,3463),(3817,3465),(3818,3466),(3819,3467),(3820,3468),(3821,3469),(3822,3471),(3824,3474),(3825,3475),(3826,3476),(3827,3477),(3828,3478),(3829,3479),(3832,3480),(3833,3482),(3834,3483),(3835,3484),(3836,3485),(3837,3486),(3839,3488),(3841,3492),(3842,3493),(3843,3494),(3844,3496),(3845,3497),(3846,3499),(3848,3502),(3849,3503),(3850,3504),(3851,3505),(3853,3506),(3854,3508),(3856,3512),(3857,3513),(3858,3514),(3861,3515),(3863,3516),(3864,3517),(3865,3518),(3867,3519),(3869,3521),(3871,3522),(3873,3526),(3874,3527),(3876,3528),(3877,3529),(3878,3530),(3879,3533),(3881,3536),(3882,3537),(3883,3538),(3884,3539),(3886,3540),(3887,3542),(3889,3548),(3891,3549),(3892,3550),(3893,3551),(3894,3552),(3895,3553),(3896,3554),(3897,3555),(3898,3556),(3899,3557),(3900,3558),(3901,3559),(3902,3560),(3903,3561),(3904,3562),(3905,3563),(3906,3565),(3907,3566),(3908,3567),(3909,3568),(3910,3569),(3911,3570),(3912,3571),(3913,3572),(3914,3573),(3915,3574),(3916,3575),(3917,3576),(3918,3577),(3919,3578),(3920,3579),(3921,3580),(3922,3581),(3923,3583),(3924,3584),(3925,3585),(3926,3586),(3927,3587),(3928,3589),(3929,3590),(3930,3591),(3931,3592),(3932,3593),(3933,3595),(3934,3596),(3935,3597),(3936,3598),(3937,3599),(3938,3600),(3939,3601),(3940,3602),(3941,3603),(3942,3604),(3944,3605),(3946,3607),(3947,3608),(3949,3610),(3950,3611),(3951,3612),(3952,3613),(3954,3614),(3955,3615),(3957,3616),(3959,3617),(3960,3620),(3961,3622),(3962,3623),(3963,3624),(3964,3625),(3965,3626),(3966,3627),(3968,3628),(3969,3630),(3970,3631),(3971,3632),(3972,3633),(3977,3635),(3978,3638),(3979,3639),(3980,3640),(3981,3641),(3983,3642),(3984,3643),(3985,3644),(3986,3645),(3987,3646),(3988,3647),(3989,3648),(3990,3649),(3991,3650),(3992,3651),(3993,3652),(3994,3653),(3995,3654),(3996,3656),(3997,3657),(3998,3658),(4000,3659),(4002,3660),(4008,3661),(4009,3662),(4012,3664),(4015,3667),(4017,3669),(4019,3670),(4020,3671),(4022,3672),(4024,3673),(4026,3674),(4029,3675),(4032,3676),(4034,3680),(4035,3681),(4036,3682),(4037,3683),(4038,3684),(4039,3685),(4040,3686),(4041,3687),(4042,3688),(4043,3689),(4044,3690),(4045,3691),(4046,3692),(4047,3693),(4048,3695),(4049,3696),(4050,3697),(4052,3698),(4054,3699),(4060,3700),(4061,3701),(4063,3703),(4064,3705),(4065,3706),(4068,3707),(4069,3708),(4070,3709),(4071,3710),(4072,3712),(4073,3713),(4074,3714),(4075,3715),(4076,3717),(4077,3718),(4078,3719),(4079,3720),(4080,3721),(4081,3722),(4082,3723),(4083,3724),(4084,3725),(4085,3726),(4089,3727),(4090,3728),(4091,3729),(4093,3731),(4095,3732),(4097,3736),(4098,3737),(4099,3738),(4100,3740),(4101,3741),(4102,3744),(4103,3745),(4104,3746),(4105,3747),(4106,3748),(4107,3749),(4108,3751),(4109,3753),(4110,3754),(4111,3755),(4112,3756),(4113,3758),(4114,3760),(4115,3762),(4116,3763),(4119,3764),(4123,3765),(4130,3768),(4131,3769),(4132,3770),(4133,3771),(4134,3772),(4136,3773),(4137,3775),(4139,3778),(4141,3779),(4142,3780),(4143,3781),(4144,3782),(4145,3783),(4146,3784),(4147,3785),(4148,3786),(4149,3787),(4150,3788),(4151,3789),(4152,3790),(4153,3791),(4155,3793),(4156,3794),(4157,3795),(4158,3796),(4159,3798),(4160,3799),(4161,3801),(4162,3803),(4163,3804),(4164,3805),(4165,3806),(4166,3807),(4167,3808),(4168,3809),(4169,3810),(4170,3811),(4171,3812),(4172,3813),(4173,3814),(4174,3815),(4175,3816),(4176,3817),(4177,3818),(4178,3819),(4179,3820),(4180,3821),(4181,3822),(4182,3823),(4183,3824),(4184,3825),(4185,3826),(4186,3827),(4187,3828),(4188,3829),(4189,3830),(4190,3831),(4191,3832),(4196,3835),(4197,3836),(4200,3837),(4201,3838),(4202,3839),(4203,3840),(4204,3841),(4205,3842),(4206,3843),(4207,3844),(4208,3845),(4209,3846),(4210,3847),(4211,3848),(4212,3849),(4213,3850),(4214,3851),(4215,3852),(4216,3853),(4217,3854),(4218,3855),(4219,3856),(4220,3857),(4222,3860),(4223,3861),(4225,3862),(4227,3863),(4229,3864),(4231,3865),(4233,3866),(4235,3867),(4236,3868),(4238,3869),(4240,3872),(4241,3873),(4242,3874),(4244,3875),(4246,3878),(4247,3879),(4248,3880),(4249,3881),(4250,3882),(4252,3884),(4253,3885),(4255,3886),(4256,3887),(4258,3888),(4260,3891),(4261,3892),(4263,3893),(4265,3894),(4267,3895),(4269,3896),(4271,3897),(4273,3898),(4275,3899),(4277,3900),(4279,3901),(4281,3902),(4283,3903),(4285,3904),(4287,3905),(4289,3906),(4291,3907),(4293,3914),(4295,3915),(4296,3916),(4297,3917),(4300,3918),(4301,3919),(4302,3920),(4303,3921),(4306,3922),(4307,3923),(4308,3924),(4309,3925),(4310,3926),(4311,3927),(4312,3928),(4314,3929),(4315,3930),(4319,3932),(4322,3934),(4323,3935),(4324,3936),(4325,3938),(4326,3939),(4327,3940),(4328,3941),(4329,3942),(4330,3943),(4331,3944),(4334,3945),(4337,3946),(4338,3947),(4339,3948),(4340,3949),(4341,3950),(4342,3951),(4343,3953),(4344,3954),(4345,3955),(4346,3956),(4347,3957),(4348,3958),(4349,3959),(4350,3960),(4351,3961),(4352,3962),(4353,3963),(4354,3964),(4355,3965),(4356,3966),(4357,3969),(4358,3970),(4359,3972),(4360,3973),(4361,3974),(4362,3975),(4364,3976),(4367,3977),(4369,3978),(4370,3979),(4371,3980),(4372,3981),(4373,3982),(4374,3983),(4375,3984),(4376,3985),(4377,3986),(4378,3987),(4379,3988),(4380,3989),(4381,3990),(4382,3991),(4383,3992),(4384,3993),(4386,3994),(4387,3995),(4389,3997),(4390,3998),(4391,3999),(4392,4000),(4393,4002),(4394,4003),(4395,4004),(4396,4005),(4397,4006),(4398,4007),(4401,4008),(4406,4009),(4409,4010),(4410,4011),(4411,4012),(4412,4014),(4413,4015),(4414,4016),(4416,4017),(4419,4018),(4421,4019),(4422,4020),(4423,4021),(4424,4022),(4425,4023),(4426,4025),(4427,4026),(4428,4027),(4429,4030),(4430,4031),(4431,4032),(4432,4033),(4433,4034),(4434,4035),(4435,4036),(4436,4037),(4437,4038),(4438,4039),(4439,4040),(4440,4041),(4441,4042),(4442,4043),(4443,4044),(4444,4045),(4445,4046),(4446,4047),(4447,4049),(4448,4050),(4449,4051),(4450,4052),(4451,4053),(4452,4054),(4453,4055),(4454,4056),(4455,4057),(4456,4058),(4457,4059),(4458,4060),(4459,4061),(4460,4062),(4462,4063),(4464,4064),(4467,4065),(4469,4066),(4470,4067),(4471,4068),(4474,4069),(4475,4072),(4476,4073),(4477,4074),(4478,4075),(4479,4077),(4480,4078),(4481,4079),(4482,4080),(4483,4081),(4484,4082),(4485,4083),(4486,4084),(4487,4085),(4488,4086),(4489,4087),(4490,4088),(4491,4089),(4492,4090),(4493,4091),(4496,4092),(4497,4095),(4498,4096),(4499,4097),(4500,4098),(4501,4099),(4502,4100),(4503,4101),(4504,4103),(4505,4104),(4506,4105),(4507,4106),(4508,4107),(4509,4109),(4510,4110),(4511,4111),(4512,4113),(4513,4114),(4514,4115),(4515,4116),(4516,4117),(4517,4119),(4519,4121),(4520,4122),(4521,4123),(4522,4124),(4523,4125),(4524,4126),(4525,4127),(4526,4128),(4527,4129),(4528,4130),(4529,4131),(4530,4132),(4531,4133),(4535,4134),(4538,4135),(4539,4136),(4540,4137),(4541,4138),(4542,4139),(4543,4142),(4544,4143),(4545,4144),(4546,4145),(4547,4146),(4548,4147),(4549,4148),(4550,4149),(4551,4150),(4552,4151),(4553,4152),(4554,4153),(4555,4154),(4556,4155),(4557,4156),(4558,4157),(4559,4158),(4560,4159),(4562,4160),(4563,4162),(4564,4163),(4565,4164),(4566,4165),(4567,4166),(4568,4167),(4569,4168),(4570,4169),(4571,4170),(4572,4172),(4573,4173),(4574,4174),(4575,4175),(4576,4176),(4577,4177),(4579,4178),(4581,4179),(4582,4181),(4583,4182),(4585,4183),(4587,4184),(4589,4186),(4590,4187),(4591,4188),(4592,4189),(4593,4190),(4594,4191),(4595,4192),(4596,4193),(4597,4194),(4598,4195),(4599,4196),(4600,4197),(4601,4198),(4602,4199),(4603,4201),(4604,4202),(4605,4203),(4606,4204),(4607,4205),(4608,4206),(4609,4207),(4610,4208),(4611,4209),(4612,4210),(4613,4211),(4614,4212),(4615,4213),(4616,4214),(4621,4215),(4622,4216),(4623,4217),(4624,4218),(4625,4219),(4626,4220),(4628,4222),(4629,4223),(4630,4224),(4631,4225),(4632,4226),(4633,4227),(4634,4228),(4635,4229),(4636,4230),(4637,4231),(4638,4232),(4639,4234),(4640,4235),(4641,4236),(4642,4237),(4643,4238),(4646,4239),(4647,4240),(4651,4242),(4654,4244),(4655,4245),(4656,4249),(4659,4250),(4662,4251),(4663,4252),(4664,4253),(4665,4254),(4666,4255),(4667,4256),(4668,4257),(4669,4258),(4670,4259),(4671,4260),(4672,4261),(4673,4262),(4674,4263),(4675,4264),(4678,4265),(4679,4266),(4680,4267),(4681,4268),(4682,4269),(4685,4270),(4688,4272),(4689,4273),(4690,4274),(4691,4275),(4692,4276),(4693,4277),(4694,4278),(4695,4279),(4696,4280),(4701,4281),(4702,4284),(4703,4285),(4704,4286),(4705,4287),(4706,4288),(4707,4289),(4708,4290),(4709,4291),(4714,4292),(4715,4294),(4716,4295),(4717,4296),(4718,4297),(4719,4299),(4721,4300),(4722,4301),(4723,4302),(4724,4303),(4725,4304),(4726,4305),(4727,4306),(4729,4307),(4731,4308),(4732,4309),(4733,4310),(4734,4311),(4735,4312),(4736,4315),(4737,4316),(4738,4317),(4739,4318),(4740,4319),(4741,4320),(4742,4321),(4743,4322),(4744,4323),(4747,4325),(4748,4327),(4749,4328),(4750,4329),(4751,4330),(4754,4331),(4755,4332),(4756,4334),(4757,4335),(4760,4336),(4761,4338),(4762,4339),(4763,4340),(4764,4341),(4765,4342),(4766,4343),(4767,4344),(4768,4345),(4770,4346),(4771,4347),(4772,4348),(4775,4349),(4776,4350),(4778,4352),(4781,4354),(4782,4355),(4783,4356),(4784,4357),(4785,4361),(4786,4362),(4787,4363),(4788,4364),(4789,4365),(4790,4366),(4791,4367),(4792,4368),(4793,4369),(4794,4370),(4795,4371),(4796,4372),(4799,4373),(4800,4374),(4801,4375),(4803,4376),(4804,4377),(4805,4378),(4807,4379),(4810,4380),(4811,4381),(4813,4382),(4814,4383),(4817,4384),(4818,4385),(4820,4386),(4821,4387),(4823,4388),(4824,4389),(4825,4390),(4829,4391),(4830,4392),(4831,4393),(4834,4394),(4835,4395),(4839,4396),(4841,4397),(4844,4398),(4846,4400),(4848,4401),(4849,4402),(4850,4403),(4851,4404),(4854,4405),(4855,4406),(4858,4407),(4859,4409),(4860,4410),(4861,4411),(4862,4412),(4863,4413),(4864,4414),(4865,4415),(4866,4416),(4868,4417),(4874,4418),(4875,4419),(4876,4423),(4877,4424),(4878,4425),(4879,4426),(4880,4427),(4881,4428),(4882,4429),(4883,4430),(4884,4431),(4885,4432),(4886,4433),(4887,4434),(4891,4435),(4892,4436),(4893,4438),(4894,4441),(4895,4442),(4896,4443),(4897,4444),(4898,4446),(4899,4447),(4900,4448),(4901,4449),(4902,4450),(4903,4451),(4904,4452),(4905,4453),(4906,4454),(4907,4456),(4908,4457),(4909,4458),(4910,4459),(4911,4460),(4912,4462),(4913,4463),(4914,4464),(4915,4465),(4916,4466),(4917,4467),(4918,4468),(4919,4469),(4920,4470),(4921,4471),(4922,4472),(4923,4473),(4924,4474),(4925,4475),(4927,4476),(4928,4477),(4930,4479),(4931,4480),(4932,4481),(4933,4482),(4934,4483),(4935,4484),(4936,4485),(4937,4486),(4938,4487),(4939,4489),(4941,4491),(4942,4492),(4943,4493),(4945,4494),(4946,4495),(4948,4498),(4949,4499),(4950,4500),(4951,4501),(4952,4503),(4953,4504),(4954,4506),(4955,4507),(4956,4508),(4957,4509),(4958,4510),(4959,4511),(4960,4512),(4962,4513),(4963,4514),(4964,4515),(4965,4519),(4966,4520),(4967,4521),(4968,4522),(4969,4523),(4970,4524),(4971,4525),(4972,4526),(4973,4527),(4974,4528),(4975,4529),(4976,4530),(4977,4531),(4978,4532),(4979,4533),(4982,4534),(4984,4535),(4985,4536),(4986,4537),(4987,4538),(4988,4539),(4989,4541),(4990,4543),(4991,4548),(4992,4549),(4993,4550),(4994,4551),(4995,4552),(4996,4553),(5000,4555),(5001,4557),(5002,4558),(5003,4559),(5004,4560),(5005,4561),(5006,4562),(5007,4563),(5009,4564),(5012,4565),(5013,4566),(5014,4567),(5015,4568),(5017,4569),(5018,4570),(5019,4571),(5022,4572),(5023,4573),(5025,4575),(5028,4577),(5029,4578),(5030,4579),(5031,4582),(5032,4583),(5033,4584),(5034,4585),(5035,4586),(5036,4587),(5038,4590),(5040,4591),(5041,4592),(5042,4593),(5043,4594),(5044,4595),(5045,4596),(5048,4597),(5052,4598),(5053,4599),(5054,4600),(5055,4601),(5056,4602),(5061,4603),(5062,4604),(5065,4605),(5067,4607),(5070,4608),(5077,4609),(5078,4610),(5079,4611),(5080,4612),(5081,4613),(5082,4614),(5084,4617),(5085,4618),(5086,4619),(5087,4620),(5088,4621),(5089,4622),(5090,4624),(5091,4625),(5092,4626),(5093,4627),(5094,4628),(5095,4629),(5097,4630),(5100,4631),(5102,4632),(5103,4633),(5104,4634),(5105,4635),(5106,4636),(5107,4638),(5108,4639),(5109,4640),(5110,4641),(5111,4642),(5112,4643),(5113,4644),(5118,4645),(5119,4646),(5120,4647),(5121,4648),(5122,4649),(5123,4650),(5125,4651),(5128,4652),(5129,4653),(5130,4654),(5131,4655),(5132,4656),(5133,4657),(5134,4658),(5135,4659),(5136,4660),(5138,4661),(5139,4662),(5140,4663),(5142,4665),(5143,4666),(5144,4668),(5145,4669),(5146,4670),(5147,4671),(5150,4672),(5153,4673),(5154,4674),(5155,4675),(5156,4677),(5157,4678),(5158,4679),(5160,4680),(5161,4681),(5162,4682),(5163,4683),(5164,4684),(5169,4685),(5170,4688),(5171,4689),(5172,4690),(5174,4691),(5176,4693),(5177,4694),(5178,4695),(5179,4696),(5181,4698),(5182,4700),(5183,4701),(5184,4702),(5185,4703),(5186,4704),(5188,4705),(5189,4706),(5193,4708),(5194,4710),(5195,4711),(5196,4712),(5197,4713),(5198,4714),(5200,4716),(5201,4717),(5205,4718),(5208,4719),(5211,4720),(5212,4721),(5213,4724),(5214,4725),(5216,4727),(5217,4728),(5218,4729),(5219,4732),(5220,4733),(5221,4734),(5222,4735),(5223,4736),(5224,4737),(5225,4738),(5226,4739),(5227,4740),(5228,4741),(5229,4742),(5230,4743),(5231,4744),(5232,4745),(5234,4746),(5235,4747),(5236,4748),(5237,4749),(5238,4750),(5240,4751),(5244,4752),(5247,4753),(5248,4754),(5249,4755),(5250,4757),(5251,4758),(5252,4759),(5253,4760),(5254,4761),(5258,4762),(5261,4763),(5262,4764),(5263,4765),(5264,4767),(5265,4768),(5266,4769),(5267,4770),(5268,4771),(5272,4772),(5275,4773),(5276,4775),(5277,4776),(5278,4777),(5279,4779),(5280,4780),(5281,4781),(5282,4782),(5283,4783),(5284,4784),(5285,4785),(5286,4786),(5288,4787),(5291,4788),(5292,4789),(5293,4790),(5294,4792),(5296,4793),(5297,4794),(5299,4795),(5302,4796),(5303,4797),(5310,4798),(5317,4799),(5318,4800),(5320,4801),(5325,4802),(5329,4804),(5330,4805),(5331,4806),(5332,4807),(5334,4808),(5339,4809),(5342,4811),(5343,4812),(5344,4813),(5345,4814),(5346,4815),(5347,4816),(5348,4817),(5349,4818),(5350,4819),(5351,4821),(5352,4822),(5353,4823),(5354,4824),(5355,4825),(5356,4826),(5357,4828),(5358,4829),(5359,4830),(5360,4831),(5361,4832),(5362,4833),(5363,4834),(5364,4835),(5365,4836),(5366,4837),(5367,4838),(5368,4839),(5369,4840),(5370,4841),(5371,4842),(5372,4843),(5373,4844),(5374,4845),(5377,4846),(5379,4847),(5380,4848),(5381,4850),(5382,4851),(5383,4852),(5384,4853),(5385,4854),(5386,4855),(5387,4856),(5388,4857),(5389,4858),(5390,4859),(5391,4860),(5392,4861),(5393,4862),(5394,4863),(5395,4864),(5396,4865),(5397,4866),(5398,4867),(5399,4868),(5400,4869),(5403,4870),(5404,4871),(5405,4873),(5406,4874),(5407,4875),(5408,4876),(5409,4877),(5410,4878),(5411,4879),(5412,4880),(5413,4881),(5416,4882),(5417,4883),(5418,4884),(5419,4885),(5420,4886),(5421,4887),(5422,4888),(5423,4889),(5425,4890),(5426,4891),(5427,4892),(5428,4894),(5429,4895),(5430,4896),(5431,4898),(5432,4899),(5433,4900),(5434,4901),(5435,4902),(5436,4904),(5437,4905),(5438,4906),(5439,4907),(5440,4908),(5441,4909),(5442,4910),(5443,4911),(5444,4914),(5445,4915),(5446,4916),(5447,4917),(5448,4918),(5449,4919),(5450,4920),(5451,4921),(5452,4922),(5455,4923),(5456,4926),(5459,4928),(5460,4929),(5461,4930),(5462,4932),(5463,4933),(5464,4934),(5465,4935),(5466,4936),(5467,4937),(5470,4938),(5471,4940),(5472,4941),(5473,4942),(5474,4943),(5475,4944),(5476,4945),(5477,4946),(5480,4947),(5481,4948),(5482,4949),(5483,4950),(5484,4951),(5485,4952),(5487,4953),(5490,4954),(5491,4955),(5493,4956),(5494,4957),(5495,4958),(5496,4959),(5497,4960),(5498,4961),(5502,4962),(5503,4963),(5504,4964),(5507,4965),(5508,4966),(5512,4967),(5515,4969),(5516,4970),(5517,4971),(5518,4972),(5519,4973),(5522,4974),(5523,4975),(5524,4977),(5525,4978),(5526,4979),(5527,4980),(5528,4981),(5529,4982),(5530,4983),(5531,4984),(5533,4985),(5539,4986),(5540,4987),(5541,4989),(5543,4993),(5545,4994),(5546,4995),(5548,4996),(5549,4997),(5550,4998),(5551,4999),(5552,5001),(5553,5003),(5554,5004),(5555,5005),(5556,5006),(5557,5008),(5558,5009),(5560,5012),(5562,5013),(5563,5014),(5564,5015),(5565,5016),(5566,5017),(5567,5018),(5568,5019),(5570,5020),(5573,5021),(5575,5022),(5576,5023),(5577,5024),(5578,5025),(5579,5026),(5580,5027),(5581,5028),(5582,5029),(5584,5030),(5587,5031),(5589,5032),(5590,5033),(5591,5034),(5592,5037),(5593,5038),(5595,5039),(5596,5040),(5600,5041),(5606,5043),(5607,5044),(5611,5045),(5618,5048),(5619,5049),(5623,5050),(5629,5052),(5630,5053),(5634,5054),(5640,5059),(5643,5060),(5644,5061),(5645,5062),(5647,5063),(5649,5064),(5656,5065),(5663,5066),(5665,5068),(5666,5069),(5667,5070),(5670,5071),(5671,5072),(5675,5075),(5676,5076),(5677,5077),(5678,5078),(5679,5079),(5680,5080),(5683,5084),(5684,5085),(5686,5086),(5687,5087),(5688,5088),(5691,5089),(5692,5090),(5693,5091),(5696,5093),(5699,5095),(5700,5096),(5704,5097),(5705,5098),(5708,5099),(5712,5100),(5715,5102),(5718,5103),(5719,5105),(5720,5106),(5721,5107),(5725,5108),(5726,5110),(5727,5111),(5730,5112),(5731,5113),(5733,5114),(5736,5115),(5737,5116),(5738,5117),(5739,5118),(5743,5119),(5744,5121),(5746,5123),(5747,5124),(5750,5125),(5751,5126),(5753,5127),(5756,5128),(5757,5129),(5758,5130),(5759,5132),(5760,5133),(5761,5134),(5762,5135),(5763,5136),(5764,5137),(5767,5138),(5769,5139),(5770,5140),(5772,5141),(5773,5143),(5774,5144),(5775,5145),(5776,5146),(5777,5147),(5778,5148),(5780,5149),(5783,5150),(5785,5151),(5787,5154),(5789,5155),(5790,5156),(5791,5157),(5792,5158),(5793,5159),(5794,5160),(5795,5161),(5797,5162),(5800,5163),(5802,5164),(5803,5165),(5804,5166),(5805,5167),(5806,5168),(5807,5169),(5808,5170),(5809,5171),(5810,5172),(5813,5173),(5815,5174),(5816,5175),(5820,5176),(5821,5177),(5822,5178),(5823,5179),(5825,5180),(5829,5181),(5830,5182),(5831,5183),(5832,5184),(5833,5185),(5834,5186),(5835,5187),(5836,5188),(5837,5189),(5839,5190),(5845,5192),(5846,5193),(5847,5194),(5848,5195),(5850,5196),(5851,5197),(5855,5198),(5861,5200),(5862,5201),(5866,5202),(5872,5204),(5875,5205),(5876,5206),(5877,5207),(5880,5208),(5881,5209),(5884,5212),(5885,5213),(5887,5214),(5888,5215),(5893,5216),(5894,5217),(5895,5218),(5898,5220),(5901,5222),(5902,5223),(5906,5224),(5907,5225),(5912,5226),(5916,5227),(5919,5229),(5924,5230),(5925,5232),(5926,5233),(5927,5234),(5928,5235),(5929,5236),(5930,5237),(5933,5238),(5935,5239),(5936,5240),(5938,5241),(5939,5244),(5940,5245),(5941,5246),(5942,5247),(5943,5248),(5944,5249),(5946,5250),(5949,5251),(5951,5252),(5953,5255),(5955,5256),(5956,5257),(5957,5258),(5958,5259),(5959,5260),(5960,5261),(5961,5262),(5963,5263),(5966,5264),(5968,5265),(5969,5266),(5970,5267),(5971,5268),(5972,5270),(5973,5271),(5974,5272),(5976,5273),(5977,5274),(5978,5275),(5979,5277),(5980,5278),(5981,5279),(5985,5280),(5991,5282),(5994,5283),(5995,5284),(5996,5285),(5997,5286),(6001,5289),(6004,5292),(6005,5293),(6007,5294),(6008,5295),(6009,5296),(6010,5297),(6013,5298),(6014,5299),(6021,5301),(6024,5302),(6025,5303),(6034,5306),(6037,5307),(6038,5308),(6046,5310),(6047,5311),(6052,5313),(6053,5314),(6056,5315),(6057,5316),(6058,5317),(6059,5318),(6060,5319),(6064,5320),(6067,5321),(6068,5322),(6071,5325),(6072,5326),(6073,5327),(6074,5328),(6075,5329),(6076,5330),(6079,5331),(6081,5332),(6082,5333),(6084,5334),(6085,5336),(6086,5337),(6087,5338),(6088,5339),(6089,5340),(6090,5341),(6092,5342),(6095,5343),(6097,5344),(6099,5347),(6101,5348),(6102,5349),(6103,5350),(6104,5351),(6105,5352),(6106,5353),(6107,5354),(6109,5355),(6112,5356),(6114,5357),(6115,5358),(6116,5359),(6117,5360),(6118,5361),(6119,5362),(6120,5363),(6121,5364),(6122,5366),(6127,5367),(6131,5368),(6132,5369),(6133,5370),(6134,5371),(6135,5372),(6136,5373),(6137,5374),(6138,5375),(6139,5376),(6140,5379),(6141,5380),(6142,5381),(6143,5382),(6144,5383),(6146,5385),(6147,5387),(6149,5388),(6151,5389),(6154,5390),(6155,5391),(6156,5392),(6157,5393),(6158,5394),(6160,5396),(6161,5398),(6162,5399),(6163,5400),(6164,5401),(6165,5402),(6166,5403),(6167,5404),(6170,5405),(6175,5407),(6176,5408),(6177,5409),(6178,5410),(6179,5411),(6180,5412),(6182,5413),(6185,5414),(6187,5415),(6190,5416),(6192,5419),(6194,5420),(6195,5421),(6196,5422),(6197,5423),(6198,5424),(6199,5425),(6200,5426),(6202,5427),(6205,5428),(6207,5429),(6208,5430),(6209,5431),(6210,5432),(6211,5433),(6212,5434),(6213,5435),(6214,5436),(6215,5437),(6220,5438),(6224,5439),(6225,5440),(6226,5441),(6227,5442),(6228,5443),(6229,5444),(6230,5445),(6231,5446),(6232,5447),(6233,5450),(6234,5451),(6235,5452),(6236,5453),(6237,5454),(6239,5456),(6240,5458),(6243,5459),(6244,5460),(6245,5461),(6246,5462),(6247,5463),(6249,5465),(6250,5467),(6251,5468),(6252,5469),(6253,5470),(6254,5471),(6255,5472),(6256,5473),(6259,5474),(6264,5476),(6265,5477),(6266,5478),(6267,5479),(6268,5480),(6269,5481),(6271,5482),(6274,5483),(6276,5484),(6279,5485),(6281,5488),(6283,5489),(6284,5490),(6285,5491),(6286,5492),(6287,5493),(6288,5494),(6289,5495),(6291,5496),(6294,5497),(6296,5498),(6297,5499),(6298,5500),(6299,5501),(6300,5502),(6301,5503),(6302,5504),(6304,5505),(6307,5506),(6309,5507),(6310,5508),(6311,5510),(6312,5511),(6313,5512),(6316,5513),(6317,5514),(6321,5516),(6322,5517),(6326,5519),(6327,5520),(6330,5521),(6331,5522),(6332,5523),(6335,5524),(6336,5525),(6337,5526),(6340,5527),(6342,5528),(6343,5529),(6348,5530),(6349,5531),(6355,5533),(6356,5534),(6357,5535),(6358,5536),(6359,5537),(6362,5538),(6363,5539),(6366,5540),(6367,5541),(6370,5542),(6371,5543),(6374,5547),(6375,5548),(6376,5549),(6377,5550),(6378,5551),(6379,5552),(6382,5553),(6384,5554),(6385,5555),(6387,5556),(6388,5558),(6389,5559),(6390,5560),(6391,5561),(6392,5562),(6393,5563),(6395,5564),(6398,5565),(6400,5566),(6402,5569),(6404,5570),(6405,5571),(6406,5572),(6407,5573),(6408,5574),(6409,5575),(6410,5576),(6412,5577),(6415,5578),(6417,5579),(6418,5580),(6419,5581),(6420,5582),(6421,5583),(6422,5584),(6423,5585),(6426,5586),(6428,5587),(6429,5588),(6430,5589),(6433,5590),(6434,5591),(6438,5593),(6439,5594),(6443,5596),(6444,5597),(6447,5598),(6448,5599),(6449,5600),(6452,5601),(6453,5602),(6454,5603),(6455,5604),(6456,5605),(6459,5606),(6460,5607),(6461,5608),(6462,5609),(6465,5610),(6466,5611),(6469,5614),(6470,5615),(6471,5616),(6472,5617),(6473,5618),(6474,5619),(6477,5620),(6479,5621),(6480,5622),(6482,5623),(6483,5625),(6484,5626),(6485,5627),(6486,5628),(6487,5629),(6488,5630),(6490,5631),(6493,5632),(6495,5633),(6497,5636),(6499,5637),(6500,5638),(6501,5639),(6502,5640),(6503,5641),(6504,5642),(6505,5643),(6507,5644),(6510,5645),(6512,5646),(6513,5647),(6514,5648),(6515,5649),(6516,5650),(6517,5651),(6518,5652),(6521,5653),(6523,5654),(6524,5655),(6525,5656),(6528,5657),(6529,5658),(6533,5660),(6534,5661),(6538,5663),(6539,5664),(6542,5665),(6543,5666),(6544,5667),(6547,5668),(6548,5669),(6549,5670),(6550,5671),(6551,5672),(6554,5673),(6555,5674),(6556,5675),(6557,5676),(6560,5677),(6561,5678),(6564,5681),(6565,5682),(6566,5683),(6567,5684),(6568,5685),(6569,5686),(6572,5687),(6574,5688),(6575,5689),(6577,5690),(6578,5692),(6579,5693),(6580,5694),(6581,5695),(6582,5696),(6583,5697),(6585,5698),(6588,5699),(6590,5700),(6592,5703),(6594,5704),(6595,5705),(6596,5706),(6597,5707),(6598,5708),(6599,5709),(6600,5710),(6602,5711),(6605,5712),(6607,5713),(6608,5714),(6613,5715),(6614,5716),(6615,5717),(6616,5718),(6617,5719),(6618,5720),(6619,5721),(6620,5722),(6621,5723),(6622,5724),(6623,5725),(6624,5726),(6625,5727),(6626,5728),(6627,5729),(6628,5730),(6629,5731),(6630,5732),(6631,5733),(6634,5734),(6639,5735),(6640,5737),(6641,5738),(6642,5739),(6643,5740),(6644,5741),(6645,5742),(6647,5743),(6650,5744),(6652,5745),(6654,5748),(6656,5749),(6657,5750),(6658,5751),(6659,5752),(6660,5753),(6661,5754),(6662,5755),(6664,5756),(6667,5757),(6669,5758),(6670,5759),(6675,5760),(6676,5761),(6677,5762),(6678,5763),(6679,5764),(6680,5765),(6681,5766),(6682,5767),(6683,5768),(6684,5769),(6685,5770),(6686,5771),(6687,5772),(6688,5773),(6689,5774),(6690,5775),(6691,5776),(6692,5777),(6693,5778),(6696,5779),(6701,5780),(6702,5782),(6703,5783),(6704,5784),(6705,5785),(6706,5786),(6707,5787),(6709,5788),(6712,5789),(6714,5790),(6716,5793),(6718,5794),(6719,5795),(6720,5796),(6721,5797),(6722,5798),(6723,5799),(6724,5800),(6726,5801),(6729,5802),(6731,5803),(6732,5804),(6737,5805),(6738,5806),(6739,5807),(6740,5808),(6741,5809),(6742,5810),(6743,5811),(6744,5812),(6745,5813),(6748,5814),(6749,5815),(6750,5816),(6751,5817),(6752,5818),(6753,5819),(6754,5820),(6755,5821),(6758,5822),(6759,5823),(6760,5824),(6761,5825),(6764,5826),(6765,5827),(6766,5828),(6767,5829),(6768,5830),(6771,5831),(6772,5832),(6773,5833),(6774,5834),(6775,5835),(6776,5836),(6777,5837),(6779,5838),(6780,5839),(6781,5840),(6782,5841),(6783,5842),(6784,5843),(6786,5845),(6789,5847),(6790,5848),(6791,5849),(6792,5850),(6793,5852),(6794,5853),(6795,5854),(6796,5855),(6797,5856),(6798,5857),(6800,5858),(6803,5859),(6805,5860),(6807,5863),(6809,5864),(6810,5865),(6811,5866),(6812,5867),(6813,5868),(6814,5869),(6815,5870),(6816,5871),(6817,5872),(6818,5873),(6819,5874),(6820,5875),(6822,5876),(6825,5877),(6826,5878),(6827,5879),(6829,5880),(6830,5882),(6831,5883),(6832,5884),(6833,5885),(6834,5886),(6835,5887),(6836,5888),(6837,5889),(6838,5890),(6839,5891),(6840,5892),(6841,5893),(6842,5894),(6843,5895),(6844,5896),(6847,5897),(6848,5898),(6849,5899),(6850,5901),(6851,5902),(6852,5904),(6853,5905),(6854,5906),(6855,5907),(6856,5910),(6857,5911),(6858,5912),(6859,5913),(6860,5914),(6861,5915),(6862,5916),(6863,5917),(6864,5918),(6865,5920),(6867,5921),(6868,5922),(6869,5923),(6872,5924),(6873,5925),(6877,5926),(6878,5927),(6879,5928),(6880,5929),(6881,5930),(6882,5931),(6883,5932),(6884,5933),(6885,5934),(6886,5935),(6887,5936),(6888,5937),(6889,5938),(6890,5939),(6891,5940),(6892,5941),(6893,5942),(6896,5943),(6899,5944),(6901,5945),(6902,5946),(6905,5947),(6908,5948),(6910,5949),(6911,5950),(6914,5951),(6917,5952),(6919,5953),(6920,5954),(6923,5955),(6929,5956),(6931,5957),(6932,5958),(6938,5959),(6939,5960),(6940,5961),(6942,5962),(6948,5964),(6952,5966),(6953,5967),(6954,5968),(6956,5969),(6962,5971),(6966,5973),(6967,5974),(6970,5975),(6971,5976),(6975,5978),(6978,5980),(6980,5982),(6981,5983),(6982,5984),(6983,5985),(6984,5986),(6985,5987),(6986,5988),(6987,5989),(6989,5990),(6990,5991),(6991,5992),(6992,5993),(6993,5994),(6995,5996),(6996,5997),(6997,5999),(6998,6000),(7001,6001),(7004,6002),(7006,6003),(7007,6004),(7010,6005),(7013,6006),(7015,6007),(7016,6008),(7019,6009),(7022,6010),(7024,6011),(7025,6012),(7028,6013),(7034,6014),(7036,6015),(7037,6016),(7043,6017),(7044,6018),(7045,6019),(7047,6020),(7053,6022),(7056,6024),(7057,6025),(7058,6026),(7067,6027),(7068,6028),(7072,6029),(7073,6030),(7077,6031),(7081,6032),(7083,6034),(7086,6036),(7087,6037),(7090,6038),(7091,6039),(7099,6040),(7103,6042),(7111,6043),(7114,6045),(7115,6047),(7116,6048),(7117,6049),(7118,6050),(7119,6051),(7120,6052),(7121,6053),(7124,6054),(7130,6055),(7131,6056),(7132,6060),(7133,6061),(7134,6062),(7135,6063),(7136,6064),(7137,6065),(7139,6066),(7141,6067),(7142,6069),(7143,6070),(7144,6071),(7145,6072),(7146,6073),(7147,6074),(7148,6075),(7149,6076),(7150,6077),(7151,6078),(7152,6079),(7154,6080),(7157,6081),(7158,6082),(7159,6083),(7160,6084),(7162,6085),(7165,6086),(7166,6088),(7167,6089),(7168,6090),(7169,6091),(7170,6092),(7172,6093),(7173,6094),(7175,6095),(7176,6096),(7177,6097),(7178,6098),(7179,6099),(7180,6100),(7181,6101),(7182,6102),(7183,6103),(7186,6104),(7187,6105),(7188,6106),(7189,6111),(7190,6113),(7192,6116),(7193,6117),(7195,6121),(7197,6122),(7198,6123),(7199,6124),(7200,6125),(7201,6126),(7202,6127),(7203,6128),(7204,6129),(7205,6130),(7206,6131),(7207,6132),(7209,6133),(7212,6134),(7213,6135),(7218,6136),(7219,6137),(7220,6138),(7221,6139),(7222,6141),(7223,6142),(7224,6144),(7225,6145),(7226,6146),(7227,6147),(7228,6150),(7229,6151),(7230,6152),(7233,6154),(7234,6155),(7236,6157),(7237,6159),(7238,6160),(7239,6161),(7240,6162),(7242,6163),(7244,6164),(7245,6166),(7246,6167),(7247,6168),(7248,6169),(7249,6170),(7250,6171),(7251,6172),(7252,6173),(7253,6174),(7254,6175),(7255,6176),(7256,6177),(7257,6178),(7260,6179),(7263,6180),(7264,6182),(7265,6183),(7267,6184),(7268,6185),(7269,6186),(7270,6188),(7273,6189),(7274,6192),(7275,6193),(7277,6194),(7278,6200),(7279,6201),(7280,6202),(7281,6203),(7282,6204),(7283,6205),(7284,6206),(7285,6207),(7286,6208),(7287,6209),(7288,6210),(7289,6211),(7291,6212),(7292,6213),(7293,6214),(7294,6215),(7296,6216),(7299,6217),(7300,6218),(7301,6219),(7302,6220),(7305,6221),(7306,6222),(7307,6223),(7309,6224),(7312,6225),(7313,6226),(7316,6227),(7318,6229),(7321,6230),(7322,6232),(7323,6237),(7324,6238),(7325,6239),(7326,6240),(7327,6241),(7328,6242),(7329,6243),(7330,6244),(7331,6245),(7332,6247),(7334,6248),(7337,6249),(7338,6250),(7342,6251),(7343,6252),(7344,6253),(7346,6254),(7347,6255),(7348,6256),(7349,6257),(7350,6258),(7351,6259),(7352,6260),(7353,6261),(7354,6262),(7359,6263),(7360,6264),(7361,6265),(7362,6267),(7363,6268),(7364,6269),(7365,6270),(7366,6271),(7367,6272),(7368,6273),(7369,6274),(7370,6275),(7371,6276),(7373,6278),(7375,6282),(7377,6285),(7378,6286),(7392,6287),(7410,6288),(7425,6289),(7427,6291),(7428,6292),(7442,6293),(7460,6294),(7475,6295),(7477,6297),(7478,6298),(7492,6299),(7510,6300),(7525,6301),(7527,6303),(7528,6304),(7535,6305),(7541,6306),(7546,6308),(7547,6309),(7554,6311),(7555,6312),(7565,6313),(7579,6314),(7594,6315),(7596,6317),(7597,6318),(7607,6319),(7622,6320),(7624,6322),(7625,6323),(7627,6325),(7628,6326),(7642,6327),(7661,6328),(7664,6331),(7678,6332),(7697,6333),(7699,6335),(7700,6339),(7701,6340),(7702,6341),(7703,6342),(7704,6343),(7706,6344),(7708,6345),(7709,6347),(7710,6348),(7711,6349),(7712,6350),(7713,6351),(7714,6352),(7715,6353),(7716,6354),(7717,6355),(7718,6356),(7720,6357),(7723,6358),(7724,6359),(7725,6360),(7726,6361),(7727,6362),(7728,6363),(7729,6364),(7730,6365),(7731,6366),(7732,6367),(7733,6368),(7734,6370),(7735,6371),(7736,6372),(7737,6373),(7738,6374),(7739,6375),(7740,6376),(7741,6377),(7742,6378),(7743,6379),(7744,6380),(7745,6381),(7747,6383),(7748,6384),(7749,6385),(7750,6386),(7751,6387),(7753,6390),(7754,6392),(7755,6393),(7756,6394),(7757,6399),(7758,6402),(7759,6403),(7760,6404),(7762,6410),(7763,6411),(7764,6412),(7765,6413),(7766,6414),(7767,6415),(7768,6417),(7770,6418),(7771,6419),(7772,6420),(7774,6423),(7775,6424),(7778,6425),(7781,6426),(7784,6427),(7787,6428),(7789,6431),(7790,6432),(7791,6433),(7792,6434),(7794,6435),(7795,6436),(7797,6437),(7799,6439),(7801,6442),(7802,6443),(7803,6444),(7804,6445),(7806,6446),(7807,6447),(7808,6449),(7810,6452),(7811,6453),(7812,6454),(7813,6455),(7815,6456),(7816,6457),(7817,6459),(7819,6462),(7820,6463),(7821,6464),(7822,6465),(7824,6466),(7825,6467),(7827,6468),(7830,6469),(7831,6471),(7833,6475),(7834,6476),(7835,6477),(7836,6478),(7837,6479),(7838,6480),(7839,6481),(7844,6482),(7846,6483),(7847,6484),(7848,6485),(7849,6486),(7850,6487),(7852,6488),(7853,6489),(7854,6491),(7855,6492),(7858,6493),(7859,6495),(7861,6498),(7863,6499),(7864,6500),(7865,6501),(7866,6502),(7867,6503),(7868,6504),(7869,6505),(7874,6506),(7876,6507),(7877,6508),(7878,6509),(7879,6510),(7880,6511),(7881,6512),(7882,6513),(7885,6514),(7886,6515),(7887,6516),(7888,6518),(7889,6519),(7890,6520),(7891,6521),(7892,6522),(7893,6523),(7894,6524),(7895,6525),(7896,6526),(7897,6527),(7898,6528),(7899,6529),(7900,6530),(7901,6531),(7902,6532),(7903,6533),(7904,6534),(7905,6535),(7907,6536),(7912,6537),(7913,6538),(7914,6539),(7918,6540),(7919,6541),(7921,6542),(7923,6543),(7924,6545),(7925,6546),(7926,6547),(7927,6548),(7930,6549),(7931,6550),(7932,6551),(7933,6552),(7936,6553),(7937,6554),(7942,6555),(7943,6557),(7944,6558),(7946,6559),(7951,6560),(7952,6561),(7953,6562),(7957,6563),(7959,6564),(7960,6566),(7962,6569),(7964,6570),(7967,6571),(7968,6572),(7970,6575),(7971,6576),(7972,6577),(7973,6578),(7974,6579),(7975,6580),(7976,6581),(7977,6582),(7978,6583),(7980,6584),(7983,6585),(7984,6586),(7985,6587),(7986,6588),(7987,6589),(7988,6590),(7991,6591),(7992,6594),(7993,6595),(7994,6596),(7995,6597),(7996,6598),(7997,6599),(7998,6601),(7999,6602),(8000,6603),(8001,6604),(8002,6605),(8004,6607),(8005,6610),(8006,6611),(8009,6612),(8012,6613),(8013,6614),(8014,6615),(8015,6616),(8016,6617),(8019,6618),(8022,6620),(8026,6623),(8027,6626),(8028,6627),(8031,6628),(8032,6630),(8033,6631),(8034,6632),(8035,6633),(8036,6634),(8037,6635),(8038,6636),(8039,6637),(8040,6638),(8042,6639),(8046,6640),(8051,6641),(8052,6642),(8053,6643),(8054,6644),(8055,6645),(8060,6646),(8061,6647),(8063,6648),(8065,6649),(8066,6651),(8067,6652),(8068,6653),(8069,6654),(8072,6655),(8073,6656),(8074,6657),(8075,6658),(8078,6659),(8079,6660),(8084,6661),(8085,6663),(8086,6664),(8088,6665),(8092,6666),(8097,6667),(8098,6668),(8099,6669),(8100,6670),(8101,6671),(8106,6672),(8108,6673),(8109,6675),(8111,6678),(8113,6679),(8116,6680),(8117,6681),(8118,6682),(8119,6683),(8120,6684),(8122,6686),(8123,6688),(8124,6690),(8125,6691),(8126,6692),(8127,6693),(8128,6694),(8130,6695),(8133,6696),(8134,6697),(8135,6698),(8136,6699),(8137,6700),(8138,6701),(8139,6702),(8140,6703),(8141,6704),(8143,6706),(8144,6708),(8146,6710),(8147,6711),(8148,6712),(8149,6713),(8150,6714),(8151,6715),(8153,6717),(8154,6719),(8155,6721),(8156,6722),(8157,6723),(8158,6724),(8159,6725),(8161,6726),(8164,6727),(8165,6728),(8166,6729),(8167,6730),(8168,6731),(8169,6732),(8170,6733),(8171,6734),(8172,6735),(8173,6736),(8174,6737),(8175,6738),(8176,6739),(8177,6740),(8178,6741),(8179,6742),(8182,6743),(8183,6744),(8187,6746),(8189,6750),(8190,6751),(8191,6752),(8193,6755),(8194,6756),(8195,6758),(8196,6759),(8199,6760),(8200,6762),(8202,6765),(8204,6766),(8205,6767),(8206,6768),(8207,6769),(8208,6770),(8209,6771),(8212,6772),(8213,6773),(8216,6774),(8219,6775),(8220,6776),(8222,6778),(8223,6779),(8224,6780),(8225,6781),(8226,6783),(8227,6784),(8228,6785),(8230,6788),(8231,6789),(8233,6790),(8235,6791),(8236,6792),(8237,6793),(8238,6794),(8239,6795),(8241,6796),(8243,6797),(8245,6798),(8246,6800),(8248,6803),(8249,6804),(8250,6805),(8251,6806),(8252,6807),(8253,6808),(8255,6809),(8257,6810),(8258,6812),(8259,6814),(8261,6815),(8262,6816),(8263,6817),(8264,6818),(8265,6819),(8267,6820),(8269,6821),(8271,6822),(8273,6823),(8274,6825),(8276,6828),(8277,6829),(8278,6830),(8279,6831),(8280,6832),(8281,6833),(8282,6834),(8283,6835),(8284,6836),(8285,6837),(8287,6838),(8288,6839),(8289,6840),(8290,6842),(8291,6843),(8292,6844),(8293,6846),(8294,6847),(8295,6848),(8296,6849),(8298,6850),(8299,6851),(8300,6852),(8302,6855),(8303,6856),(8304,6857),(8305,6859),(8306,6860),(8307,6862),(8309,6865),(8310,6866),(8311,6867),(8312,6868),(8313,6869),(8314,6870),(8315,6871),(8316,6872),(8322,6873),(8328,6874),(8332,6875),(8333,6876),(8334,6877),(8335,6878),(8336,6879),(8337,6881),(8338,6882),(8339,6883),(8340,6885),(8341,6886),(8342,6887),(8343,6888),(8344,6889),(8345,6891),(8346,6892),(8347,6893),(8348,6894),(8349,6895),(8350,6896),(8351,6897),(8354,6898),(8357,6899),(8358,6901),(8360,6903),(8361,6905),(8364,6907),(8365,6909),(8367,6912),(8369,6913),(8370,6914),(8371,6915),(8372,6916),(8373,6917),(8374,6918),(8377,6920),(8378,6921),(8379,6922),(8380,6923),(8381,6924),(8383,6925),(8385,6930),(8387,6931),(8388,6932),(8389,6933),(8392,6934),(8395,6935),(8396,6937),(8397,6938),(8398,6939),(8399,6940),(8400,6941),(8401,6942),(8402,6943),(8403,6944),(8404,6945),(8405,6946),(8406,6947),(8408,6948),(8409,6949),(8410,6950),(8411,6951),(8412,6952),(8413,6953),(8414,6954),(8415,6955),(8416,6956),(8417,6957),(8418,6958),(8419,6959),(8420,6960),(8421,6961),(8422,6962),(8423,6963),(8424,6964),(8425,6965),(8426,6966),(8428,6967),(8429,6968),(8430,6969),(8431,6970),(8433,6972),(8434,6973),(8436,6974),(8437,6975),(8438,6976),(8439,6977),(8440,6980),(8441,6983),(8442,6984),(8443,6985),(8444,6986),(8445,6987),(8446,6988),(8447,6989),(8448,6990),(8449,6991),(8450,6992),(8451,6993),(8453,6994),(8454,6995),(8455,6996),(8457,6997),(8458,6998),(8459,6999),(8460,7000),(8461,7001),(8462,7002),(8463,7003),(8464,7006),(8465,7007),(8466,7008),(8467,7009),(8468,7010),(8469,7013),(8470,7014),(8471,7015),(8472,7016),(8473,7017),(8476,7018),(8477,7019),(8478,7020),(8479,7021),(8480,7022),(8483,7024),(8485,7026),(8487,7027),(8488,7028),(8492,7029),(8495,7030),(8496,7031),(8499,7032),(8504,7033),(8505,7035),(8509,7036),(8513,7037),(8517,7038),(8520,7039),(8521,7040),(8524,7041),(8529,7042),(8530,7044),(8534,7045),(8535,7046),(8536,7047),(8537,7048),(8541,7049),(8542,7050),(8543,7051),(8545,7052),(8546,7053),(8547,7054),(8551,7055),(8552,7056),(8553,7057),(8557,7058),(8561,7059),(8566,7060),(8568,7061),(8569,7063),(8573,7064),(8574,7065),(8575,7066),(8577,7067),(8579,7068),(8580,7069),(8582,7070),(8584,7073),(8585,7074),(8587,7075),(8588,7076),(8589,7077),(8590,7078),(8591,7079),(8592,7080),(8593,7081),(8596,7082),(8598,7084),(8601,7085),(8602,7086),(8603,7087),(8606,7088),(8607,7090),(8609,7091),(8610,7092),(8612,7093),(8613,7094),(8614,7095),(8615,7096),(8616,7097),(8617,7098),(8618,7099),(8619,7100),(8620,7102),(8621,7104),(8622,7105),(8623,7106),(8624,7107),(8625,7108),(8626,7109),(8627,7110),(8628,7111),(8629,7112),(8632,7113),(8633,7114),(8634,7115),(8635,7116),(8637,7118),(8638,7121),(8639,7122),(8640,7123),(8641,7124),(8642,7125),(8643,7126),(8644,7127),(8645,7128),(8646,7130),(8647,7133),(8648,7134),(8649,7135),(8651,7137),(8652,7138),(8653,7139),(8654,7140),(8657,7141),(8658,7143),(8659,7146),(8660,7147),(8661,7148),(8662,7149),(8663,7150),(8664,7151),(8666,7152),(8668,7153),(8669,7155),(8670,7157),(8671,7158),(8672,7159),(8673,7160),(8674,7161),(8675,7162),(8679,7163),(8680,7164),(8682,7165),(8683,7166),(8684,7167),(8688,7168),(8689,7169),(8690,7170),(8694,7171),(8695,7172),(8696,7173),(8698,7174),(8699,7176),(8700,7177),(8701,7178),(8702,7179),(8703,7180),(8704,7181),(8705,7182),(8706,7183),(8708,7184),(8709,7185),(8710,7186),(8711,7187),(8712,7188),(8713,7189),(8714,7190),(8715,7191),(8716,7192),(8717,7193),(8718,7194),(8721,7195),(8723,7197),(8724,7198),(8726,7199),(8727,7200),(8728,7201),(8729,7202),(8730,7203),(8731,7204),(8732,7205),(8733,7206),(8734,7207),(8735,7208),(8736,7209),(8737,7210),(8740,7211),(8743,7213),(8745,7215),(8746,7216),(8748,7217),(8749,7218),(8750,7219),(8751,7220),(8752,7221),(8753,7223),(8754,7224),(8755,7225),(8756,7226),(8757,7227),(8758,7228),(8759,7229),(8760,7230),(8761,7231),(8764,7232),(8765,7233),(8766,7234),(8767,7235),(8768,7236),(8770,7238),(8771,7239),(8772,7240),(8773,7241),(8774,7242),(8775,7243),(8778,7244),(8781,7246),(8783,7248),(8784,7249),(8786,7250),(8787,7251),(8788,7252),(8789,7253),(8790,7254),(8791,7255),(8792,7257),(8793,7258),(8794,7259),(8795,7262),(8796,7263),(8797,7264),(8798,7265),(8799,7266),(8800,7267),(8801,7268),(8804,7270),(8805,7271),(8807,7272),(8810,7273),(8811,7274),(8812,7275),(8813,7276),(8814,7277),(8815,7279),(8818,7280),(8819,7281),(8822,7282),(8823,7283),(8826,7285),(8827,7286),(8832,7287),(8837,7289),(8839,7292),(8840,7293),(8841,7294),(8842,7296),(8843,7298),(8844,7299),(8845,7302),(8846,7303),(8847,7304),(8848,7305),(8849,7306),(8850,7307),(8852,7308),(8853,7311),(8854,7312),(8855,7313),(8856,7314),(8857,7315),(8858,7316),(8860,7317),(8861,7320),(8862,7321),(8863,7322),(8864,7323),(8865,7324),(8866,7325),(8867,7326),(8869,7328),(8870,7330),(8871,7331),(8873,7335),(8874,7336),(8875,7337),(8876,7338),(8877,7339),(8878,7340),(8879,7341),(8880,7342),(8882,7343),(8883,7345),(8884,7346),(8885,7347),(8886,7348),(8887,7349),(8889,7351),(8890,7353),(8891,7355),(8892,7357),(8895,7360),(8897,7361),(8898,7362),(8901,7363),(8902,7364),(8903,7365),(8904,7367),(8905,7368),(8906,7369),(8907,7370),(8908,7371),(8910,7372),(8912,7373),(8914,7374),(8915,7376),(8916,7377),(8917,7378),(8918,7379),(8919,7380),(8920,7381),(8921,7382),(8922,7384),(8923,7385),(8925,7387),(8926,7388),(8927,7389),(8928,7390),(8929,7391),(8930,7393),(8931,7394),(8936,7395),(8938,7396),(8939,7397),(8940,7399),(8941,7400),(8942,7401),(8943,7402),(8944,7403),(8945,7404),(8946,7405),(8947,7406),(8948,7407),(8949,7408),(8950,7409),(8951,7410),(8952,7411),(8953,7413),(8958,7414),(8959,7415),(8960,7416),(8961,7417),(8962,7418),(8963,7419),(8965,7420),(8966,7421),(8967,7423),(8968,7424),(8969,7425),(8970,7426),(8971,7427),(8972,7429),(8973,7430),(8974,7431),(8975,7432),(8976,7434),(8979,7435),(8980,7438),(8981,7441),(8982,7442),(8983,7443),(8984,7444),(8985,7445),(8986,7446),(8991,7447),(8993,7448),(8994,7449),(8995,7450),(8996,7451),(8997,7452),(8999,7453),(9000,7454),(9001,7456),(9002,7457),(9003,7458),(9004,7459),(9005,7460),(9006,7461),(9007,7462),(9008,7464),(9009,7466),(9012,7467),(9013,7469),(9014,7473),(9015,7474),(9016,7475),(9017,7476),(9018,7477),(9019,7478),(9020,7479),(9021,7480),(9022,7481),(9023,7482),(9024,7483),(9025,7484),(9026,7485),(9029,7486),(9031,7488),(9032,7490),(9033,7491),(9034,7492),(9035,7493),(9036,7496),(9037,7497),(9038,7498),(9039,7499),(9040,7500),(9042,7501),(9044,7502),(9045,7503),(9046,7504),(9047,7505),(9048,7506),(9049,7507),(9052,7508),(9055,7509),(9056,7510),(9057,7511),(9058,7512),(9061,7513),(9064,7515),(9065,7516),(9066,7517),(9067,7518),(9070,7519),(9071,7521),(9072,7523),(9073,7524),(9074,7526),(9075,7527),(9076,7528),(9077,7529),(9082,7530),(9083,7531),(9084,7532),(9086,7533),(9087,7535),(9088,7536),(9089,7537),(9090,7538),(9091,7539),(9092,7540),(9093,7541),(9094,7542),(9095,7543),(9096,7544),(9097,7545),(9098,7546),(9099,7548),(9100,7549),(9101,7550),(9102,7551),(9103,7552),(9104,7553),(9105,7554),(9106,7555),(9107,7557),(9108,7558),(9109,7559),(9110,7560),(9111,7561),(9112,7562),(9113,7563),(9114,7564),(9115,7566),(9116,7567),(9117,7568),(9118,7569),(9119,7570),(9120,7572),(9121,7573),(9122,7574),(9123,7575),(9124,7576),(9125,7579),(9126,7580),(9127,7581),(9128,7582),(9130,7584),(9133,7586),(9134,7587),(9135,7588),(9136,7589),(9137,7590),(9138,7591),(9139,7592),(9140,7593),(9142,7594),(9143,7595),(9144,7596),(9145,7597),(9146,7599),(9148,7600),(9149,7601),(9150,7602),(9151,7603),(9152,7604),(9153,7605),(9155,7606),(9156,7607),(9158,7608),(9159,7610),(9160,7611),(9161,7612),(9162,7613),(9163,7614),(9164,7615),(9165,7616),(9166,7617),(9167,7618),(9168,7619),(9169,7620),(9170,7621),(9171,7622),(9172,7623),(9173,7624),(9174,7625),(9176,7627),(9177,7628),(9178,7629),(9179,7630),(9180,7631),(9181,7632),(9182,7633),(9183,7634),(9184,7636),(9185,7638),(9186,7640),(9187,7641),(9188,7642),(9189,7643),(9190,7644),(9191,7645),(9192,7646),(9193,7647),(9194,7648),(9195,7649),(9196,7650),(9197,7651),(9198,7652),(9199,7653),(9202,7655),(9204,7658),(9205,7661),(9206,7662),(9207,7663),(9208,7664),(9212,7665),(9213,7666),(9214,7667),(9215,7668),(9216,7669),(9217,7671),(9218,7672),(9219,7673),(9222,7674),(9225,7676),(9226,7677),(9227,7678),(9228,7679),(9230,7680),(9231,7681),(9232,7682),(9234,7683),(9235,7685),(9236,7686),(9237,7687),(9238,7688),(9239,7689),(9242,7690),(9243,7691),(9244,7693),(9246,7694),(9248,7697),(9249,7698),(9250,7699),(9251,7700),(9252,7701),(9257,7702),(9259,7703),(9260,7704),(9261,7706),(9262,7707),(9263,7708),(9264,7709),(9265,7710),(9266,7711),(9269,7712),(9270,7713),(9271,7714),(9272,7716),(9273,7717),(9274,7718),(9277,7719),(9281,7720),(9284,7721),(9285,7722),(9286,7723),(9287,7724),(9288,7725),(9289,7726),(9290,7727),(9291,7728),(9292,7729),(9293,7730),(9294,7731),(9295,7732),(9298,7733),(9299,7734),(9304,7735),(9305,7737),(9306,7738),(9308,7739),(9309,7740),(9310,7741),(9311,7742),(9313,7743),(9315,7745),(9316,7746),(9317,7747),(9318,7748),(9321,7749),(9322,7752),(9324,7753),(9325,7754),(9326,7755),(9327,7756),(9328,7757),(9329,7758),(9330,7759),(9331,7760),(9332,7761),(9335,7762),(9336,7763),(9337,7764),(9338,7765),(9339,7766),(9340,7767),(9341,7768),(9342,7769),(9343,7770),(9344,7771),(9345,7772),(9346,7773),(9348,7775),(9349,7776),(9350,7777),(9351,7778),(9352,7779),(9353,7780),(9354,7781),(9355,7782),(9356,7783),(9357,7784),(9358,7785),(9359,7787),(9360,7788),(9363,7789),(9364,7790),(9365,7791),(9366,7792),(9367,7793),(9368,7794),(9369,7795),(9370,7796),(9371,7797),(9372,7798),(9375,7799),(9376,7800),(9378,7801),(9379,7802),(9380,7803),(9381,7804),(9385,7805),(9386,7806),(9388,7807),(9390,7808),(9391,7810),(9392,7811),(9393,7812),(9394,7813),(9398,7814),(9400,7815),(9402,7819),(9403,7820),(9404,7821),(9405,7822),(9406,7823),(9408,7825),(9409,7826),(9410,7828),(9411,7832),(9413,7833),(9416,7834),(9417,7836),(9419,7841),(9420,7842),(9421,7843),(9422,7844),(9423,7845),(9424,7846),(9425,7847),(9426,7848),(9427,7849),(9428,7850),(9429,7851),(9430,7852),(9431,7853),(9432,7854),(9433,7855),(9434,7856),(9435,7857),(9436,7858),(9437,7859),(9438,7860),(9439,7861),(9440,7863),(9441,7864),(9442,7866),(9443,7867),(9444,7869),(9445,7870),(9446,7871),(9448,7873),(9449,7876),(9450,7877),(9451,7878),(9452,7879),(9453,7880),(9454,7881),(9455,7882),(9456,7883),(9457,7884),(9458,7885),(9459,7886),(9460,7887),(9461,7888),(9462,7889),(9463,7890),(9464,7891),(9465,7893),(9466,7894),(9467,7895),(9468,7896),(9469,7898),(9470,7899),(9471,7900),(9472,7901),(9474,7903),(9475,7904),(9476,7905),(9477,7906),(9478,7909),(9479,7910),(9480,7911),(9481,7912),(9482,7914),(9483,7915),(9484,7916),(9485,7917),(9486,7918),(9487,7919),(9488,7920),(9489,7921),(9490,7922),(9491,7923),(9492,7924),(9493,7925),(9494,7926),(9495,7928),(9496,7930),(9497,7931),(9498,7932),(9499,7933),(9500,7934),(9501,7935),(9502,7936),(9503,7937),(9504,7938),(9505,7940),(9506,7941),(9507,7943),(9508,7944),(9509,7946),(9510,7947),(9511,7948),(9512,7949),(9513,7951),(9514,7952),(9515,7953),(9516,7954),(9517,7955),(9518,7956),(9519,7957),(9520,7958),(9521,7959),(9522,7961),(9523,7962),(9524,7963),(9525,7964),(9526,7965),(9527,7966),(9528,7967),(9529,7968),(9530,7969),(9531,7970),(9532,7971),(9533,7972),(9534,7973),(9535,7974),(9536,7975),(9537,7976),(9538,7977),(9539,7978),(9540,7979),(9541,7980),(9542,7981),(9543,7982),(9544,7983),(9545,7984),(9546,7985),(9547,7986),(9548,7987),(9549,7988),(9550,7989),(9551,7990),(9552,7992),(9553,7993),(9554,7994),(9555,7995),(9556,7996),(9557,7998),(9558,7999),(9559,8000),(9560,8001),(9561,8002),(9562,8004),(9563,8005),(9564,8006),(9565,8007),(9566,8009),(9567,8010),(9568,8012),(9569,8013),(9570,8014),(9571,8015),(9572,8017),(9573,8019),(9574,8020),(9575,8022),(9576,8023),(9577,8025),(9578,8026),(9579,8027),(9580,8028),(9581,8030),(9582,8031),(9583,8032),(9584,8034),(9585,8035),(9586,8036),(9587,8037),(9588,8039),(9589,8040),(9590,8041),(9591,8043),(9592,8044),(9593,8045),(9594,8046),(9595,8048),(9596,8049),(9597,8050),(9598,8052),(9599,8053),(9600,8054),(9601,8055),(9602,8057),(9603,8058),(9604,8059),(9605,8061),(9606,8062),(9607,8063),(9608,8064),(9609,8066),(9610,8067),(9611,8068),(9612,8070),(9613,8071),(9614,8072),(9615,8073),(9616,8075),(9617,8076),(9618,8077),(9619,8079),(9620,8080),(9621,8081),(9622,8082),(9623,8084),(9624,8085),(9625,8086),(9626,8088),(9627,8089),(9628,8090),(9629,8091),(9630,8093),(9631,8094),(9632,8095),(9633,8097),(9634,8098),(9635,8100),(9636,8101),(9637,8102),(9638,8103),(9639,8105),(9640,8106),(9641,8107),(9642,8108),(9643,8109),(9644,8110),(9645,8111),(9646,8113),(9647,8114),(9648,8116),(9649,8117),(9650,8118),(9651,8119),(9652,8120),(9653,8121),(9654,8122),(9655,8123),(9656,8124),(9657,8125),(9658,8126),(9659,8127),(9660,8128),(9661,8129),(9662,8130),(9663,8131),(9664,8132),(9665,8133),(9666,8134),(9667,8135),(9668,8137),(9669,8138),(9670,8139),(9671,8140),(9672,8141),(9673,8142),(9674,8143),(9675,8144),(9676,8145),(9678,8147),(9679,8148),(9680,8150),(9681,8151),(9682,8153),(9683,8154),(9684,8157),(9685,8158),(9686,8159),(9687,8160),(9688,8161),(9689,8162),(9690,8163),(9691,8164),(9692,8165),(9693,8166),(9694,8168),(9695,8169),(9696,8170),(9697,8171),(9698,8172),(9699,8173),(9700,8174),(9701,8175),(9702,8177),(9703,8178),(9704,8179),(9705,8180),(9706,8181),(9707,8182),(9708,8183),(9709,8184),(9710,8186),(9711,8187),(9712,8188),(9713,8189),(9714,8190),(9715,8191),(9716,8193),(9717,8194),(9718,8195),(9719,8196),(9720,8197),(9721,8198),(9722,8199),(9723,8200),(9724,8201),(9725,8202),(9726,8203),(9727,8204),(9728,8205),(9729,8206),(9730,8208),(9731,8209),(9732,8210),(9733,8211),(9734,8212),(9735,8213),(9736,8214),(9737,8215),(9738,8216),(9739,8217),(9740,8218),(9741,8220),(9742,8221),(9743,8222),(9744,8223),(9745,8224),(9746,8225),(9747,8226),(9748,8227),(9749,8228),(9750,8229),(9751,8231),(9752,8232),(9753,8233),(9754,8235),(9755,8236),(9756,8238),(9757,8239),(9758,8240),(9759,8242),(9760,8243),(9761,8244),(9762,8245),(9763,8246),(9764,8247),(9765,8248),(9766,8249),(9767,8250),(9768,8251),(9769,8252),(9770,8253),(9771,8254),(9772,8255),(9773,8256),(9774,8257),(9775,8259),(9776,8260),(9777,8261),(9778,8262),(9779,8263),(9780,8264),(9781,8266),(9782,8267),(9783,8268),(9784,8269),(9785,8270),(9786,8271),(9787,8272),(9788,8273),(9789,8274),(9790,8276),(9791,8277),(9792,8278),(9793,8279),(9794,8280),(9795,8281),(9796,8282),(9797,8283),(9798,8284),(9799,8285),(9800,8286),(9801,8287),(9802,8288),(9803,8289),(9804,8290),(9805,8291),(9806,8292),(9807,8293),(9808,8294),(9809,8295),(9810,8296),(9811,8297),(9812,8298),(9813,8299),(9814,8300),(9815,8301),(9816,8302),(9817,8303),(9818,8304),(9819,8305),(9820,8306),(9821,8307),(9822,8308),(9823,8309),(9824,8310),(9825,8311),(9826,8312),(9827,8313),(9828,8314),(9829,8315),(9830,8316),(9831,8317),(9832,8319),(9833,8320),(9834,8321),(9835,8322),(9836,8323),(9837,8324),(9838,8326),(9839,8327),(9840,8328),(9841,8329),(9842,8330),(9843,8331),(9844,8332),(9845,8333),(9846,8334),(9847,8335),(9848,8337),(9849,8338),(9850,8339),(9851,8340),(9852,8341),(9853,8343),(9854,8345),(9855,8346),(9856,8347),(9857,8348),(9858,8349),(9859,8350),(9860,8352),(9861,8353),(9862,8354),(9863,8355),(9864,8356),(9865,8357),(9866,8358),(9867,8359),(9868,8360),(9869,8361),(9870,8362),(9871,8363),(9872,8364),(9873,8365),(9874,8366),(9875,8367),(9876,8368),(9877,8369),(9878,8370),(9879,8371),(9880,8372),(9881,8373),(9882,8374),(9883,8375),(9884,8376),(9885,8377),(9886,8378),(9887,8379),(9888,8380),(9889,8381),(9890,8382),(9891,8383),(9892,8384),(9893,8385),(9894,8386),(9895,8387),(9896,8388),(9897,8389),(9898,8390),(9899,8391),(9900,8392),(9901,8393),(9902,8394),(9903,8395),(9904,8396),(9905,8397),(9906,8398),(9907,8399),(9908,8400),(9909,8401),(9910,8402),(9911,8403),(9912,8404),(9913,8405),(9915,8407),(9916,8408),(9918,8415),(9920,8416),(9922,8417),(9923,8418),(9924,8419),(9927,8420),(9928,8421),(9929,8422),(9930,8423),(9931,8424),(9934,8426),(9935,8428),(9937,8431),(9938,8432),(9940,8433),(9942,8434),(9944,8437),(9945,8438),(9946,8439),(9948,8440),(9949,8441),(9950,8442),(9951,8443),(9954,8444),(9955,8445),(9956,8446),(9958,8447),(9960,8448),(9961,8449),(9962,8450),(9963,8451),(9966,8452),(9967,8454),(9969,8457),(9970,8459),(9972,8462),(9973,8463),(9974,8464),(9975,8465),(9976,8466),(9979,8467),(9980,8468),(9982,8472),(9984,8473),(9985,8474),(9988,8475),(9989,8476),(9990,8477),(9991,8478),(9994,8480),(9996,8482),(9997,8484),(9998,8485),(9999,8486),(10000,8487),(10001,8488),(10002,8489),(10003,8490),(10004,8491),(10005,8492),(10006,8493),(10007,8495),(10008,8498),(10012,8501),(10013,8502),(10014,8503),(10015,8504),(10016,8505),(10017,8506),(10018,8507),(10019,8508),(10020,8509),(10021,8510),(10022,8511),(10023,8512),(10024,8513),(10025,8514),(10026,8515),(10027,8516),(10028,8517),(10029,8518),(10030,8519),(10031,8520),(10032,8521),(10033,8522),(10034,8523),(10035,8524),(10036,8525),(10037,8526),(10038,8527),(10039,8528),(10040,8529),(10041,8530),(10042,8531),(10043,8532),(10044,8533),(10045,8534),(10046,8535),(10047,8536),(10048,8537),(10049,8538),(10050,8539),(10051,8541),(10052,8542),(10053,8543),(10054,8544),(10055,8545),(10056,8546),(10057,8547),(10058,8549),(10060,8550),(10062,8551),(10065,8552),(10068,8553),(10072,8554),(10074,8555),(10076,8556),(10078,8558),(10079,8559),(10082,8560),(10083,8561),(10084,8562),(10085,8563),(10086,8564),(10087,8565),(10088,8567),(10090,8568),(10092,8569),(10094,8570),(10096,8571),(10098,8572),(10100,8573),(10102,8574),(10104,8575),(10105,8576),(10106,8577),(10107,8579),(10108,8580),(10109,8582),(10110,8583),(10111,8585),(10113,8586),(10115,8587),(10117,8588),(10119,8589),(10121,8590),(10123,8591),(10125,8592),(10127,8593),(10129,8594),(10131,8595),(10133,8596),(10135,8597),(10137,8598),(10139,8599),(10141,8600),(10143,8601),(10145,8602),(10147,8603),(10149,8604),(10150,8605),(10151,8607),(10153,8608),(10155,8609),(10157,8610),(10158,8611),(10159,8613),(10160,8614),(10161,8615),(10163,8616),(10164,8618),(10166,8619),(10168,8620),(10170,8621),(10172,8622),(10174,8623),(10176,8624),(10177,8625),(10178,8627),(10180,8628),(10182,8629),(10184,8630),(10186,8633),(10188,8634),(10189,8635),(10190,8636),(10191,8637),(10192,8638),(10193,8639),(10194,8640),(10195,8641),(10196,8642),(10197,8643),(10198,8644),(10199,8645),(10200,8646),(10201,8648),(10202,8649),(10203,8650),(10204,8651),(10205,8652),(10206,8653),(10207,8654),(10208,8655),(10209,8656),(10210,8657),(10212,8658),(10213,8660),(10214,8661),(10215,8664),(10216,8665),(10217,8666),(10218,8667),(10219,8668),(10220,8669),(10221,8670),(10222,8671),(10223,8672),(10224,8673),(10225,8674),(10226,8675),(10227,8676),(10228,8677),(10229,8678),(10230,8679),(10231,8680),(10232,8681),(10233,8682),(10234,8683),(10235,8684),(10236,8685),(10237,8686),(10238,8687),(10239,8688),(10240,8689),(10241,8690),(10242,8691),(10243,8692),(10245,8693),(10246,8694),(10247,8695),(10248,8696),(10249,8697),(10250,8698),(10251,8699),(10252,8700),(10258,8701),(10260,8702),(10261,8703),(10262,8704),(10263,8705),(10264,8706),(10265,8707),(10267,8708),(10271,8709),(10274,8710),(10278,8711),(10279,8712),(10283,8713),(10284,8715),(10285,8716),(10286,8717),(10288,8718),(10290,8719),(10293,8720),(10294,8721),(10295,8724),(10296,8725),(10297,8726),(10298,8727),(10299,8728),(10300,8729),(10301,8730),(10302,8731),(10303,8732),(10304,8733),(10305,8734),(10306,8735),(10307,8736),(10308,8737),(10309,8738),(10310,8739),(10311,8740),(10312,8741),(10313,8742),(10314,8743),(10315,8744),(10316,8745),(10317,8746),(10318,8747),(10319,8748),(10320,8749),(10321,8750),(10322,8751),(10323,8752),(10324,8753),(10326,8754),(10327,8755),(10328,8756),(10329,8757),(10330,8758),(10331,8759),(10332,8760),(10333,8761),(10334,8762),(10335,8763),(10336,8764),(10337,8765),(10338,8766),(10339,8767),(10340,8768),(10341,8769),(10342,8770),(10343,8771),(10344,8772),(10345,8773),(10346,8774),(10347,8775),(10348,8776),(10349,8777),(10350,8778),(10351,8779),(10352,8780),(10353,8781),(10354,8782),(10355,8783),(10356,8784),(10357,8785),(10358,8786),(10359,8787),(10360,8788),(10361,8789),(10362,8790),(10363,8791),(10364,8792),(10365,8793),(10366,8794),(10367,8795),(10368,8796),(10369,8797),(10370,8798),(10371,8799),(10372,8800),(10373,8801),(10374,8802),(10375,8803),(10376,8804),(10377,8805),(10378,8806),(10379,8807),(10380,8808),(10381,8809),(10382,8810),(10383,8811),(10384,8812),(10385,8813),(10386,8814),(10387,8815),(10388,8816),(10389,8817),(10390,8818),(10391,8819),(10392,8820),(10393,8821),(10394,8822),(10395,8823),(10396,8824),(10397,8825),(10398,8826),(10399,8827),(10400,8828),(10401,8829),(10402,8830),(10403,8831),(10404,8832),(10405,8833),(10406,8834),(10407,8835),(10408,8836),(10409,8837),(10410,8838),(10411,8839),(10412,8840),(10413,8841),(10414,8842),(10415,8843),(10416,8844),(10417,8845),(10418,8846),(10419,8847),(10420,8848),(10421,8849),(10422,8852),(10423,8853),(10424,8854),(10425,8855),(10426,8857),(10427,8858),(10428,8859),(10429,8860),(10430,8861),(10431,8862),(10432,8863),(10433,8864),(10434,8865),(10437,8866),(10438,8867),(10439,8868),(10440,8869),(10443,8870),(10444,8871),(10445,8872),(10446,8873),(10447,8874),(10448,8875),(10449,8876),(10450,8877),(10451,8878),(10452,8879),(10453,8880),(10454,8881),(10455,8882),(10456,8883),(10457,8884),(10458,8885),(10459,8886),(10460,8887),(10461,8888),(10462,8889),(10463,8890),(10464,8891),(10465,8893),(10466,8894),(10467,8895),(10468,8897),(10469,8898),(10470,8899),(10471,8901),(10473,8903),(10474,8904),(10475,8906),(10476,8907),(10477,8908),(10478,8909),(10479,8910),(10480,8911),(10481,8912),(10482,8913),(10483,8914),(10484,8916),(10485,8917),(10486,8918),(10487,8920),(10488,8921),(10489,8922),(10490,8923),(10491,8925),(10492,8926),(10494,8927),(10495,8928),(10496,8929),(10497,8930),(10498,8931),(10500,8932),(10501,8933),(10503,8935),(10504,8936),(10505,8937),(10506,8938),(10507,8939),(10508,8940),(10510,8941),(10512,8942),(10513,8943),(10514,8944),(10515,8946),(10516,8947),(10517,8948),(10518,8949),(10519,8951),(10520,8952),(10521,8953),(10522,8954),(10523,8955),(10524,8956),(10525,8957),(10526,8958),(10528,8961),(10529,8962),(10530,8964),(10531,8965),(10533,8968),(10534,8969),(10536,8972),(10537,8974),(10538,8977),(10539,8978),(10540,8979),(10541,8980),(10542,8981),(10543,8983),(10544,8987),(10545,8988),(10546,8989),(10547,8990),(10549,8991),(10550,8992),(10551,8993),(10552,8994),(10554,8995),(10555,8996),(10556,8997),(10557,8998),(10559,8999),(10563,9001),(10566,9002),(10569,9003),(10571,9008),(10572,9009),(10573,9010),(10574,9011),(10575,9012),(10576,9013),(10577,9015),(10578,9016),(10579,9017),(10581,9018),(10584,9019),(10585,9021),(10587,9023),(10588,9024),(10589,9025),(10591,9026),(10594,9027),(10595,9030),(10596,9031),(10597,9032),(10598,9033),(10599,9036),(10600,9037),(10601,9038),(10602,9039),(10603,9040),(10604,9041),(10605,9042),(10606,9043),(10607,9044),(10608,9045),(10609,9046),(10610,9047),(10611,9048),(10612,9049),(10613,9050),(10619,9052),(10620,9053),(10622,9055),(10623,9056),(10624,9057),(10625,9058),(10626,9059),(10627,9061),(10628,9062),(10629,9063),(10630,9064),(10631,9066),(10632,9067),(10633,9069),(10634,9070),(10635,9073),(10636,9074),(10637,9075),(10638,9076),(10639,9077),(10640,9078),(10641,9079),(10642,9080),(10643,9082),(10644,9085),(10645,9086),(10646,9087),(10647,9088),(10648,9089),(10651,9090),(10652,9092),(10653,9093),(10654,9094),(10655,9095),(10656,9099),(10657,9100),(10658,9101),(10659,9102),(10660,9103),(10661,9104),(10663,9106),(10664,9107),(10665,9109),(10666,9110),(10667,9111),(10668,9112),(10669,9113),(10670,9114),(10671,9115),(10672,9116),(10673,9117),(10674,9118),(10676,9119),(10679,9120),(10680,9122),(10681,9124),(10682,9125),(10683,9126),(10684,9127),(10686,9128),(10689,9129),(10690,9131),(10691,9133),(10692,9134),(10694,9136),(10695,9137),(10696,9138),(10698,9139),(10700,9141),(10701,9142),(10704,9143),(10705,9145),(10706,9146),(10709,9147),(10710,9148),(10713,9149),(10714,9150),(10716,9154),(10717,9155),(10718,9156),(10719,9157),(10720,9158),(10722,9159),(10723,9160),(10724,9162),(10725,9165),(10726,9166),(10727,9167),(10728,9168),(10729,9169),(10730,9170),(10731,9171),(10733,9172),(10736,9173),(10737,9175),(10738,9177),(10739,9178),(10740,9179),(10741,9180),(10743,9181),(10746,9182),(10747,9184),(10748,9186),(10749,9189),(10750,9190),(10751,9191),(10753,9192),(10754,9196),(10757,9197),(10764,9198),(10768,9199),(10774,9200),(10779,9201),(10783,9202),(10791,9203),(10802,9204),(10810,9205),(10818,9206),(10821,9207),(10827,9208),(10831,9209),(10834,9210),(10840,9211),(10843,9212),(10847,9213),(10859,9214),(10861,9215),(10866,9216),(10868,9217),(10872,9218),(10879,9219),(10884,9220),(10890,9221),(10892,9222)]
if __name__ == '__main__':
    _run_main(main, 2)
