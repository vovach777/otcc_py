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
block_depth = 0
glb_name = 0
glb_hnext = 0
glb_hhead = 0
fn_hnext = 0
fn_hhead = 0
id_hhead = 0
id_hnext = 0
id_off = 0
id_tok = 0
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
    nb = _cast(_malloc(new_cap * 4, 308), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 310)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 319), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 321)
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
    if c == 95:
        if pool_eq_lit(start, 95, 66, 105, 116, 73, 110, 116, 0):
            return 139
        return 3
    return 3

def intern_id(start, h):
    global pool_len, id_hnext, id_off, id_tok, n_id, id_cap
    i = id_hhead[h if h >= 0 else _neg(id_hhead, h)]
    while i >= 0:
        if pool_eq(id_off[i if i >= 0 else _neg(id_off, i)], start):
            pool_len = start
            return i
        i = id_hnext[i if i >= 0 else _neg(id_hnext, i)]
    if n_id >= id_cap:
        id_cap = id_cap * 2
        id_hnext = grow_i32(id_hnext, n_id, id_cap)
        id_off = grow_i32(id_off, n_id, id_cap)
        id_tok = grow_i32(id_tok, n_id, id_cap)
    idx = ((n_id := n_id + 1) - 1)
    id_off[idx if idx >= 0 else _neg(id_off, idx)] = start
    id_tok[idx if idx >= 0 else _neg(id_tok, idx)] = c_kw_tok(start)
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
    if_raw = _cast(_malloc(rcap * 4, 1601), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1652), _I32)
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
    _free(if_raw, 1673)
    _free(if_exp_buf, 1674)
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
                fname = _cast(_malloc(256, 1812), 'B')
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
                pbuf = _cast(_malloc(512, 1849), 'B')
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
                _free(pbuf, 1880)
                _free(fname, 1881)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 1890), _I32)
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
                _free(hbuf, 1916)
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
            _L1_v = 0
            if in_ch(src_pos) == 92:
                src_pos += 1
                _L1_v = parse_esc()
            else:
                _L1_v = in_ch(src_pos)
                src_pos += 1
            if 1 if src_pos < src_len and in_ch(src_pos) == 39 else 0:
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
            h = 0
            while src_pos < src_len:
                _L2_ch = in_ch(src_pos)
                if 1 if (0 if is_alpha(_L2_ch) else 1) and (0 if is_digit(_L2_ch) else 1) else 0:
                    break
                if pool_len >= pool_cap:
                    pool_cap = pool_cap * 2
                    pool = grow_i32(pool, pool_len, pool_cap)
                pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = _L2_ch
                h = h * 31 + _L2_ch & 4095
                src_pos += 1
            if pool_len >= pool_cap:
                pool_cap = pool_cap * 2
                pool = grow_i32(pool, pool_len, pool_cap)
            pool[_i0 if (_i0 := ((pool_len := pool_len + 1) - 1)) >= 0 else _neg(pool, _i0)] = 0
            id = intern_id(start, h)
            ioff = id_off[id if id >= 0 else _neg(id_off, id)]
            midx = find_mac(ioff)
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
    floc = _cast(_malloc(floc_cap * 4, 3157), _I32)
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
            _L1_id_s = ft_id[k]
            if after_type:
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
    _free(floc, 3249)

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

def scan_fn_nonneg(pnames, nparams):
    global nn_loc_name, n_nn_loc, nn_loc_cap
    n_nn_loc = 0
    c_cap = 128
    cname = _cast(_malloc(c_cap * 4, 3289), _I32)
    cok = _cast(_malloc(c_cap * 4, 3290), _I32)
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
                    if pnames[pi] == id_s:
                        is_p = 1
                    pi += 1
                dup = -1
                ci = 0
                while ci < nc:
                    if cname[ci] == id_s:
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
            _L1_ci = 0
            while _L1_ci < nc:
                if 1 if cok[_L1_ci] and cname[_L1_ci] == id_s else 0:
                    if prev_t == 29:
                        cok[_L1_ci] = 0
                        break
                    if k + 1 < k_end:
                        nt = ft_tok[k + 1]
                        if nt == 29:
                            cok[_L1_ci] = 0
                        elif nt == 28:
                            pass
                        elif nt == 30:
                            if 0 if is_nonneg_atom_tok(k + 2, k_end) else 1:
                                cok[_L1_ci] = 0
                        elif nt == 61:
                            if 0 if is_nonneg_rhs_tok(k + 2, k_end, cname[_L1_ci]) else 1:
                                cok[_L1_ci] = 0
                        elif 1 if nt >= 31 and nt <= 36 else 0:
                            cok[_L1_ci] = 0
                        elif 1 if nt >= 141 and nt <= 143 else 0:
                            cok[_L1_ci] = 0
                    break
                _L1_ci += 1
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
    _free(cname, 3398)
    _free(cok, 3399)

def is_ssa_loc(name_off):
    i = 0
    while i < n_ssa_loc:
        if ssa_loc_name[i] == name_off:
            return 1
        i += 1
    return 0

def scan_fn_ssa(pnames, nparams):
    global ssa_loc_name, n_ssa_loc, ssa_loc_cap
    n_ssa_loc = 0
    cap = 128
    nm = _cast(_malloc(cap * 4, 3417), _I32)
    wcnt = _cast(_malloc(cap * 4, 3418), _I32)
    wpos = _cast(_malloc(cap * 4, 3419), _I32)
    fpos = _cast(_malloc(cap * 4, 3420), _I32)
    bad = _cast(_malloc(cap * 4, 3421), _I32)
    nc = 0
    k = 1
    k_end = fn_end_pos
    in_decl = 0
    while k < k_end:
        t = ft_tok[k]
        if 1 if (1 if t == 59 or t == 123 else 0) or t == 125 else 0:
            in_decl = 0
            k += 1
            continue
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if t == 10 or t == 130 else 0) or t == 131 else 0) or t == 132 else 0) or t == 133 else 0) or t == 137 else 0) or t == 138 else 0) or t == 139 else 0:
            if 1 if (1 if t == 139 and k + 1 < k_end else 0) and ft_tok[k + 1] == 40 else 0:
                pd = 1
                k += 2
                while 1 if k < k_end and pd > 0 else 0:
                    if ft_tok[k] == 40:
                        pd += 1
                    elif ft_tok[k] == 41:
                        pd -= 1
                    k += 1
                in_decl = 1
                continue
            in_decl = 1
            k += 1
            continue
        if t == 42:
            k += 1
            continue
        if t == 3:
            id = ft_id[k]
            is_p = 0
            pi = 0
            while pi < nparams:
                if pnames[pi] == id:
                    is_p = 1
                    break
                pi += 1
            ci = -1
            j = 0
            while j < nc:
                if nm[j] == id:
                    ci = j
                    break
                j += 1
            if 1 if (1 if (1 if in_decl and (0 if is_p else 1) else 0) and (0 if is_esc_name(id) else 1) else 0) and (1 if k + 1 >= k_end or (1 if ft_tok[k + 1] != 91 and ft_tok[k + 1] != 40 else 0) else 0) else 0:
                if ci < 0:
                    if nc >= cap:
                        cap = cap * 2
                        nm = grow_i32(nm, nc, cap)
                        wcnt = grow_i32(wcnt, nc, cap)
                        wpos = grow_i32(wpos, nc, cap)
                        fpos = grow_i32(fpos, nc, cap)
                        bad = grow_i32(bad, nc, cap)
                    ci = ((nc := nc + 1) - 1)
                    nm[ci if ci >= 0 else _neg(nm, ci)] = id
                    wcnt[ci if ci >= 0 else _neg(wcnt, ci)] = 0
                    wpos[ci if ci >= 0 else _neg(wpos, ci)] = -1
                    fpos[ci if ci >= 0 else _neg(fpos, ci)] = -1
                    bad[ci if ci >= 0 else _neg(bad, ci)] = 0
                else:
                    bad[ci if ci >= 0 else _neg(bad, ci)] = 1
                if 1 if k + 1 < k_end and ft_tok[k + 1] == 61 else 0:
                    _ainc(wcnt, ci, 1)
                    wpos[ci if ci >= 0 else _neg(wpos, ci)] = k
                    in_decl = 0
                    k += 2
                    continue
                if 1 if k + 1 < k_end and ft_tok[k + 1] == 44 else 0:
                    k += 2
                    continue
                in_decl = 0
                k += 1
                continue
            if ci >= 0:
                prev_t = ft_tok[_i0 if (_i0 := k - 1) >= 0 else _neg(ft_tok, _i0)] if k > 0 else 0
                nt = ft_tok[k + 1] if k + 1 < k_end else 0
                if 1 if prev_t == 28 or prev_t == 29 else 0:
                    bad[ci if ci >= 0 else _neg(bad, ci)] = 1
                elif nt == 61:
                    _ainc(wcnt, ci, 1)
                    if wcnt[ci if ci >= 0 else _neg(wcnt, ci)] == 1:
                        wpos[ci if ci >= 0 else _neg(wpos, ci)] = k
                    else:
                        bad[ci if ci >= 0 else _neg(bad, ci)] = 1
                elif 1 if (1 if (1 if nt == 28 or nt == 29 else 0) or (1 if nt >= 30 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                    bad[ci if ci >= 0 else _neg(bad, ci)] = 1
                else:
                    if fpos[ci if ci >= 0 else _neg(fpos, ci)] < 0:
                        fpos[ci if ci >= 0 else _neg(fpos, ci)] = k
                    if 1 if wpos[ci if ci >= 0 else _neg(wpos, ci)] >= 0 and k > wpos[ci if ci >= 0 else _neg(wpos, ci)] else 0:
                        q = wpos[ci if ci >= 0 else _neg(wpos, ci)] + 1
                        same_stmt = 1
                        while q < k:
                            if 1 if (1 if ft_tok[q if q >= 0 else _neg(ft_tok, q)] == 59 or ft_tok[q if q >= 0 else _neg(ft_tok, q)] == 123 else 0) or ft_tok[q if q >= 0 else _neg(ft_tok, q)] == 125 else 0:
                                same_stmt = 0
                                break
                            q += 1
                        if same_stmt:
                            bad[ci if ci >= 0 else _neg(bad, ci)] = 1
        k += 1
    i = 0
    while i < nc:
        if 1 if (1 if (0 if bad[i] else 1) and wcnt[i] == 1 else 0) and (1 if fpos[i] < 0 or fpos[i] > wpos[i] else 0) else 0:
            if n_ssa_loc >= ssa_loc_cap:
                ssa_loc_cap = ssa_loc_cap * 2
                ssa_loc_name = grow_i32(ssa_loc_name, n_ssa_loc, ssa_loc_cap)
            ssa_loc_name[_i0 if (_i0 := ((n_ssa_loc := n_ssa_loc + 1) - 1)) >= 0 else _neg(ssa_loc_name, _i0)] = nm[i]
        i += 1
    _free(nm, 3521)
    _free(wcnt, 3521)
    _free(wpos, 3521)
    _free(fpos, 3521)
    _free(bad, 3521)

def find_fn(name_off):
    i = fn_hhead[id_bucket(name_off)]
    r = -1
    while i >= 0:
        if fn_name[i if i >= 0 else _neg(fn_name, i)] == name_off:
            r = i
        i = fn_hnext[i if i >= 0 else _neg(fn_hnext, i)]
    return r

def reg_fn(name_off, ret_kind, ret_bt, def_kind, is_stat, dline):
    global fn_hnext, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, n_fn, fn_cap, err_count, fn_out_s, fn_out_e, fn_live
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, inl_sp, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, n_eu_calls, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, cg_from, cg_to, n_cg, cg_cap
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
            args = _cast(_malloc(32 * 4, 3788), _I32)
            arg_precs = _cast(_malloc(32 * 4, 3789), _I32)
            arg_bts = _cast(_malloc(32 * 4, 3790), _I32)
            arg_ptrs = _cast(_malloc(32 * 4, 3791), _I32)
            arg_cs = _cast(_malloc(32 * 4, 3792), _I32)
            arg_cvs = _cast(_malloc(32 * 4, 3793), _I32)
            arg_hrs = _cast(_malloc(32 * 4, 3794), _I32)
            arg_rlos = _cast(_malloc(32 * 4, 3795), _I32)
            arg_rhis = _cast(_malloc(32 * 4, 3796), _I32)
            arg_nns = _cast(_malloc(32 * 4, 3797), _I32)
            arg_vars = _cast(_malloc(32 * 4, 3798), _I32)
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
                            arg_hrs[nargs] = 0
                            arg_rlos[nargs] = 0
                            arg_rhis[nargs] = 0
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
                    ae_arg = parse_assign()
                    ae_arg = e_mat_cur(ae_arg)
                    args[nargs] = ae_arg
                    arg_precs[nargs] = expr_prec
                    arg_bts[nargs] = expr_bt
                    arg_ptrs[nargs] = expr_is_ptr
                    arg_cs[nargs] = expr_is_const
                    arg_cvs[nargs] = expr_cval
                    arg_hrs[nargs] = expr_has_rng
                    arg_rlos[nargs] = expr_lo
                    arg_rhis[nargs] = expr_hi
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
                _L2_s = epos
                ech(40)
                ecopy_p(args[0], arg_precs[0], 8)
                e_s6(32, 38, 32, 52, 50, 57)
                e_s6(52, 57, 54, 55, 50, 57)
                e_s6(53, 41, 46, 98, 105, 116)
                e_s6(95, 108, 101, 110, 103, 116)
                e_s4(104, 40, 41, 0)
                eend()
                _free(args, 3880)
                _free(arg_precs, 3880)
                _free(arg_bts, 3880)
                _free(arg_ptrs, 3880)
                _free(arg_cs, 3881)
                _free(arg_cvs, 3881)
                _free(arg_hrs, 3881)
                _free(arg_rlos, 3881)
                _free(arg_rhis, 3881)
                _free(arg_nns, 3881)
                _free(arg_vars, 3881)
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
                bind_names = _cast(_malloc(32 * 4, 3898), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 3899), _I32)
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
                    need_pconv = 1 if (1 if (1 if (1 if (1 if pp == 0 and pb != 1 else 0) and pb != 7 else 0) and needs_conv(arg_bts[k if k >= 0 else _neg(arg_bts, k)], pb) else 0) and (0 if (1 if arg_hrs[k if k >= 0 else _neg(arg_hrs, k)] and rng_fits_bt(arg_rlos[k if k >= 0 else _neg(arg_rlos, k)], arg_rhis[k if k >= 0 else _neg(arg_rhis, k)], pb) else 0) else 1) else 0) else 0
                    ae = args[k if k >= 0 else _neg(args, k)]
                    aprec = arg_precs[k if k >= 0 else _neg(arg_precs, k)]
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
                    if 1 if (1 if arg_cs[k if k >= 0 else _neg(arg_cs, k)] and (0 if need_pconv else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if arg_vars[k if k >= 0 else _neg(arg_vars, k)] and (0 if need_pconv else 1) else 0) and (0 if body_impure else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if (0 if need_pconv else 1) and uses == 1 else 0) and nargs == 1 else 0) and (1 if arg_vars[k if k >= 0 else _neg(arg_vars, k)] or (0 if body_br else 1) else 0) else 0:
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
                        sub_c[sub_len if sub_len >= 0 else _neg(sub_c, sub_len)] = arg_cs[k if k >= 0 else _neg(arg_cs, k)]
                        sub_cv[sub_len if sub_len >= 0 else _neg(sub_cv, sub_len)] = arg_cvs[k if k >= 0 else _neg(arg_cvs, k)]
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
                    sub_nn[sub_len if sub_len >= 0 else _neg(sub_nn, sub_len)] = 1 if (1 if pp == 0 and (1 if bt_is_uns(pb) or (1 if (0 if need_pconv else 1) and arg_nns[k if k >= 0 else _neg(arg_nns, k)] else 0) else 0) else 0) else 0
                    if 1 if (1 if pp == 0 and (0 if need_pconv else 1) else 0) and arg_hrs[k if k >= 0 else _neg(arg_hrs, k)] else 0:
                        sub_hr[sub_len if sub_len >= 0 else _neg(sub_hr, sub_len)] = 1
                        sub_rlo[sub_len if sub_len >= 0 else _neg(sub_rlo, sub_len)] = arg_rlos[k if k >= 0 else _neg(arg_rlos, k)]
                        sub_rhi[sub_len if sub_len >= 0 else _neg(sub_rhi, sub_len)] = arg_rhis[k if k >= 0 else _neg(arg_rhis, k)]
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
                _free(bind_names, 4049)
                _free(bind_exprs, 4049)
                _free(args, 4050)
                _free(arg_precs, 4050)
                _free(arg_bts, 4050)
                _free(arg_ptrs, 4050)
                _free(arg_cs, 4051)
                _free(arg_cvs, 4051)
                _free(arg_hrs, 4051)
                _free(arg_rlos, 4051)
                _free(arg_rhis, 4051)
                _free(arg_nns, 4051)
                _free(arg_vars, 4051)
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
                ecopy(args[i])
                i += 1
            if 1 if is_mem_fn(name) and (0 if opt_no_asan else 1) else 0:
                if nargs > 0:
                    ech(44)
                    ech(32)
                e_int(src_line)
            ech(41)
            eend()
            _free(args, 4091)
            _free(arg_precs, 4091)
            _free(arg_bts, 4091)
            _free(arg_ptrs, 4091)
            _free(arg_cs, 4092)
            _free(arg_cvs, 4092)
            _free(arg_hrs, 4092)
            _free(arg_rlos, 4092)
            _free(arg_rhis, 4092)
            _free(arg_nns, 4092)
            _free(arg_vars, 4092)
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
    global epos, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, in_sizeof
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
        if is_type_tok(tok):
            _L3_bt = parse_base_type()
            _L4_is_p = 0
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
    if tok == 3:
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
                ihr = expr_has_rng
                ilo = expr_lo
                ihi = expr_hi
                idir = expr_dirty
                o_str(_str(b" = _slot("))
                print_fmt_tok(bt)
                o_str(_str(b", "))
                o_conv_to(init, iprec, ibt, idir, ihr, ilo, ihi, bt)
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
            _L1_init = parse_assign()
            _L2_ibt = expr_bt
            _L3_iprec = expr_prec
            _L4_ihr = expr_has_rng
            _L5_ilo = expr_lo
            _L6_ihi = expr_hi
            _L7_idir = expr_dirty
            if 1 if (1 if pk != 0 and pk != 7 else 0) and expr_is_ptr != pk else 0:
                o_str(_str(b" = _cast("))
                print_ebuf(_L1_init)
                o_str(_str(b", "))
                print_fmt_tok(pk)
                o_ch(41)
                nl()
            elif pk == 0:
                o_str(_str(b" = "))
                o_conv_to(_L1_init, _L3_iprec, _L2_ibt, _L7_idir, _L4_ihr, _L5_ilo, _L6_ihi, bt)
                nl()
                s_li = n_loc - 1
                if is_ssa_loc(name):
                    if 1 if (1 if _L4_ihr and (0 if _L7_idir else 1) else 0) and (1 if (0 if needs_conv(_L2_ibt, bt) else 1) or rng_fits_bt(_L5_ilo, _L6_ihi, bt) else 0) else 0:
                        loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                        loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = _L5_ilo
                        loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = _L6_ihi
                    elif bt_has_safe_rng(bt):
                        loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 1
                        loc_rlo[s_li if s_li >= 0 else _neg(loc_rlo, s_li)] = bt_rng_lo(bt)
                        loc_rhi[s_li if s_li >= 0 else _neg(loc_rhi, s_li)] = bt_rng_hi(bt)
                    else:
                        loc_has_rng[s_li if s_li >= 0 else _neg(loc_has_rng, s_li)] = 0
            else:
                o_str(_str(b" = "))
                print_ebuf(_L1_init)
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
    global epos, n_loc, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, loop_depth, outer_loop_start, indent, for_id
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
            cond_off = e_mat_cur(cond_off)
        expect(59)
        clen = 0
        if has_cond:
            while ebuf[_i0 if (_i0 := cond_off + clen) >= 0 else _neg(ebuf, _i0)] != 0:
                clen += 1
        cond_save = _cast(_malloc((clen + 1) * 4, 6643), _I32)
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
            emit_indent()
            emit_expr_stmt_body()
            nl()
            epos = 0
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
            indent += 1
            parse_stmt_or_block()
            indent -= 1
            loop_depth -= 1
            outer_loop_start = saved_ols3
        _free(cond_save, 6756)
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, n_seen_loc, loc_uid, block_depth, glb_name, glb_hnext, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, n_glb, glb_cap, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, n_esc, n_nn_loc, fn_has_stack, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_ret_bt, cur_fn_ret_ptr, cur_fn_idx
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
            pnames = _cast(_malloc(32 * 4, 6881), _I32)
            pptr = _cast(_malloc(32 * 4, 6882), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 6883), _I32)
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
                _free(pnames, 6928)
                _free(pptr, 6929)
                _free(pbt_arr, 6930)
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
                scan_fn_ssa(pnames, nparams)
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
            _free(pnames, 7091)
            _free(pptr, 7092)
            _free(pbt_arr, 7093)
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
            init_hr = 0
            init_lo = 0
            init_hi = 0
            init_dir = 0
            if tok == 61:
                next_tok()
                has_init = 1
                epos = 0
                init_e = parse_expr()
                init_prec = expr_prec
                init_bt = expr_bt
                init_hr = expr_has_rng
                init_lo = expr_lo
                init_hi = expr_hi
                init_dir = expr_dirty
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
        _free(dead_to, 7784)
    dead_to = _cast(_malloc((out_len + 1) * 4, 7785), _I32)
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
        _free(dead_to, 7866)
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, block_depth, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_tok, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_cap, opt_no_inline, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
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
    src = _cast(_malloc(src_cap * 4, 8033), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 8035), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 8037), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 8039), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 8041), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 8042), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 8043), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 8044), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 8045), _I32)
    loc_py = _cast(_malloc(loc_cap * 4, 8046), _I32)
    loc_has_rng = _cast(_malloc(loc_cap * 4, 8047), _I32)
    loc_rlo = _cast(_malloc(loc_cap * 4, 8048), _I32)
    loc_rhi = _cast(_malloc(loc_cap * 4, 8049), _I32)
    ssa_loc_cap = 128
    ssa_loc_name = _cast(_malloc(ssa_loc_cap * 4, 8051), _I32)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _cast(_malloc(seen_loc_cap * 4, 8054), _I32)
    n_seen_loc = 0
    loc_uid = 0
    block_depth = 0
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 8059), _I32)
    glb_hnext = _cast(_malloc(glb_cap * 4, 8060), _I32)
    glb_hhead = _cast(_malloc(4096 * 4, 8061), _I32)
    fn_hhead = _cast(_malloc(4096 * 4, 8062), _I32)
    id_hhead = _cast(_malloc(4096 * 4, 8063), _I32)
    hi = 0
    while hi < 4096:
        glb_hhead[hi] = -1
        fn_hhead[hi] = -1
        id_hhead[hi] = -1
        hi += 1
    id_cap = 1024
    n_id = 0
    id_hnext = _cast(_malloc(id_cap * 4, 8066), _I32)
    id_off = _cast(_malloc(id_cap * 4, 8067), _I32)
    id_tok = _cast(_malloc(id_cap * 4, 8068), _I32)
    glb_ptr = _cast(_malloc(glb_cap * 4, 8069), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 8070), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 8071), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 8072), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 8073), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 8074), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 8075), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 8077), _I32)
    fn_hnext = _cast(_malloc(fn_cap * 4, 8078), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 8079), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 8080), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 8081), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 8082), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 8083), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 8084), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 8085), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 8086), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 8087), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 8088), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 8089), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 8090), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 8091), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 8092), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 8093), _I32)
    fn_has_rng = _cast(_malloc(fn_cap * 4, 8094), _I32)
    fn_rlo = _cast(_malloc(fn_cap * 4, 8095), _I32)
    fn_rhi = _cast(_malloc(fn_cap * 4, 8096), _I32)
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 8100), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 8101), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 8102), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 8103), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 8104), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 8105), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 8108), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 8109), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 8110), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 8113), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 8114), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 8115), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 8116), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 8119), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 8120), _I32)
    sub_first = _cast(_malloc(sub_cap * 4, 8121), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 8122), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 8123), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 8124), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 8125), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 8126), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 8127), _I32)
    sub_hr = _cast(_malloc(sub_cap * 4, 8128), _I32)
    sub_rlo = _cast(_malloc(sub_cap * 4, 8129), _I32)
    sub_rhi = _cast(_malloc(sub_cap * 4, 8130), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 8132), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 8135), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 8138), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 8139), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 8140), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 8141), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 8142), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 8144), _I32)
    pp_taken = _cast(_malloc(64 * 4, 8145), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 8149), _I32)
    in_pos = _cast(_malloc(32 * 4, 8150), _I32)
    in_end = _cast(_malloc(32 * 4, 8151), _I32)
    in_mac = _cast(_malloc(32 * 4, 8152), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 8156), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 8157), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 8158), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 8159), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 8160), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 8161), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 8163), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 8171), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 8172), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 8173), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 8174), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 8176), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 8179), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 8180), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 8182), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 8184), _I32)
    eu_mod = _cast(_malloc(128 * 4, 8185), _I32)
    eu_read = _cast(_malloc(128 * 4, 8186), _I32)
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"899"))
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
                    _L1_ns = pool_len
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
                    def_mac_text(_L1_ns, bs, bl)
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", argv[ai])
                return 1
        else:
            arg_file_idx = ai
        ai += 1
    if arg_mod_idx >= 0:
        self_mod = pool_len
        _L2_k = 0
        while _rd(argv[arg_mod_idx if arg_mod_idx >= 0 else _neg(argv, arg_mod_idx)], _L2_k) != 0:
            pool_push(_rd(argv[arg_mod_idx if arg_mod_idx >= 0 else _neg(argv, arg_mod_idx)], ((_L2_k := _L2_k + 1) - 1)))
        pool_push(0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        _L3_k = 0
        while _rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], _L3_k) != 0:
            pool_push(_rd(argv[arg_src_idx if arg_src_idx >= 0 else _neg(argv, arg_src_idx)], ((_L3_k := _L3_k + 1) - 1)))
        pool_push(0)
    elif arg_file_idx >= 0:
        _L4_k = 0
        while _rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], _L4_k) != 0:
            pool_push(_rd(argv[arg_file_idx if arg_file_idx >= 0 else _neg(argv, arg_file_idx)], ((_L4_k := _L4_k + 1) - 1)))
        pool_push(0)
    elif self_mod >= 0:
        _L5_k = self_mod
        while pool[_L5_k if _L5_k >= 0 else _neg(pool, _L5_k)] != 0:
            pool_push(pool[_i0 if (_i0 := ((_L5_k := _L5_k + 1) - 1)) >= 0 else _neg(pool, _i0)])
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
            _L6_ch = ___fgetc(fp)
            if _L6_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = _L6_ch
        ___fclose(fp)
    else:
        while 1:
            _L7_ch = _getchar()
            if _L7_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            src[_i0 if (_i0 := ((src_len := src_len + 1) - 1)) >= 0 else _neg(src, _i0)] = _L7_ch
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
        out_buf = _cast(_malloc(out_cap, 8380), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 8381), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 8382), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 8383), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 8385), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 8386), _I32)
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
                _L8_first_ex = 1
                fi = 0
                while fi < n_fn:
                    if 1 if fn_def[fi] == 1 and (0 if fn_stat[fi] else 1) else 0:
                        if 0 if _L8_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(fn_name[fi])
                        _putchar(39)
                        _L8_first_ex = 0
                    fi += 1
                _L9_gi = 0
                while _L9_gi < n_glb:
                    if 0 if glb_stat[_L9_gi] else 1:
                        if 0 if _L8_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(glb_name[_L9_gi])
                        _putchar(39)
                        _L8_first_ex = 0
                    _L9_gi += 1
                _printf("])\n")
            if out_mode != 1:
                _printf("if __name__ == '__main__':\n")
                if opt_linebuf:
                    _printf("    _linebuf_on()\n")
                _printf("    _run_main(main, %d)\n", main_nparams)
    if dead_ready:
        _free(dead_to, 8520)
        dead_ready = 0
    if opt_compact:
        _free(out_buf, 8521)
        _free(fn_out_s, 8521)
        _free(fn_out_e, 8521)
        _free(fn_live, 8521)
        _free(cg_from, 8521)
        _free(cg_to, 8521)
    _free(src, 8522)
    _free(pool, 8522)
    _free(ebuf, 8522)
    _free(str_buf, 8522)
    _free(loc_name, 8523)
    _free(loc_ptr, 8523)
    _free(loc_bt, 8523)
    _free(loc_arr, 8523)
    _free(loc_esc, 8523)
    _free(loc_py, 8523)
    _free(loc_has_rng, 8524)
    _free(loc_rlo, 8524)
    _free(loc_rhi, 8524)
    _free(ssa_loc_name, 8524)
    _free(seen_loc, 8524)
    _free(glb_name, 8525)
    _free(glb_hnext, 8525)
    _free(glb_hhead, 8525)
    _free(fn_hhead, 8525)
    _free(id_hhead, 8526)
    _free(id_hnext, 8526)
    _free(id_off, 8526)
    _free(id_tok, 8526)
    _free(glb_ptr, 8526)
    _free(glb_bt, 8526)
    _free(glb_arr, 8526)
    _free(glb_file, 8526)
    _free(glb_line, 8526)
    _free(glb_stat, 8526)
    _free(glb_written, 8526)
    _free(fn_name, 8527)
    _free(fn_hnext, 8527)
    _free(fn_ret, 8527)
    _free(fn_ret_bt, 8527)
    _free(fn_def, 8527)
    _free(fn_file, 8527)
    _free(fn_line, 8527)
    _free(fn_stat, 8527)
    _free(fn_called, 8528)
    _free(fn_cfile, 8528)
    _free(fn_cline, 8528)
    _free(fn_is_inl, 8529)
    _free(fn_inl_pos, 8529)
    _free(fn_inl_end, 8529)
    _free(fn_inl_np, 8529)
    _free(fn_inl_pbase, 8529)
    _free(fn_inl_busy, 8529)
    _free(fn_has_rng, 8530)
    _free(fn_rlo, 8530)
    _free(fn_rhi, 8530)
    _free(inl_tok, 8531)
    _free(inl_num, 8531)
    _free(inl_id, 8531)
    _free(inl_uns, 8531)
    _free(inl_nstr, 8531)
    _free(inl_line, 8531)
    _free(inl_pname, 8532)
    _free(inl_pptr, 8532)
    _free(inl_pbt, 8532)
    _free(inl_pos_st, 8533)
    _free(inl_end_st, 8533)
    _free(inl_sbase_st, 8533)
    _free(inl_np_st, 8533)
    _free(sub_name, 8534)
    _free(sub_ebuf, 8534)
    _free(sub_first, 8534)
    _free(sub_prec, 8534)
    _free(sub_bt, 8534)
    _free(sub_ptr, 8534)
    _free(sub_nn, 8534)
    _free(sub_c, 8534)
    _free(sub_cv, 8534)
    _free(sub_hr, 8534)
    _free(sub_rlo, 8534)
    _free(sub_rhi, 8534)
    _free(esc_name, 8535)
    _free(nn_loc_name, 8535)
    _free(mac_name, 8536)
    _free(mac_body, 8536)
    _free(mac_blen, 8536)
    _free(mac_def, 8536)
    _free(mac_busy, 8536)
    _free(pp_active, 8537)
    _free(pp_taken, 8537)
    _free(in_is_pool, 8538)
    _free(in_pos, 8538)
    _free(in_end, 8538)
    _free(in_mac, 8538)
    _free(ft_tok, 8539)
    _free(ft_num, 8539)
    _free(ft_id, 8539)
    _free(ft_uns, 8539)
    _free(ft_nstr, 8539)
    _free(ft_line, 8539)
    _free(ft_sbuf, 8539)
    _free(ext_name, 8540)
    _free(ext_mod, 8540)
    _free(ext_ptr, 8540)
    _free(ext_bt, 8540)
    _free(imp_mod, 8540)
    _free(lmap_py, 8541)
    _free(lmap_c, 8541)
    _free(inc_dirs, 8541)
    _free(eu_calls, 8541)
    _free(eu_mod, 8541)
    _free(eu_read, 8541)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(232,303),(233,304),(234,305),(235,306),(236,308),(237,309),(239,310),(240,311),(242,314),(243,315),(244,316),(245,317),(246,319),(247,320),(249,321),(250,322),(252,325),(254,326),(255,327),(256,328),(257,330),(259,333),(261,334),(262,335),(263,336),(264,338),(266,341),(268,342),(269,343),(270,344),(271,346),(273,350),(274,351),(276,352),(277,353),(278,354),(280,355),(282,356),(283,358),(285,361),(286,362),(288,365),(289,366),(291,367),(293,368),(295,369),(297,370),(299,371),(301,372),(303,373),(305,374),(307,375),(309,376),(311,377),(313,378),(315,379),(317,380),(319,381),(321,382),(323,383),(325,386),(326,387),(327,388),(328,389),(330,390),(332,391),(334,392),(335,394),(336,395),(338,396),(340,397),(341,399),(342,400),(344,401),(346,402),(348,403),(349,405),(350,406),(352,407),(354,408),(356,409),(358,410),(359,412),(363,413),(367,414),(371,415),(375,416),(379,417),(383,418),(387,419),(391,420),(393,423),(395,424),(396,425),(397,426),(398,427),(399,428),(400,430),(401,432),(402,433),(403,434),(404,435),(405,436),(406,438),(407,439),(408,440),(409,441),(410,442),(411,443),(413,446),(415,447),(416,448),(417,449),(418,451),(419,452),(421,455),(422,456),(424,459),(426,460),(427,461),(428,462),(431,463),(432,464),(434,468),(436,469),(437,470),(438,471),(441,472),(442,473),(444,477),(445,478),(446,479),(447,480),(448,481),(453,482),(458,483),(459,485),(460,487),(462,488),(464,491),(465,492),(466,493),(469,496),(470,497),(471,498),(473,499),(475,500),(478,503),(479,504),(480,505),(482,506),(484,507),(486,508),(488,509),(491,512),(493,513),(494,514),(495,515),(496,516),(497,518),(498,519),(500,521),(502,525),(503,526),(504,527),(505,528),(506,529),(508,533),(509,534),(510,535),(511,536),(514,537),(515,539),(517,540),(519,543),(520,544),(521,545),(522,546),(523,547),(525,551),(526,552),(527,553),(528,554),(529,555),(531,559),(532,560),(533,563),(535,564),(537,565),(539,566),(541,567),(543,568),(545,569),(547,570),(549,571),(551,572),(553,573),(555,574),(557,575),(559,576),(561,577),(563,578),(565,579),(567,580),(569,581),(571,582),(573,583),(575,590),(576,591),(577,592),(578,593),(580,594),(581,596),(583,599),(585,600),(586,601),(589,603),(590,604),(592,608),(594,609),(595,610),(596,611),(597,612),(598,613),(599,615),(600,616),(601,617),(603,621),(604,622),(605,623),(606,624),(607,625),(609,629),(610,630),(611,631),(613,634),(615,635),(616,636),(617,637),(618,638),(620,640),(622,644),(624,645),(625,646),(626,647),(628,650),(629,651),(630,652),(631,653),(633,654),(634,656),(636,659),(638,660),(640,661),(641,662),(642,663),(643,664),(644,665),(645,667),(646,668),(648,672),(650,673),(652,674),(653,675),(654,676),(655,677),(656,678),(657,680),(658,681),(660,685),(661,686),(663,687),(665,688),(667,689),(671,690),(673,691),(675,692),(677,693),(679,694),(681,695),(683,696),(685,697),(687,698),(689,699),(691,700),(693,701),(695,702),(697,703),(699,704),(701,705),(703,706),(705,707),(707,708),(709,709),(712,710),(714,713),(716,714),(718,715),(719,716),(720,717),(721,718),(722,719),(723,720),(724,722),(725,723),(726,724),(727,725),(728,726),(730,729),(732,730),(733,731),(734,732),(736,733),(737,735),(738,736),(739,737),(740,738),(741,740),(742,741),(743,742),(744,743),(745,744),(747,747),(748,748),(749,749),(750,750),(751,751),(752,752),(753,753),(754,755),(756,758),(757,759),(758,760),(759,761),(760,762),(761,763),(762,764),(763,765),(765,766),(766,768),(767,769),(768,770),(769,771),(770,772),(771,775),(772,776),(773,778),(774,779),(775,780),(776,781),(777,783),(778,784),(779,786),(780,787),(781,788),(782,789),(783,790),(784,793),(786,796),(787,797),(788,798),(789,799),(790,800),(791,801),(792,803),(794,804),(795,805),(796,807),(797,808),(798,809),(799,810),(800,811),(801,814),(803,815),(805,818),(806,819),(807,820),(808,821),(809,822),(810,823),(812,827),(813,828),(814,829),(815,830),(816,831),(818,833),(820,837),(821,838),(822,839),(823,840),(824,841),(826,842),(827,844),(829,847),(830,848),(831,849),(832,850),(833,851),(834,852),(837,853),(840,854),(843,855),(846,856),(849,857),(850,858),(851,859),(852,860),(854,861),(855,862),(857,864),(858,866),(859,868),(861,871),(862,872),(863,873),(864,874),(866,878),(867,879),(869,880),(871,881),(873,882),(875,885),(876,886),(878,887),(880,890),(881,891),(883,892),(885,893),(887,894),(889,897),(890,898),(892,899),(894,900),(896,903),(897,904),(899,907),(901,908),(902,909),(903,910),(905,911),(907,912),(909,913),(911,914),(912,915),(913,916),(914,917),(915,918),(916,920),(917,922),(919,926),(920,927),(921,928),(922,929),(924,930),(925,932),(927,935),(928,936),(929,937),(931,938),(933,941),(935,942),(936,943),(937,944),(938,945),(939,946),(940,947),(941,949),(942,950),(943,951),(944,952),(945,953),(946,954),(947,955),(948,957),(949,958),(950,959),(951,960),(952,961),(953,962),(955,965),(956,966),(957,967),(958,968),(961,969),(962,970),(963,971),(964,972),(967,973),(968,974),(970,977),(971,978),(972,979),(975,982),(977,983),(980,986),(982,987),(984,988),(985,989),(986,990),(988,994),(990,995),(991,996),(992,997),(993,998),(994,1000),(995,1001),(997,1004),(999,1005),(1001,1006),(1002,1007),(1003,1008),(1004,1009),(1005,1010),(1007,1014),(1009,1015),(1010,1016),(1011,1017),(1012,1018),(1013,1019),(1014,1021),(1015,1022),(1016,1023),(1017,1024),(1018,1026),(1019,1027),(1020,1028),(1021,1029),(1022,1031),(1023,1032),(1024,1033),(1025,1034),(1027,1035),(1028,1037),(1029,1038),(1031,1040),(1032,1041),(1033,1042),(1034,1044),(1035,1046),(1037,1050),(1038,1051),(1040,1052),(1041,1053),(1043,1054),(1045,1055),(1047,1060),(1049,1061),(1050,1062),(1052,1063),(1053,1064),(1054,1065),(1055,1067),(1056,1068),(1057,1069),(1058,1070),(1059,1071),(1061,1072),(1062,1073),(1063,1074),(1064,1075),(1065,1077),(1066,1078),(1067,1080),(1068,1081),(1069,1082),(1070,1083),(1071,1084),(1072,1086),(1073,1087),(1074,1088),(1075,1089),(1076,1090),(1077,1091),(1078,1093),(1080,1095),(1081,1096),(1082,1098),(1083,1099),(1084,1100),(1085,1102),(1086,1103),(1088,1104),(1089,1105),(1090,1107),(1091,1108),(1092,1109),(1093,1110),(1094,1111),(1095,1112),(1096,1113),(1097,1114),(1098,1115),(1099,1116),(1100,1118),(1101,1119),(1102,1120),(1103,1121),(1104,1123),(1106,1124),(1107,1125),(1108,1126),(1109,1127),(1110,1128),(1111,1129),(1112,1131),(1113,1132),(1114,1133),(1115,1135),(1118,1137),(1119,1138),(1120,1139),(1121,1140),(1122,1143),(1123,1144),(1124,1145),(1125,1146),(1128,1147),(1129,1148),(1130,1150),(1131,1151),(1132,1152),(1133,1154),(1134,1155),(1135,1156),(1136,1158),(1137,1159),(1138,1161),(1139,1162),(1140,1163),(1141,1164),(1142,1165),(1143,1166),(1144,1167),(1145,1168),(1146,1169),(1147,1170),(1148,1171),(1149,1173),(1150,1174),(1151,1175),(1152,1177),(1153,1178),(1154,1179),(1155,1180),(1156,1181),(1157,1182),(1158,1183),(1159,1184),(1160,1186),(1161,1188),(1162,1189),(1163,1191),(1164,1192),(1165,1193),(1166,1195),(1167,1196),(1169,1199),(1171,1200),(1172,1201),(1174,1202),(1175,1203),(1176,1204),(1177,1206),(1178,1207),(1179,1208),(1180,1209),(1181,1210),(1183,1211),(1184,1213),(1187,1214),(1190,1215),(1195,1216),(1197,1219),(1199,1220),(1200,1221),(1201,1222),(1202,1223),(1203,1224),(1205,1225),(1206,1226),(1207,1227),(1208,1228),(1209,1229),(1210,1230),(1212,1231),(1213,1232),(1214,1233),(1217,1234),(1219,1236),(1220,1237),(1221,1238),(1222,1239),(1223,1241),(1224,1242),(1225,1243),(1226,1244),(1227,1245),(1229,1247),(1230,1250),(1232,1252),(1233,1255),(1234,1256),(1236,1259),(1238,1260),(1239,1261),(1240,1262),(1241,1263),(1242,1264),(1244,1265),(1245,1266),(1246,1267),(1247,1268),(1248,1269),(1249,1270),(1251,1271),(1252,1272),(1253,1273),(1255,1275),(1256,1277),(1258,1279),(1259,1282),(1260,1283),(1262,1286),(1264,1287),(1265,1288),(1266,1289),(1267,1290),(1268,1291),(1270,1292),(1271,1293),(1272,1294),(1273,1295),(1274,1296),(1275,1297),(1277,1298),(1280,1299),(1281,1300),(1282,1301),(1283,1302),(1284,1303),(1286,1304),(1289,1305),(1291,1307),(1292,1310),(1293,1311),(1295,1314),(1297,1315),(1298,1316),(1299,1317),(1300,1318),(1301,1319),(1303,1320),(1304,1321),(1305,1322),(1306,1323),(1309,1324),(1312,1325),(1315,1326),(1319,1327),(1320,1328),(1321,1329),(1322,1330),(1323,1331),(1325,1332),(1327,1333),(1330,1334),(1332,1336),(1334,1337),(1336,1338),(1339,1339),(1340,1341),(1341,1343),(1342,1344),(1344,1347),(1346,1348),(1347,1349),(1348,1350),(1349,1351),(1350,1352),(1352,1353),(1353,1354),(1354,1355),(1355,1356),(1356,1357),(1357,1358),(1358,1359),(1359,1360),(1360,1361),(1361,1362),(1362,1363),(1363,1364),(1365,1366),(1366,1369),(1367,1370),(1369,1373),(1371,1374),(1372,1375),(1373,1376),(1374,1377),(1375,1378),(1377,1379),(1378,1380),(1379,1381),(1380,1382),(1381,1383),(1382,1384),(1383,1385),(1385,1387),(1386,1390),(1387,1391),(1389,1394),(1391,1395),(1392,1396),(1393,1397),(1394,1398),(1395,1399),(1397,1400),(1398,1401),(1399,1402),(1400,1403),(1401,1404),(1403,1406),(1404,1409),(1405,1410),(1407,1413),(1409,1414),(1410,1415),(1411,1416),(1412,1417),(1413,1418),(1415,1419),(1416,1420),(1417,1421),(1418,1422),(1419,1423),(1420,1424),(1421,1425),(1423,1427),(1424,1430),(1425,1431),(1427,1434),(1429,1435),(1430,1436),(1431,1437),(1432,1438),(1433,1439),(1435,1440),(1436,1441),(1437,1442),(1438,1443),(1439,1444),(1440,1445),(1442,1446),(1443,1447),(1444,1448),(1445,1449),(1447,1451),(1448,1454),(1449,1455),(1451,1458),(1453,1459),(1454,1460),(1455,1461),(1456,1462),(1457,1463),(1459,1464),(1460,1465),(1461,1466),(1462,1467),(1463,1468),(1464,1469),(1466,1470),(1467,1471),(1468,1472),(1469,1473),(1471,1475),(1472,1478),(1473,1479),(1475,1482),(1477,1483),(1478,1484),(1479,1485),(1481,1486),(1482,1487),(1483,1488),(1484,1489),(1485,1490),(1487,1491),(1488,1492),(1489,1493),(1490,1494),(1492,1495),(1493,1496),(1494,1497),(1495,1498),(1496,1500),(1497,1501),(1499,1502),(1500,1503),(1501,1504),(1502,1505),(1503,1506),(1504,1508),(1505,1509),(1507,1512),(1509,1513),(1510,1514),(1511,1515),(1512,1517),(1514,1520),(1516,1521),(1517,1522),(1518,1523),(1519,1524),(1520,1525),(1521,1526),(1522,1527),(1523,1528),(1524,1529),(1525,1530),(1526,1531),(1527,1532),(1528,1533),(1529,1534),(1530,1535),(1531,1536),(1532,1537),(1533,1540),(1534,1542),(1535,1543),(1536,1544),(1537,1545),(1538,1546),(1539,1547),(1541,1548),(1542,1549),(1543,1551),(1544,1552),(1545,1553),(1546,1554),(1547,1555),(1550,1556),(1551,1557),(1552,1558),(1554,1559),(1555,1560),(1556,1562),(1557,1563),(1558,1564),(1559,1565),(1560,1566),(1561,1567),(1563,1568),(1564,1569),(1565,1572),(1566,1573),(1567,1574),(1569,1575),(1570,1576),(1571,1578),(1572,1580),(1573,1581),(1574,1582),(1575,1583),(1576,1584),(1578,1585),(1579,1586),(1580,1587),(1582,1589),(1583,1590),(1586,1592),(1587,1594),(1588,1595),(1590,1599),(1592,1600),(1593,1601),(1594,1602),(1595,1603),(1596,1604),(1597,1605),(1598,1606),(1599,1607),(1600,1608),(1601,1609),(1604,1611),(1605,1612),(1608,1614),(1609,1615),(1610,1616),(1611,1617),(1613,1618),(1614,1620),(1615,1621),(1616,1622),(1619,1623),(1621,1625),(1622,1626),(1623,1628),(1624,1630),(1625,1631),(1626,1632),(1629,1633),(1631,1634),(1632,1635),(1633,1636),(1636,1637),(1637,1638),(1638,1639),(1641,1640),(1642,1641),(1643,1642),(1644,1645),(1645,1647),(1648,1648),(1649,1649),(1650,1651),(1651,1652),(1652,1653),(1653,1654),(1654,1655),(1655,1657),(1659,1658),(1663,1659),(1664,1660),(1665,1661),(1666,1662),(1667,1663),(1668,1664),(1669,1665),(1670,1666),(1671,1667),(1672,1668),(1673,1672),(1677,1673),(1678,1674),(1679,1675),(1680,1676),(1682,1679),(1684,1680),(1685,1681),(1686,1682),(1687,1683),(1688,1684),(1689,1685),(1690,1686),(1691,1687),(1692,1688),(1693,1689),(1694,1690),(1695,1691),(1696,1693),(1697,1694),(1698,1695),(1699,1696),(1700,1697),(1701,1698),(1702,1699),(1703,1700),(1704,1701),(1705,1702),(1706,1703),(1707,1705),(1708,1706),(1709,1707),(1710,1708),(1711,1709),(1712,1710),(1714,1711),(1715,1712),(1716,1713),(1717,1714),(1718,1715),(1719,1717),(1720,1718),(1721,1719),(1722,1720),(1723,1721),(1724,1722),(1725,1723),(1726,1724),(1727,1725),(1728,1726),(1731,1728),(1732,1731),(1733,1732),(1734,1733),(1735,1734),(1736,1735),(1737,1737),(1738,1738),(1740,1739),(1741,1740),(1742,1741),(1743,1742),(1744,1743),(1745,1744),(1746,1745),(1748,1747),(1749,1748),(1750,1749),(1751,1750),(1752,1751),(1753,1752),(1754,1753),(1756,1755),(1757,1756),(1758,1757),(1759,1758),(1760,1759),(1761,1760),(1762,1761),(1763,1762),(1766,1764),(1767,1765),(1770,1767),(1771,1768),(1772,1769),(1773,1770),(1775,1771),(1776,1773),(1780,1774),(1782,1775),(1783,1777),(1784,1778),(1785,1779),(1787,1780),(1788,1781),(1789,1782),(1790,1783),(1791,1784),(1792,1785),(1793,1786),(1794,1789),(1795,1791),(1796,1792),(1797,1794),(1799,1795),(1800,1796),(1801,1797),(1803,1801),(1804,1802),(1805,1803),(1806,1804),(1807,1805),(1808,1807),(1809,1808),(1810,1809),(1811,1810),(1812,1811),(1813,1812),(1814,1813),(1815,1814),(1816,1815),(1817,1816),(1818,1817),(1819,1819),(1820,1820),(1821,1821),(1823,1822),(1824,1825),(1825,1826),(1826,1827),(1827,1828),(1829,1829),(1830,1831),(1831,1832),(1832,1833),(1833,1834),(1834,1835),(1835,1837),(1836,1839),(1837,1840),(1838,1841),(1839,1842),(1840,1843),(1841,1845),(1842,1848),(1843,1849),(1844,1850),(1845,1851),(1846,1852),(1847,1853),(1849,1854),(1850,1856),(1851,1857),(1852,1858),(1853,1859),(1856,1860),(1857,1861),(1859,1862),(1860,1863),(1861,1865),(1862,1866),(1863,1868),(1864,1869),(1865,1870),(1866,1871),(1867,1872),(1869,1873),(1871,1874),(1872,1875),(1874,1876),(1875,1877),(1876,1878),(1877,1880),(1878,1881),(1879,1882),(1880,1883),(1881,1884),(1882,1885),(1883,1886),(1884,1887),(1885,1889),(1886,1890),(1887,1891),(1888,1892),(1889,1893),(1890,1894),(1892,1895),(1893,1896),(1894,1897),(1895,1899),(1896,1900),(1897,1902),(1898,1903),(1902,1904),(1905,1905),(1907,1906),(1909,1907),(1913,1908),(1915,1909),(1916,1910),(1917,1911),(1918,1912),(1922,1913),(1925,1914),(1927,1915),(1929,1916),(1930,1917),(1931,1921),(1933,1924),(1934,1925),(1936,1926),(1938,1927),(1940,1928),(1942,1931),(1943,1932),(1945,1933),(1947,1934),(1949,1935),(1951,1936),(1953,1939),(1955,1940),(1956,1941),(1957,1942),(1958,1943),(1959,1944),(1960,1945),(1961,1946),(1962,1947),(1963,1949),(1964,1950),(1967,1951),(1968,1952),(1969,1953),(1970,1954),(1972,1956),(1973,1957),(1974,1958),(1975,1959),(1977,1963),(1979,1964),(1980,1965),(1981,1966),(1982,1967),(1983,1968),(1984,1969),(1986,1972),(1988,1973),(1989,1974),(1991,1977),(1992,1978),(1994,1979),(1996,1982),(1997,1983),(1999,1984),(2001,1987),(2002,1988),(2004,1989),(2006,1992),(2007,1993),(2008,1994),(2009,1995),(2011,1997),(2013,2001),(2014,2002),(2016,2005),(2018,2006),(2019,2007),(2020,2008),(2021,2009),(2022,2010),(2024,2012),(2025,2014),(2026,2016),(2027,2017),(2028,2018),(2029,2019),(2031,2021),(2032,2023),(2033,2025),(2034,2026),(2035,2027),(2036,2028),(2038,2029),(2039,2031),(2040,2032),(2041,2033),(2042,2034),(2043,2035),(2044,2036),(2045,2037),(2046,2038),(2047,2039),(2048,2041),(2049,2042),(2050,2044),(2051,2045),(2052,2046),(2053,2048),(2054,2049),(2055,2050),(2056,2052),(2057,2053),(2059,2054),(2060,2056),(2061,2057),(2062,2058),(2063,2059),(2065,2060),(2066,2062),(2068,2063),(2069,2065),(2070,2068),(2071,2071),(2072,2072),(2073,2073),(2074,2074),(2075,2075),(2076,2076),(2077,2077),(2078,2078),(2079,2079),(2080,2080),(2082,2081),(2083,2083),(2084,2084),(2085,2085),(2086,2086),(2087,2087),(2088,2088),(2089,2089),(2091,2090),(2093,2093),(2094,2094),(2095,2095),(2097,2096),(2098,2099),(2099,2100),(2100,2101),(2101,2102),(2102,2103),(2103,2104),(2104,2105),(2107,2106),(2110,2107),(2111,2108),(2114,2109),(2115,2111),(2116,2112),(2117,2113),(2118,2114),(2119,2116),(2120,2117),(2121,2118),(2122,2119),(2123,2120),(2124,2121),(2127,2122),(2131,2123),(2134,2124),(2136,2125),(2138,2127),(2139,2129),(2140,2130),(2141,2134),(2142,2135),(2143,2136),(2144,2137),(2145,2138),(2146,2139),(2148,2141),(2149,2142),(2150,2144),(2152,2145),(2154,2146),(2155,2147),(2156,2148),(2157,2149),(2158,2150),(2159,2154),(2160,2155),(2161,2156),(2162,2157),(2163,2158),(2164,2159),(2165,2160),(2166,2161),(2168,2163),(2169,2164),(2170,2166),(2171,2168),(2173,2169),(2174,2170),(2175,2174),(2176,2175),(2177,2176),(2178,2177),(2179,2178),(2180,2179),(2182,2180),(2185,2181),(2186,2182),(2187,2183),(2188,2185),(2191,2186),(2192,2187),(2193,2188),(2194,2191),(2195,2192),(2196,2193),(2197,2194),(2198,2195),(2199,2196),(2200,2197),(2201,2198),(2202,2200),(2203,2201),(2204,2202),(2205,2203),(2206,2204),(2207,2205),(2208,2206),(2209,2207),(2210,2208),(2211,2209),(2212,2210),(2213,2213),(2214,2214),(2215,2215),(2216,2219),(2217,2220),(2219,2221),(2223,2222),(2227,2223),(2231,2224),(2235,2225),(2239,2226),(2243,2227),(2244,2228),(2246,2229),(2250,2230),(2254,2231),(2258,2232),(2262,2233),(2266,2234),(2270,2235),(2274,2236),(2278,2237),(2282,2238),(2286,2239),(2290,2240),(2294,2241),(2298,2242),(2302,2244),(2303,2245),(2304,2246),(2306,2250),(2307,2251),(2308,2252),(2309,2253),(2310,2254),(2311,2255),(2312,2256),(2313,2257),(2314,2258),(2315,2260),(2317,2266),(2318,2267),(2320,2268),(2322,2269),(2324,2270),(2326,2273),(2327,2274),(2329,2277),(2330,2278),(2332,2279),(2334,2280),(2336,2283),(2337,2284),(2339,2285),(2341,2286),(2343,2287),(2345,2288),(2347,2289),(2349,2292),(2350,2293),(2351,2294),(2353,2295),(2355,2296),(2357,2297),(2359,2298),(2361,2301),(2362,2302),(2364,2306),(2365,2307),(2367,2308),(2369,2312),(2370,2313),(2371,2314),(2372,2315),(2374,2316),(2375,2317),(2376,2318),(2377,2319),(2378,2320),(2379,2321),(2380,2322),(2382,2323),(2384,2324),(2385,2326),(2386,2327),(2387,2328),(2388,2329),(2389,2330),(2390,2331),(2391,2332),(2393,2333),(2395,2335),(2397,2338),(2398,2339),(2400,2340),(2401,2341),(2402,2342),(2403,2343),(2404,2344),(2405,2345),(2407,2346),(2408,2348),(2410,2349),(2412,2350),(2414,2354),(2415,2355),(2417,2358),(2418,2359),(2420,2362),(2421,2363),(2423,2364),(2424,2365),(2426,2366),(2428,2369),(2429,2370),(2430,2371),(2431,2372),(2433,2373),(2435,2374),(2436,2376),(2438,2377),(2440,2380),(2441,2381),(2443,2382),(2444,2383),(2445,2384),(2447,2385),(2449,2386),(2450,2388),(2452,2389),(2453,2390),(2455,2393),(2456,2394),(2458,2395),(2460,2396),(2462,2399),(2463,2400),(2465,2401),(2467,2402),(2469,2405),(2470,2406),(2472,2407),(2474,2408),(2476,2411),(2477,2412),(2479,2413),(2481,2416),(2482,2417),(2483,2418),(2485,2419),(2487,2420),(2489,2423),(2491,2424),(2492,2425),(2493,2426),(2494,2427),(2496,2429),(2497,2430),(2498,2431),(2500,2435),(2501,2436),(2502,2437),(2503,2438),(2504,2439),(2505,2440),(2506,2441),(2507,2442),(2508,2444),(2510,2448),(2511,2449),(2512,2450),(2513,2451),(2514,2452),(2515,2453),(2516,2454),(2517,2455),(2518,2457),(2520,2461),(2521,2462),(2526,2463),(2529,2464),(2531,2465),(2532,2466),(2533,2467),(2535,2469),(2536,2470),(2537,2471),(2539,2475),(2540,2476),(2543,2477),(2546,2478),(2547,2479),(2548,2480),(2549,2481),(2551,2483),(2552,2484),(2553,2485),(2555,2489),(2556,2490),(2561,2491),(2564,2492),(2566,2493),(2567,2494),(2568,2495),(2570,2497),(2571,2498),(2572,2499),(2574,2503),(2575,2504),(2578,2505),(2581,2506),(2582,2507),(2583,2508),(2584,2509),(2586,2511),(2587,2512),(2588,2513),(2590,2518),(2592,2519),(2593,2520),(2594,2521),(2595,2522),(2599,2523),(2600,2524),(2601,2525),(2607,2526),(2609,2528),(2610,2529),(2611,2530),(2612,2531),(2614,2534),(2615,2535),(2619,2536),(2620,2537),(2621,2538),(2624,2539),(2625,2540),(2626,2541),(2631,2542),(2635,2543),(2637,2545),(2638,2546),(2639,2547),(2640,2548),(2641,2549),(2642,2550),(2643,2551),(2644,2552),(2645,2553),(2647,2558),(2648,2559),(2649,2560),(2650,2561),(2651,2562),(2654,2563),(2655,2564),(2661,2566),(2666,2567),(2667,2568),(2670,2571),(2671,2572),(2674,2573),(2675,2574),(2678,2575),(2679,2576),(2687,2578),(2688,2579),(2693,2580),(2694,2581),(2696,2582),(2698,2583),(2701,2589),(2703,2590),(2704,2591),(2705,2592),(2706,2594),(2707,2595),(2708,2596),(2709,2597),(2711,2600),(2713,2601),(2715,2602),(2716,2603),(2717,2604),(2718,2605),(2720,2606),(2722,2607),(2724,2611),(2726,2612),(2727,2613),(2728,2614),(2729,2616),(2730,2617),(2732,2618),(2733,2619),(2734,2620),(2735,2621),(2736,2622),(2737,2624),(2738,2625),(2739,2626),(2740,2627),(2745,2628),(2746,2630),(2747,2631),(2748,2632),(2749,2633),(2750,2634),(2751,2636),(2752,2637),(2754,2640),(2755,2641),(2756,2642),(2759,2643),(2760,2644),(2761,2646),(2762,2647),(2764,2648),(2765,2649),(2766,2650),(2767,2652),(2768,2653),(2769,2654),(2774,2655),(2775,2657),(2776,2658),(2778,2660),(2780,2665),(2782,2666),(2784,2667),(2785,2668),(2786,2669),(2787,2670),(2788,2671),(2791,2672),(2792,2673),(2794,2674),(2797,2675),(2801,2676),(2803,2677),(2808,2678),(2812,2679),(2813,2680),(2816,2681),(2817,2682),(2819,2683),(2822,2684),(2826,2685),(2828,2686),(2833,2687),(2837,2688),(2838,2689),(2841,2690),(2842,2691),(2844,2692),(2847,2693),(2851,2694),(2853,2695),(2858,2696),(2861,2697),(2866,2699),(2869,2700),(2870,2701),(2873,2702),(2877,2703),(2879,2704),(2884,2705),(2885,2707),(2886,2708),(2887,2709),(2888,2710),(2889,2711),(2890,2712),(2891,2713),(2892,2714),(2894,2715),(2895,2716),(2896,2717),(2898,2722),(2900,2723),(2902,2724),(2903,2725),(2904,2726),(2905,2727),(2906,2729),(2907,2730),(2908,2731),(2909,2734),(2910,2735),(2911,2736),(2912,2737),(2915,2738),(2916,2740),(2917,2741),(2918,2742),(2919,2743),(2922,2744),(2923,2748),(2924,2749),(2925,2750),(2929,2751),(2930,2752),(2931,2753),(2938,2755),(2940,2756),(2943,2757),(2945,2758),(2951,2759),(2953,2762),(2957,2764),(2958,2767),(2959,2768),(2960,2769),(2961,2770),(2962,2771),(2966,2772),(2967,2773),(2970,2774),(2974,2775),(2977,2777),(2981,2779),(2982,2780),(2983,2781),(2987,2782),(2988,2783),(2991,2784),(2995,2785),(2998,2787),(3002,2789),(3003,2790),(3004,2791),(3008,2792),(3009,2793),(3012,2794),(3016,2795),(3019,2797),(3023,2799),(3024,2800),(3030,2801),(3036,2802),(3042,2803),(3043,2804),(3044,2805),(3050,2806),(3051,2807),(3052,2808),(3053,2809),(3062,2810),(3063,2811),(3064,2812),(3068,2813),(3069,2814),(3073,2815),(3077,2816),(3080,2818),(3084,2820),(3085,2821),(3086,2822),(3095,2823),(3096,2824),(3097,2825),(3101,2826),(3102,2827),(3106,2828),(3110,2829),(3113,2831),(3117,2833),(3118,2834),(3122,2835),(3123,2836),(3128,2838),(3132,2840),(3133,2843),(3134,2844),(3135,2845),(3137,2846),(3138,2847),(3140,2850),(3141,2851),(3142,2852),(3143,2853),(3144,2854),(3145,2857),(3146,2858),(3147,2859),(3149,2860),(3154,2861),(3157,2862),(3158,2864),(3159,2865),(3162,2866),(3166,2867),(3168,2868),(3169,2869),(3170,2870),(3171,2871),(3172,2873),(3173,2874),(3174,2875),(3175,2876),(3176,2877),(3177,2878),(3178,2879),(3179,2880),(3181,2881),(3182,2882),(3183,2883),(3185,2886),(3187,2887),(3188,2888),(3189,2889),(3190,2890),(3191,2891),(3192,2892),(3194,2893),(3196,2894),(3198,2895),(3200,2896),(3202,2897),(3203,2898),(3204,2899),(3205,2900),(3206,2901),(3207,2902),(3208,2903),(3209,2905),(3210,2907),(3211,2908),(3212,2909),(3213,2910),(3214,2912),(3215,2913),(3216,2914),(3217,2915),(3218,2916),(3219,2917),(3220,2918),(3221,2919),(3222,2920),(3223,2921),(3224,2922),(3225,2923),(3226,2924),(3227,2925),(3228,2926),(3229,2927),(3230,2929),(3231,2931),(3233,2932),(3235,2933),(3237,2934),(3239,2937),(3241,2938),(3242,2939),(3243,2940),(3244,2941),(3245,2942),(3246,2943),(3248,2947),(3249,2948),(3250,2949),(3251,2950),(3255,2951),(3259,2952),(3265,2953),(3269,2956),(3270,2957),(3271,2958),(3272,2959),(3274,2960),(3276,2961),(3279,2962),(3281,2966),(3282,2967),(3283,2968),(3284,2969),(3286,2970),(3287,2972),(3289,2975),(3290,2976),(3291,2977),(3292,2978),(3294,2979),(3295,2981),(3297,2984),(3298,2985),(3299,2986),(3300,2987),(3302,2988),(3303,2990),(3305,2993),(3307,2994),(3309,2995),(3310,2996),(3311,2997),(3312,2999),(3314,3002),(3318,3003),(3319,3004),(3320,3005),(3321,3006),(3322,3007),(3323,3008),(3324,3009),(3325,3010),(3328,3011),(3331,3012),(3332,3013),(3333,3014),(3334,3015),(3335,3016),(3336,3017),(3337,3019),(3338,3020),(3342,3023),(3344,3024),(3345,3025),(3346,3026),(3347,3027),(3349,3028),(3351,3029),(3353,3030),(3355,3031),(3357,3033),(3358,3034),(3359,3035),(3360,3036),(3361,3037),(3362,3038),(3363,3039),(3364,3040),(3365,3041),(3366,3042),(3367,3043),(3368,3044),(3369,3046),(3370,3047),(3371,3048),(3372,3049),(3373,3050),(3374,3051),(3375,3052),(3376,3053),(3377,3054),(3378,3055),(3380,3057),(3381,3058),(3382,3059),(3383,3061),(3385,3064),(3386,3065),(3388,3068),(3389,3069),(3390,3070),(3391,3071),(3393,3072),(3394,3074),(3396,3077),(3397,3078),(3399,3079),(3400,3080),(3402,3081),(3404,3084),(3405,3085),(3406,3086),(3407,3087),(3408,3088),(3410,3090),(3411,3091),(3413,3092),(3414,3093),(3416,3094),(3418,3097),(3419,3098),(3420,3099),(3422,3100),(3423,3101),(3425,3102),(3427,3105),(3429,3106),(3430,3107),(3431,3108),(3432,3109),(3433,3110),(3434,3111),(3435,3112),(3436,3113),(3437,3114),(3438,3115),(3439,3116),(3440,3117),(3441,3119),(3442,3120),(3443,3121),(3444,3122),(3445,3123),(3446,3124),(3447,3126),(3448,3127),(3449,3128),(3450,3129),(3451,3130),(3452,3131),(3453,3132),(3455,3135),(3456,3136),(3457,3137),(3458,3138),(3459,3140),(3460,3141),(3462,3142),(3463,3143),(3464,3144),(3466,3146),(3467,3148),(3469,3151),(3471,3152),(3472,3153),(3473,3154),(3474,3155),(3477,3156),(3478,3157),(3479,3158),(3480,3159),(3481,3160),(3482,3161),(3483,3162),(3484,3163),(3485,3164),(3486,3165),(3487,3166),(3488,3167),(3489,3168),(3490,3169),(3491,3171),(3492,3172),(3494,3173),(3495,3174),(3496,3175),(3497,3177),(3498,3178),(3499,3179),(3500,3180),(3501,3181),(3502,3182),(3504,3183),(3505,3184),(3507,3185),(3509,3186),(3510,3189),(3511,3191),(3512,3192),(3513,3193),(3514,3194),(3515,3195),(3516,3196),(3517,3197),(3518,3198),(3519,3199),(3520,3201),(3521,3202),(3522,3205),(3523,3206),(3524,3207),(3525,3209),(3526,3210),(3527,3211),(3528,3213),(3529,3214),(3530,3215),(3531,3216),(3532,3217),(3533,3218),(3534,3219),(3535,3221),(3537,3224),(3538,3225),(3539,3226),(3540,3227),(3541,3228),(3542,3229),(3545,3230),(3546,3232),(3547,3233),(3548,3234),(3549,3235),(3550,3236),(3552,3238),(3554,3242),(3555,3243),(3556,3244),(3557,3246),(3558,3247),(3559,3249),(3561,3252),(3562,3253),(3563,3254),(3564,3255),(3566,3256),(3567,3258),(3569,3262),(3570,3263),(3571,3264),(3574,3265),(3576,3266),(3577,3267),(3578,3268),(3580,3269),(3582,3271),(3584,3272),(3586,3276),(3587,3277),(3589,3278),(3590,3279),(3591,3280),(3592,3283),(3594,3286),(3596,3287),(3597,3288),(3598,3289),(3599,3290),(3600,3291),(3601,3292),(3602,3293),(3603,3294),(3604,3295),(3605,3296),(3606,3297),(3607,3298),(3608,3299),(3609,3300),(3610,3301),(3611,3302),(3612,3304),(3613,3305),(3615,3306),(3616,3307),(3617,3308),(3618,3310),(3619,3311),(3620,3312),(3621,3313),(3622,3314),(3623,3315),(3625,3316),(3626,3317),(3628,3318),(3630,3319),(3631,3322),(3632,3324),(3633,3325),(3634,3326),(3635,3327),(3636,3328),(3637,3329),(3641,3330),(3642,3331),(3643,3332),(3647,3333),(3648,3334),(3649,3335),(3650,3336),(3651,3338),(3652,3339),(3655,3341),(3656,3342),(3657,3343),(3658,3344),(3659,3346),(3660,3347),(3661,3348),(3663,3351),(3665,3353),(3667,3354),(3668,3355),(3669,3356),(3670,3358),(3671,3359),(3672,3360),(3673,3361),(3676,3362),(3677,3363),(3678,3364),(3680,3365),(3682,3366),(3683,3367),(3685,3368),(3686,3369),(3688,3370),(3689,3371),(3690,3372),(3691,3373),(3692,3376),(3693,3378),(3694,3380),(3695,3381),(3696,3382),(3697,3384),(3698,3385),(3699,3387),(3700,3388),(3701,3389),(3702,3390),(3703,3391),(3704,3392),(3705,3394),(3706,3396),(3707,3398),(3708,3399),(3710,3402),(3711,3403),(3712,3404),(3713,3405),(3715,3406),(3716,3408),(3718,3414),(3720,3415),(3721,3416),(3722,3417),(3723,3418),(3724,3419),(3725,3420),(3726,3421),(3727,3422),(3728,3424),(3729,3425),(3730,3426),(3731,3427),(3732,3428),(3733,3429),(3737,3430),(3738,3431),(3739,3432),(3741,3433),(3742,3434),(3744,3435),(3746,3436),(3747,3438),(3748,3439),(3749,3441),(3750,3442),(3751,3443),(3752,3445),(3755,3446),(3756,3447),(3757,3448),(3758,3449),(3759,3450),(3764,3451),(3765,3452),(3766,3453),(3771,3454),(3772,3455),(3773,3456),(3774,3457),(3775,3458),(3776,3459),(3777,3460),(3778,3461),(3779,3462),(3780,3464),(3781,3465),(3787,3468),(3788,3470),(3789,3471),(3791,3472),(3792,3473),(3793,3474),(3794,3476),(3797,3477),(3798,3478),(3799,3479),(3800,3481),(3801,3482),(3802,3483),(3803,3484),(3804,3485),(3805,3486),(3806,3487),(3807,3488),(3810,3489),(3811,3490),(3812,3491),(3814,3494),(3816,3496),(3817,3497),(3818,3498),(3819,3499),(3820,3500),(3823,3501),(3824,3503),(3826,3508),(3827,3510),(3828,3511),(3829,3512),(3830,3513),(3831,3514),(3832,3515),(3833,3517),(3834,3519),(3835,3521),(3841,3524),(3842,3525),(3843,3526),(3844,3527),(3845,3528),(3847,3529),(3848,3531),(3850,3534),(3852,3535),(3853,3536),(3854,3537),(3855,3538),(3856,3539),(3857,3540),(3858,3541),(3859,3542),(3860,3543),(3861,3544),(3862,3545),(3863,3546),(3864,3547),(3866,3549),(3867,3550),(3868,3551),(3869,3552),(3870,3554),(3871,3555),(3872,3557),(3873,3559),(3874,3560),(3875,3561),(3876,3562),(3877,3563),(3878,3564),(3879,3565),(3880,3566),(3881,3567),(3882,3568),(3883,3569),(3884,3570),(3885,3571),(3886,3572),(3887,3573),(3888,3574),(3889,3575),(3890,3576),(3891,3577),(3892,3578),(3893,3579),(3894,3580),(3895,3581),(3896,3582),(3897,3583),(3898,3584),(3899,3585),(3900,3586),(3901,3587),(3906,3590),(3907,3591),(3910,3592),(3911,3593),(3912,3594),(3913,3595),(3914,3596),(3915,3597),(3916,3598),(3917,3599),(3918,3600),(3919,3601),(3920,3602),(3921,3603),(3922,3604),(3923,3605),(3924,3606),(3925,3607),(3926,3608),(3927,3609),(3928,3610),(3929,3611),(3931,3614),(3932,3615),(3934,3616),(3936,3617),(3938,3618),(3940,3619),(3942,3620),(3944,3621),(3945,3622),(3947,3623),(3949,3626),(3950,3627),(3951,3628),(3953,3629),(3955,3632),(3956,3633),(3957,3634),(3958,3635),(3959,3636),(3961,3638),(3962,3639),(3964,3640),(3965,3641),(3967,3642),(3969,3645),(3970,3646),(3972,3647),(3974,3648),(3976,3649),(3978,3650),(3980,3651),(3982,3652),(3984,3653),(3986,3654),(3988,3655),(3990,3656),(3992,3657),(3994,3658),(3996,3659),(3998,3660),(4000,3661),(4002,3668),(4004,3669),(4005,3670),(4006,3671),(4009,3672),(4010,3673),(4011,3674),(4012,3675),(4015,3676),(4016,3677),(4017,3678),(4018,3679),(4019,3680),(4020,3681),(4021,3682),(4023,3683),(4024,3684),(4028,3686),(4031,3688),(4032,3689),(4033,3690),(4034,3692),(4035,3693),(4036,3694),(4037,3695),(4038,3696),(4039,3697),(4040,3698),(4043,3699),(4046,3700),(4047,3701),(4048,3702),(4049,3703),(4050,3704),(4051,3705),(4052,3707),(4053,3708),(4054,3709),(4055,3710),(4056,3711),(4057,3712),(4058,3713),(4059,3714),(4060,3715),(4061,3716),(4062,3717),(4063,3718),(4064,3719),(4065,3720),(4066,3723),(4067,3724),(4068,3726),(4069,3727),(4070,3728),(4071,3729),(4073,3730),(4076,3731),(4078,3732),(4079,3733),(4080,3734),(4081,3735),(4082,3736),(4083,3737),(4084,3738),(4085,3739),(4086,3740),(4087,3741),(4088,3742),(4089,3743),(4090,3744),(4091,3745),(4092,3746),(4093,3747),(4095,3748),(4096,3749),(4098,3751),(4099,3752),(4100,3753),(4101,3754),(4102,3756),(4103,3757),(4104,3758),(4105,3759),(4106,3760),(4107,3761),(4110,3762),(4115,3763),(4118,3764),(4119,3765),(4120,3766),(4121,3768),(4122,3769),(4123,3770),(4125,3771),(4128,3772),(4130,3773),(4131,3774),(4132,3775),(4133,3776),(4134,3777),(4135,3779),(4136,3780),(4137,3781),(4138,3784),(4139,3785),(4140,3786),(4141,3787),(4142,3788),(4143,3789),(4144,3790),(4145,3791),(4146,3792),(4147,3793),(4148,3794),(4149,3795),(4150,3796),(4151,3797),(4152,3798),(4153,3799),(4154,3800),(4155,3801),(4156,3802),(4157,3803),(4158,3804),(4159,3805),(4160,3806),(4161,3807),(4162,3808),(4163,3809),(4164,3810),(4165,3811),(4167,3812),(4169,3813),(4172,3814),(4174,3815),(4175,3816),(4176,3817),(4179,3818),(4180,3821),(4181,3822),(4182,3823),(4183,3824),(4184,3826),(4185,3827),(4186,3828),(4187,3829),(4188,3830),(4189,3831),(4190,3832),(4191,3833),(4192,3834),(4193,3835),(4194,3836),(4195,3837),(4196,3838),(4197,3839),(4198,3840),(4201,3841),(4202,3844),(4203,3845),(4204,3846),(4205,3847),(4206,3848),(4207,3849),(4208,3850),(4209,3852),(4210,3853),(4211,3854),(4212,3855),(4213,3856),(4214,3858),(4215,3859),(4216,3860),(4217,3862),(4218,3863),(4219,3864),(4220,3865),(4221,3866),(4222,3868),(4224,3870),(4225,3871),(4226,3872),(4227,3873),(4228,3874),(4229,3875),(4230,3876),(4231,3877),(4232,3878),(4233,3879),(4234,3880),(4238,3881),(4245,3882),(4246,3883),(4250,3884),(4253,3885),(4254,3886),(4255,3887),(4256,3888),(4257,3889),(4258,3892),(4259,3893),(4260,3894),(4261,3895),(4262,3896),(4263,3897),(4264,3898),(4265,3899),(4266,3900),(4267,3901),(4268,3902),(4269,3903),(4270,3904),(4271,3905),(4272,3906),(4273,3907),(4274,3908),(4275,3909),(4277,3910),(4278,3912),(4279,3913),(4280,3914),(4281,3915),(4282,3916),(4283,3917),(4284,3918),(4285,3919),(4286,3920),(4287,3922),(4288,3923),(4289,3924),(4290,3925),(4291,3926),(4292,3927),(4294,3928),(4296,3929),(4297,3931),(4298,3932),(4300,3933),(4302,3934),(4304,3936),(4305,3937),(4306,3938),(4307,3939),(4308,3940),(4309,3941),(4310,3942),(4311,3943),(4312,3944),(4313,3945),(4314,3946),(4315,3947),(4316,3948),(4317,3949),(4318,3951),(4319,3952),(4320,3953),(4321,3954),(4322,3955),(4323,3956),(4324,3957),(4325,3958),(4326,3959),(4327,3960),(4328,3961),(4329,3962),(4330,3963),(4331,3964),(4336,3965),(4337,3966),(4338,3967),(4339,3968),(4340,3969),(4341,3970),(4343,3972),(4344,3973),(4345,3974),(4346,3975),(4347,3976),(4348,3977),(4349,3978),(4350,3979),(4351,3980),(4352,3981),(4353,3982),(4354,3984),(4355,3985),(4356,3986),(4357,3987),(4358,3988),(4361,3989),(4362,3990),(4366,3992),(4369,3994),(4370,3995),(4371,3999),(4374,4000),(4377,4001),(4378,4002),(4379,4003),(4380,4004),(4381,4005),(4382,4006),(4383,4007),(4384,4008),(4385,4009),(4386,4010),(4387,4011),(4388,4012),(4389,4013),(4390,4014),(4393,4015),(4394,4016),(4395,4017),(4396,4018),(4397,4019),(4400,4020),(4403,4022),(4404,4023),(4405,4024),(4406,4025),(4407,4026),(4408,4027),(4409,4028),(4410,4029),(4411,4030),(4416,4031),(4417,4034),(4418,4035),(4419,4036),(4420,4037),(4421,4038),(4422,4039),(4423,4040),(4424,4041),(4429,4042),(4430,4044),(4431,4045),(4432,4046),(4433,4047),(4434,4049),(4436,4050),(4440,4051),(4447,4052),(4448,4053),(4449,4054),(4450,4055),(4451,4056),(4452,4057),(4454,4058),(4456,4059),(4457,4060),(4458,4061),(4459,4062),(4460,4063),(4461,4066),(4462,4067),(4463,4068),(4464,4069),(4465,4070),(4466,4071),(4467,4072),(4468,4073),(4469,4074),(4472,4076),(4473,4078),(4474,4079),(4475,4080),(4476,4081),(4479,4082),(4480,4083),(4481,4085),(4482,4086),(4485,4087),(4486,4089),(4487,4090),(4488,4091),(4492,4092),(4499,4093),(4500,4094),(4501,4095),(4502,4096),(4503,4097),(4505,4098),(4506,4099),(4507,4100),(4510,4101),(4511,4102),(4513,4104),(4516,4106),(4517,4107),(4518,4108),(4519,4109),(4520,4113),(4521,4114),(4522,4115),(4523,4116),(4524,4117),(4525,4118),(4526,4119),(4527,4120),(4528,4121),(4529,4122),(4530,4123),(4531,4124),(4534,4125),(4535,4126),(4536,4127),(4538,4128),(4539,4129),(4540,4130),(4542,4131),(4545,4132),(4546,4133),(4548,4134),(4549,4135),(4552,4136),(4553,4137),(4555,4138),(4556,4139),(4558,4140),(4559,4141),(4560,4142),(4564,4143),(4565,4144),(4566,4145),(4569,4146),(4570,4147),(4574,4148),(4576,4149),(4579,4150),(4581,4152),(4583,4153),(4584,4154),(4585,4155),(4586,4156),(4589,4157),(4590,4158),(4593,4159),(4594,4161),(4595,4162),(4596,4163),(4597,4164),(4598,4165),(4599,4166),(4600,4167),(4601,4168),(4603,4169),(4609,4170),(4610,4171),(4611,4175),(4612,4176),(4613,4177),(4614,4178),(4615,4179),(4616,4180),(4617,4181),(4618,4182),(4619,4183),(4620,4184),(4621,4185),(4622,4186),(4626,4187),(4627,4188),(4628,4190),(4629,4193),(4630,4194),(4631,4195),(4632,4196),(4633,4198),(4634,4199),(4635,4200),(4636,4201),(4637,4202),(4638,4203),(4639,4204),(4640,4205),(4641,4206),(4642,4208),(4643,4209),(4644,4210),(4645,4211),(4646,4212),(4647,4214),(4648,4215),(4649,4216),(4650,4217),(4651,4218),(4652,4219),(4653,4220),(4654,4221),(4655,4222),(4656,4223),(4657,4224),(4658,4225),(4659,4226),(4660,4227),(4662,4228),(4663,4229),(4665,4231),(4666,4232),(4667,4233),(4668,4234),(4669,4235),(4670,4236),(4671,4237),(4672,4238),(4673,4239),(4674,4241),(4676,4243),(4677,4244),(4678,4245),(4680,4246),(4681,4247),(4683,4250),(4684,4251),(4685,4252),(4686,4253),(4687,4255),(4688,4256),(4689,4258),(4690,4259),(4691,4260),(4692,4261),(4693,4262),(4694,4263),(4695,4264),(4697,4265),(4698,4266),(4699,4267),(4700,4271),(4701,4272),(4702,4273),(4703,4274),(4704,4275),(4705,4276),(4706,4277),(4707,4278),(4708,4279),(4709,4280),(4710,4281),(4711,4282),(4712,4283),(4713,4284),(4714,4285),(4717,4286),(4719,4287),(4720,4288),(4721,4289),(4722,4290),(4723,4291),(4724,4293),(4725,4295),(4726,4300),(4727,4301),(4728,4302),(4729,4303),(4730,4304),(4731,4305),(4735,4307),(4736,4309),(4737,4310),(4738,4311),(4739,4312),(4740,4313),(4741,4314),(4742,4315),(4744,4316),(4747,4317),(4748,4318),(4749,4319),(4750,4320),(4752,4321),(4753,4322),(4754,4323),(4757,4324),(4758,4325),(4760,4327),(4763,4329),(4764,4330),(4765,4331),(4766,4334),(4767,4335),(4768,4336),(4769,4337),(4770,4338),(4771,4339),(4773,4342),(4775,4343),(4776,4344),(4777,4345),(4778,4346),(4779,4347),(4780,4348),(4781,4349),(4782,4350),(4783,4351),(4784,4352),(4789,4353),(4790,4354),(4793,4355),(4795,4357),(4796,4358),(4797,4359),(4798,4360),(4799,4361),(4800,4362),(4801,4363),(4803,4366),(4804,4367),(4805,4368),(4806,4369),(4807,4370),(4808,4371),(4809,4373),(4810,4374),(4811,4375),(4812,4376),(4813,4377),(4814,4378),(4816,4379),(4819,4380),(4821,4381),(4822,4382),(4823,4383),(4824,4384),(4825,4385),(4826,4387),(4827,4388),(4828,4389),(4829,4390),(4830,4391),(4831,4392),(4832,4393),(4837,4394),(4838,4395),(4839,4396),(4840,4397),(4841,4398),(4842,4399),(4844,4400),(4847,4401),(4848,4402),(4849,4403),(4850,4404),(4851,4405),(4852,4406),(4853,4407),(4854,4408),(4855,4409),(4857,4410),(4858,4411),(4859,4412),(4861,4414),(4862,4415),(4863,4417),(4864,4418),(4865,4419),(4866,4420),(4869,4421),(4872,4422),(4873,4423),(4874,4424),(4875,4426),(4876,4427),(4877,4428),(4879,4429),(4880,4430),(4881,4431),(4882,4432),(4883,4433),(4888,4434),(4889,4437),(4890,4438),(4891,4439),(4893,4440),(4895,4442),(4896,4443),(4897,4444),(4898,4445),(4900,4447),(4901,4449),(4902,4450),(4903,4451),(4904,4452),(4905,4453),(4907,4454),(4908,4455),(4912,4457),(4913,4459),(4914,4460),(4915,4461),(4916,4462),(4917,4463),(4919,4465),(4920,4466),(4924,4467),(4927,4468),(4930,4469),(4931,4470),(4932,4473),(4933,4474),(4935,4476),(4936,4477),(4937,4478),(4938,4481),(4939,4482),(4940,4483),(4941,4484),(4942,4485),(4943,4486),(4944,4487),(4945,4488),(4946,4489),(4947,4490),(4948,4491),(4949,4492),(4950,4493),(4951,4494),(4953,4495),(4954,4496),(4955,4497),(4956,4498),(4957,4499),(4959,4500),(4963,4501),(4966,4502),(4967,4503),(4968,4504),(4969,4506),(4970,4507),(4971,4508),(4972,4509),(4973,4510),(4977,4511),(4980,4512),(4981,4513),(4982,4514),(4983,4516),(4984,4517),(4985,4518),(4986,4519),(4987,4520),(4991,4521),(4994,4522),(4995,4524),(4996,4525),(4997,4526),(4998,4528),(4999,4529),(5000,4530),(5001,4531),(5002,4532),(5003,4533),(5004,4534),(5005,4535),(5007,4536),(5010,4537),(5011,4538),(5012,4539),(5013,4541),(5015,4542),(5016,4543),(5018,4544),(5021,4545),(5022,4546),(5029,4547),(5036,4548),(5037,4549),(5039,4550),(5044,4551),(5048,4553),(5049,4554),(5050,4555),(5051,4556),(5053,4557),(5058,4558),(5061,4560),(5062,4561),(5063,4562),(5064,4563),(5065,4564),(5066,4565),(5067,4566),(5068,4567),(5069,4568),(5070,4570),(5071,4571),(5072,4572),(5073,4573),(5074,4574),(5075,4575),(5076,4577),(5077,4578),(5078,4579),(5079,4580),(5080,4581),(5081,4582),(5082,4583),(5083,4584),(5084,4585),(5085,4586),(5086,4587),(5087,4588),(5088,4589),(5089,4590),(5090,4591),(5091,4592),(5092,4593),(5093,4594),(5096,4595),(5098,4596),(5099,4597),(5100,4599),(5101,4600),(5102,4601),(5103,4602),(5104,4603),(5105,4604),(5106,4605),(5107,4606),(5108,4607),(5109,4608),(5110,4609),(5111,4610),(5112,4611),(5113,4612),(5114,4613),(5115,4614),(5116,4615),(5117,4616),(5118,4617),(5119,4618),(5122,4619),(5123,4620),(5124,4622),(5125,4623),(5126,4624),(5127,4625),(5128,4626),(5129,4627),(5130,4628),(5131,4629),(5132,4630),(5135,4631),(5136,4632),(5137,4633),(5138,4634),(5139,4635),(5140,4636),(5141,4637),(5142,4638),(5144,4639),(5145,4640),(5146,4641),(5147,4643),(5148,4644),(5149,4645),(5150,4647),(5151,4648),(5152,4649),(5153,4650),(5154,4651),(5155,4653),(5156,4654),(5157,4655),(5158,4656),(5159,4657),(5160,4658),(5161,4659),(5162,4660),(5163,4663),(5164,4664),(5165,4665),(5166,4666),(5167,4667),(5168,4668),(5169,4669),(5170,4670),(5171,4671),(5174,4672),(5175,4675),(5178,4677),(5179,4678),(5180,4679),(5181,4681),(5182,4682),(5183,4683),(5184,4684),(5185,4685),(5186,4686),(5189,4687),(5190,4689),(5191,4690),(5192,4691),(5193,4692),(5194,4693),(5195,4694),(5196,4695),(5199,4696),(5200,4697),(5201,4698),(5202,4699),(5203,4700),(5204,4701),(5206,4702),(5209,4703),(5210,4704),(5212,4705),(5213,4706),(5214,4707),(5215,4708),(5216,4709),(5217,4710),(5221,4711),(5222,4712),(5223,4713),(5226,4714),(5227,4715),(5231,4716),(5234,4718),(5235,4719),(5236,4720),(5237,4721),(5238,4722),(5241,4723),(5242,4724),(5243,4726),(5244,4727),(5245,4728),(5246,4729),(5247,4730),(5248,4731),(5249,4732),(5250,4733),(5252,4734),(5258,4735),(5259,4736),(5260,4738),(5262,4742),(5264,4743),(5265,4744),(5267,4745),(5268,4746),(5269,4747),(5270,4748),(5271,4750),(5272,4752),(5273,4753),(5274,4754),(5275,4755),(5276,4757),(5277,4758),(5279,4761),(5281,4762),(5282,4763),(5283,4764),(5284,4765),(5285,4766),(5286,4767),(5287,4768),(5289,4769),(5292,4770),(5294,4771),(5295,4772),(5296,4773),(5297,4774),(5298,4775),(5299,4776),(5300,4777),(5301,4778),(5303,4779),(5306,4780),(5308,4781),(5309,4782),(5310,4783),(5311,4786),(5312,4787),(5314,4788),(5315,4789),(5319,4790),(5325,4792),(5326,4793),(5330,4794),(5337,4797),(5338,4798),(5342,4799),(5348,4801),(5349,4802),(5353,4803),(5359,4808),(5362,4809),(5363,4810),(5364,4811),(5366,4812),(5368,4813),(5375,4814),(5382,4815),(5384,4817),(5385,4818),(5386,4819),(5389,4820),(5390,4821),(5394,4824),(5395,4825),(5396,4826),(5397,4827),(5398,4828),(5399,4829),(5402,4833),(5403,4834),(5405,4835),(5406,4836),(5407,4837),(5410,4838),(5411,4839),(5412,4840),(5415,4842),(5418,4844),(5419,4845),(5423,4846),(5424,4847),(5427,4848),(5431,4849),(5434,4851),(5437,4852),(5438,4854),(5439,4855),(5440,4856),(5444,4857),(5445,4859),(5446,4860),(5449,4861),(5450,4862),(5452,4863),(5455,4864),(5456,4865),(5457,4866),(5458,4867),(5462,4868),(5463,4870),(5465,4872),(5466,4873),(5469,4874),(5470,4875),(5472,4876),(5475,4877),(5476,4878),(5477,4879),(5478,4881),(5479,4882),(5480,4883),(5481,4884),(5482,4885),(5483,4886),(5486,4887),(5488,4888),(5489,4889),(5491,4890),(5492,4892),(5493,4893),(5494,4894),(5495,4895),(5496,4896),(5497,4897),(5499,4898),(5502,4899),(5504,4900),(5506,4903),(5508,4904),(5509,4905),(5510,4906),(5511,4907),(5512,4908),(5513,4909),(5514,4910),(5516,4911),(5519,4912),(5521,4913),(5522,4914),(5523,4915),(5524,4916),(5525,4917),(5526,4918),(5527,4919),(5528,4920),(5529,4921),(5532,4922),(5534,4923),(5535,4924),(5539,4925),(5540,4926),(5541,4927),(5542,4928),(5544,4929),(5548,4930),(5549,4931),(5550,4932),(5551,4933),(5552,4934),(5553,4935),(5554,4936),(5555,4937),(5556,4938),(5558,4939),(5564,4941),(5565,4942),(5566,4943),(5567,4944),(5569,4945),(5570,4946),(5574,4947),(5580,4949),(5581,4950),(5585,4951),(5591,4953),(5594,4954),(5595,4955),(5596,4956),(5599,4957),(5600,4958),(5603,4961),(5604,4962),(5606,4963),(5607,4964),(5612,4965),(5613,4966),(5614,4967),(5617,4969),(5620,4971),(5621,4972),(5625,4973),(5626,4974),(5631,4975),(5635,4976),(5638,4978),(5643,4979),(5644,4981),(5645,4982),(5646,4983),(5647,4984),(5648,4985),(5649,4986),(5652,4987),(5654,4988),(5655,4989),(5657,4990),(5658,4993),(5659,4994),(5660,4995),(5661,4996),(5662,4997),(5663,4998),(5665,4999),(5668,5000),(5670,5001),(5672,5004),(5674,5005),(5675,5006),(5676,5007),(5677,5008),(5678,5009),(5679,5010),(5680,5011),(5682,5012),(5685,5013),(5687,5014),(5688,5015),(5689,5016),(5690,5017),(5691,5019),(5692,5020),(5693,5021),(5695,5022),(5696,5023),(5697,5024),(5698,5026),(5699,5027),(5700,5028),(5704,5029),(5710,5031),(5713,5032),(5714,5033),(5715,5034),(5716,5035),(5720,5038),(5723,5041),(5724,5042),(5726,5043),(5727,5044),(5728,5045),(5729,5046),(5732,5047),(5733,5048),(5740,5050),(5743,5051),(5744,5052),(5753,5055),(5756,5056),(5757,5057),(5765,5059),(5766,5060),(5771,5062),(5772,5063),(5775,5064),(5776,5065),(5777,5066),(5778,5067),(5779,5068),(5783,5069),(5786,5070),(5787,5071),(5790,5074),(5791,5075),(5792,5076),(5793,5077),(5794,5078),(5795,5079),(5798,5080),(5800,5081),(5801,5082),(5803,5083),(5804,5085),(5805,5086),(5806,5087),(5807,5088),(5808,5089),(5809,5090),(5811,5091),(5814,5092),(5816,5093),(5818,5096),(5820,5097),(5821,5098),(5822,5099),(5823,5100),(5824,5101),(5825,5102),(5826,5103),(5828,5104),(5831,5105),(5833,5106),(5834,5107),(5835,5108),(5836,5109),(5837,5110),(5838,5111),(5839,5112),(5840,5113),(5841,5115),(5846,5116),(5850,5117),(5851,5118),(5852,5119),(5853,5120),(5854,5121),(5855,5122),(5856,5123),(5857,5124),(5858,5125),(5859,5128),(5860,5129),(5861,5130),(5862,5131),(5863,5132),(5865,5134),(5866,5136),(5868,5137),(5870,5138),(5873,5139),(5874,5140),(5875,5141),(5876,5142),(5877,5143),(5879,5145),(5880,5147),(5881,5148),(5882,5149),(5883,5150),(5884,5151),(5885,5152),(5886,5153),(5889,5154),(5894,5156),(5895,5157),(5896,5158),(5897,5159),(5898,5160),(5899,5161),(5901,5162),(5904,5163),(5906,5164),(5909,5165),(5911,5168),(5913,5169),(5914,5170),(5915,5171),(5916,5172),(5917,5173),(5918,5174),(5919,5175),(5921,5176),(5924,5177),(5926,5178),(5927,5179),(5928,5180),(5929,5181),(5930,5182),(5931,5183),(5932,5184),(5933,5185),(5934,5186),(5939,5187),(5943,5188),(5944,5189),(5945,5190),(5946,5191),(5947,5192),(5948,5193),(5949,5194),(5950,5195),(5951,5196),(5952,5199),(5953,5200),(5954,5201),(5955,5202),(5956,5203),(5958,5205),(5959,5207),(5962,5208),(5963,5209),(5964,5210),(5965,5211),(5966,5212),(5968,5214),(5969,5216),(5970,5217),(5971,5218),(5972,5219),(5973,5220),(5974,5221),(5975,5222),(5978,5223),(5983,5225),(5984,5226),(5985,5227),(5986,5228),(5987,5229),(5988,5230),(5990,5231),(5993,5232),(5995,5233),(5998,5234),(6000,5237),(6002,5238),(6003,5239),(6004,5240),(6005,5241),(6006,5242),(6007,5243),(6008,5244),(6010,5245),(6013,5246),(6015,5247),(6016,5248),(6017,5249),(6018,5250),(6019,5251),(6020,5252),(6021,5253),(6023,5254),(6026,5255),(6028,5256),(6029,5257),(6030,5259),(6031,5260),(6032,5261),(6035,5262),(6036,5263),(6040,5265),(6041,5266),(6045,5268),(6046,5269),(6049,5270),(6050,5271),(6051,5272),(6054,5273),(6055,5274),(6056,5275),(6059,5276),(6061,5277),(6062,5278),(6067,5279),(6068,5280),(6074,5282),(6075,5283),(6076,5284),(6077,5285),(6078,5286),(6081,5287),(6082,5288),(6085,5289),(6086,5290),(6089,5291),(6090,5292),(6093,5296),(6094,5297),(6095,5298),(6096,5299),(6097,5300),(6098,5301),(6101,5302),(6103,5303),(6104,5304),(6106,5305),(6107,5307),(6108,5308),(6109,5309),(6110,5310),(6111,5311),(6112,5312),(6114,5313),(6117,5314),(6119,5315),(6121,5318),(6123,5319),(6124,5320),(6125,5321),(6126,5322),(6127,5323),(6128,5324),(6129,5325),(6131,5326),(6134,5327),(6136,5328),(6137,5329),(6138,5330),(6139,5331),(6140,5332),(6141,5333),(6142,5334),(6145,5335),(6147,5336),(6148,5337),(6149,5338),(6152,5339),(6153,5340),(6157,5342),(6158,5343),(6162,5345),(6163,5346),(6166,5347),(6167,5348),(6168,5349),(6171,5350),(6172,5351),(6173,5352),(6174,5353),(6175,5354),(6178,5355),(6179,5356),(6180,5357),(6181,5358),(6184,5359),(6185,5360),(6188,5363),(6189,5364),(6190,5365),(6191,5366),(6192,5367),(6193,5368),(6196,5369),(6198,5370),(6199,5371),(6201,5372),(6202,5374),(6203,5375),(6204,5376),(6205,5377),(6206,5378),(6207,5379),(6209,5380),(6212,5381),(6214,5382),(6216,5385),(6218,5386),(6219,5387),(6220,5388),(6221,5389),(6222,5390),(6223,5391),(6224,5392),(6226,5393),(6229,5394),(6231,5395),(6232,5396),(6233,5397),(6234,5398),(6235,5399),(6236,5400),(6237,5401),(6240,5402),(6242,5403),(6243,5404),(6244,5405),(6247,5406),(6248,5407),(6252,5409),(6253,5410),(6257,5412),(6258,5413),(6261,5414),(6262,5415),(6263,5416),(6266,5417),(6267,5418),(6268,5419),(6269,5420),(6270,5421),(6273,5422),(6274,5423),(6275,5424),(6276,5425),(6279,5426),(6280,5427),(6283,5430),(6284,5431),(6285,5432),(6286,5433),(6287,5434),(6288,5435),(6291,5436),(6293,5437),(6294,5438),(6296,5439),(6297,5441),(6298,5442),(6299,5443),(6300,5444),(6301,5445),(6302,5446),(6304,5447),(6307,5448),(6309,5449),(6311,5452),(6313,5453),(6314,5454),(6315,5455),(6316,5456),(6317,5457),(6318,5458),(6319,5459),(6321,5460),(6324,5461),(6326,5462),(6327,5463),(6332,5464),(6333,5465),(6334,5466),(6335,5467),(6336,5468),(6337,5469),(6338,5470),(6339,5471),(6340,5472),(6341,5473),(6342,5474),(6343,5475),(6344,5476),(6345,5477),(6346,5478),(6347,5479),(6348,5480),(6349,5481),(6350,5482),(6353,5483),(6358,5484),(6359,5486),(6360,5487),(6361,5488),(6362,5489),(6363,5490),(6364,5491),(6366,5492),(6369,5493),(6371,5494),(6373,5497),(6375,5498),(6376,5499),(6377,5500),(6378,5501),(6379,5502),(6380,5503),(6381,5504),(6383,5505),(6386,5506),(6388,5507),(6389,5508),(6394,5509),(6395,5510),(6396,5511),(6397,5512),(6398,5513),(6399,5514),(6400,5515),(6401,5516),(6402,5517),(6403,5518),(6404,5519),(6405,5520),(6406,5521),(6407,5522),(6408,5523),(6409,5524),(6410,5525),(6411,5526),(6412,5527),(6415,5528),(6420,5529),(6421,5531),(6422,5532),(6423,5533),(6424,5534),(6425,5535),(6426,5536),(6428,5537),(6431,5538),(6433,5539),(6435,5542),(6437,5543),(6438,5544),(6439,5545),(6440,5546),(6441,5547),(6442,5548),(6443,5549),(6445,5550),(6448,5551),(6450,5552),(6451,5553),(6456,5554),(6457,5555),(6458,5556),(6459,5557),(6460,5558),(6461,5559),(6462,5560),(6463,5561),(6464,5562),(6467,5563),(6468,5564),(6469,5565),(6470,5566),(6471,5567),(6472,5568),(6473,5569),(6474,5570),(6477,5571),(6478,5572),(6479,5573),(6480,5574),(6483,5575),(6484,5576),(6485,5577),(6486,5578),(6487,5579),(6490,5580),(6491,5581),(6492,5582),(6493,5583),(6494,5584),(6495,5585),(6496,5586),(6498,5587),(6499,5588),(6500,5589),(6501,5590),(6502,5591),(6503,5592),(6505,5594),(6508,5596),(6509,5597),(6510,5598),(6511,5599),(6512,5601),(6513,5602),(6514,5603),(6515,5604),(6516,5605),(6517,5606),(6519,5607),(6522,5608),(6524,5609),(6526,5612),(6528,5613),(6529,5614),(6530,5615),(6531,5616),(6532,5617),(6533,5618),(6534,5619),(6535,5620),(6536,5621),(6537,5622),(6538,5623),(6539,5624),(6541,5625),(6544,5626),(6545,5627),(6546,5628),(6548,5629),(6549,5631),(6550,5632),(6551,5633),(6552,5634),(6553,5635),(6554,5636),(6555,5637),(6556,5638),(6557,5639),(6558,5640),(6559,5641),(6560,5642),(6561,5643),(6562,5644),(6563,5645),(6566,5646),(6567,5647),(6568,5648),(6569,5650),(6570,5651),(6571,5653),(6572,5654),(6573,5655),(6574,5656),(6575,5659),(6576,5660),(6577,5661),(6578,5662),(6579,5663),(6580,5664),(6581,5665),(6582,5666),(6583,5667),(6584,5669),(6586,5670),(6587,5671),(6588,5672),(6591,5673),(6592,5674),(6596,5675),(6597,5676),(6598,5677),(6599,5678),(6600,5679),(6601,5680),(6602,5681),(6603,5682),(6604,5683),(6605,5684),(6606,5685),(6607,5686),(6608,5687),(6609,5688),(6610,5689),(6611,5690),(6612,5691),(6615,5692),(6618,5693),(6620,5694),(6621,5695),(6624,5696),(6627,5697),(6629,5698),(6630,5699),(6633,5700),(6636,5701),(6638,5702),(6639,5703),(6642,5704),(6648,5705),(6650,5706),(6651,5707),(6657,5708),(6658,5709),(6659,5710),(6661,5711),(6667,5713),(6671,5715),(6672,5716),(6673,5717),(6675,5718),(6681,5720),(6685,5722),(6686,5723),(6689,5724),(6690,5725),(6694,5727),(6697,5729),(6699,5731),(6700,5732),(6701,5733),(6702,5734),(6703,5735),(6704,5736),(6705,5737),(6706,5738),(6708,5739),(6709,5740),(6710,5741),(6711,5742),(6712,5743),(6714,5745),(6715,5746),(6716,5748),(6717,5749),(6720,5750),(6723,5751),(6725,5752),(6726,5753),(6729,5754),(6732,5755),(6734,5756),(6735,5757),(6738,5758),(6741,5759),(6743,5760),(6744,5761),(6747,5762),(6753,5763),(6755,5764),(6756,5765),(6762,5766),(6763,5767),(6764,5768),(6766,5769),(6772,5771),(6775,5773),(6776,5774),(6777,5775),(6786,5776),(6787,5777),(6791,5778),(6792,5779),(6796,5780),(6800,5781),(6802,5783),(6805,5785),(6806,5786),(6809,5787),(6810,5788),(6818,5789),(6822,5791),(6830,5792),(6833,5794),(6834,5796),(6835,5797),(6836,5798),(6837,5799),(6838,5800),(6839,5801),(6840,5802),(6843,5803),(6849,5804),(6850,5805),(6851,5809),(6852,5810),(6853,5811),(6854,5812),(6855,5813),(6856,5814),(6858,5815),(6860,5816),(6861,5818),(6862,5819),(6863,5820),(6864,5821),(6865,5822),(6866,5823),(6867,5824),(6868,5825),(6869,5826),(6870,5827),(6871,5828),(6873,5829),(6876,5830),(6877,5831),(6878,5832),(6879,5833),(6881,5834),(6884,5835),(6885,5837),(6886,5838),(6887,5839),(6888,5840),(6889,5841),(6891,5842),(6892,5843),(6894,5844),(6895,5845),(6896,5846),(6897,5847),(6898,5848),(6899,5849),(6900,5850),(6901,5851),(6902,5852),(6905,5853),(6906,5854),(6907,5855),(6908,5860),(6909,5862),(6911,5865),(6912,5866),(6914,5870),(6916,5871),(6917,5872),(6918,5873),(6919,5874),(6920,5875),(6921,5876),(6922,5877),(6923,5878),(6924,5879),(6925,5880),(6926,5881),(6928,5882),(6931,5883),(6932,5884),(6937,5885),(6938,5886),(6939,5887),(6940,5888),(6941,5890),(6942,5891),(6943,5893),(6944,5894),(6945,5895),(6946,5896),(6947,5899),(6948,5900),(6949,5901),(6950,5902),(6951,5903),(6952,5904),(6953,5905),(6954,5906),(6955,5907),(6956,5908),(6957,5909),(6958,5910),(6960,5911),(6961,5912),(6962,5913),(6963,5914),(6965,5915),(6968,5916),(6969,5917),(6970,5918),(6971,5919),(6974,5920),(6975,5921),(6976,5922),(6978,5923),(6981,5924),(6982,5925),(6985,5926),(6987,5928),(6990,5929),(6991,5931),(6992,5936),(6993,5937),(6994,5938),(6995,5939),(6996,5940),(6997,5941),(6998,5942),(6999,5943),(7000,5944),(7001,5946),(7003,5947),(7006,5948),(7007,5949),(7011,5950),(7012,5951),(7013,5952),(7015,5953),(7016,5954),(7017,5955),(7018,5956),(7019,5957),(7020,5958),(7021,5959),(7022,5960),(7023,5961),(7028,5962),(7029,5963),(7030,5964),(7031,5966),(7032,5967),(7033,5968),(7034,5969),(7035,5970),(7036,5971),(7037,5972),(7038,5973),(7039,5974),(7040,5975),(7042,5977),(7044,5981),(7046,5984),(7047,5985),(7061,5986),(7079,5987),(7094,5988),(7096,5990),(7097,5991),(7111,5992),(7129,5993),(7144,5994),(7146,5996),(7147,5997),(7161,5998),(7179,5999),(7194,6000),(7196,6002),(7197,6003),(7204,6004),(7210,6005),(7215,6007),(7216,6008),(7223,6010),(7224,6011),(7234,6012),(7248,6013),(7263,6014),(7265,6016),(7266,6017),(7276,6018),(7291,6019),(7293,6021),(7294,6022),(7296,6024),(7297,6025),(7311,6026),(7330,6027),(7333,6030),(7347,6031),(7366,6032),(7368,6034),(7369,6038),(7370,6039),(7371,6040),(7372,6041),(7373,6042),(7375,6043),(7377,6044),(7378,6046),(7379,6047),(7380,6048),(7381,6049),(7382,6050),(7383,6051),(7384,6052),(7385,6053),(7386,6054),(7387,6055),(7389,6056),(7392,6057),(7393,6058),(7394,6059),(7395,6060),(7396,6061),(7397,6062),(7398,6063),(7399,6064),(7400,6065),(7401,6066),(7402,6067),(7403,6069),(7404,6070),(7405,6071),(7406,6072),(7407,6073),(7408,6074),(7409,6075),(7410,6076),(7411,6077),(7412,6078),(7413,6079),(7414,6080),(7416,6082),(7417,6083),(7418,6084),(7419,6085),(7420,6086),(7422,6089),(7423,6091),(7424,6092),(7425,6093),(7426,6098),(7427,6101),(7428,6102),(7429,6103),(7431,6109),(7432,6110),(7433,6111),(7434,6112),(7435,6113),(7436,6114),(7437,6116),(7439,6117),(7440,6118),(7441,6119),(7443,6122),(7444,6123),(7447,6124),(7450,6125),(7453,6126),(7456,6127),(7458,6130),(7459,6131),(7460,6132),(7461,6133),(7463,6134),(7464,6135),(7466,6136),(7468,6138),(7470,6141),(7471,6142),(7472,6143),(7473,6144),(7475,6145),(7476,6146),(7477,6148),(7479,6151),(7480,6152),(7481,6153),(7482,6154),(7484,6155),(7485,6156),(7486,6158),(7488,6161),(7489,6162),(7490,6163),(7491,6164),(7493,6165),(7494,6166),(7496,6167),(7499,6168),(7500,6170),(7502,6174),(7504,6175),(7505,6176),(7506,6177),(7507,6178),(7508,6179),(7513,6180),(7515,6181),(7516,6182),(7517,6183),(7518,6184),(7519,6185),(7520,6186),(7521,6187),(7522,6188),(7523,6190),(7524,6191),(7525,6192),(7526,6193),(7527,6194),(7528,6195),(7529,6196),(7530,6197),(7533,6198),(7534,6199),(7535,6200),(7536,6201),(7537,6202),(7539,6204),(7540,6206),(7541,6207),(7542,6208),(7543,6209),(7544,6210),(7545,6211),(7547,6212),(7550,6213),(7551,6214),(7552,6215),(7553,6216),(7554,6217),(7555,6218),(7556,6219),(7557,6220),(7558,6221),(7560,6223),(7561,6225),(7563,6227),(7564,6228),(7565,6229),(7566,6230),(7567,6231),(7568,6232),(7570,6234),(7571,6236),(7572,6238),(7573,6239),(7574,6240),(7575,6241),(7576,6242),(7578,6243),(7581,6244),(7582,6245),(7583,6246),(7584,6247),(7585,6248),(7586,6249),(7587,6250),(7588,6251),(7589,6252),(7590,6253),(7591,6254),(7592,6255),(7593,6256),(7594,6257),(7595,6258),(7596,6259),(7599,6260),(7600,6261),(7604,6263),(7606,6267),(7607,6268),(7608,6269),(7610,6272),(7611,6273),(7612,6275),(7613,6276),(7616,6277),(7617,6279),(7619,6282),(7621,6283),(7622,6284),(7623,6285),(7624,6286),(7625,6287),(7626,6288),(7629,6289),(7632,6290),(7633,6291),(7634,6293),(7635,6294),(7636,6295),(7637,6296),(7638,6298),(7639,6299),(7640,6300),(7642,6303),(7643,6304),(7645,6305),(7647,6306),(7648,6307),(7649,6308),(7650,6309),(7651,6310),(7653,6311),(7655,6312),(7657,6313),(7658,6315),(7660,6318),(7661,6319),(7662,6320),(7663,6321),(7664,6322),(7665,6323),(7667,6324),(7669,6325),(7670,6327),(7671,6329),(7673,6330),(7674,6331),(7675,6332),(7676,6333),(7677,6334),(7679,6335),(7681,6336),(7683,6337),(7685,6338),(7686,6340),(7688,6343),(7689,6344),(7690,6345),(7691,6346),(7692,6347),(7693,6348),(7694,6349),(7695,6350),(7696,6351),(7697,6352),(7699,6353),(7700,6354),(7701,6355),(7702,6357),(7703,6358),(7704,6359),(7705,6361),(7706,6362),(7707,6363),(7708,6364),(7710,6365),(7711,6366),(7712,6367),(7714,6370),(7715,6371),(7716,6372),(7717,6374),(7718,6375),(7719,6377),(7721,6380),(7722,6381),(7723,6382),(7724,6383),(7725,6384),(7726,6385),(7727,6386),(7728,6387),(7734,6388),(7740,6389),(7744,6390),(7745,6391),(7746,6392),(7747,6393),(7748,6394),(7749,6396),(7750,6397),(7751,6398),(7752,6400),(7753,6401),(7754,6402),(7755,6403),(7756,6404),(7757,6406),(7758,6407),(7759,6408),(7760,6409),(7761,6410),(7762,6411),(7763,6412),(7766,6413),(7769,6414),(7770,6416),(7772,6418),(7773,6420),(7776,6422),(7777,6424),(7779,6427),(7780,6428),(7781,6429),(7782,6430),(7783,6431),(7784,6432),(7785,6433),(7786,6434),(7788,6436),(7790,6440),(7792,6441),(7793,6442),(7794,6443),(7797,6444),(7800,6445),(7801,6447),(7802,6448),(7803,6449),(7804,6450),(7805,6451),(7806,6452),(7807,6453),(7808,6454),(7809,6455),(7810,6456),(7811,6457),(7813,6458),(7814,6459),(7815,6460),(7816,6461),(7817,6462),(7818,6463),(7819,6464),(7820,6465),(7821,6466),(7822,6467),(7823,6468),(7824,6469),(7825,6470),(7826,6471),(7827,6472),(7828,6473),(7829,6474),(7830,6475),(7831,6476),(7833,6477),(7834,6478),(7835,6479),(7836,6480),(7838,6482),(7839,6483),(7841,6484),(7842,6485),(7843,6486),(7844,6487),(7845,6490),(7846,6493),(7847,6494),(7848,6495),(7849,6496),(7850,6497),(7851,6498),(7852,6499),(7853,6500),(7854,6501),(7855,6502),(7856,6503),(7858,6504),(7859,6505),(7860,6506),(7862,6507),(7863,6508),(7864,6509),(7865,6510),(7866,6511),(7867,6512),(7868,6513),(7869,6516),(7870,6517),(7871,6518),(7872,6519),(7873,6520),(7874,6523),(7875,6524),(7876,6525),(7877,6526),(7878,6527),(7881,6528),(7882,6529),(7883,6530),(7884,6531),(7885,6532),(7888,6534),(7890,6536),(7892,6537),(7893,6538),(7897,6539),(7900,6540),(7901,6541),(7904,6542),(7909,6543),(7910,6545),(7914,6546),(7918,6547),(7922,6548),(7925,6549),(7926,6550),(7929,6551),(7934,6552),(7935,6554),(7939,6555),(7940,6556),(7941,6557),(7942,6558),(7946,6559),(7947,6560),(7948,6561),(7950,6562),(7951,6563),(7952,6564),(7956,6565),(7957,6566),(7958,6567),(7962,6568),(7966,6569),(7971,6570),(7973,6571),(7974,6573),(7978,6574),(7979,6575),(7980,6576),(7982,6577),(7984,6578),(7985,6579),(7987,6580),(7989,6583),(7990,6584),(7992,6585),(7993,6586),(7994,6587),(7995,6588),(7996,6589),(7997,6590),(7998,6591),(8001,6592),(8003,6594),(8006,6595),(8007,6596),(8008,6597),(8011,6598),(8012,6600),(8014,6601),(8015,6602),(8017,6603),(8018,6604),(8019,6605),(8020,6606),(8021,6607),(8022,6608),(8023,6609),(8024,6610),(8025,6612),(8026,6614),(8027,6615),(8028,6616),(8029,6617),(8030,6618),(8031,6619),(8032,6620),(8033,6621),(8034,6622),(8036,6624),(8037,6627),(8038,6628),(8039,6629),(8040,6630),(8041,6631),(8042,6632),(8043,6633),(8044,6634),(8045,6636),(8046,6639),(8047,6640),(8048,6641),(8050,6643),(8051,6644),(8052,6645),(8053,6646),(8056,6647),(8057,6649),(8058,6652),(8059,6653),(8060,6654),(8061,6655),(8062,6656),(8063,6657),(8065,6658),(8067,6659),(8068,6661),(8069,6663),(8070,6664),(8071,6665),(8072,6666),(8073,6667),(8074,6668),(8078,6669),(8079,6670),(8081,6671),(8082,6672),(8083,6673),(8087,6674),(8088,6675),(8089,6676),(8093,6677),(8094,6678),(8095,6679),(8097,6680),(8098,6682),(8099,6683),(8100,6684),(8101,6685),(8102,6686),(8103,6687),(8104,6688),(8105,6689),(8106,6690),(8107,6691),(8108,6692),(8109,6693),(8110,6694),(8111,6695),(8112,6696),(8113,6697),(8116,6698),(8118,6700),(8119,6701),(8121,6702),(8122,6703),(8123,6704),(8124,6705),(8125,6706),(8126,6707),(8127,6708),(8128,6709),(8129,6710),(8130,6711),(8131,6712),(8132,6713),(8135,6714),(8138,6716),(8140,6718),(8141,6719),(8143,6720),(8144,6721),(8145,6722),(8146,6723),(8147,6724),(8148,6726),(8149,6727),(8150,6728),(8151,6729),(8152,6730),(8153,6731),(8154,6732),(8155,6733),(8156,6734),(8157,6735),(8159,6737),(8160,6738),(8161,6739),(8162,6740),(8163,6741),(8164,6742),(8167,6743),(8170,6745),(8172,6747),(8173,6748),(8175,6749),(8176,6750),(8177,6751),(8178,6752),(8179,6753),(8180,6754),(8181,6756),(8182,6757),(8183,6758),(8184,6761),(8185,6762),(8186,6763),(8187,6764),(8188,6765),(8189,6766),(8190,6767),(8193,6769),(8194,6770),(8196,6771),(8199,6772),(8200,6773),(8201,6774),(8202,6775),(8203,6776),(8204,6778),(8207,6779),(8208,6780),(8211,6781),(8212,6782),(8215,6784),(8216,6785),(8221,6786),(8226,6788),(8228,6791),(8229,6792),(8230,6793),(8231,6795),(8232,6797),(8233,6798),(8234,6801),(8235,6802),(8236,6803),(8237,6804),(8238,6805),(8239,6806),(8241,6807),(8242,6810),(8243,6811),(8244,6812),(8245,6813),(8246,6814),(8247,6815),(8249,6816),(8250,6819),(8251,6820),(8252,6821),(8253,6822),(8254,6823),(8255,6824),(8257,6828),(8258,6829),(8259,6830),(8260,6831),(8261,6832),(8262,6833),(8263,6834),(8264,6835),(8266,6836),(8267,6838),(8268,6839),(8269,6840),(8270,6841),(8271,6842),(8273,6844),(8274,6846),(8275,6848),(8276,6850),(8279,6853),(8281,6854),(8282,6855),(8283,6856),(8284,6857),(8285,6858),(8286,6859),(8288,6860),(8290,6861),(8292,6862),(8293,6864),(8294,6865),(8295,6866),(8296,6867),(8297,6868),(8298,6869),(8299,6870),(8300,6872),(8301,6873),(8302,6874),(8307,6875),(8309,6876),(8310,6877),(8311,6879),(8312,6880),(8313,6881),(8314,6882),(8315,6883),(8316,6884),(8317,6885),(8318,6886),(8319,6887),(8320,6888),(8322,6889),(8323,6890),(8328,6891),(8329,6892),(8330,6893),(8331,6894),(8332,6895),(8333,6896),(8334,6898),(8335,6899),(8336,6900),(8337,6901),(8338,6902),(8339,6904),(8342,6905),(8343,6908),(8344,6911),(8345,6912),(8346,6913),(8347,6914),(8348,6915),(8349,6916),(8350,6917),(8351,6918),(8352,6919),(8353,6920),(8354,6921),(8355,6922),(8356,6923),(8359,6924),(8361,6926),(8362,6928),(8363,6929),(8364,6930),(8365,6931),(8366,6934),(8367,6935),(8368,6936),(8369,6937),(8370,6938),(8372,6939),(8374,6940),(8375,6941),(8376,6942),(8377,6943),(8378,6944),(8379,6945),(8382,6946),(8385,6947),(8386,6948),(8387,6949),(8388,6950),(8391,6951),(8394,6952),(8395,6953),(8396,6954),(8397,6956),(8398,6957),(8399,6958),(8400,6959),(8405,6960),(8406,6961),(8407,6962),(8409,6963),(8410,6965),(8411,6966),(8412,6967),(8413,6968),(8414,6969),(8415,6970),(8416,6971),(8417,6972),(8418,6973),(8419,6974),(8420,6975),(8421,6976),(8422,6978),(8423,6979),(8424,6980),(8425,6981),(8426,6982),(8427,6983),(8428,6984),(8429,6985),(8430,6987),(8431,6988),(8432,6989),(8433,6990),(8434,6991),(8435,6992),(8436,6993),(8437,6994),(8438,6996),(8439,6997),(8440,6998),(8441,6999),(8442,7000),(8443,7002),(8444,7003),(8445,7004),(8446,7005),(8447,7006),(8448,7009),(8449,7010),(8450,7011),(8451,7012),(8453,7014),(8456,7016),(8457,7017),(8458,7018),(8459,7019),(8460,7020),(8461,7021),(8462,7022),(8463,7023),(8465,7024),(8466,7025),(8467,7026),(8468,7027),(8469,7029),(8471,7030),(8472,7031),(8473,7032),(8474,7033),(8475,7034),(8476,7035),(8478,7036),(8479,7037),(8481,7038),(8482,7040),(8483,7041),(8484,7042),(8485,7043),(8486,7044),(8487,7045),(8488,7046),(8489,7047),(8490,7048),(8491,7049),(8492,7050),(8493,7051),(8494,7052),(8495,7053),(8496,7054),(8497,7055),(8499,7057),(8500,7058),(8501,7059),(8502,7060),(8503,7061),(8504,7062),(8505,7063),(8506,7064),(8507,7066),(8508,7068),(8509,7070),(8510,7071),(8511,7072),(8512,7073),(8513,7074),(8514,7075),(8515,7076),(8516,7077),(8517,7078),(8518,7079),(8519,7080),(8520,7081),(8521,7082),(8522,7083),(8525,7085),(8527,7088),(8528,7091),(8529,7092),(8530,7093),(8531,7094),(8535,7095),(8536,7096),(8537,7097),(8538,7098),(8539,7099),(8540,7101),(8541,7102),(8542,7103),(8545,7104),(8548,7106),(8549,7107),(8550,7108),(8551,7109),(8553,7110),(8554,7111),(8555,7112),(8557,7113),(8558,7115),(8559,7116),(8560,7117),(8562,7118),(8564,7121),(8565,7122),(8566,7123),(8567,7124),(8568,7125),(8569,7126),(8570,7128),(8571,7129),(8572,7130),(8575,7131),(8579,7132),(8580,7133),(8581,7134),(8582,7135),(8583,7136),(8584,7137),(8585,7138),(8586,7139),(8589,7140),(8590,7142),(8591,7143),(8592,7144),(8593,7145),(8594,7146),(8595,7147),(8596,7148),(8597,7149),(8598,7150),(8599,7151),(8602,7152),(8603,7153),(8604,7154),(8605,7155),(8606,7156),(8607,7157),(8608,7158),(8609,7159),(8610,7160),(8611,7161),(8612,7162),(8613,7163),(8615,7165),(8616,7166),(8617,7167),(8618,7168),(8619,7169),(8620,7170),(8621,7171),(8622,7172),(8623,7173),(8624,7174),(8625,7175),(8626,7177),(8627,7178),(8630,7179),(8631,7180),(8632,7181),(8633,7182),(8634,7183),(8635,7184),(8636,7185),(8637,7186),(8638,7187),(8639,7188),(8642,7189),(8643,7190),(8646,7192),(8647,7193),(8648,7194),(8649,7195),(8650,7196),(8652,7198),(8653,7199),(8654,7201),(8656,7209),(8657,7210),(8658,7211),(8659,7212),(8660,7213),(8661,7214),(8662,7215),(8663,7216),(8664,7217),(8665,7218),(8666,7219),(8667,7220),(8668,7221),(8669,7222),(8670,7223),(8671,7224),(8672,7225),(8673,7226),(8674,7227),(8675,7228),(8676,7229),(8677,7231),(8678,7232),(8679,7234),(8680,7235),(8681,7237),(8682,7238),(8683,7239),(8685,7241),(8686,7244),(8687,7245),(8688,7246),(8689,7247),(8690,7248),(8691,7249),(8692,7250),(8693,7251),(8694,7252),(8695,7253),(8696,7254),(8697,7255),(8698,7256),(8699,7257),(8700,7258),(8701,7259),(8702,7261),(8703,7262),(8704,7263),(8705,7264),(8706,7266),(8707,7267),(8708,7268),(8709,7269),(8711,7271),(8712,7272),(8713,7273),(8714,7274),(8715,7277),(8716,7278),(8717,7279),(8718,7280),(8719,7282),(8720,7283),(8721,7284),(8722,7285),(8723,7286),(8724,7287),(8725,7288),(8726,7289),(8727,7290),(8728,7291),(8729,7292),(8730,7293),(8731,7294),(8732,7296),(8733,7298),(8734,7299),(8735,7300),(8736,7301),(8737,7302),(8738,7303),(8739,7304),(8740,7305),(8741,7306),(8742,7308),(8743,7309),(8744,7311),(8745,7312),(8746,7314),(8747,7315),(8748,7316),(8749,7317),(8750,7319),(8751,7320),(8752,7321),(8753,7322),(8754,7323),(8755,7324),(8756,7325),(8757,7326),(8758,7327),(8759,7329),(8760,7330),(8761,7331),(8762,7332),(8763,7333),(8764,7334),(8765,7335),(8766,7336),(8767,7337),(8768,7338),(8769,7339),(8770,7340),(8771,7341),(8772,7342),(8773,7343),(8774,7344),(8775,7345),(8776,7346),(8777,7347),(8778,7348),(8779,7349),(8780,7350),(8781,7351),(8782,7352),(8783,7353),(8784,7354),(8785,7355),(8786,7356),(8787,7357),(8788,7358),(8789,7360),(8790,7361),(8791,7362),(8792,7363),(8793,7364),(8794,7366),(8795,7367),(8796,7368),(8797,7369),(8798,7370),(8799,7372),(8800,7373),(8801,7374),(8802,7375),(8803,7377),(8804,7378),(8805,7380),(8806,7381),(8807,7382),(8808,7383),(8809,7385),(8810,7387),(8811,7388),(8812,7390),(8813,7391),(8814,7393),(8815,7394),(8816,7395),(8817,7396),(8818,7398),(8819,7399),(8820,7400),(8821,7402),(8822,7403),(8823,7404),(8824,7405),(8825,7407),(8826,7408),(8827,7409),(8828,7411),(8829,7412),(8830,7413),(8831,7414),(8832,7416),(8833,7417),(8834,7418),(8835,7420),(8836,7421),(8837,7422),(8838,7423),(8839,7425),(8840,7426),(8841,7427),(8842,7429),(8843,7430),(8844,7431),(8845,7432),(8846,7434),(8847,7435),(8848,7436),(8849,7438),(8850,7439),(8851,7440),(8852,7441),(8853,7443),(8854,7444),(8855,7445),(8856,7447),(8857,7448),(8858,7449),(8859,7450),(8860,7452),(8861,7453),(8862,7454),(8863,7456),(8864,7457),(8865,7458),(8866,7459),(8867,7461),(8868,7462),(8869,7463),(8870,7465),(8871,7466),(8872,7468),(8873,7469),(8874,7470),(8875,7471),(8876,7473),(8877,7474),(8878,7475),(8879,7476),(8880,7477),(8881,7478),(8882,7479),(8883,7481),(8884,7482),(8885,7484),(8886,7485),(8887,7486),(8888,7487),(8889,7488),(8890,7489),(8891,7490),(8892,7491),(8893,7492),(8894,7493),(8895,7494),(8896,7495),(8897,7496),(8898,7497),(8899,7498),(8900,7499),(8901,7500),(8902,7501),(8903,7502),(8904,7503),(8905,7505),(8906,7506),(8907,7507),(8908,7508),(8909,7509),(8910,7510),(8911,7511),(8912,7512),(8913,7513),(8915,7515),(8916,7516),(8917,7518),(8918,7519),(8919,7521),(8920,7522),(8921,7525),(8922,7526),(8923,7527),(8924,7528),(8925,7529),(8926,7530),(8927,7531),(8928,7532),(8929,7533),(8930,7534),(8931,7536),(8932,7537),(8933,7538),(8934,7539),(8935,7540),(8936,7541),(8937,7542),(8938,7543),(8939,7545),(8940,7546),(8941,7547),(8942,7548),(8943,7549),(8944,7550),(8945,7551),(8946,7552),(8947,7554),(8948,7555),(8949,7556),(8950,7557),(8951,7558),(8952,7559),(8953,7561),(8954,7562),(8955,7563),(8956,7564),(8957,7565),(8958,7566),(8959,7567),(8960,7568),(8961,7569),(8962,7570),(8963,7571),(8964,7572),(8965,7573),(8966,7574),(8967,7576),(8968,7577),(8969,7578),(8970,7579),(8971,7580),(8972,7581),(8973,7582),(8974,7583),(8975,7584),(8976,7585),(8977,7586),(8978,7588),(8979,7589),(8980,7590),(8981,7591),(8982,7592),(8983,7593),(8984,7594),(8985,7595),(8986,7596),(8987,7597),(8988,7599),(8989,7600),(8990,7601),(8991,7603),(8992,7604),(8993,7606),(8994,7607),(8995,7608),(8996,7610),(8997,7611),(8998,7612),(8999,7613),(9000,7614),(9001,7615),(9002,7616),(9003,7617),(9004,7618),(9005,7619),(9006,7620),(9007,7621),(9008,7622),(9009,7623),(9010,7624),(9011,7625),(9012,7627),(9013,7628),(9014,7629),(9015,7630),(9016,7631),(9017,7632),(9018,7634),(9019,7635),(9020,7636),(9021,7637),(9022,7638),(9023,7639),(9024,7640),(9025,7641),(9026,7642),(9027,7644),(9028,7645),(9029,7646),(9030,7647),(9031,7648),(9032,7649),(9033,7650),(9034,7651),(9035,7652),(9036,7653),(9037,7654),(9038,7655),(9039,7656),(9040,7657),(9041,7658),(9042,7659),(9043,7660),(9044,7661),(9045,7662),(9046,7663),(9047,7664),(9048,7665),(9049,7666),(9050,7667),(9051,7668),(9052,7669),(9053,7670),(9054,7671),(9055,7672),(9056,7673),(9057,7674),(9058,7675),(9059,7676),(9060,7677),(9061,7678),(9062,7679),(9063,7680),(9064,7681),(9065,7682),(9066,7683),(9067,7684),(9068,7685),(9069,7687),(9070,7688),(9071,7689),(9072,7690),(9073,7691),(9074,7692),(9075,7694),(9076,7695),(9077,7696),(9078,7697),(9079,7698),(9080,7699),(9081,7700),(9082,7701),(9083,7702),(9084,7703),(9085,7705),(9086,7706),(9087,7707),(9088,7708),(9089,7709),(9090,7711),(9091,7713),(9092,7714),(9093,7715),(9094,7716),(9095,7717),(9096,7718),(9097,7720),(9098,7721),(9099,7722),(9100,7723),(9101,7724),(9102,7725),(9103,7726),(9104,7727),(9105,7728),(9106,7729),(9107,7730),(9108,7731),(9109,7732),(9110,7733),(9111,7734),(9112,7735),(9113,7736),(9114,7737),(9115,7738),(9116,7739),(9117,7740),(9118,7741),(9119,7742),(9120,7743),(9121,7744),(9122,7745),(9123,7746),(9124,7747),(9125,7748),(9126,7749),(9127,7750),(9128,7751),(9129,7752),(9130,7753),(9131,7754),(9132,7755),(9133,7756),(9134,7757),(9135,7758),(9136,7759),(9137,7760),(9138,7761),(9139,7762),(9140,7763),(9141,7764),(9142,7765),(9143,7766),(9144,7767),(9145,7768),(9146,7769),(9147,7770),(9148,7771),(9149,7772),(9150,7773),(9152,7775),(9153,7776),(9155,7783),(9157,7784),(9159,7785),(9160,7786),(9161,7787),(9164,7788),(9165,7789),(9166,7790),(9167,7791),(9168,7792),(9171,7794),(9172,7796),(9174,7799),(9175,7800),(9177,7801),(9179,7802),(9181,7805),(9182,7806),(9183,7807),(9185,7808),(9186,7809),(9187,7810),(9188,7811),(9191,7812),(9192,7813),(9193,7814),(9195,7815),(9197,7816),(9198,7817),(9199,7818),(9200,7819),(9203,7820),(9204,7822),(9206,7825),(9207,7827),(9209,7830),(9210,7831),(9211,7832),(9212,7833),(9213,7834),(9216,7835),(9217,7836),(9219,7840),(9221,7841),(9222,7842),(9225,7843),(9226,7844),(9227,7845),(9228,7846),(9231,7848),(9233,7850),(9234,7852),(9235,7853),(9236,7854),(9237,7855),(9238,7856),(9239,7857),(9240,7858),(9241,7859),(9242,7860),(9243,7861),(9244,7863),(9245,7866),(9249,7869),(9250,7870),(9251,7871),(9252,7872),(9253,7873),(9254,7874),(9255,7875),(9256,7876),(9257,7877),(9258,7878),(9259,7879),(9260,7880),(9261,7881),(9262,7882),(9263,7883),(9264,7884),(9265,7885),(9266,7886),(9267,7887),(9268,7888),(9269,7889),(9270,7890),(9271,7891),(9272,7892),(9273,7893),(9274,7894),(9275,7895),(9276,7896),(9277,7897),(9278,7898),(9279,7899),(9280,7900),(9281,7901),(9282,7902),(9283,7903),(9284,7904),(9285,7905),(9286,7906),(9287,7907),(9288,7909),(9289,7910),(9290,7911),(9291,7912),(9292,7913),(9293,7914),(9294,7915),(9295,7917),(9297,7918),(9299,7919),(9302,7920),(9305,7921),(9309,7922),(9311,7923),(9313,7924),(9315,7926),(9316,7927),(9319,7928),(9320,7929),(9321,7930),(9322,7931),(9323,7932),(9324,7933),(9325,7935),(9327,7936),(9329,7937),(9331,7938),(9333,7939),(9335,7940),(9337,7941),(9339,7942),(9341,7943),(9342,7944),(9343,7945),(9344,7947),(9345,7948),(9346,7950),(9347,7951),(9348,7953),(9350,7954),(9352,7955),(9354,7956),(9356,7957),(9358,7958),(9360,7959),(9362,7960),(9364,7961),(9366,7962),(9368,7963),(9370,7964),(9372,7965),(9374,7966),(9376,7967),(9378,7968),(9380,7969),(9382,7970),(9384,7971),(9386,7972),(9387,7973),(9388,7975),(9390,7976),(9392,7977),(9394,7978),(9395,7979),(9396,7981),(9397,7982),(9398,7983),(9400,7984),(9401,7986),(9403,7987),(9405,7988),(9407,7989),(9409,7990),(9411,7991),(9413,7992),(9414,7993),(9415,7995),(9417,7996),(9419,7997),(9421,7998),(9423,8001),(9425,8002),(9426,8003),(9427,8004),(9428,8005),(9429,8006),(9430,8007),(9431,8008),(9432,8009),(9433,8010),(9434,8011),(9435,8012),(9436,8013),(9437,8014),(9438,8016),(9439,8017),(9440,8018),(9441,8019),(9442,8020),(9443,8021),(9444,8022),(9445,8023),(9446,8024),(9447,8025),(9449,8026),(9450,8028),(9451,8029),(9452,8032),(9453,8033),(9454,8034),(9455,8035),(9456,8036),(9457,8037),(9458,8038),(9459,8039),(9460,8040),(9461,8041),(9462,8042),(9463,8043),(9464,8044),(9465,8045),(9466,8046),(9467,8047),(9468,8048),(9469,8049),(9470,8050),(9471,8051),(9472,8052),(9473,8053),(9474,8054),(9475,8055),(9476,8056),(9477,8057),(9478,8058),(9479,8059),(9480,8060),(9481,8061),(9482,8062),(9483,8063),(9484,8064),(9490,8065),(9492,8066),(9493,8067),(9494,8068),(9495,8069),(9496,8070),(9497,8071),(9498,8072),(9499,8073),(9500,8074),(9501,8075),(9502,8076),(9503,8077),(9504,8078),(9505,8079),(9506,8080),(9507,8081),(9508,8082),(9509,8083),(9510,8084),(9511,8085),(9512,8086),(9513,8087),(9514,8088),(9515,8089),(9516,8090),(9517,8091),(9518,8092),(9519,8093),(9520,8094),(9521,8095),(9522,8096),(9523,8097),(9524,8098),(9525,8099),(9526,8100),(9527,8101),(9528,8102),(9529,8103),(9530,8104),(9531,8105),(9532,8106),(9533,8107),(9534,8108),(9535,8109),(9536,8110),(9537,8111),(9538,8112),(9539,8113),(9540,8114),(9541,8115),(9542,8116),(9543,8117),(9544,8118),(9545,8119),(9546,8120),(9547,8121),(9548,8122),(9549,8123),(9550,8124),(9551,8125),(9552,8126),(9553,8127),(9554,8128),(9555,8129),(9556,8130),(9557,8131),(9558,8132),(9559,8133),(9560,8134),(9561,8135),(9562,8136),(9563,8137),(9564,8138),(9565,8139),(9566,8140),(9567,8141),(9568,8142),(9569,8143),(9570,8144),(9571,8145),(9572,8146),(9573,8147),(9574,8148),(9575,8149),(9576,8150),(9577,8151),(9578,8152),(9579,8153),(9580,8154),(9581,8155),(9582,8156),(9583,8157),(9584,8158),(9585,8159),(9586,8160),(9587,8161),(9588,8162),(9589,8163),(9590,8164),(9591,8165),(9592,8166),(9593,8167),(9594,8168),(9595,8169),(9596,8170),(9597,8171),(9598,8172),(9599,8173),(9600,8174),(9601,8175),(9602,8176),(9603,8177),(9604,8178),(9605,8179),(9606,8180),(9607,8181),(9608,8182),(9609,8183),(9610,8184),(9611,8185),(9612,8186),(9613,8187),(9614,8190),(9615,8191),(9616,8192),(9617,8193),(9618,8195),(9619,8196),(9620,8197),(9621,8198),(9622,8199),(9623,8200),(9624,8201),(9625,8202),(9626,8203),(9629,8204),(9630,8205),(9631,8206),(9632,8207),(9635,8208),(9636,8209),(9637,8210),(9638,8211),(9639,8212),(9640,8213),(9641,8214),(9642,8215),(9643,8216),(9644,8217),(9645,8218),(9646,8219),(9647,8220),(9648,8221),(9649,8222),(9650,8223),(9651,8224),(9652,8225),(9653,8226),(9654,8227),(9655,8228),(9656,8229),(9657,8231),(9658,8232),(9659,8233),(9660,8235),(9661,8236),(9662,8237),(9663,8239),(9665,8241),(9666,8242),(9667,8244),(9668,8245),(9669,8246),(9670,8247),(9671,8248),(9672,8249),(9673,8250),(9674,8251),(9675,8252),(9676,8254),(9677,8255),(9678,8256),(9679,8258),(9680,8259),(9681,8260),(9682,8261),(9683,8263),(9684,8264),(9686,8265),(9687,8266),(9688,8267),(9689,8268),(9690,8269),(9692,8270),(9693,8271),(9695,8273),(9696,8274),(9697,8275),(9698,8276),(9699,8277),(9700,8278),(9702,8279),(9704,8280),(9705,8281),(9706,8282),(9707,8284),(9708,8285),(9709,8286),(9710,8287),(9711,8289),(9712,8290),(9713,8291),(9714,8292),(9715,8293),(9716,8294),(9717,8295),(9718,8296),(9720,8299),(9721,8300),(9722,8302),(9723,8303),(9725,8306),(9726,8307),(9728,8310),(9729,8312),(9730,8315),(9731,8316),(9732,8317),(9733,8318),(9734,8319),(9735,8321),(9736,8325),(9737,8326),(9738,8327),(9739,8328),(9741,8329),(9742,8330),(9743,8331),(9744,8332),(9746,8333),(9747,8334),(9748,8335),(9749,8336),(9751,8337),(9755,8339),(9758,8340),(9761,8341),(9763,8346),(9764,8347),(9765,8348),(9766,8349),(9767,8350),(9768,8351),(9769,8353),(9770,8354),(9771,8355),(9773,8356),(9776,8357),(9777,8359),(9779,8361),(9780,8362),(9781,8363),(9783,8364),(9786,8365),(9787,8368),(9788,8369),(9789,8370),(9790,8371),(9791,8374),(9792,8375),(9793,8376),(9794,8377),(9795,8378),(9796,8379),(9797,8380),(9798,8381),(9799,8382),(9800,8383),(9801,8384),(9802,8385),(9803,8386),(9804,8387),(9805,8388),(9811,8390),(9812,8391),(9814,8393),(9815,8394),(9816,8395),(9817,8396),(9818,8397),(9819,8399),(9820,8400),(9821,8401),(9822,8402),(9823,8404),(9824,8405),(9825,8407),(9826,8408),(9827,8411),(9828,8412),(9829,8413),(9830,8414),(9831,8415),(9832,8416),(9833,8417),(9834,8418),(9835,8420),(9836,8423),(9837,8424),(9838,8425),(9839,8426),(9840,8427),(9841,8428),(9843,8430),(9844,8431),(9845,8433),(9846,8434),(9847,8435),(9848,8436),(9849,8437),(9850,8438),(9851,8439),(9852,8440),(9853,8441),(9854,8442),(9856,8443),(9859,8444),(9860,8446),(9861,8448),(9862,8449),(9863,8450),(9864,8451),(9866,8452),(9869,8453),(9870,8455),(9871,8457),(9872,8458),(9874,8460),(9875,8461),(9876,8462),(9878,8463),(9880,8465),(9881,8466),(9884,8467),(9885,8469),(9886,8470),(9889,8471),(9890,8472),(9893,8473),(9894,8474),(9896,8478),(9897,8479),(9898,8480),(9899,8481),(9900,8482),(9902,8483),(9903,8484),(9904,8486),(9905,8489),(9906,8490),(9907,8491),(9908,8492),(9909,8493),(9910,8494),(9911,8495),(9913,8496),(9916,8497),(9917,8499),(9918,8501),(9919,8502),(9920,8503),(9921,8504),(9923,8505),(9926,8506),(9927,8508),(9928,8510),(9929,8513),(9930,8514),(9931,8515),(9933,8516),(9934,8520),(9937,8521),(9944,8522),(9948,8523),(9954,8524),(9959,8525),(9963,8526),(9974,8527),(9982,8528),(9985,8529),(9991,8530),(9994,8531),(10000,8532),(10003,8533),(10007,8534),(10019,8535),(10021,8536),(10026,8537),(10028,8538),(10032,8539),(10039,8540),(10044,8541),(10050,8542),(10052,8543)]
if __name__ == '__main__':
    _run_main(main, 2)
