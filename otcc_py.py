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
cg_from = 0
cg_to = 0
n_cg = 0
cg_cap = 0
def grow_i32(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap * 4, 299), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 301)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 310), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 312)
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

def name_hash(off):
    h = 0
    while pool[off if off >= 0 else _neg(pool, off)] != 0:
        h = h * 31 + pool[off if off >= 0 else _neg(pool, off)] & 16777215
        off += 1
    return h & 4095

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
    if pool[off if off >= 0 else _neg(pool, off)] == 95:
        return 1
    if 1 if pool[off if off >= 0 else _neg(pool, off)] == 118 and pool[_i0 if (_i0 := off + 1) >= 0 else _neg(pool, _i0)] == 95 else 0:
        return 1
    if pool_eq_lit(off, 105, 110, 0, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 97, 115, 0, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 116, 114, 121, 0, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 119, 105, 116, 104, 0, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 99, 108, 97, 115, 115, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 114, 97, 110, 103, 101, 0, 0, 0):
        return 1
    if pool_eq_lit(off, 103, 108, 111, 98, 97, 108, 115, 0):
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
    if_raw = _cast(_malloc(rcap * 4, 1542), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1593), _I32)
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
    _free(if_raw, 1614)
    _free(if_exp_buf, 1615)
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
                fname = _cast(_malloc(256, 1753), 'B')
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
                pbuf = _cast(_malloc(512, 1790), 'B')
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
                _free(pbuf, 1821)
                _free(fname, 1822)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 1831), _I32)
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
                _free(hbuf, 1857)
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
    c0 = pool[name_off if name_off >= 0 else _neg(pool, name_off)]
    while i >= 0:
        if 1 if pool[_i0 if (_i0 := loc_name[i if i >= 0 else _neg(loc_name, i)]) >= 0 else _neg(pool, _i0)] == c0 and pool_eq(loc_name[i if i >= 0 else _neg(loc_name, i)], name_off) else 0:
            return i
        i -= 1
    return -1

def find_glb(name_off):
    i = glb_hhead[name_hash(name_off)]
    while i >= 0:
        if pool_eq(glb_name[i if i >= 0 else _neg(glb_name, i)], name_off):
            return i
        i = glb_hnext[i if i >= 0 else _neg(glb_hnext, i)]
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
    floc = _cast(_malloc(floc_cap * 4, 3114), _I32)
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
                        if pool_eq(floc[fi], _L1_id_s):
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
    _free(floc, 3206)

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
    cname = _cast(_malloc(c_cap * 4, 3246), _I32)
    cok = _cast(_malloc(c_cap * 4, 3247), _I32)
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
            _L1_ci = 0
            while _L1_ci < nc:
                if 1 if cok[_L1_ci] and pool_eq(cname[_L1_ci], id_s) else 0:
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
    _free(cname, 3355)
    _free(cok, 3356)

def is_ssa_loc(name_off):
    i = 0
    while i < n_ssa_loc:
        if pool_eq(ssa_loc_name[i], name_off):
            return 1
        i += 1
    return 0

def scan_fn_ssa(pnames, nparams):
    global ssa_loc_name, n_ssa_loc, ssa_loc_cap
    n_ssa_loc = 0
    cap = 128
    nm = _cast(_malloc(cap * 4, 3374), _I32)
    wcnt = _cast(_malloc(cap * 4, 3375), _I32)
    wpos = _cast(_malloc(cap * 4, 3376), _I32)
    fpos = _cast(_malloc(cap * 4, 3377), _I32)
    bad = _cast(_malloc(cap * 4, 3378), _I32)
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
                if pool_eq(pnames[pi], id):
                    is_p = 1
                    break
                pi += 1
            ci = -1
            j = 0
            while j < nc:
                if pool_eq(nm[j], id):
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
    _free(nm, 3478)
    _free(wcnt, 3478)
    _free(wpos, 3478)
    _free(fpos, 3478)
    _free(bad, 3478)

def find_fn(name_off):
    i = fn_hhead[name_hash(name_off)]
    r = -1
    while i >= 0:
        if pool_eq(fn_name[i if i >= 0 else _neg(fn_name, i)], name_off):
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
    fn_hnext[n_fn if n_fn >= 0 else _neg(fn_hnext, n_fn)] = fn_hhead[name_hash(name_off)]
    fn_hhead[name_hash(name_off)] = n_fn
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
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, inl_sp, inl_uid, sub_name, sub_ebuf, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, n_eu_calls, expr_is_ptr, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, cg_from, cg_to, n_cg, cg_cap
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
            args = _cast(_malloc(32 * 4, 3746), _I32)
            arg_precs = _cast(_malloc(32 * 4, 3747), _I32)
            arg_bts = _cast(_malloc(32 * 4, 3748), _I32)
            arg_ptrs = _cast(_malloc(32 * 4, 3749), _I32)
            arg_cs = _cast(_malloc(32 * 4, 3750), _I32)
            arg_cvs = _cast(_malloc(32 * 4, 3751), _I32)
            arg_hrs = _cast(_malloc(32 * 4, 3752), _I32)
            arg_rlos = _cast(_malloc(32 * 4, 3753), _I32)
            arg_rhis = _cast(_malloc(32 * 4, 3754), _I32)
            arg_nns = _cast(_malloc(32 * 4, 3755), _I32)
            arg_vars = _cast(_malloc(32 * 4, 3756), _I32)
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
                _free(args, 3838)
                _free(arg_precs, 3838)
                _free(arg_bts, 3838)
                _free(arg_ptrs, 3838)
                _free(arg_cs, 3839)
                _free(arg_cvs, 3839)
                _free(arg_hrs, 3839)
                _free(arg_rlos, 3839)
                _free(arg_rhis, 3839)
                _free(arg_nns, 3839)
                _free(arg_vars, 3839)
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
                bind_names = _cast(_malloc(32 * 4, 3856), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 3857), _I32)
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
                        sub_hr = grow_i32(sub_hr, sub_len, sub_cap)
                        sub_rlo = grow_i32(sub_rlo, sub_len, sub_cap)
                        sub_rhi = grow_i32(sub_rhi, sub_len, sub_cap)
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
                _free(bind_names, 3989)
                _free(bind_exprs, 3989)
                _free(args, 3990)
                _free(arg_precs, 3990)
                _free(arg_bts, 3990)
                _free(arg_ptrs, 3990)
                _free(arg_cs, 3991)
                _free(arg_cvs, 3991)
                _free(arg_hrs, 3991)
                _free(arg_rlos, 3991)
                _free(arg_rhis, 3991)
                _free(arg_nns, 3991)
                _free(arg_vars, 3991)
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
            _L3_s = epos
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
            _free(args, 4031)
            _free(arg_precs, 4031)
            _free(arg_bts, 4031)
            _free(arg_ptrs, 4031)
            _free(arg_cs, 4032)
            _free(arg_cvs, 4032)
            _free(arg_hrs, 4032)
            _free(arg_rlos, 4032)
            _free(arg_rhis, 4032)
            _free(arg_nns, 4032)
            _free(arg_vars, 4032)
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
            return _L3_s
        if 1 if tok == 28 or tok == 29 else 0:
            _L4_is_inc = tok == 28
            eu_note_mod(name)
            next_tok()
            vpk = is_sym_ptr(name)
            vbt = get_sym_bt(name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            do_t = 1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) else 0
            _L5_s = epos
            if is_loc_esc(name):
                na = epos
                e_py_ident(name)
                eend()
                return e_mem_inc(na, -1, vbt, _L4_is_inc, 0)
            elif vu:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                ech(40)
                e_py_ident(name)
                if _L4_is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                e_s4(41, 32, 38, 32)
                e_mask(vn)
                ech(41)
                if _L4_is_inc:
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
                if _L4_is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                if vn != 32:
                    ech(44)
                    ech(32)
                    e_int(vn)
                ech(41)
                ech(41)
                if _L4_is_inc:
                    e_s6(32, 45, 32, 49, 41, 0)
                else:
                    e_s6(32, 43, 32, 49, 41, 0)
            else:
                ech(40)
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                e_py_ident(name)
                if _L4_is_inc:
                    e_s6(32, 43, 32, 49, 41, 32)
                else:
                    e_s6(32, 45, 32, 49, 41, 32)
                if _L4_is_inc:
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
            return _L5_s
        if tok == 91:
            apk = is_sym_ptr(name)
            _L6_cur = -1
            if inl_sp > 0:
                sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
                snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
                si = 0
                while si < snp:
                    if pool_eq(sub_name[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_name, _i0)], name):
                        apk = sub_ptr[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_ptr, _i0)]
                        _L6_cur = sub_ebuf[_i0 if (_i0 := sb + si) >= 0 else _neg(sub_ebuf, _i0)]
                        break
                    si += 1
            if _L6_cur < 0:
                _L6_cur = epos
                e_py_ident(name)
                eend()
            depth = 0
            while tok == 91:
                next_tok()
                _L7_idx = parse_expr()
                _L7_idx = e_mat_cur(_L7_idx)
                _L8_idx_nn = expr_nonneg
                idx_var = expr_is_var
                expect(93)
                depth += 1
                if 1 if tok == 28 or tok == 29 else 0:
                    _L9_is_inc = tok == 28
                    next_tok()
                    ebt = apk if (1 if (1 if depth == 1 and apk != 0 else 0) and apk != 7 else 0) else 1
                    return e_mem_inc(_L6_cur, _L7_idx, ebt, _L9_is_inc, 0)
                _L10_nxt = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if _L8_idx_nn else 1) else 0:
                    if 1 if depth == 1 and (0 if opt_no_inline else 1) else 0:
                        ecopy(_L6_cur)
                        ech(91)
                        if idx_var:
                            ecopy(_L7_idx)
                            e_s6(32, 105, 102, 32, 0, 0)
                            ecopy(_L7_idx)
                            e_s6(32, 62, 61, 32, 48, 32)
                            e_s6(101, 108, 115, 101, 32, 95)
                            e_s4(110, 101, 103, 40)
                            ecopy(_L6_cur)
                            ech(44)
                            ech(32)
                            ecopy(_L7_idx)
                            ech(41)
                        else:
                            e_s6(95, 105, 48, 32, 105, 102)
                            e_s6(32, 40, 95, 105, 48, 32)
                            e_s4(58, 61, 32, 0)
                            ecopy(_L7_idx)
                            e_s6(41, 32, 62, 61, 32, 48)
                            e_s6(32, 101, 108, 115, 101, 32)
                            e_s6(95, 110, 101, 103, 40, 0)
                            ecopy(_L6_cur)
                            e_s6(44, 32, 95, 105, 48, 41)
                        ech(93)
                    else:
                        e_s4(95, 114, 100, 40)
                        ecopy(_L6_cur)
                        ech(44)
                        ech(32)
                        ecopy(_L7_idx)
                        ech(41)
                else:
                    ecopy(_L6_cur)
                    ech(91)
                    ecopy(_L7_idx)
                    ech(93)
                eend()
                _L6_cur = _L10_nxt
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
            return _L6_cur
        if inl_sp > 0:
            _L11_sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
            _L12_snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
            _L13_si = 0
            while _L13_si < _L12_snp:
                if pool_eq(sub_name[_i0 if (_i0 := _L11_sb + _L13_si) >= 0 else _neg(sub_name, _i0)], name):
                    _L14_k = _L11_sb + _L13_si
                    expr_is_ptr = sub_ptr[_L14_k if _L14_k >= 0 else _neg(sub_ptr, _L14_k)]
                    expr_bt = sub_bt[_L14_k if _L14_k >= 0 else _neg(sub_bt, _L14_k)]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = sub_prec[_L14_k if _L14_k >= 0 else _neg(sub_prec, _L14_k)]
                    expr_nonneg = sub_nn[_L14_k if _L14_k >= 0 else _neg(sub_nn, _L14_k)]
                    expr_is_const = sub_c[_L14_k if _L14_k >= 0 else _neg(sub_c, _L14_k)]
                    expr_cval = sub_cv[_L14_k if _L14_k >= 0 else _neg(sub_cv, _L14_k)]
                    expr_has_rng = sub_hr[_L14_k if _L14_k >= 0 else _neg(sub_hr, _L14_k)]
                    expr_lo = sub_rlo[_L14_k if _L14_k >= 0 else _neg(sub_rlo, _L14_k)]
                    expr_hi = sub_rhi[_L14_k if _L14_k >= 0 else _neg(sub_rhi, _L14_k)]
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_is_var = 0
                    return sub_ebuf[_L14_k if _L14_k >= 0 else _neg(sub_ebuf, _L14_k)]
                _L13_si += 1
        eu_note_read(name)
        _L15_s = epos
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
        return _L15_s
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
        cond_save = _cast(_malloc((clen + 1) * 4, 6576), _I32)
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
        _free(cond_save, 6689)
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
            pnames = _cast(_malloc(32 * 4, 6814), _I32)
            pptr = _cast(_malloc(32 * 4, 6815), _I32)
            pbt_arr = _cast(_malloc(32 * 4, 6816), _I32)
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
                _free(pnames, 6861)
                _free(pptr, 6862)
                _free(pbt_arr, 6863)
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
            _free(pnames, 7024)
            _free(pptr, 7025)
            _free(pbt_arr, 7026)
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
                    glb_hnext[n_glb if n_glb >= 0 else _neg(glb_hnext, n_glb)] = glb_hhead[name_hash(name)]
                    glb_hhead[name_hash(name)] = n_glb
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, block_depth, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, glb_ptr, glb_bt, glb_arr, glb_file, glb_line, glb_stat, glb_written, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_cap, opt_no_inline, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_prec, sub_bt, sub_ptr, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, cg_from, cg_to, n_cg, cg_cap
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
    src = _cast(_malloc(src_cap * 4, 7953), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 7955), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 7957), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 7959), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 7961), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 7962), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 7963), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 7964), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 7965), _I32)
    loc_py = _cast(_malloc(loc_cap * 4, 7966), _I32)
    loc_has_rng = _cast(_malloc(loc_cap * 4, 7967), _I32)
    loc_rlo = _cast(_malloc(loc_cap * 4, 7968), _I32)
    loc_rhi = _cast(_malloc(loc_cap * 4, 7969), _I32)
    ssa_loc_cap = 128
    ssa_loc_name = _cast(_malloc(ssa_loc_cap * 4, 7971), _I32)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _cast(_malloc(seen_loc_cap * 4, 7974), _I32)
    n_seen_loc = 0
    loc_uid = 0
    block_depth = 0
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 7979), _I32)
    glb_hnext = _cast(_malloc(glb_cap * 4, 7980), _I32)
    glb_hhead = _cast(_malloc(4096 * 4, 7981), _I32)
    fn_hhead = _cast(_malloc(4096 * 4, 7982), _I32)
    hi = 0
    while hi < 4096:
        glb_hhead[hi] = -1
        fn_hhead[hi] = -1
        hi += 1
    glb_ptr = _cast(_malloc(glb_cap * 4, 7984), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 7985), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 7986), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 7987), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 7988), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 7989), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 7990), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 7992), _I32)
    fn_hnext = _cast(_malloc(fn_cap * 4, 7993), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 7994), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 7995), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 7996), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 7997), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 7998), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 7999), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 8000), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 8001), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 8002), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 8003), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 8004), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 8005), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 8006), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 8007), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 8008), _I32)
    fn_has_rng = _cast(_malloc(fn_cap * 4, 8009), _I32)
    fn_rlo = _cast(_malloc(fn_cap * 4, 8010), _I32)
    fn_rhi = _cast(_malloc(fn_cap * 4, 8011), _I32)
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 8015), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 8016), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 8017), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 8018), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 8019), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 8020), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 8023), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 8024), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 8025), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 8028), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 8029), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 8030), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 8031), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 8034), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 8035), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 8036), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 8037), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 8038), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 8039), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 8040), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 8041), _I32)
    sub_hr = _cast(_malloc(sub_cap * 4, 8042), _I32)
    sub_rlo = _cast(_malloc(sub_cap * 4, 8043), _I32)
    sub_rhi = _cast(_malloc(sub_cap * 4, 8044), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 8046), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 8049), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 8052), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 8053), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 8054), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 8055), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 8056), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 8058), _I32)
    pp_taken = _cast(_malloc(64 * 4, 8059), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 8063), _I32)
    in_pos = _cast(_malloc(32 * 4, 8064), _I32)
    in_end = _cast(_malloc(32 * 4, 8065), _I32)
    in_mac = _cast(_malloc(32 * 4, 8066), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 8070), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 8071), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 8072), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 8073), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 8074), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 8075), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 8077), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 8085), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 8086), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 8087), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 8088), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 8090), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 8093), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 8094), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 8096), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 8098), _I32)
    eu_mod = _cast(_malloc(128 * 4, 8099), _I32)
    eu_read = _cast(_malloc(128 * 4, 8100), _I32)
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"898"))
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
        out_buf = _cast(_malloc(out_cap, 8294), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 8295), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 8296), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 8297), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 8299), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 8300), _I32)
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
    if opt_compact:
        _free(out_buf, 8434)
        _free(fn_out_s, 8434)
        _free(fn_out_e, 8434)
        _free(fn_live, 8434)
        _free(cg_from, 8434)
        _free(cg_to, 8434)
    _free(src, 8435)
    _free(pool, 8435)
    _free(ebuf, 8435)
    _free(str_buf, 8435)
    _free(loc_name, 8436)
    _free(loc_ptr, 8436)
    _free(loc_bt, 8436)
    _free(loc_arr, 8436)
    _free(loc_esc, 8436)
    _free(loc_py, 8436)
    _free(loc_has_rng, 8437)
    _free(loc_rlo, 8437)
    _free(loc_rhi, 8437)
    _free(ssa_loc_name, 8437)
    _free(seen_loc, 8437)
    _free(glb_name, 8438)
    _free(glb_hnext, 8438)
    _free(glb_hhead, 8438)
    _free(fn_hhead, 8438)
    _free(glb_ptr, 8438)
    _free(glb_bt, 8438)
    _free(glb_arr, 8438)
    _free(glb_file, 8438)
    _free(glb_line, 8438)
    _free(glb_stat, 8438)
    _free(glb_written, 8438)
    _free(fn_name, 8439)
    _free(fn_hnext, 8439)
    _free(fn_ret, 8439)
    _free(fn_ret_bt, 8439)
    _free(fn_def, 8439)
    _free(fn_file, 8439)
    _free(fn_line, 8439)
    _free(fn_stat, 8439)
    _free(fn_called, 8440)
    _free(fn_cfile, 8440)
    _free(fn_cline, 8440)
    _free(fn_is_inl, 8441)
    _free(fn_inl_pos, 8441)
    _free(fn_inl_end, 8441)
    _free(fn_inl_np, 8441)
    _free(fn_inl_pbase, 8441)
    _free(fn_inl_busy, 8441)
    _free(fn_has_rng, 8442)
    _free(fn_rlo, 8442)
    _free(fn_rhi, 8442)
    _free(inl_tok, 8443)
    _free(inl_num, 8443)
    _free(inl_id, 8443)
    _free(inl_uns, 8443)
    _free(inl_nstr, 8443)
    _free(inl_line, 8443)
    _free(inl_pname, 8444)
    _free(inl_pptr, 8444)
    _free(inl_pbt, 8444)
    _free(inl_pos_st, 8445)
    _free(inl_end_st, 8445)
    _free(inl_sbase_st, 8445)
    _free(inl_np_st, 8445)
    _free(sub_name, 8446)
    _free(sub_ebuf, 8446)
    _free(sub_prec, 8446)
    _free(sub_bt, 8446)
    _free(sub_ptr, 8446)
    _free(sub_nn, 8446)
    _free(sub_c, 8446)
    _free(sub_cv, 8446)
    _free(sub_hr, 8446)
    _free(sub_rlo, 8446)
    _free(sub_rhi, 8446)
    _free(esc_name, 8447)
    _free(nn_loc_name, 8447)
    _free(mac_name, 8448)
    _free(mac_body, 8448)
    _free(mac_blen, 8448)
    _free(mac_def, 8448)
    _free(mac_busy, 8448)
    _free(pp_active, 8449)
    _free(pp_taken, 8449)
    _free(in_is_pool, 8450)
    _free(in_pos, 8450)
    _free(in_end, 8450)
    _free(in_mac, 8450)
    _free(ft_tok, 8451)
    _free(ft_num, 8451)
    _free(ft_id, 8451)
    _free(ft_uns, 8451)
    _free(ft_nstr, 8451)
    _free(ft_line, 8451)
    _free(ft_sbuf, 8451)
    _free(ext_name, 8452)
    _free(ext_mod, 8452)
    _free(ext_ptr, 8452)
    _free(ext_bt, 8452)
    _free(imp_mod, 8452)
    _free(lmap_py, 8453)
    _free(lmap_c, 8453)
    _free(inc_dirs, 8453)
    _free(eu_calls, 8453)
    _free(eu_mod, 8453)
    _free(eu_read, 8453)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(223,294),(224,295),(225,296),(226,297),(227,299),(228,300),(230,301),(231,302),(233,305),(234,306),(235,307),(236,308),(237,310),(238,311),(240,312),(241,313),(243,316),(245,317),(246,318),(247,319),(248,321),(250,324),(252,325),(253,326),(254,327),(255,329),(257,332),(259,333),(260,334),(261,335),(262,337),(264,341),(265,342),(266,343),(267,344),(269,345),(271,346),(272,348),(274,351),(275,352),(276,353),(277,354),(278,355),(279,357),(281,360),(282,361),(284,362),(286,363),(288,364),(290,365),(292,366),(294,367),(296,368),(298,369),(300,370),(302,371),(304,372),(306,373),(308,374),(310,375),(312,376),(314,377),(316,378),(318,381),(320,382),(321,383),(322,384),(323,386),(324,387),(326,390),(327,391),(329,394),(331,395),(332,396),(333,397),(336,398),(337,399),(339,403),(341,404),(342,405),(343,406),(346,407),(347,408),(349,412),(350,413),(351,414),(352,415),(353,416),(358,417),(363,418),(364,420),(365,422),(367,423),(369,426),(370,427),(371,428),(374,431),(375,432),(376,433),(378,434),(380,435),(383,438),(384,439),(385,440),(387,441),(389,442),(391,443),(393,444),(396,447),(398,448),(399,449),(400,450),(401,451),(402,453),(403,454),(405,456),(407,460),(408,461),(409,462),(410,463),(411,464),(413,468),(414,469),(415,470),(416,471),(419,472),(420,474),(422,475),(424,478),(425,479),(426,480),(427,481),(428,482),(430,486),(431,487),(432,488),(433,489),(434,490),(436,494),(437,495),(439,496),(441,497),(443,498),(445,499),(447,500),(449,501),(451,502),(453,503),(455,504),(457,505),(459,506),(461,507),(463,508),(465,509),(467,510),(469,511),(471,512),(473,513),(475,514),(477,515),(479,516),(481,517),(483,518),(485,519),(487,520),(489,521),(491,522),(493,523),(495,524),(497,531),(498,532),(499,533),(500,534),(502,535),(503,537),(505,540),(507,541),(508,542),(511,544),(512,545),(514,549),(516,550),(517,551),(518,552),(519,553),(520,554),(521,556),(522,557),(523,558),(525,562),(526,563),(527,564),(528,565),(529,566),(531,570),(532,571),(533,572),(535,575),(537,576),(538,577),(539,578),(540,579),(542,581),(544,585),(546,586),(547,587),(548,588),(550,591),(551,592),(552,593),(553,594),(555,595),(556,597),(558,600),(560,601),(562,602),(563,603),(564,604),(565,605),(566,606),(567,608),(568,609),(570,613),(572,614),(574,615),(575,616),(576,617),(577,618),(578,619),(579,621),(580,622),(582,626),(583,627),(585,628),(587,629),(589,630),(593,631),(595,632),(597,633),(599,634),(601,635),(603,636),(605,637),(607,638),(609,639),(611,640),(613,641),(615,642),(617,643),(619,644),(621,645),(623,646),(625,647),(627,648),(629,649),(631,650),(634,651),(636,654),(638,655),(640,656),(641,657),(642,658),(643,659),(644,660),(645,661),(646,663),(647,664),(648,665),(649,666),(650,667),(652,670),(654,671),(655,672),(656,673),(658,674),(659,676),(660,677),(661,678),(662,679),(663,681),(664,682),(665,683),(666,684),(667,685),(669,688),(670,689),(671,690),(672,691),(673,692),(674,693),(675,694),(676,696),(678,699),(679,700),(680,701),(681,702),(682,703),(683,704),(684,705),(685,706),(687,707),(688,709),(689,710),(690,711),(691,712),(692,713),(693,716),(694,717),(695,719),(696,720),(697,721),(698,722),(699,724),(700,725),(701,727),(702,728),(703,729),(704,730),(705,731),(706,734),(708,737),(709,738),(710,739),(711,740),(712,741),(713,742),(714,744),(716,745),(717,746),(718,748),(719,749),(720,750),(721,751),(722,752),(723,755),(725,756),(727,759),(728,760),(729,761),(730,762),(731,763),(732,764),(734,768),(735,769),(736,770),(737,771),(738,772),(740,774),(742,778),(743,779),(744,780),(745,781),(746,782),(748,783),(749,785),(751,788),(752,789),(753,790),(754,791),(755,792),(756,793),(759,794),(762,795),(765,796),(768,797),(771,798),(772,799),(773,800),(774,801),(776,802),(777,803),(779,805),(780,807),(781,809),(783,812),(784,813),(785,814),(786,815),(788,819),(789,820),(791,821),(793,822),(795,823),(797,826),(798,827),(800,828),(802,831),(803,832),(805,833),(807,834),(809,835),(811,838),(812,839),(814,840),(816,841),(818,844),(819,845),(821,848),(823,849),(824,850),(825,851),(827,852),(829,853),(831,854),(833,855),(834,856),(835,857),(836,858),(837,859),(838,861),(839,863),(841,867),(842,868),(843,869),(844,870),(846,871),(847,873),(849,876),(850,877),(851,878),(853,879),(855,882),(857,883),(858,884),(859,885),(860,886),(861,887),(862,888),(863,890),(864,891),(865,892),(866,893),(867,894),(868,895),(869,896),(870,898),(871,899),(872,900),(873,901),(874,902),(875,903),(877,906),(878,907),(879,908),(880,909),(883,910),(884,911),(885,912),(886,913),(889,914),(890,915),(892,918),(893,919),(894,920),(897,923),(899,924),(902,927),(904,928),(906,929),(907,930),(908,931),(910,935),(912,936),(913,937),(914,938),(915,939),(916,941),(917,942),(919,945),(921,946),(923,947),(924,948),(925,949),(926,950),(927,951),(929,955),(931,956),(932,957),(933,958),(934,959),(935,960),(936,962),(937,963),(938,964),(939,965),(940,967),(941,968),(942,969),(943,970),(944,972),(945,973),(946,974),(947,975),(949,976),(950,978),(951,979),(953,981),(954,982),(955,983),(956,985),(957,987),(959,991),(960,992),(962,993),(963,994),(965,995),(967,996),(969,1001),(971,1002),(972,1003),(974,1004),(975,1005),(976,1006),(977,1008),(978,1009),(979,1010),(980,1011),(981,1012),(983,1013),(984,1014),(985,1015),(986,1016),(987,1018),(988,1019),(989,1021),(990,1022),(991,1023),(992,1024),(993,1025),(994,1027),(995,1028),(996,1029),(997,1030),(998,1031),(999,1032),(1000,1034),(1002,1036),(1003,1037),(1004,1039),(1005,1040),(1006,1041),(1007,1043),(1008,1044),(1010,1045),(1011,1046),(1012,1048),(1013,1049),(1014,1050),(1015,1051),(1016,1052),(1017,1053),(1018,1054),(1019,1055),(1020,1056),(1021,1057),(1022,1059),(1023,1060),(1024,1061),(1025,1062),(1026,1064),(1028,1065),(1029,1066),(1030,1067),(1031,1068),(1032,1069),(1033,1070),(1034,1072),(1035,1073),(1036,1074),(1037,1076),(1040,1078),(1041,1079),(1042,1080),(1043,1081),(1044,1084),(1045,1085),(1046,1086),(1047,1087),(1050,1088),(1051,1089),(1052,1091),(1053,1092),(1054,1093),(1055,1095),(1056,1096),(1057,1097),(1058,1099),(1059,1100),(1060,1102),(1061,1103),(1062,1104),(1063,1105),(1064,1106),(1065,1107),(1066,1108),(1067,1109),(1068,1110),(1069,1111),(1070,1112),(1071,1114),(1072,1115),(1073,1116),(1074,1118),(1075,1119),(1076,1120),(1077,1121),(1078,1122),(1079,1123),(1080,1124),(1081,1125),(1082,1127),(1083,1129),(1084,1130),(1085,1132),(1086,1133),(1087,1134),(1088,1136),(1089,1137),(1091,1140),(1093,1141),(1094,1142),(1096,1143),(1097,1144),(1098,1145),(1099,1147),(1100,1148),(1101,1149),(1102,1150),(1103,1151),(1105,1152),(1106,1154),(1109,1155),(1112,1156),(1117,1157),(1119,1160),(1121,1161),(1122,1162),(1123,1163),(1124,1164),(1125,1165),(1127,1166),(1128,1167),(1129,1168),(1130,1169),(1131,1170),(1132,1171),(1134,1172),(1135,1173),(1136,1174),(1139,1175),(1141,1177),(1142,1178),(1143,1179),(1144,1180),(1145,1182),(1146,1183),(1147,1184),(1148,1185),(1149,1186),(1151,1188),(1152,1191),(1154,1193),(1155,1196),(1156,1197),(1158,1200),(1160,1201),(1161,1202),(1162,1203),(1163,1204),(1164,1205),(1166,1206),(1167,1207),(1168,1208),(1169,1209),(1170,1210),(1171,1211),(1173,1212),(1174,1213),(1175,1214),(1177,1216),(1178,1218),(1180,1220),(1181,1223),(1182,1224),(1184,1227),(1186,1228),(1187,1229),(1188,1230),(1189,1231),(1190,1232),(1192,1233),(1193,1234),(1194,1235),(1195,1236),(1196,1237),(1197,1238),(1199,1239),(1202,1240),(1203,1241),(1204,1242),(1205,1243),(1206,1244),(1208,1245),(1211,1246),(1213,1248),(1214,1251),(1215,1252),(1217,1255),(1219,1256),(1220,1257),(1221,1258),(1222,1259),(1223,1260),(1225,1261),(1226,1262),(1227,1263),(1228,1264),(1231,1265),(1234,1266),(1237,1267),(1241,1268),(1242,1269),(1243,1270),(1244,1271),(1245,1272),(1247,1273),(1249,1274),(1252,1275),(1254,1277),(1256,1278),(1258,1279),(1261,1280),(1262,1282),(1263,1284),(1264,1285),(1266,1288),(1268,1289),(1269,1290),(1270,1291),(1271,1292),(1272,1293),(1274,1294),(1275,1295),(1276,1296),(1277,1297),(1278,1298),(1279,1299),(1280,1300),(1281,1301),(1282,1302),(1283,1303),(1284,1304),(1285,1305),(1287,1307),(1288,1310),(1289,1311),(1291,1314),(1293,1315),(1294,1316),(1295,1317),(1296,1318),(1297,1319),(1299,1320),(1300,1321),(1301,1322),(1302,1323),(1303,1324),(1304,1325),(1305,1326),(1307,1328),(1308,1331),(1309,1332),(1311,1335),(1313,1336),(1314,1337),(1315,1338),(1316,1339),(1317,1340),(1319,1341),(1320,1342),(1321,1343),(1322,1344),(1323,1345),(1325,1347),(1326,1350),(1327,1351),(1329,1354),(1331,1355),(1332,1356),(1333,1357),(1334,1358),(1335,1359),(1337,1360),(1338,1361),(1339,1362),(1340,1363),(1341,1364),(1342,1365),(1343,1366),(1345,1368),(1346,1371),(1347,1372),(1349,1375),(1351,1376),(1352,1377),(1353,1378),(1354,1379),(1355,1380),(1357,1381),(1358,1382),(1359,1383),(1360,1384),(1361,1385),(1362,1386),(1364,1387),(1365,1388),(1366,1389),(1367,1390),(1369,1392),(1370,1395),(1371,1396),(1373,1399),(1375,1400),(1376,1401),(1377,1402),(1378,1403),(1379,1404),(1381,1405),(1382,1406),(1383,1407),(1384,1408),(1385,1409),(1386,1410),(1388,1411),(1389,1412),(1390,1413),(1391,1414),(1393,1416),(1394,1419),(1395,1420),(1397,1423),(1399,1424),(1400,1425),(1401,1426),(1403,1427),(1404,1428),(1405,1429),(1406,1430),(1407,1431),(1409,1432),(1410,1433),(1411,1434),(1412,1435),(1414,1436),(1415,1437),(1416,1438),(1417,1439),(1418,1441),(1419,1442),(1421,1443),(1422,1444),(1423,1445),(1424,1446),(1425,1447),(1426,1449),(1427,1450),(1429,1453),(1431,1454),(1432,1455),(1433,1456),(1434,1458),(1436,1461),(1438,1462),(1439,1463),(1440,1464),(1441,1465),(1442,1466),(1443,1467),(1444,1468),(1445,1469),(1446,1470),(1447,1471),(1448,1472),(1449,1473),(1450,1474),(1451,1475),(1452,1476),(1453,1477),(1454,1478),(1455,1481),(1456,1483),(1457,1484),(1458,1485),(1459,1486),(1460,1487),(1461,1488),(1463,1489),(1464,1490),(1465,1492),(1466,1493),(1467,1494),(1468,1495),(1469,1496),(1472,1497),(1473,1498),(1474,1499),(1476,1500),(1477,1501),(1478,1503),(1479,1504),(1480,1505),(1481,1506),(1482,1507),(1483,1508),(1485,1509),(1486,1510),(1487,1513),(1488,1514),(1489,1515),(1491,1516),(1492,1517),(1493,1519),(1494,1521),(1495,1522),(1496,1523),(1497,1524),(1498,1525),(1500,1526),(1501,1527),(1502,1528),(1504,1530),(1505,1531),(1508,1533),(1509,1535),(1510,1536),(1512,1540),(1514,1541),(1515,1542),(1516,1543),(1517,1544),(1518,1545),(1519,1546),(1520,1547),(1521,1548),(1522,1549),(1523,1550),(1526,1552),(1527,1553),(1530,1555),(1531,1556),(1532,1557),(1533,1558),(1535,1559),(1536,1561),(1537,1562),(1538,1563),(1541,1564),(1543,1566),(1544,1567),(1545,1569),(1546,1571),(1547,1572),(1548,1573),(1551,1574),(1553,1575),(1554,1576),(1555,1577),(1558,1578),(1559,1579),(1560,1580),(1563,1581),(1564,1582),(1565,1583),(1566,1586),(1567,1588),(1570,1589),(1571,1590),(1572,1592),(1573,1593),(1574,1594),(1575,1595),(1576,1596),(1577,1598),(1581,1599),(1585,1600),(1586,1601),(1587,1602),(1588,1603),(1589,1604),(1590,1605),(1591,1606),(1592,1607),(1593,1608),(1594,1609),(1595,1613),(1599,1614),(1600,1615),(1601,1616),(1602,1617),(1604,1620),(1606,1621),(1607,1622),(1608,1623),(1609,1624),(1610,1625),(1611,1626),(1612,1627),(1613,1628),(1614,1629),(1615,1630),(1616,1631),(1617,1632),(1618,1634),(1619,1635),(1620,1636),(1621,1637),(1622,1638),(1623,1639),(1624,1640),(1625,1641),(1626,1642),(1627,1643),(1628,1644),(1629,1646),(1630,1647),(1631,1648),(1632,1649),(1633,1650),(1634,1651),(1636,1652),(1637,1653),(1638,1654),(1639,1655),(1640,1656),(1641,1658),(1642,1659),(1643,1660),(1644,1661),(1645,1662),(1646,1663),(1647,1664),(1648,1665),(1649,1666),(1650,1667),(1653,1669),(1654,1672),(1655,1673),(1656,1674),(1657,1675),(1658,1676),(1659,1678),(1660,1679),(1662,1680),(1663,1681),(1664,1682),(1665,1683),(1666,1684),(1667,1685),(1668,1686),(1670,1688),(1671,1689),(1672,1690),(1673,1691),(1674,1692),(1675,1693),(1676,1694),(1678,1696),(1679,1697),(1680,1698),(1681,1699),(1682,1700),(1683,1701),(1684,1702),(1685,1703),(1688,1705),(1689,1706),(1692,1708),(1693,1709),(1694,1710),(1695,1711),(1697,1712),(1698,1714),(1702,1715),(1704,1716),(1705,1718),(1706,1719),(1707,1720),(1709,1721),(1710,1722),(1711,1723),(1712,1724),(1713,1725),(1714,1726),(1715,1727),(1716,1730),(1717,1732),(1718,1733),(1719,1735),(1721,1736),(1722,1737),(1723,1738),(1725,1742),(1726,1743),(1727,1744),(1728,1745),(1729,1746),(1730,1748),(1731,1749),(1732,1750),(1733,1751),(1734,1752),(1735,1753),(1736,1754),(1737,1755),(1738,1756),(1739,1757),(1740,1758),(1741,1760),(1742,1761),(1743,1762),(1745,1763),(1746,1766),(1747,1767),(1748,1768),(1749,1769),(1751,1770),(1752,1772),(1753,1773),(1754,1774),(1755,1775),(1756,1776),(1757,1778),(1758,1780),(1759,1781),(1760,1782),(1761,1783),(1762,1784),(1763,1786),(1764,1789),(1765,1790),(1766,1791),(1767,1792),(1768,1793),(1769,1794),(1771,1795),(1772,1797),(1773,1798),(1774,1799),(1775,1800),(1778,1801),(1779,1802),(1781,1803),(1782,1804),(1783,1806),(1784,1807),(1785,1809),(1786,1810),(1787,1811),(1788,1812),(1789,1813),(1791,1814),(1793,1815),(1794,1816),(1796,1817),(1797,1818),(1798,1819),(1799,1821),(1800,1822),(1801,1823),(1802,1824),(1803,1825),(1804,1826),(1805,1827),(1806,1828),(1807,1830),(1808,1831),(1809,1832),(1810,1833),(1811,1834),(1812,1835),(1814,1836),(1815,1837),(1816,1838),(1817,1840),(1818,1841),(1819,1843),(1820,1844),(1824,1845),(1827,1846),(1829,1847),(1831,1848),(1835,1849),(1837,1850),(1838,1851),(1839,1852),(1840,1853),(1844,1854),(1847,1855),(1849,1856),(1851,1857),(1852,1858),(1853,1862),(1855,1865),(1856,1866),(1858,1867),(1860,1868),(1862,1869),(1864,1872),(1865,1873),(1867,1874),(1869,1875),(1871,1876),(1873,1877),(1875,1880),(1877,1881),(1878,1882),(1879,1883),(1880,1884),(1881,1885),(1882,1886),(1883,1887),(1884,1888),(1885,1890),(1886,1891),(1889,1892),(1890,1893),(1891,1894),(1892,1895),(1894,1897),(1895,1898),(1896,1899),(1897,1900),(1899,1904),(1901,1905),(1902,1906),(1903,1907),(1904,1908),(1905,1909),(1906,1910),(1908,1913),(1910,1914),(1911,1915),(1913,1918),(1914,1919),(1916,1920),(1918,1923),(1919,1924),(1921,1925),(1923,1928),(1924,1929),(1926,1930),(1928,1933),(1929,1934),(1930,1935),(1931,1936),(1933,1938),(1935,1942),(1936,1943),(1938,1946),(1940,1947),(1941,1948),(1942,1949),(1943,1950),(1944,1951),(1946,1953),(1947,1955),(1948,1957),(1949,1958),(1950,1959),(1951,1960),(1953,1962),(1954,1964),(1955,1966),(1956,1967),(1957,1968),(1958,1969),(1960,1970),(1961,1972),(1962,1973),(1963,1974),(1964,1975),(1965,1976),(1966,1977),(1967,1978),(1968,1979),(1969,1980),(1970,1982),(1971,1983),(1972,1985),(1973,1986),(1974,1987),(1975,1989),(1976,1990),(1977,1991),(1978,1993),(1979,1994),(1981,1995),(1982,1997),(1983,1998),(1984,1999),(1985,2000),(1987,2001),(1988,2003),(1990,2004),(1991,2006),(1992,2009),(1993,2012),(1994,2013),(1995,2014),(1996,2015),(1997,2016),(1998,2017),(1999,2018),(2000,2019),(2001,2020),(2002,2021),(2004,2022),(2005,2024),(2006,2025),(2007,2026),(2008,2027),(2009,2028),(2010,2029),(2011,2030),(2013,2031),(2015,2034),(2016,2035),(2017,2036),(2019,2037),(2020,2040),(2021,2041),(2022,2042),(2023,2043),(2024,2044),(2025,2045),(2026,2046),(2029,2047),(2032,2048),(2033,2049),(2036,2050),(2037,2052),(2038,2053),(2039,2054),(2040,2055),(2041,2057),(2042,2058),(2043,2059),(2044,2060),(2045,2061),(2046,2062),(2049,2063),(2053,2064),(2056,2065),(2058,2066),(2060,2068),(2061,2070),(2062,2071),(2063,2075),(2064,2076),(2065,2077),(2066,2078),(2067,2079),(2068,2080),(2070,2082),(2071,2083),(2072,2085),(2074,2086),(2076,2087),(2077,2088),(2078,2089),(2079,2090),(2080,2091),(2081,2095),(2082,2096),(2083,2097),(2084,2098),(2085,2099),(2086,2100),(2087,2101),(2088,2102),(2090,2104),(2091,2105),(2092,2107),(2093,2109),(2095,2110),(2096,2111),(2097,2115),(2098,2116),(2099,2117),(2100,2118),(2103,2119),(2104,2120),(2105,2122),(2108,2123),(2109,2126),(2110,2127),(2111,2128),(2112,2129),(2113,2130),(2114,2131),(2115,2132),(2116,2133),(2117,2134),(2118,2136),(2119,2137),(2120,2138),(2121,2139),(2122,2140),(2123,2141),(2124,2142),(2125,2143),(2126,2144),(2127,2145),(2128,2146),(2129,2149),(2130,2150),(2133,2151),(2136,2152),(2139,2153),(2142,2154),(2145,2155),(2148,2156),(2151,2157),(2154,2158),(2157,2159),(2160,2160),(2163,2161),(2166,2162),(2169,2163),(2172,2164),(2175,2165),(2178,2166),(2181,2167),(2184,2168),(2187,2169),(2190,2170),(2191,2171),(2192,2175),(2193,2176),(2195,2177),(2199,2178),(2203,2179),(2207,2180),(2211,2181),(2215,2182),(2219,2183),(2220,2184),(2222,2185),(2226,2186),(2230,2187),(2234,2188),(2238,2189),(2242,2190),(2246,2191),(2250,2192),(2254,2193),(2258,2194),(2262,2195),(2266,2196),(2270,2197),(2274,2198),(2278,2200),(2279,2201),(2280,2202),(2282,2206),(2283,2207),(2284,2208),(2285,2209),(2286,2210),(2287,2211),(2288,2212),(2289,2213),(2290,2214),(2291,2216),(2293,2222),(2294,2223),(2296,2224),(2298,2225),(2300,2226),(2302,2229),(2303,2230),(2305,2233),(2306,2234),(2308,2235),(2310,2236),(2312,2239),(2313,2240),(2315,2241),(2317,2242),(2319,2243),(2321,2244),(2323,2245),(2325,2248),(2326,2249),(2327,2250),(2329,2251),(2331,2252),(2333,2253),(2335,2254),(2337,2257),(2338,2258),(2340,2262),(2341,2263),(2343,2264),(2345,2268),(2346,2269),(2347,2270),(2348,2271),(2350,2272),(2351,2273),(2352,2274),(2353,2275),(2354,2276),(2355,2277),(2356,2278),(2358,2279),(2360,2280),(2361,2282),(2362,2283),(2363,2284),(2364,2285),(2365,2286),(2366,2287),(2367,2288),(2369,2289),(2371,2291),(2373,2294),(2374,2295),(2376,2296),(2377,2297),(2378,2298),(2379,2299),(2380,2300),(2381,2301),(2383,2302),(2384,2304),(2386,2305),(2388,2306),(2390,2310),(2391,2311),(2393,2314),(2394,2315),(2396,2318),(2397,2319),(2399,2320),(2400,2321),(2402,2322),(2404,2325),(2405,2326),(2406,2327),(2407,2328),(2409,2329),(2411,2330),(2412,2332),(2414,2333),(2416,2336),(2417,2337),(2419,2338),(2420,2339),(2421,2340),(2423,2341),(2425,2342),(2426,2344),(2428,2345),(2429,2346),(2431,2349),(2432,2350),(2434,2351),(2436,2352),(2438,2355),(2439,2356),(2441,2357),(2443,2358),(2445,2361),(2446,2362),(2448,2363),(2450,2364),(2452,2367),(2453,2368),(2455,2369),(2457,2372),(2458,2373),(2459,2374),(2461,2375),(2463,2376),(2465,2379),(2467,2380),(2468,2381),(2469,2382),(2470,2383),(2472,2385),(2473,2386),(2474,2387),(2476,2391),(2477,2392),(2478,2393),(2479,2394),(2480,2395),(2481,2396),(2482,2397),(2483,2398),(2484,2400),(2486,2404),(2487,2405),(2488,2406),(2489,2407),(2490,2408),(2491,2409),(2492,2410),(2493,2411),(2494,2413),(2496,2417),(2497,2418),(2502,2419),(2505,2420),(2507,2421),(2508,2422),(2509,2423),(2511,2425),(2512,2426),(2513,2427),(2515,2431),(2516,2432),(2519,2433),(2522,2434),(2523,2435),(2524,2436),(2525,2437),(2527,2439),(2528,2440),(2529,2441),(2531,2445),(2532,2446),(2537,2447),(2540,2448),(2542,2449),(2543,2450),(2544,2451),(2546,2453),(2547,2454),(2548,2455),(2550,2459),(2551,2460),(2554,2461),(2557,2462),(2558,2463),(2559,2464),(2560,2465),(2562,2467),(2563,2468),(2564,2469),(2566,2474),(2568,2475),(2569,2476),(2570,2477),(2571,2478),(2575,2479),(2576,2480),(2577,2481),(2583,2482),(2585,2484),(2586,2485),(2587,2486),(2588,2487),(2590,2490),(2591,2491),(2595,2492),(2596,2493),(2597,2494),(2600,2495),(2601,2496),(2602,2497),(2607,2498),(2611,2499),(2613,2501),(2614,2502),(2615,2503),(2616,2504),(2617,2505),(2618,2506),(2619,2507),(2620,2508),(2621,2509),(2623,2514),(2624,2515),(2625,2516),(2626,2517),(2627,2518),(2630,2519),(2631,2520),(2637,2522),(2642,2523),(2643,2524),(2646,2527),(2647,2528),(2650,2529),(2651,2530),(2654,2531),(2655,2532),(2663,2534),(2664,2535),(2669,2536),(2670,2537),(2672,2538),(2674,2539),(2677,2545),(2679,2546),(2680,2547),(2681,2548),(2682,2550),(2683,2551),(2684,2552),(2685,2553),(2687,2556),(2689,2557),(2691,2558),(2692,2559),(2693,2560),(2694,2561),(2696,2562),(2698,2563),(2700,2567),(2702,2568),(2703,2569),(2704,2570),(2705,2572),(2706,2573),(2708,2574),(2709,2575),(2710,2576),(2711,2577),(2712,2578),(2713,2580),(2714,2581),(2715,2582),(2716,2583),(2721,2584),(2722,2586),(2723,2587),(2724,2588),(2725,2589),(2726,2590),(2727,2592),(2728,2593),(2730,2596),(2731,2597),(2732,2598),(2735,2599),(2736,2600),(2737,2602),(2738,2603),(2740,2604),(2741,2605),(2742,2606),(2743,2608),(2744,2609),(2745,2610),(2750,2611),(2751,2613),(2752,2614),(2754,2616),(2756,2621),(2758,2622),(2760,2623),(2761,2624),(2762,2625),(2763,2626),(2764,2627),(2767,2628),(2768,2629),(2770,2630),(2773,2631),(2777,2632),(2779,2633),(2784,2634),(2788,2635),(2789,2636),(2792,2637),(2793,2638),(2795,2639),(2798,2640),(2802,2641),(2804,2642),(2809,2643),(2813,2644),(2814,2645),(2817,2646),(2818,2647),(2820,2648),(2823,2649),(2827,2650),(2829,2651),(2834,2652),(2837,2653),(2842,2655),(2845,2656),(2846,2657),(2849,2658),(2853,2659),(2855,2660),(2860,2661),(2861,2663),(2862,2664),(2863,2665),(2864,2666),(2865,2667),(2866,2668),(2867,2669),(2868,2670),(2870,2671),(2871,2672),(2872,2673),(2874,2678),(2876,2679),(2878,2680),(2879,2681),(2880,2682),(2881,2683),(2882,2685),(2883,2686),(2884,2687),(2885,2690),(2886,2691),(2887,2692),(2888,2693),(2891,2694),(2892,2696),(2893,2697),(2894,2698),(2895,2699),(2898,2700),(2899,2704),(2900,2705),(2901,2706),(2905,2707),(2906,2708),(2907,2709),(2914,2711),(2916,2712),(2919,2713),(2921,2714),(2927,2715),(2929,2718),(2933,2720),(2934,2723),(2935,2724),(2936,2725),(2937,2726),(2938,2727),(2942,2728),(2943,2729),(2946,2730),(2950,2731),(2953,2733),(2957,2735),(2958,2736),(2959,2737),(2963,2738),(2964,2739),(2967,2740),(2971,2741),(2974,2743),(2978,2745),(2979,2746),(2980,2747),(2984,2748),(2985,2749),(2988,2750),(2992,2751),(2995,2753),(2999,2755),(3000,2756),(3006,2757),(3012,2758),(3018,2759),(3019,2760),(3020,2761),(3026,2762),(3027,2763),(3028,2764),(3029,2765),(3038,2766),(3039,2767),(3040,2768),(3044,2769),(3045,2770),(3049,2771),(3053,2772),(3056,2774),(3060,2776),(3061,2777),(3062,2778),(3071,2779),(3072,2780),(3073,2781),(3077,2782),(3078,2783),(3082,2784),(3086,2785),(3089,2787),(3093,2789),(3094,2790),(3098,2791),(3099,2792),(3104,2794),(3108,2796),(3109,2799),(3110,2800),(3111,2801),(3113,2802),(3114,2803),(3116,2806),(3117,2807),(3118,2808),(3119,2809),(3120,2810),(3121,2813),(3122,2814),(3123,2815),(3125,2816),(3130,2817),(3133,2818),(3134,2820),(3135,2821),(3138,2822),(3142,2823),(3144,2824),(3145,2825),(3146,2826),(3147,2827),(3148,2829),(3149,2830),(3150,2831),(3151,2832),(3152,2833),(3153,2834),(3154,2835),(3155,2836),(3157,2837),(3158,2838),(3159,2839),(3161,2842),(3163,2843),(3164,2844),(3165,2845),(3166,2846),(3167,2847),(3168,2848),(3170,2849),(3172,2850),(3174,2851),(3176,2852),(3178,2853),(3179,2854),(3180,2855),(3181,2856),(3182,2857),(3183,2858),(3184,2859),(3185,2861),(3186,2863),(3187,2864),(3188,2865),(3189,2866),(3190,2868),(3191,2869),(3192,2870),(3193,2871),(3194,2872),(3195,2873),(3196,2874),(3197,2875),(3198,2876),(3199,2877),(3200,2878),(3201,2879),(3202,2880),(3203,2881),(3204,2882),(3205,2883),(3206,2885),(3207,2887),(3209,2888),(3211,2889),(3213,2890),(3215,2893),(3217,2894),(3218,2895),(3219,2896),(3220,2897),(3221,2898),(3222,2899),(3224,2903),(3225,2904),(3226,2905),(3227,2906),(3231,2907),(3235,2908),(3241,2909),(3245,2912),(3246,2913),(3247,2914),(3248,2915),(3250,2916),(3252,2917),(3255,2918),(3257,2922),(3258,2923),(3259,2924),(3260,2925),(3261,2926),(3263,2927),(3264,2929),(3266,2932),(3267,2933),(3268,2934),(3269,2935),(3271,2936),(3272,2938),(3274,2941),(3275,2942),(3276,2943),(3277,2944),(3279,2945),(3280,2947),(3282,2950),(3284,2951),(3286,2952),(3287,2953),(3288,2954),(3289,2956),(3291,2959),(3295,2960),(3296,2961),(3297,2962),(3298,2963),(3299,2964),(3300,2965),(3301,2966),(3302,2967),(3305,2968),(3308,2969),(3309,2970),(3310,2971),(3311,2972),(3312,2973),(3313,2974),(3314,2976),(3315,2977),(3319,2980),(3321,2981),(3322,2982),(3323,2983),(3324,2984),(3326,2985),(3328,2986),(3330,2987),(3332,2988),(3334,2990),(3335,2991),(3336,2992),(3337,2993),(3338,2994),(3339,2995),(3340,2996),(3341,2997),(3342,2998),(3343,2999),(3344,3000),(3345,3001),(3346,3003),(3347,3004),(3348,3005),(3349,3006),(3350,3007),(3351,3008),(3352,3009),(3353,3010),(3354,3011),(3355,3012),(3357,3014),(3358,3015),(3359,3016),(3360,3018),(3362,3021),(3363,3022),(3365,3025),(3366,3026),(3367,3027),(3368,3028),(3370,3029),(3371,3031),(3373,3034),(3374,3035),(3376,3036),(3377,3037),(3379,3038),(3381,3041),(3382,3042),(3383,3043),(3384,3044),(3385,3045),(3387,3047),(3388,3048),(3390,3049),(3391,3050),(3393,3051),(3395,3054),(3396,3055),(3397,3056),(3399,3057),(3400,3058),(3402,3059),(3404,3062),(3406,3063),(3407,3064),(3408,3065),(3409,3066),(3410,3067),(3411,3068),(3412,3069),(3413,3070),(3414,3071),(3415,3072),(3416,3073),(3417,3074),(3418,3076),(3419,3077),(3420,3078),(3421,3079),(3422,3080),(3423,3081),(3424,3083),(3425,3084),(3426,3085),(3427,3086),(3428,3087),(3429,3088),(3430,3089),(3432,3092),(3433,3093),(3434,3094),(3435,3095),(3436,3097),(3437,3098),(3439,3099),(3440,3100),(3441,3101),(3443,3103),(3444,3105),(3446,3108),(3448,3109),(3449,3110),(3450,3111),(3451,3112),(3454,3113),(3455,3114),(3456,3115),(3457,3116),(3458,3117),(3459,3118),(3460,3119),(3461,3120),(3462,3121),(3463,3122),(3464,3123),(3465,3124),(3466,3125),(3467,3126),(3468,3128),(3469,3129),(3471,3130),(3472,3131),(3473,3132),(3474,3134),(3475,3135),(3476,3136),(3477,3137),(3478,3138),(3479,3139),(3481,3140),(3482,3141),(3484,3142),(3486,3143),(3487,3146),(3488,3148),(3489,3149),(3490,3150),(3491,3151),(3492,3152),(3493,3153),(3494,3154),(3495,3155),(3496,3156),(3497,3158),(3498,3159),(3499,3162),(3500,3163),(3501,3164),(3502,3166),(3503,3167),(3504,3168),(3505,3170),(3506,3171),(3507,3172),(3508,3173),(3509,3174),(3510,3175),(3511,3176),(3512,3178),(3514,3181),(3515,3182),(3516,3183),(3517,3184),(3518,3185),(3519,3186),(3522,3187),(3523,3189),(3524,3190),(3525,3191),(3526,3192),(3527,3193),(3529,3195),(3531,3199),(3532,3200),(3533,3201),(3534,3203),(3535,3204),(3536,3206),(3538,3209),(3539,3210),(3540,3211),(3541,3212),(3543,3213),(3544,3215),(3546,3219),(3547,3220),(3548,3221),(3551,3222),(3553,3223),(3554,3224),(3555,3225),(3557,3226),(3559,3228),(3561,3229),(3563,3233),(3564,3234),(3566,3235),(3567,3236),(3568,3237),(3569,3240),(3571,3243),(3573,3244),(3574,3245),(3575,3246),(3576,3247),(3577,3248),(3578,3249),(3579,3250),(3580,3251),(3581,3252),(3582,3253),(3583,3254),(3584,3255),(3585,3256),(3586,3257),(3587,3258),(3588,3259),(3589,3261),(3590,3262),(3592,3263),(3593,3264),(3594,3265),(3595,3267),(3596,3268),(3597,3269),(3598,3270),(3599,3271),(3600,3272),(3602,3273),(3603,3274),(3605,3275),(3607,3276),(3608,3279),(3609,3281),(3610,3282),(3611,3283),(3612,3284),(3613,3285),(3614,3286),(3618,3287),(3619,3288),(3620,3289),(3624,3290),(3625,3291),(3626,3292),(3627,3293),(3628,3295),(3629,3296),(3632,3298),(3633,3299),(3634,3300),(3635,3301),(3636,3303),(3637,3304),(3638,3305),(3640,3308),(3642,3310),(3644,3311),(3645,3312),(3646,3313),(3647,3315),(3648,3316),(3649,3317),(3650,3318),(3653,3319),(3654,3320),(3655,3321),(3657,3322),(3659,3323),(3660,3324),(3662,3325),(3663,3326),(3665,3327),(3666,3328),(3667,3329),(3668,3330),(3669,3333),(3670,3335),(3671,3337),(3672,3338),(3673,3339),(3674,3341),(3675,3342),(3676,3344),(3677,3345),(3678,3346),(3679,3347),(3680,3348),(3681,3349),(3682,3351),(3683,3353),(3684,3355),(3685,3356),(3687,3359),(3688,3360),(3689,3361),(3690,3362),(3692,3363),(3693,3365),(3695,3371),(3697,3372),(3698,3373),(3699,3374),(3700,3375),(3701,3376),(3702,3377),(3703,3378),(3704,3379),(3705,3381),(3706,3382),(3707,3383),(3708,3384),(3709,3385),(3710,3386),(3714,3387),(3715,3388),(3716,3389),(3718,3390),(3719,3391),(3721,3392),(3723,3393),(3724,3395),(3725,3396),(3726,3398),(3727,3399),(3728,3400),(3729,3402),(3732,3403),(3733,3404),(3734,3405),(3735,3406),(3736,3407),(3741,3408),(3742,3409),(3743,3410),(3748,3411),(3749,3412),(3750,3413),(3751,3414),(3752,3415),(3753,3416),(3754,3417),(3755,3418),(3756,3419),(3757,3421),(3758,3422),(3764,3425),(3765,3427),(3766,3428),(3768,3429),(3769,3430),(3770,3431),(3771,3433),(3774,3434),(3775,3435),(3776,3436),(3777,3438),(3778,3439),(3779,3440),(3780,3441),(3781,3442),(3782,3443),(3783,3444),(3784,3445),(3787,3446),(3788,3447),(3789,3448),(3791,3451),(3793,3453),(3794,3454),(3795,3455),(3796,3456),(3797,3457),(3800,3458),(3801,3460),(3803,3465),(3804,3467),(3805,3468),(3806,3469),(3807,3470),(3808,3471),(3809,3472),(3810,3474),(3811,3476),(3812,3478),(3818,3481),(3819,3482),(3820,3483),(3821,3484),(3822,3485),(3824,3486),(3825,3488),(3827,3491),(3829,3492),(3830,3493),(3831,3494),(3832,3495),(3833,3496),(3834,3497),(3835,3498),(3836,3499),(3837,3500),(3838,3501),(3839,3502),(3840,3503),(3841,3504),(3843,3506),(3844,3507),(3845,3508),(3846,3509),(3847,3511),(3848,3512),(3849,3514),(3850,3516),(3851,3517),(3852,3518),(3853,3519),(3854,3520),(3855,3521),(3856,3522),(3857,3523),(3858,3524),(3859,3525),(3860,3526),(3861,3527),(3862,3528),(3863,3529),(3864,3530),(3865,3531),(3866,3532),(3867,3533),(3868,3534),(3869,3535),(3870,3536),(3871,3537),(3872,3538),(3873,3539),(3874,3540),(3875,3541),(3876,3542),(3877,3543),(3878,3544),(3883,3547),(3884,3548),(3885,3549),(3886,3550),(3887,3551),(3888,3552),(3889,3553),(3890,3554),(3891,3555),(3892,3556),(3893,3557),(3894,3558),(3895,3559),(3896,3560),(3897,3561),(3898,3562),(3899,3563),(3900,3564),(3901,3565),(3902,3566),(3903,3567),(3904,3568),(3905,3569),(3907,3572),(3908,3573),(3910,3574),(3912,3575),(3914,3576),(3916,3577),(3918,3578),(3920,3579),(3921,3580),(3923,3581),(3925,3584),(3926,3585),(3927,3586),(3929,3587),(3931,3590),(3932,3591),(3933,3592),(3934,3593),(3935,3594),(3937,3596),(3938,3597),(3940,3598),(3941,3599),(3943,3600),(3945,3603),(3946,3604),(3948,3605),(3950,3606),(3952,3607),(3954,3608),(3956,3609),(3958,3610),(3960,3611),(3962,3612),(3964,3613),(3966,3614),(3968,3615),(3970,3616),(3972,3617),(3974,3618),(3976,3619),(3978,3626),(3980,3627),(3981,3628),(3982,3629),(3985,3630),(3986,3631),(3987,3632),(3988,3633),(3991,3634),(3992,3635),(3993,3636),(3994,3637),(3995,3638),(3996,3639),(3997,3640),(3999,3641),(4000,3642),(4004,3644),(4007,3646),(4008,3647),(4009,3648),(4010,3650),(4011,3651),(4012,3652),(4013,3653),(4014,3654),(4015,3655),(4016,3656),(4019,3657),(4022,3658),(4023,3659),(4024,3660),(4025,3661),(4026,3662),(4027,3663),(4028,3665),(4029,3666),(4030,3667),(4031,3668),(4032,3669),(4033,3670),(4034,3671),(4035,3672),(4036,3673),(4037,3674),(4038,3675),(4039,3676),(4040,3677),(4041,3678),(4042,3681),(4043,3682),(4044,3684),(4045,3685),(4046,3686),(4047,3687),(4049,3688),(4052,3689),(4054,3690),(4055,3691),(4056,3692),(4057,3693),(4058,3694),(4059,3695),(4060,3696),(4061,3697),(4062,3698),(4063,3699),(4064,3700),(4065,3701),(4066,3702),(4067,3703),(4068,3704),(4069,3705),(4071,3706),(4072,3707),(4074,3709),(4075,3710),(4076,3711),(4077,3712),(4078,3714),(4079,3715),(4080,3716),(4081,3717),(4082,3718),(4083,3719),(4086,3720),(4091,3721),(4094,3722),(4095,3723),(4096,3724),(4097,3726),(4098,3727),(4099,3728),(4101,3729),(4104,3730),(4106,3731),(4107,3732),(4108,3733),(4109,3734),(4110,3735),(4111,3737),(4112,3738),(4113,3739),(4114,3742),(4115,3743),(4116,3744),(4117,3745),(4118,3746),(4119,3747),(4120,3748),(4121,3749),(4122,3750),(4123,3751),(4124,3752),(4125,3753),(4126,3754),(4127,3755),(4128,3756),(4129,3757),(4130,3758),(4131,3759),(4132,3760),(4133,3761),(4134,3762),(4135,3763),(4136,3764),(4137,3765),(4138,3766),(4139,3767),(4140,3768),(4141,3769),(4143,3770),(4145,3771),(4148,3772),(4150,3773),(4151,3774),(4152,3775),(4155,3776),(4156,3779),(4157,3780),(4158,3781),(4159,3782),(4160,3784),(4161,3785),(4162,3786),(4163,3787),(4164,3788),(4165,3789),(4166,3790),(4167,3791),(4168,3792),(4169,3793),(4170,3794),(4171,3795),(4172,3796),(4173,3797),(4174,3798),(4177,3799),(4178,3802),(4179,3803),(4180,3804),(4181,3805),(4182,3806),(4183,3807),(4184,3808),(4185,3810),(4186,3811),(4187,3812),(4188,3813),(4189,3814),(4190,3816),(4191,3817),(4192,3818),(4193,3820),(4194,3821),(4195,3822),(4196,3823),(4197,3824),(4198,3826),(4200,3828),(4201,3829),(4202,3830),(4203,3831),(4204,3832),(4205,3833),(4206,3834),(4207,3835),(4208,3836),(4209,3837),(4210,3838),(4214,3839),(4221,3840),(4222,3841),(4226,3842),(4229,3843),(4230,3844),(4231,3845),(4232,3846),(4233,3847),(4234,3850),(4235,3851),(4236,3852),(4237,3853),(4238,3854),(4239,3855),(4240,3856),(4241,3857),(4242,3858),(4243,3859),(4244,3860),(4245,3861),(4246,3862),(4247,3863),(4248,3864),(4249,3865),(4250,3866),(4251,3867),(4253,3868),(4254,3870),(4255,3871),(4256,3872),(4257,3873),(4258,3874),(4259,3875),(4260,3876),(4261,3877),(4262,3878),(4263,3880),(4264,3881),(4265,3882),(4266,3883),(4267,3884),(4270,3885),(4271,3887),(4272,3888),(4274,3889),(4276,3891),(4277,3892),(4278,3893),(4279,3894),(4280,3895),(4281,3896),(4282,3897),(4283,3898),(4284,3899),(4285,3900),(4286,3901),(4287,3902),(4288,3903),(4289,3905),(4290,3906),(4291,3907),(4292,3908),(4293,3909),(4294,3910),(4296,3912),(4297,3913),(4298,3914),(4299,3915),(4300,3916),(4301,3917),(4302,3918),(4303,3919),(4304,3920),(4305,3921),(4306,3922),(4307,3924),(4308,3925),(4309,3926),(4310,3927),(4311,3928),(4314,3929),(4315,3930),(4319,3932),(4322,3934),(4323,3935),(4324,3939),(4327,3940),(4330,3941),(4331,3942),(4332,3943),(4333,3944),(4334,3945),(4335,3946),(4336,3947),(4337,3948),(4338,3949),(4339,3950),(4340,3951),(4341,3952),(4342,3953),(4343,3954),(4346,3955),(4347,3956),(4348,3957),(4349,3958),(4350,3959),(4353,3960),(4356,3962),(4357,3963),(4358,3964),(4359,3965),(4360,3966),(4361,3967),(4362,3968),(4363,3969),(4364,3970),(4369,3971),(4370,3974),(4371,3975),(4372,3976),(4373,3977),(4374,3978),(4375,3979),(4376,3980),(4377,3981),(4382,3982),(4383,3984),(4384,3985),(4385,3986),(4386,3987),(4387,3989),(4389,3990),(4393,3991),(4400,3992),(4401,3993),(4402,3994),(4403,3995),(4404,3996),(4405,3997),(4407,3998),(4409,3999),(4410,4000),(4411,4001),(4412,4002),(4413,4003),(4414,4006),(4415,4007),(4416,4008),(4417,4009),(4418,4010),(4419,4011),(4420,4012),(4421,4013),(4422,4014),(4425,4016),(4426,4018),(4427,4019),(4428,4020),(4429,4021),(4432,4022),(4433,4023),(4434,4025),(4435,4026),(4438,4027),(4439,4029),(4440,4030),(4441,4031),(4445,4032),(4452,4033),(4453,4034),(4454,4035),(4455,4036),(4456,4037),(4458,4038),(4459,4039),(4460,4040),(4463,4041),(4464,4042),(4466,4044),(4469,4046),(4470,4047),(4471,4048),(4472,4049),(4473,4053),(4474,4054),(4475,4055),(4476,4056),(4477,4057),(4478,4058),(4479,4059),(4480,4060),(4481,4061),(4482,4062),(4483,4063),(4484,4064),(4487,4065),(4488,4066),(4489,4067),(4491,4068),(4492,4069),(4493,4070),(4495,4071),(4498,4072),(4499,4073),(4501,4074),(4502,4075),(4505,4076),(4506,4077),(4508,4078),(4509,4079),(4511,4080),(4512,4081),(4513,4082),(4517,4083),(4518,4084),(4519,4085),(4522,4086),(4523,4087),(4527,4088),(4529,4089),(4532,4090),(4534,4092),(4536,4093),(4537,4094),(4538,4095),(4539,4096),(4542,4097),(4543,4098),(4546,4099),(4547,4101),(4548,4102),(4549,4103),(4550,4104),(4551,4105),(4552,4106),(4553,4107),(4554,4108),(4556,4109),(4562,4110),(4563,4111),(4564,4115),(4565,4116),(4566,4117),(4567,4118),(4568,4119),(4569,4120),(4570,4121),(4571,4122),(4572,4123),(4573,4124),(4574,4125),(4575,4126),(4576,4128),(4577,4131),(4578,4132),(4579,4133),(4580,4134),(4581,4136),(4582,4137),(4583,4138),(4584,4139),(4585,4140),(4586,4141),(4587,4142),(4588,4143),(4589,4144),(4590,4146),(4591,4147),(4592,4148),(4593,4149),(4594,4150),(4595,4152),(4596,4153),(4597,4154),(4598,4155),(4599,4156),(4600,4157),(4601,4158),(4602,4159),(4603,4160),(4604,4161),(4605,4162),(4606,4163),(4607,4164),(4608,4165),(4610,4166),(4611,4167),(4613,4169),(4614,4170),(4615,4171),(4616,4172),(4617,4173),(4618,4174),(4619,4175),(4620,4176),(4621,4177),(4622,4179),(4624,4181),(4625,4182),(4626,4183),(4628,4184),(4629,4185),(4631,4188),(4632,4189),(4633,4190),(4634,4191),(4635,4193),(4636,4194),(4637,4196),(4638,4197),(4639,4198),(4640,4199),(4641,4200),(4642,4201),(4643,4202),(4645,4203),(4646,4204),(4647,4205),(4648,4209),(4649,4210),(4650,4211),(4651,4212),(4652,4213),(4653,4214),(4654,4215),(4655,4216),(4656,4217),(4657,4218),(4658,4219),(4659,4220),(4660,4221),(4661,4222),(4662,4223),(4665,4224),(4667,4225),(4668,4226),(4669,4228),(4670,4233),(4671,4234),(4672,4235),(4673,4236),(4674,4237),(4675,4238),(4679,4240),(4680,4242),(4681,4243),(4682,4244),(4683,4245),(4684,4246),(4685,4247),(4686,4248),(4688,4249),(4691,4250),(4692,4251),(4693,4252),(4694,4253),(4696,4254),(4697,4255),(4698,4256),(4701,4257),(4702,4258),(4704,4260),(4707,4262),(4708,4263),(4709,4264),(4710,4267),(4711,4268),(4712,4269),(4713,4270),(4714,4271),(4715,4272),(4717,4275),(4719,4276),(4720,4277),(4721,4278),(4722,4279),(4723,4280),(4724,4281),(4725,4282),(4726,4283),(4727,4284),(4728,4285),(4733,4286),(4734,4287),(4737,4288),(4739,4290),(4740,4291),(4741,4292),(4742,4293),(4743,4294),(4744,4295),(4745,4296),(4747,4299),(4748,4300),(4749,4301),(4750,4302),(4751,4303),(4752,4304),(4753,4306),(4754,4307),(4755,4308),(4756,4309),(4757,4310),(4758,4311),(4760,4312),(4763,4313),(4765,4314),(4766,4315),(4767,4316),(4768,4317),(4769,4318),(4770,4320),(4771,4321),(4772,4322),(4773,4323),(4774,4324),(4775,4325),(4776,4326),(4781,4327),(4782,4328),(4783,4329),(4784,4330),(4785,4331),(4786,4332),(4788,4333),(4791,4334),(4792,4335),(4793,4336),(4794,4337),(4795,4338),(4796,4339),(4797,4340),(4798,4341),(4799,4342),(4801,4343),(4802,4344),(4803,4345),(4805,4347),(4806,4348),(4807,4350),(4808,4351),(4809,4352),(4810,4353),(4813,4354),(4816,4355),(4817,4356),(4818,4357),(4819,4359),(4820,4360),(4821,4361),(4823,4362),(4824,4363),(4825,4364),(4826,4365),(4827,4366),(4832,4367),(4833,4370),(4834,4371),(4835,4372),(4837,4373),(4839,4375),(4840,4376),(4841,4377),(4842,4378),(4844,4380),(4845,4382),(4846,4383),(4847,4384),(4848,4385),(4849,4386),(4851,4387),(4852,4388),(4856,4390),(4857,4392),(4858,4393),(4859,4394),(4860,4395),(4861,4396),(4863,4398),(4864,4399),(4868,4400),(4871,4401),(4874,4402),(4875,4403),(4876,4406),(4877,4407),(4879,4409),(4880,4410),(4881,4411),(4882,4414),(4883,4415),(4884,4416),(4885,4417),(4886,4418),(4887,4419),(4888,4420),(4889,4421),(4890,4422),(4891,4423),(4892,4424),(4893,4425),(4894,4426),(4895,4427),(4897,4428),(4898,4429),(4899,4430),(4900,4431),(4901,4432),(4903,4433),(4907,4434),(4910,4435),(4911,4436),(4912,4437),(4913,4439),(4914,4440),(4915,4441),(4916,4442),(4917,4443),(4921,4444),(4924,4445),(4925,4446),(4926,4447),(4927,4449),(4928,4450),(4929,4451),(4930,4452),(4931,4453),(4935,4454),(4938,4455),(4939,4457),(4940,4458),(4941,4459),(4942,4461),(4943,4462),(4944,4463),(4945,4464),(4946,4465),(4947,4466),(4948,4467),(4949,4468),(4951,4469),(4954,4470),(4955,4471),(4956,4472),(4957,4474),(4959,4475),(4960,4476),(4962,4477),(4965,4478),(4966,4479),(4973,4480),(4980,4481),(4981,4482),(4983,4483),(4988,4484),(4992,4486),(4993,4487),(4994,4488),(4995,4489),(4997,4490),(5002,4491),(5005,4493),(5006,4494),(5007,4495),(5008,4496),(5009,4497),(5010,4498),(5011,4499),(5012,4500),(5013,4501),(5014,4503),(5015,4504),(5016,4505),(5017,4506),(5018,4507),(5019,4508),(5020,4510),(5021,4511),(5022,4512),(5023,4513),(5024,4514),(5025,4515),(5026,4516),(5027,4517),(5028,4518),(5029,4519),(5030,4520),(5031,4521),(5032,4522),(5033,4523),(5034,4524),(5035,4525),(5036,4526),(5037,4527),(5040,4528),(5042,4529),(5043,4530),(5044,4532),(5045,4533),(5046,4534),(5047,4535),(5048,4536),(5049,4537),(5050,4538),(5051,4539),(5052,4540),(5053,4541),(5054,4542),(5055,4543),(5056,4544),(5057,4545),(5058,4546),(5059,4547),(5060,4548),(5061,4549),(5062,4550),(5063,4551),(5066,4552),(5067,4553),(5068,4555),(5069,4556),(5070,4557),(5071,4558),(5072,4559),(5073,4560),(5074,4561),(5075,4562),(5076,4563),(5079,4564),(5080,4565),(5081,4566),(5082,4567),(5083,4568),(5084,4569),(5085,4570),(5086,4571),(5088,4572),(5089,4573),(5090,4574),(5091,4576),(5092,4577),(5093,4578),(5094,4580),(5095,4581),(5096,4582),(5097,4583),(5098,4584),(5099,4586),(5100,4587),(5101,4588),(5102,4589),(5103,4590),(5104,4591),(5105,4592),(5106,4593),(5107,4596),(5108,4597),(5109,4598),(5110,4599),(5111,4600),(5112,4601),(5113,4602),(5114,4603),(5115,4604),(5118,4605),(5119,4608),(5122,4610),(5123,4611),(5124,4612),(5125,4614),(5126,4615),(5127,4616),(5128,4617),(5129,4618),(5130,4619),(5133,4620),(5134,4622),(5135,4623),(5136,4624),(5137,4625),(5138,4626),(5139,4627),(5140,4628),(5143,4629),(5144,4630),(5145,4631),(5146,4632),(5147,4633),(5148,4634),(5150,4635),(5153,4636),(5154,4637),(5156,4638),(5157,4639),(5158,4640),(5159,4641),(5160,4642),(5161,4643),(5165,4644),(5166,4645),(5167,4646),(5170,4647),(5171,4648),(5175,4649),(5178,4651),(5179,4652),(5180,4653),(5181,4654),(5182,4655),(5185,4656),(5186,4657),(5187,4659),(5188,4660),(5189,4661),(5190,4662),(5191,4663),(5192,4664),(5193,4665),(5194,4666),(5196,4667),(5202,4668),(5203,4669),(5204,4671),(5206,4675),(5208,4676),(5209,4677),(5211,4678),(5212,4679),(5213,4680),(5214,4681),(5215,4683),(5216,4685),(5217,4686),(5218,4687),(5219,4688),(5220,4690),(5221,4691),(5223,4694),(5225,4695),(5226,4696),(5227,4697),(5228,4698),(5229,4699),(5230,4700),(5231,4701),(5233,4702),(5236,4703),(5238,4704),(5239,4705),(5240,4706),(5241,4707),(5242,4708),(5243,4709),(5244,4710),(5245,4711),(5247,4712),(5250,4713),(5252,4714),(5253,4715),(5254,4716),(5255,4719),(5256,4720),(5258,4721),(5259,4722),(5263,4723),(5269,4725),(5270,4726),(5274,4727),(5281,4730),(5282,4731),(5286,4732),(5292,4734),(5293,4735),(5297,4736),(5303,4741),(5306,4742),(5307,4743),(5308,4744),(5310,4745),(5312,4746),(5319,4747),(5326,4748),(5328,4750),(5329,4751),(5330,4752),(5333,4753),(5334,4754),(5338,4757),(5339,4758),(5340,4759),(5341,4760),(5342,4761),(5343,4762),(5346,4766),(5347,4767),(5349,4768),(5350,4769),(5351,4770),(5354,4771),(5355,4772),(5356,4773),(5359,4775),(5362,4777),(5363,4778),(5367,4779),(5368,4780),(5371,4781),(5375,4782),(5378,4784),(5381,4785),(5382,4787),(5383,4788),(5384,4789),(5388,4790),(5389,4792),(5390,4793),(5393,4794),(5394,4795),(5396,4796),(5399,4797),(5400,4798),(5401,4799),(5402,4800),(5406,4801),(5407,4803),(5409,4805),(5410,4806),(5413,4807),(5414,4808),(5416,4809),(5419,4810),(5420,4811),(5421,4812),(5422,4814),(5423,4815),(5424,4816),(5425,4817),(5426,4818),(5427,4819),(5430,4820),(5432,4821),(5433,4822),(5435,4823),(5436,4825),(5437,4826),(5438,4827),(5439,4828),(5440,4829),(5441,4830),(5443,4831),(5446,4832),(5448,4833),(5450,4836),(5452,4837),(5453,4838),(5454,4839),(5455,4840),(5456,4841),(5457,4842),(5458,4843),(5460,4844),(5463,4845),(5465,4846),(5466,4847),(5467,4848),(5468,4849),(5469,4850),(5470,4851),(5471,4852),(5472,4853),(5473,4854),(5476,4855),(5478,4856),(5479,4857),(5483,4858),(5484,4859),(5485,4860),(5486,4861),(5488,4862),(5492,4863),(5493,4864),(5494,4865),(5495,4866),(5496,4867),(5497,4868),(5498,4869),(5499,4870),(5500,4871),(5502,4872),(5508,4874),(5509,4875),(5510,4876),(5511,4877),(5513,4878),(5514,4879),(5518,4880),(5524,4882),(5525,4883),(5529,4884),(5535,4886),(5538,4887),(5539,4888),(5540,4889),(5543,4890),(5544,4891),(5547,4894),(5548,4895),(5550,4896),(5551,4897),(5556,4898),(5557,4899),(5558,4900),(5561,4902),(5564,4904),(5565,4905),(5569,4906),(5570,4907),(5575,4908),(5579,4909),(5582,4911),(5587,4912),(5588,4914),(5589,4915),(5590,4916),(5591,4917),(5592,4918),(5593,4919),(5596,4920),(5598,4921),(5599,4922),(5601,4923),(5602,4926),(5603,4927),(5604,4928),(5605,4929),(5606,4930),(5607,4931),(5609,4932),(5612,4933),(5614,4934),(5616,4937),(5618,4938),(5619,4939),(5620,4940),(5621,4941),(5622,4942),(5623,4943),(5624,4944),(5626,4945),(5629,4946),(5631,4947),(5632,4948),(5633,4949),(5634,4950),(5635,4952),(5636,4953),(5637,4954),(5639,4955),(5640,4956),(5641,4957),(5642,4959),(5643,4960),(5644,4961),(5648,4962),(5654,4964),(5657,4965),(5658,4966),(5659,4967),(5660,4968),(5664,4971),(5667,4974),(5668,4975),(5670,4976),(5671,4977),(5672,4978),(5673,4979),(5676,4980),(5677,4981),(5684,4983),(5687,4984),(5688,4985),(5697,4988),(5700,4989),(5701,4990),(5709,4992),(5710,4993),(5715,4995),(5716,4996),(5719,4997),(5720,4998),(5721,4999),(5722,5000),(5723,5001),(5727,5002),(5730,5003),(5731,5004),(5734,5007),(5735,5008),(5736,5009),(5737,5010),(5738,5011),(5739,5012),(5742,5013),(5744,5014),(5745,5015),(5747,5016),(5748,5018),(5749,5019),(5750,5020),(5751,5021),(5752,5022),(5753,5023),(5755,5024),(5758,5025),(5760,5026),(5762,5029),(5764,5030),(5765,5031),(5766,5032),(5767,5033),(5768,5034),(5769,5035),(5770,5036),(5772,5037),(5775,5038),(5777,5039),(5778,5040),(5779,5041),(5780,5042),(5781,5043),(5782,5044),(5783,5045),(5784,5046),(5785,5048),(5790,5049),(5794,5050),(5795,5051),(5796,5052),(5797,5053),(5798,5054),(5799,5055),(5800,5056),(5801,5057),(5802,5058),(5803,5061),(5804,5062),(5805,5063),(5806,5064),(5807,5065),(5809,5067),(5810,5069),(5812,5070),(5814,5071),(5817,5072),(5818,5073),(5819,5074),(5820,5075),(5821,5076),(5823,5078),(5824,5080),(5825,5081),(5826,5082),(5827,5083),(5828,5084),(5829,5085),(5830,5086),(5833,5087),(5838,5089),(5839,5090),(5840,5091),(5841,5092),(5842,5093),(5843,5094),(5845,5095),(5848,5096),(5850,5097),(5853,5098),(5855,5101),(5857,5102),(5858,5103),(5859,5104),(5860,5105),(5861,5106),(5862,5107),(5863,5108),(5865,5109),(5868,5110),(5870,5111),(5871,5112),(5872,5113),(5873,5114),(5874,5115),(5875,5116),(5876,5117),(5877,5118),(5878,5119),(5883,5120),(5887,5121),(5888,5122),(5889,5123),(5890,5124),(5891,5125),(5892,5126),(5893,5127),(5894,5128),(5895,5129),(5896,5132),(5897,5133),(5898,5134),(5899,5135),(5900,5136),(5902,5138),(5903,5140),(5906,5141),(5907,5142),(5908,5143),(5909,5144),(5910,5145),(5912,5147),(5913,5149),(5914,5150),(5915,5151),(5916,5152),(5917,5153),(5918,5154),(5919,5155),(5922,5156),(5927,5158),(5928,5159),(5929,5160),(5930,5161),(5931,5162),(5932,5163),(5934,5164),(5937,5165),(5939,5166),(5942,5167),(5944,5170),(5946,5171),(5947,5172),(5948,5173),(5949,5174),(5950,5175),(5951,5176),(5952,5177),(5954,5178),(5957,5179),(5959,5180),(5960,5181),(5961,5182),(5962,5183),(5963,5184),(5964,5185),(5965,5186),(5967,5187),(5970,5188),(5972,5189),(5973,5190),(5974,5192),(5975,5193),(5976,5194),(5979,5195),(5980,5196),(5984,5198),(5985,5199),(5989,5201),(5990,5202),(5993,5203),(5994,5204),(5995,5205),(5998,5206),(5999,5207),(6000,5208),(6003,5209),(6005,5210),(6006,5211),(6011,5212),(6012,5213),(6018,5215),(6019,5216),(6020,5217),(6021,5218),(6022,5219),(6025,5220),(6026,5221),(6029,5222),(6030,5223),(6033,5224),(6034,5225),(6037,5229),(6038,5230),(6039,5231),(6040,5232),(6041,5233),(6042,5234),(6045,5235),(6047,5236),(6048,5237),(6050,5238),(6051,5240),(6052,5241),(6053,5242),(6054,5243),(6055,5244),(6056,5245),(6058,5246),(6061,5247),(6063,5248),(6065,5251),(6067,5252),(6068,5253),(6069,5254),(6070,5255),(6071,5256),(6072,5257),(6073,5258),(6075,5259),(6078,5260),(6080,5261),(6081,5262),(6082,5263),(6083,5264),(6084,5265),(6085,5266),(6086,5267),(6089,5268),(6091,5269),(6092,5270),(6093,5271),(6096,5272),(6097,5273),(6101,5275),(6102,5276),(6106,5278),(6107,5279),(6110,5280),(6111,5281),(6112,5282),(6115,5283),(6116,5284),(6117,5285),(6118,5286),(6119,5287),(6122,5288),(6123,5289),(6124,5290),(6125,5291),(6128,5292),(6129,5293),(6132,5296),(6133,5297),(6134,5298),(6135,5299),(6136,5300),(6137,5301),(6140,5302),(6142,5303),(6143,5304),(6145,5305),(6146,5307),(6147,5308),(6148,5309),(6149,5310),(6150,5311),(6151,5312),(6153,5313),(6156,5314),(6158,5315),(6160,5318),(6162,5319),(6163,5320),(6164,5321),(6165,5322),(6166,5323),(6167,5324),(6168,5325),(6170,5326),(6173,5327),(6175,5328),(6176,5329),(6177,5330),(6178,5331),(6179,5332),(6180,5333),(6181,5334),(6184,5335),(6186,5336),(6187,5337),(6188,5338),(6191,5339),(6192,5340),(6196,5342),(6197,5343),(6201,5345),(6202,5346),(6205,5347),(6206,5348),(6207,5349),(6210,5350),(6211,5351),(6212,5352),(6213,5353),(6214,5354),(6217,5355),(6218,5356),(6219,5357),(6220,5358),(6223,5359),(6224,5360),(6227,5363),(6228,5364),(6229,5365),(6230,5366),(6231,5367),(6232,5368),(6235,5369),(6237,5370),(6238,5371),(6240,5372),(6241,5374),(6242,5375),(6243,5376),(6244,5377),(6245,5378),(6246,5379),(6248,5380),(6251,5381),(6253,5382),(6255,5385),(6257,5386),(6258,5387),(6259,5388),(6260,5389),(6261,5390),(6262,5391),(6263,5392),(6265,5393),(6268,5394),(6270,5395),(6271,5396),(6276,5397),(6277,5398),(6278,5399),(6279,5400),(6280,5401),(6281,5402),(6282,5403),(6283,5404),(6284,5405),(6285,5406),(6286,5407),(6287,5408),(6288,5409),(6289,5410),(6290,5411),(6291,5412),(6292,5413),(6293,5414),(6294,5415),(6297,5416),(6302,5417),(6303,5419),(6304,5420),(6305,5421),(6306,5422),(6307,5423),(6308,5424),(6310,5425),(6313,5426),(6315,5427),(6317,5430),(6319,5431),(6320,5432),(6321,5433),(6322,5434),(6323,5435),(6324,5436),(6325,5437),(6327,5438),(6330,5439),(6332,5440),(6333,5441),(6338,5442),(6339,5443),(6340,5444),(6341,5445),(6342,5446),(6343,5447),(6344,5448),(6345,5449),(6346,5450),(6347,5451),(6348,5452),(6349,5453),(6350,5454),(6351,5455),(6352,5456),(6353,5457),(6354,5458),(6355,5459),(6356,5460),(6359,5461),(6364,5462),(6365,5464),(6366,5465),(6367,5466),(6368,5467),(6369,5468),(6370,5469),(6372,5470),(6375,5471),(6377,5472),(6379,5475),(6381,5476),(6382,5477),(6383,5478),(6384,5479),(6385,5480),(6386,5481),(6387,5482),(6389,5483),(6392,5484),(6394,5485),(6395,5486),(6400,5487),(6401,5488),(6402,5489),(6403,5490),(6404,5491),(6405,5492),(6406,5493),(6407,5494),(6408,5495),(6411,5496),(6412,5497),(6413,5498),(6414,5499),(6415,5500),(6416,5501),(6417,5502),(6418,5503),(6421,5504),(6422,5505),(6423,5506),(6424,5507),(6427,5508),(6428,5509),(6429,5510),(6430,5511),(6431,5512),(6434,5513),(6435,5514),(6436,5515),(6437,5516),(6438,5517),(6439,5518),(6440,5519),(6442,5520),(6443,5521),(6444,5522),(6445,5523),(6446,5524),(6447,5525),(6449,5527),(6452,5529),(6453,5530),(6454,5531),(6455,5532),(6456,5534),(6457,5535),(6458,5536),(6459,5537),(6460,5538),(6461,5539),(6463,5540),(6466,5541),(6468,5542),(6470,5545),(6472,5546),(6473,5547),(6474,5548),(6475,5549),(6476,5550),(6477,5551),(6478,5552),(6479,5553),(6480,5554),(6481,5555),(6482,5556),(6483,5557),(6485,5558),(6488,5559),(6489,5560),(6490,5561),(6492,5562),(6493,5564),(6494,5565),(6495,5566),(6496,5567),(6497,5568),(6498,5569),(6499,5570),(6500,5571),(6501,5572),(6502,5573),(6503,5574),(6504,5575),(6505,5576),(6506,5577),(6507,5578),(6510,5579),(6511,5580),(6512,5581),(6513,5583),(6514,5584),(6515,5586),(6516,5587),(6517,5588),(6518,5589),(6519,5592),(6520,5593),(6521,5594),(6522,5595),(6523,5596),(6524,5597),(6525,5598),(6526,5599),(6527,5600),(6528,5602),(6530,5603),(6531,5604),(6532,5605),(6535,5606),(6536,5607),(6540,5608),(6541,5609),(6542,5610),(6543,5611),(6544,5612),(6545,5613),(6546,5614),(6547,5615),(6548,5616),(6549,5617),(6550,5618),(6551,5619),(6552,5620),(6553,5621),(6554,5622),(6555,5623),(6556,5624),(6559,5625),(6562,5626),(6564,5627),(6565,5628),(6568,5629),(6571,5630),(6573,5631),(6574,5632),(6577,5633),(6580,5634),(6582,5635),(6583,5636),(6586,5637),(6592,5638),(6594,5639),(6595,5640),(6601,5641),(6602,5642),(6603,5643),(6605,5644),(6611,5646),(6615,5648),(6616,5649),(6617,5650),(6619,5651),(6625,5653),(6629,5655),(6630,5656),(6633,5657),(6634,5658),(6638,5660),(6641,5662),(6643,5664),(6644,5665),(6645,5666),(6646,5667),(6647,5668),(6648,5669),(6649,5670),(6650,5671),(6652,5672),(6653,5673),(6654,5674),(6655,5675),(6656,5676),(6658,5678),(6659,5679),(6660,5681),(6661,5682),(6664,5683),(6667,5684),(6669,5685),(6670,5686),(6673,5687),(6676,5688),(6678,5689),(6679,5690),(6682,5691),(6685,5692),(6687,5693),(6688,5694),(6691,5695),(6697,5696),(6699,5697),(6700,5698),(6706,5699),(6707,5700),(6708,5701),(6710,5702),(6716,5704),(6719,5706),(6720,5707),(6721,5708),(6730,5709),(6731,5710),(6735,5711),(6736,5712),(6740,5713),(6744,5714),(6746,5716),(6749,5718),(6750,5719),(6753,5720),(6754,5721),(6762,5722),(6766,5724),(6774,5725),(6777,5727),(6778,5729),(6779,5730),(6780,5731),(6781,5732),(6782,5733),(6783,5734),(6784,5735),(6787,5736),(6793,5737),(6794,5738),(6795,5742),(6796,5743),(6797,5744),(6798,5745),(6799,5746),(6800,5747),(6802,5748),(6804,5749),(6805,5751),(6806,5752),(6807,5753),(6808,5754),(6809,5755),(6810,5756),(6811,5757),(6812,5758),(6813,5759),(6814,5760),(6815,5761),(6817,5762),(6820,5763),(6821,5764),(6822,5765),(6823,5766),(6825,5767),(6828,5768),(6829,5770),(6830,5771),(6831,5772),(6832,5773),(6833,5774),(6835,5775),(6836,5776),(6838,5777),(6839,5778),(6840,5779),(6841,5780),(6842,5781),(6843,5782),(6844,5783),(6845,5784),(6846,5785),(6849,5786),(6850,5787),(6851,5788),(6852,5793),(6853,5795),(6855,5798),(6856,5799),(6858,5803),(6860,5804),(6861,5805),(6862,5806),(6863,5807),(6864,5808),(6865,5809),(6866,5810),(6867,5811),(6868,5812),(6869,5813),(6870,5814),(6872,5815),(6875,5816),(6876,5817),(6881,5818),(6882,5819),(6883,5820),(6884,5821),(6885,5823),(6886,5824),(6887,5826),(6888,5827),(6889,5828),(6890,5829),(6891,5832),(6892,5833),(6893,5834),(6894,5835),(6895,5836),(6896,5837),(6897,5838),(6898,5839),(6899,5840),(6900,5841),(6901,5842),(6902,5843),(6904,5844),(6905,5845),(6906,5846),(6907,5847),(6909,5848),(6912,5849),(6913,5850),(6914,5851),(6915,5852),(6918,5853),(6919,5854),(6920,5855),(6922,5856),(6925,5857),(6926,5858),(6929,5859),(6931,5861),(6934,5862),(6935,5864),(6936,5869),(6937,5870),(6938,5871),(6939,5872),(6940,5873),(6941,5874),(6942,5875),(6943,5876),(6944,5877),(6945,5879),(6947,5880),(6950,5881),(6951,5882),(6955,5883),(6956,5884),(6957,5885),(6959,5886),(6960,5887),(6961,5888),(6962,5889),(6963,5890),(6964,5891),(6965,5892),(6966,5893),(6967,5894),(6972,5895),(6973,5896),(6974,5897),(6975,5899),(6976,5900),(6977,5901),(6978,5902),(6979,5903),(6980,5904),(6981,5905),(6982,5906),(6983,5907),(6984,5908),(6986,5910),(6988,5914),(6990,5917),(6991,5918),(7005,5919),(7023,5920),(7038,5921),(7040,5923),(7041,5924),(7055,5925),(7073,5926),(7088,5927),(7090,5929),(7091,5930),(7105,5931),(7123,5932),(7138,5933),(7140,5935),(7141,5936),(7148,5937),(7154,5938),(7159,5940),(7160,5941),(7167,5943),(7168,5944),(7178,5945),(7192,5946),(7207,5947),(7209,5949),(7210,5950),(7220,5951),(7235,5952),(7237,5954),(7238,5955),(7240,5957),(7241,5958),(7255,5959),(7274,5960),(7277,5963),(7291,5964),(7310,5965),(7312,5967),(7313,5971),(7314,5972),(7315,5973),(7316,5974),(7317,5975),(7319,5976),(7321,5977),(7322,5979),(7323,5980),(7324,5981),(7325,5982),(7326,5983),(7327,5984),(7328,5985),(7329,5986),(7330,5987),(7331,5988),(7333,5989),(7336,5990),(7337,5991),(7338,5992),(7339,5993),(7340,5994),(7341,5995),(7342,5996),(7343,5997),(7344,5998),(7345,5999),(7346,6000),(7347,6002),(7348,6003),(7349,6004),(7350,6005),(7351,6006),(7352,6007),(7353,6008),(7354,6009),(7355,6010),(7356,6011),(7357,6012),(7358,6013),(7360,6015),(7361,6016),(7362,6017),(7363,6018),(7364,6019),(7366,6022),(7367,6024),(7368,6025),(7369,6026),(7370,6031),(7371,6034),(7372,6035),(7373,6036),(7375,6042),(7376,6043),(7377,6044),(7378,6045),(7379,6046),(7380,6047),(7381,6049),(7383,6050),(7384,6051),(7385,6052),(7387,6055),(7388,6056),(7391,6057),(7394,6058),(7397,6059),(7400,6060),(7402,6063),(7403,6064),(7404,6065),(7405,6066),(7407,6067),(7408,6068),(7410,6069),(7412,6071),(7414,6074),(7415,6075),(7416,6076),(7417,6077),(7419,6078),(7420,6079),(7421,6081),(7423,6084),(7424,6085),(7425,6086),(7426,6087),(7428,6088),(7429,6089),(7430,6091),(7432,6094),(7433,6095),(7434,6096),(7435,6097),(7437,6098),(7438,6099),(7440,6100),(7443,6101),(7444,6103),(7446,6107),(7448,6108),(7449,6109),(7450,6110),(7451,6111),(7452,6112),(7457,6113),(7459,6114),(7460,6115),(7461,6116),(7462,6117),(7463,6118),(7464,6119),(7465,6120),(7466,6121),(7467,6123),(7468,6124),(7469,6125),(7470,6126),(7471,6127),(7472,6128),(7473,6129),(7474,6130),(7477,6131),(7478,6132),(7479,6133),(7480,6134),(7481,6135),(7483,6137),(7484,6139),(7485,6140),(7486,6141),(7487,6142),(7488,6143),(7489,6144),(7491,6145),(7494,6146),(7495,6147),(7496,6148),(7497,6149),(7498,6150),(7499,6151),(7500,6152),(7501,6153),(7502,6154),(7504,6156),(7505,6158),(7507,6160),(7508,6161),(7509,6162),(7510,6163),(7511,6164),(7512,6165),(7514,6167),(7515,6169),(7516,6171),(7517,6172),(7518,6173),(7519,6174),(7520,6175),(7522,6176),(7525,6177),(7526,6178),(7527,6179),(7528,6180),(7529,6181),(7530,6182),(7531,6183),(7532,6184),(7533,6185),(7534,6186),(7535,6187),(7536,6188),(7537,6189),(7538,6190),(7539,6191),(7540,6192),(7543,6193),(7544,6194),(7548,6196),(7550,6200),(7551,6201),(7552,6202),(7554,6205),(7555,6206),(7556,6208),(7557,6209),(7560,6210),(7561,6212),(7563,6215),(7565,6216),(7566,6217),(7567,6218),(7568,6219),(7569,6220),(7570,6221),(7573,6222),(7576,6223),(7577,6224),(7578,6226),(7579,6227),(7580,6228),(7581,6229),(7582,6231),(7583,6232),(7584,6233),(7586,6236),(7587,6237),(7589,6238),(7591,6239),(7592,6240),(7593,6241),(7594,6242),(7595,6243),(7597,6244),(7599,6245),(7601,6246),(7602,6248),(7604,6251),(7605,6252),(7606,6253),(7607,6254),(7608,6255),(7609,6256),(7611,6257),(7613,6258),(7614,6260),(7615,6262),(7617,6263),(7618,6264),(7619,6265),(7620,6266),(7621,6267),(7623,6268),(7625,6269),(7627,6270),(7629,6271),(7630,6273),(7632,6276),(7633,6277),(7634,6278),(7635,6279),(7636,6280),(7637,6281),(7638,6282),(7639,6283),(7640,6284),(7641,6285),(7643,6286),(7644,6287),(7645,6288),(7646,6290),(7647,6291),(7648,6292),(7649,6294),(7650,6295),(7651,6296),(7652,6297),(7654,6298),(7655,6299),(7656,6300),(7658,6303),(7659,6304),(7660,6305),(7661,6307),(7662,6308),(7663,6310),(7665,6313),(7666,6314),(7667,6315),(7668,6316),(7669,6317),(7670,6318),(7671,6319),(7672,6320),(7678,6321),(7684,6322),(7688,6323),(7689,6324),(7690,6325),(7691,6326),(7692,6327),(7693,6329),(7694,6330),(7695,6331),(7696,6333),(7697,6334),(7698,6335),(7699,6336),(7700,6337),(7701,6339),(7702,6340),(7703,6341),(7704,6342),(7705,6343),(7706,6344),(7707,6345),(7710,6346),(7713,6347),(7714,6349),(7716,6351),(7717,6353),(7720,6355),(7721,6357),(7723,6360),(7724,6361),(7725,6362),(7726,6363),(7727,6364),(7728,6365),(7729,6366),(7730,6367),(7732,6369),(7734,6373),(7736,6374),(7737,6375),(7738,6376),(7741,6377),(7744,6378),(7745,6380),(7746,6381),(7747,6382),(7748,6383),(7749,6384),(7750,6385),(7751,6386),(7752,6387),(7753,6388),(7754,6389),(7755,6390),(7757,6391),(7758,6392),(7759,6393),(7760,6394),(7761,6395),(7762,6396),(7763,6397),(7764,6398),(7765,6399),(7766,6400),(7767,6401),(7768,6402),(7769,6403),(7770,6404),(7771,6405),(7772,6406),(7773,6407),(7774,6408),(7775,6409),(7777,6410),(7778,6411),(7779,6412),(7780,6413),(7782,6415),(7783,6416),(7785,6417),(7786,6418),(7787,6419),(7788,6420),(7789,6423),(7790,6426),(7791,6427),(7792,6428),(7793,6429),(7794,6430),(7795,6431),(7796,6432),(7797,6433),(7798,6434),(7799,6435),(7800,6436),(7802,6437),(7803,6438),(7804,6439),(7806,6440),(7807,6441),(7808,6442),(7809,6443),(7810,6444),(7811,6445),(7812,6446),(7813,6449),(7814,6450),(7815,6451),(7816,6452),(7817,6453),(7818,6456),(7819,6457),(7820,6458),(7821,6459),(7822,6460),(7825,6461),(7826,6462),(7827,6463),(7828,6464),(7829,6465),(7832,6467),(7834,6469),(7836,6470),(7837,6471),(7841,6472),(7844,6473),(7845,6474),(7848,6475),(7853,6476),(7854,6478),(7858,6479),(7862,6480),(7866,6481),(7869,6482),(7870,6483),(7873,6484),(7878,6485),(7879,6487),(7883,6488),(7884,6489),(7885,6490),(7886,6491),(7890,6492),(7891,6493),(7892,6494),(7894,6495),(7895,6496),(7896,6497),(7900,6498),(7901,6499),(7902,6500),(7906,6501),(7910,6502),(7915,6503),(7917,6504),(7918,6506),(7922,6507),(7923,6508),(7924,6509),(7926,6510),(7928,6511),(7929,6512),(7931,6513),(7933,6516),(7934,6517),(7936,6518),(7937,6519),(7938,6520),(7939,6521),(7940,6522),(7941,6523),(7942,6524),(7945,6525),(7947,6527),(7950,6528),(7951,6529),(7952,6530),(7955,6531),(7956,6533),(7958,6534),(7959,6535),(7961,6536),(7962,6537),(7963,6538),(7964,6539),(7965,6540),(7966,6541),(7967,6542),(7968,6543),(7969,6545),(7970,6547),(7971,6548),(7972,6549),(7973,6550),(7974,6551),(7975,6552),(7976,6553),(7977,6554),(7978,6555),(7980,6557),(7981,6560),(7982,6561),(7983,6562),(7984,6563),(7985,6564),(7986,6565),(7987,6566),(7988,6567),(7989,6569),(7990,6572),(7991,6573),(7992,6574),(7994,6576),(7995,6577),(7996,6578),(7997,6579),(8000,6580),(8001,6582),(8002,6585),(8003,6586),(8004,6587),(8005,6588),(8006,6589),(8007,6590),(8009,6591),(8011,6592),(8012,6594),(8013,6596),(8014,6597),(8015,6598),(8016,6599),(8017,6600),(8018,6601),(8022,6602),(8023,6603),(8025,6604),(8026,6605),(8027,6606),(8031,6607),(8032,6608),(8033,6609),(8037,6610),(8038,6611),(8039,6612),(8041,6613),(8042,6615),(8043,6616),(8044,6617),(8045,6618),(8046,6619),(8047,6620),(8048,6621),(8049,6622),(8050,6623),(8051,6624),(8052,6625),(8053,6626),(8054,6627),(8055,6628),(8056,6629),(8057,6630),(8060,6631),(8062,6633),(8063,6634),(8065,6635),(8066,6636),(8067,6637),(8068,6638),(8069,6639),(8070,6640),(8071,6641),(8072,6642),(8073,6643),(8074,6644),(8075,6645),(8076,6646),(8079,6647),(8082,6649),(8084,6651),(8085,6652),(8087,6653),(8088,6654),(8089,6655),(8090,6656),(8091,6657),(8092,6659),(8093,6660),(8094,6661),(8095,6662),(8096,6663),(8097,6664),(8098,6665),(8099,6666),(8100,6667),(8101,6668),(8103,6670),(8104,6671),(8105,6672),(8106,6673),(8107,6674),(8108,6675),(8111,6676),(8114,6678),(8116,6680),(8117,6681),(8119,6682),(8120,6683),(8121,6684),(8122,6685),(8123,6686),(8124,6687),(8125,6689),(8126,6690),(8127,6691),(8128,6694),(8129,6695),(8130,6696),(8131,6697),(8132,6698),(8133,6699),(8134,6700),(8137,6702),(8138,6703),(8140,6704),(8143,6705),(8144,6706),(8145,6707),(8146,6708),(8147,6709),(8148,6711),(8151,6712),(8152,6713),(8155,6714),(8156,6715),(8159,6717),(8160,6718),(8165,6719),(8170,6721),(8172,6724),(8173,6725),(8174,6726),(8175,6728),(8176,6730),(8177,6731),(8178,6734),(8179,6735),(8180,6736),(8181,6737),(8182,6738),(8183,6739),(8185,6740),(8186,6743),(8187,6744),(8188,6745),(8189,6746),(8190,6747),(8191,6748),(8193,6749),(8194,6752),(8195,6753),(8196,6754),(8197,6755),(8198,6756),(8199,6757),(8201,6761),(8202,6762),(8203,6763),(8204,6764),(8205,6765),(8206,6766),(8207,6767),(8208,6768),(8210,6769),(8211,6771),(8212,6772),(8213,6773),(8214,6774),(8215,6775),(8217,6777),(8218,6779),(8219,6781),(8220,6783),(8223,6786),(8225,6787),(8226,6788),(8227,6789),(8228,6790),(8229,6791),(8230,6792),(8232,6793),(8234,6794),(8236,6795),(8237,6797),(8238,6798),(8239,6799),(8240,6800),(8241,6801),(8242,6802),(8243,6803),(8244,6805),(8245,6806),(8246,6807),(8251,6808),(8253,6809),(8254,6810),(8255,6812),(8256,6813),(8257,6814),(8258,6815),(8259,6816),(8260,6817),(8261,6818),(8262,6819),(8263,6820),(8264,6821),(8266,6822),(8267,6823),(8272,6824),(8273,6825),(8274,6826),(8275,6827),(8276,6828),(8277,6829),(8278,6831),(8279,6832),(8280,6833),(8281,6834),(8282,6835),(8283,6837),(8286,6838),(8287,6841),(8288,6844),(8289,6845),(8290,6846),(8291,6847),(8292,6848),(8293,6849),(8294,6850),(8295,6851),(8296,6852),(8297,6853),(8298,6854),(8299,6855),(8300,6856),(8303,6857),(8305,6859),(8306,6861),(8307,6862),(8308,6863),(8309,6864),(8310,6867),(8311,6868),(8312,6869),(8313,6870),(8314,6871),(8316,6872),(8318,6873),(8319,6874),(8320,6875),(8321,6876),(8322,6877),(8323,6878),(8326,6879),(8329,6880),(8330,6881),(8331,6882),(8332,6883),(8335,6884),(8338,6885),(8339,6886),(8340,6887),(8341,6889),(8342,6890),(8343,6891),(8344,6892),(8349,6893),(8350,6894),(8351,6895),(8353,6896),(8354,6898),(8355,6899),(8356,6900),(8357,6901),(8358,6902),(8359,6903),(8360,6904),(8361,6905),(8362,6906),(8363,6907),(8364,6908),(8365,6909),(8366,6911),(8367,6912),(8368,6913),(8369,6914),(8370,6915),(8371,6916),(8372,6917),(8373,6918),(8374,6920),(8375,6921),(8376,6922),(8377,6923),(8378,6924),(8379,6925),(8380,6926),(8381,6927),(8382,6929),(8383,6930),(8384,6931),(8385,6932),(8386,6933),(8387,6935),(8388,6936),(8389,6937),(8390,6938),(8391,6939),(8392,6942),(8393,6943),(8394,6944),(8395,6945),(8397,6947),(8400,6949),(8401,6950),(8402,6951),(8403,6952),(8404,6953),(8405,6954),(8406,6955),(8407,6956),(8409,6957),(8410,6958),(8411,6959),(8412,6960),(8413,6962),(8415,6963),(8416,6964),(8417,6965),(8418,6966),(8419,6967),(8420,6968),(8422,6969),(8423,6970),(8425,6971),(8426,6973),(8427,6974),(8428,6975),(8429,6976),(8430,6977),(8431,6978),(8432,6979),(8433,6980),(8434,6981),(8435,6982),(8436,6983),(8437,6984),(8438,6985),(8439,6986),(8440,6987),(8441,6988),(8443,6990),(8444,6991),(8445,6992),(8446,6993),(8447,6994),(8448,6995),(8449,6996),(8450,6997),(8451,6999),(8452,7001),(8453,7003),(8454,7004),(8455,7005),(8456,7006),(8457,7007),(8458,7008),(8459,7009),(8460,7010),(8461,7011),(8462,7012),(8463,7013),(8464,7014),(8465,7015),(8466,7016),(8469,7018),(8471,7021),(8472,7024),(8473,7025),(8474,7026),(8475,7027),(8479,7028),(8480,7029),(8481,7030),(8482,7031),(8483,7032),(8484,7034),(8485,7035),(8486,7036),(8489,7037),(8492,7039),(8493,7040),(8494,7041),(8495,7042),(8497,7043),(8498,7044),(8499,7045),(8501,7046),(8502,7048),(8503,7049),(8504,7050),(8506,7051),(8508,7054),(8509,7055),(8510,7056),(8511,7057),(8512,7058),(8513,7059),(8514,7061),(8515,7062),(8516,7063),(8519,7064),(8523,7065),(8524,7066),(8525,7067),(8526,7068),(8527,7069),(8528,7070),(8529,7071),(8530,7072),(8533,7073),(8534,7075),(8535,7076),(8536,7077),(8537,7078),(8538,7079),(8539,7080),(8540,7081),(8541,7082),(8542,7083),(8543,7084),(8546,7085),(8547,7086),(8548,7087),(8549,7088),(8550,7089),(8551,7090),(8552,7091),(8553,7092),(8554,7093),(8555,7094),(8556,7095),(8557,7096),(8559,7098),(8560,7099),(8561,7100),(8562,7101),(8563,7102),(8564,7103),(8565,7104),(8566,7105),(8567,7106),(8568,7107),(8569,7108),(8570,7110),(8571,7111),(8572,7112),(8573,7113),(8574,7114),(8575,7115),(8576,7116),(8577,7117),(8578,7118),(8579,7119),(8580,7120),(8581,7121),(8582,7122),(8585,7123),(8586,7124),(8589,7126),(8590,7127),(8591,7128),(8592,7129),(8593,7130),(8595,7132),(8596,7133),(8597,7135),(8599,7143),(8600,7144),(8601,7145),(8602,7146),(8603,7147),(8604,7148),(8605,7149),(8606,7150),(8607,7151),(8608,7152),(8609,7153),(8610,7154),(8611,7155),(8612,7156),(8613,7157),(8614,7158),(8615,7159),(8616,7160),(8617,7161),(8618,7162),(8619,7163),(8620,7165),(8621,7166),(8622,7168),(8623,7169),(8624,7171),(8625,7172),(8626,7173),(8628,7175),(8629,7178),(8630,7179),(8631,7180),(8632,7181),(8633,7182),(8634,7183),(8635,7184),(8636,7185),(8637,7186),(8638,7187),(8639,7188),(8640,7189),(8641,7190),(8642,7191),(8643,7192),(8644,7193),(8645,7195),(8646,7196),(8647,7197),(8648,7198),(8649,7200),(8650,7201),(8651,7202),(8652,7203),(8654,7205),(8655,7206),(8656,7207),(8657,7208),(8658,7211),(8659,7212),(8660,7213),(8661,7214),(8662,7216),(8663,7217),(8664,7218),(8665,7219),(8666,7220),(8667,7221),(8668,7222),(8669,7223),(8670,7224),(8671,7225),(8672,7226),(8673,7227),(8674,7228),(8675,7230),(8676,7232),(8677,7233),(8678,7234),(8679,7235),(8680,7236),(8681,7237),(8682,7238),(8683,7239),(8684,7240),(8685,7242),(8686,7243),(8687,7245),(8688,7246),(8689,7248),(8690,7249),(8691,7250),(8692,7251),(8693,7253),(8694,7254),(8695,7255),(8696,7256),(8697,7257),(8698,7258),(8699,7259),(8700,7260),(8701,7261),(8702,7263),(8703,7264),(8704,7265),(8705,7266),(8706,7267),(8707,7268),(8708,7269),(8709,7270),(8710,7271),(8711,7272),(8712,7273),(8713,7274),(8714,7275),(8715,7276),(8716,7277),(8717,7278),(8718,7279),(8719,7280),(8720,7281),(8721,7282),(8722,7283),(8723,7284),(8724,7285),(8725,7286),(8726,7287),(8727,7288),(8728,7289),(8729,7290),(8730,7291),(8731,7292),(8732,7294),(8733,7295),(8734,7296),(8735,7297),(8736,7298),(8737,7300),(8738,7301),(8739,7302),(8740,7303),(8741,7304),(8742,7306),(8743,7307),(8744,7308),(8745,7309),(8746,7311),(8747,7312),(8748,7314),(8749,7315),(8750,7316),(8751,7317),(8752,7319),(8753,7321),(8754,7322),(8755,7324),(8756,7325),(8757,7327),(8758,7328),(8759,7329),(8760,7330),(8761,7332),(8762,7333),(8763,7334),(8764,7336),(8765,7337),(8766,7338),(8767,7339),(8768,7341),(8769,7342),(8770,7343),(8771,7345),(8772,7346),(8773,7347),(8774,7348),(8775,7350),(8776,7351),(8777,7352),(8778,7354),(8779,7355),(8780,7356),(8781,7357),(8782,7359),(8783,7360),(8784,7361),(8785,7363),(8786,7364),(8787,7365),(8788,7366),(8789,7368),(8790,7369),(8791,7370),(8792,7372),(8793,7373),(8794,7374),(8795,7375),(8796,7377),(8797,7378),(8798,7379),(8799,7381),(8800,7382),(8801,7383),(8802,7384),(8803,7386),(8804,7387),(8805,7388),(8806,7390),(8807,7391),(8808,7392),(8809,7393),(8810,7395),(8811,7396),(8812,7397),(8813,7399),(8814,7400),(8815,7402),(8816,7403),(8817,7404),(8818,7405),(8819,7407),(8820,7408),(8821,7409),(8822,7410),(8823,7411),(8824,7412),(8825,7413),(8826,7415),(8827,7416),(8828,7418),(8829,7419),(8830,7420),(8831,7421),(8832,7422),(8833,7423),(8834,7424),(8835,7425),(8836,7426),(8837,7427),(8838,7428),(8839,7429),(8840,7430),(8841,7431),(8842,7432),(8843,7433),(8844,7434),(8845,7435),(8846,7436),(8847,7437),(8848,7439),(8849,7440),(8850,7441),(8851,7442),(8852,7443),(8853,7444),(8854,7445),(8855,7446),(8856,7447),(8858,7449),(8859,7450),(8860,7452),(8861,7453),(8862,7455),(8863,7456),(8864,7459),(8865,7460),(8866,7461),(8867,7462),(8868,7463),(8869,7464),(8870,7465),(8871,7466),(8872,7467),(8873,7468),(8874,7470),(8875,7471),(8876,7472),(8877,7473),(8878,7474),(8879,7475),(8880,7476),(8881,7477),(8882,7479),(8883,7480),(8884,7481),(8885,7482),(8886,7483),(8887,7484),(8888,7485),(8889,7486),(8890,7488),(8891,7489),(8892,7490),(8893,7491),(8894,7492),(8895,7493),(8896,7495),(8897,7496),(8898,7497),(8899,7498),(8900,7499),(8901,7500),(8902,7501),(8903,7502),(8904,7503),(8905,7504),(8906,7505),(8907,7506),(8908,7507),(8909,7508),(8910,7510),(8911,7511),(8912,7512),(8913,7513),(8914,7514),(8915,7515),(8916,7516),(8917,7517),(8918,7518),(8919,7519),(8920,7520),(8921,7522),(8922,7523),(8923,7524),(8924,7525),(8925,7526),(8926,7527),(8927,7528),(8928,7529),(8929,7530),(8930,7531),(8931,7533),(8932,7534),(8933,7535),(8934,7537),(8935,7538),(8936,7540),(8937,7541),(8938,7542),(8939,7544),(8940,7545),(8941,7546),(8942,7547),(8943,7548),(8944,7549),(8945,7550),(8946,7551),(8947,7552),(8948,7553),(8949,7554),(8950,7555),(8951,7556),(8952,7557),(8953,7558),(8954,7559),(8955,7561),(8956,7562),(8957,7563),(8958,7564),(8959,7565),(8960,7566),(8961,7568),(8962,7569),(8963,7570),(8964,7571),(8965,7572),(8966,7573),(8967,7574),(8968,7575),(8969,7576),(8970,7578),(8971,7579),(8972,7580),(8973,7581),(8974,7582),(8975,7583),(8976,7584),(8977,7585),(8978,7586),(8979,7587),(8980,7588),(8981,7589),(8982,7590),(8983,7591),(8984,7592),(8985,7593),(8986,7594),(8987,7595),(8988,7596),(8989,7597),(8990,7598),(8991,7599),(8992,7600),(8993,7601),(8994,7602),(8995,7603),(8996,7604),(8997,7605),(8998,7606),(8999,7607),(9000,7608),(9001,7609),(9002,7610),(9003,7611),(9004,7612),(9005,7613),(9006,7614),(9007,7615),(9008,7616),(9009,7617),(9010,7618),(9011,7619),(9012,7621),(9013,7622),(9014,7623),(9015,7624),(9016,7625),(9017,7626),(9018,7628),(9019,7629),(9020,7630),(9021,7631),(9022,7632),(9023,7633),(9024,7634),(9025,7635),(9026,7636),(9027,7637),(9028,7639),(9029,7640),(9030,7641),(9031,7642),(9032,7643),(9033,7645),(9034,7647),(9035,7648),(9036,7649),(9037,7650),(9038,7651),(9039,7652),(9040,7654),(9041,7655),(9042,7656),(9043,7657),(9044,7658),(9045,7659),(9046,7660),(9047,7661),(9048,7662),(9049,7663),(9050,7664),(9051,7665),(9052,7666),(9053,7667),(9054,7668),(9055,7669),(9056,7670),(9057,7671),(9058,7672),(9059,7673),(9060,7674),(9061,7675),(9062,7676),(9063,7677),(9064,7678),(9065,7679),(9066,7680),(9067,7681),(9068,7682),(9069,7683),(9070,7684),(9071,7685),(9072,7686),(9073,7687),(9074,7688),(9075,7689),(9076,7690),(9077,7691),(9078,7692),(9079,7693),(9080,7694),(9081,7695),(9082,7696),(9083,7697),(9084,7698),(9085,7699),(9086,7700),(9087,7701),(9088,7702),(9089,7703),(9090,7704),(9091,7705),(9092,7706),(9093,7707),(9095,7709),(9096,7710),(9098,7715),(9099,7716),(9100,7717),(9101,7718),(9102,7719),(9104,7721),(9105,7723),(9107,7726),(9108,7727),(9109,7728),(9111,7729),(9112,7730),(9113,7731),(9114,7732),(9117,7733),(9118,7734),(9119,7735),(9121,7736),(9123,7737),(9124,7738),(9125,7739),(9126,7740),(9129,7741),(9130,7743),(9132,7746),(9133,7748),(9135,7751),(9136,7752),(9137,7753),(9138,7754),(9139,7755),(9142,7756),(9143,7757),(9145,7761),(9146,7762),(9147,7763),(9150,7764),(9151,7765),(9152,7766),(9153,7767),(9156,7769),(9158,7771),(9159,7773),(9160,7774),(9161,7775),(9162,7776),(9163,7777),(9164,7778),(9165,7779),(9166,7780),(9167,7781),(9168,7782),(9169,7784),(9171,7789),(9172,7790),(9173,7791),(9174,7792),(9175,7793),(9176,7794),(9177,7795),(9178,7796),(9179,7797),(9180,7798),(9181,7799),(9182,7800),(9183,7801),(9184,7802),(9185,7803),(9186,7804),(9187,7805),(9188,7806),(9189,7807),(9190,7808),(9191,7809),(9192,7810),(9193,7811),(9194,7812),(9195,7813),(9196,7814),(9197,7815),(9198,7816),(9199,7817),(9200,7818),(9201,7819),(9202,7820),(9203,7821),(9204,7822),(9205,7823),(9206,7824),(9207,7825),(9208,7826),(9209,7827),(9210,7829),(9211,7830),(9212,7831),(9213,7832),(9214,7833),(9215,7834),(9216,7835),(9217,7837),(9219,7838),(9221,7839),(9224,7840),(9227,7841),(9231,7842),(9233,7843),(9235,7844),(9237,7846),(9238,7847),(9241,7848),(9242,7849),(9243,7850),(9244,7851),(9245,7852),(9246,7853),(9247,7855),(9249,7856),(9251,7857),(9253,7858),(9255,7859),(9257,7860),(9259,7861),(9261,7862),(9263,7863),(9264,7864),(9265,7865),(9266,7867),(9267,7868),(9268,7870),(9269,7871),(9270,7873),(9272,7874),(9274,7875),(9276,7876),(9278,7877),(9280,7878),(9282,7879),(9284,7880),(9286,7881),(9288,7882),(9290,7883),(9292,7884),(9294,7885),(9296,7886),(9298,7887),(9300,7888),(9302,7889),(9304,7890),(9306,7891),(9308,7892),(9309,7893),(9310,7895),(9312,7896),(9314,7897),(9316,7898),(9317,7899),(9318,7901),(9319,7902),(9320,7903),(9322,7904),(9323,7906),(9325,7907),(9327,7908),(9329,7909),(9331,7910),(9333,7911),(9335,7912),(9336,7913),(9337,7915),(9339,7916),(9341,7917),(9343,7918),(9345,7921),(9347,7922),(9348,7923),(9349,7924),(9350,7925),(9351,7926),(9352,7927),(9353,7928),(9354,7929),(9355,7930),(9356,7931),(9357,7932),(9358,7933),(9359,7934),(9360,7936),(9361,7937),(9362,7938),(9363,7939),(9364,7940),(9365,7941),(9366,7942),(9367,7943),(9368,7944),(9369,7945),(9371,7946),(9372,7948),(9373,7949),(9374,7952),(9375,7953),(9376,7954),(9377,7955),(9378,7956),(9379,7957),(9380,7958),(9381,7959),(9382,7960),(9383,7961),(9384,7962),(9385,7963),(9386,7964),(9387,7965),(9388,7966),(9389,7967),(9390,7968),(9391,7969),(9392,7970),(9393,7971),(9394,7972),(9395,7973),(9396,7974),(9397,7975),(9398,7976),(9399,7977),(9400,7978),(9401,7979),(9402,7980),(9403,7981),(9404,7982),(9405,7983),(9410,7984),(9411,7985),(9412,7986),(9413,7987),(9414,7988),(9415,7989),(9416,7990),(9417,7991),(9418,7992),(9419,7993),(9420,7994),(9421,7995),(9422,7996),(9423,7997),(9424,7998),(9425,7999),(9426,8000),(9427,8001),(9428,8002),(9429,8003),(9430,8004),(9431,8005),(9432,8006),(9433,8007),(9434,8008),(9435,8009),(9436,8010),(9437,8011),(9438,8012),(9439,8013),(9440,8014),(9441,8015),(9442,8016),(9443,8017),(9444,8018),(9445,8019),(9446,8020),(9447,8021),(9448,8022),(9449,8023),(9450,8024),(9451,8025),(9452,8026),(9453,8027),(9454,8028),(9455,8029),(9456,8030),(9457,8031),(9458,8032),(9459,8033),(9460,8034),(9461,8035),(9462,8036),(9463,8037),(9464,8038),(9465,8039),(9466,8040),(9467,8041),(9468,8042),(9469,8043),(9470,8044),(9471,8045),(9472,8046),(9473,8047),(9474,8048),(9475,8049),(9476,8050),(9477,8051),(9478,8052),(9479,8053),(9480,8054),(9481,8055),(9482,8056),(9483,8057),(9484,8058),(9485,8059),(9486,8060),(9487,8061),(9488,8062),(9489,8063),(9490,8064),(9491,8065),(9492,8066),(9493,8067),(9494,8068),(9495,8069),(9496,8070),(9497,8071),(9498,8072),(9499,8073),(9500,8074),(9501,8075),(9502,8076),(9503,8077),(9504,8078),(9505,8079),(9506,8080),(9507,8081),(9508,8082),(9509,8083),(9510,8084),(9511,8085),(9512,8086),(9513,8087),(9514,8088),(9515,8089),(9516,8090),(9517,8091),(9518,8092),(9519,8093),(9520,8094),(9521,8095),(9522,8096),(9523,8097),(9524,8098),(9525,8099),(9526,8100),(9527,8101),(9528,8104),(9529,8105),(9530,8106),(9531,8107),(9532,8109),(9533,8110),(9534,8111),(9535,8112),(9536,8113),(9537,8114),(9538,8115),(9539,8116),(9540,8117),(9543,8118),(9544,8119),(9545,8120),(9546,8121),(9549,8122),(9550,8123),(9551,8124),(9552,8125),(9553,8126),(9554,8127),(9555,8128),(9556,8129),(9557,8130),(9558,8131),(9559,8132),(9560,8133),(9561,8134),(9562,8135),(9563,8136),(9564,8137),(9565,8138),(9566,8139),(9567,8140),(9568,8141),(9569,8142),(9570,8143),(9571,8145),(9572,8146),(9573,8147),(9574,8149),(9575,8150),(9576,8151),(9577,8153),(9579,8155),(9580,8156),(9581,8158),(9582,8159),(9583,8160),(9584,8161),(9585,8162),(9586,8163),(9587,8164),(9588,8165),(9589,8166),(9590,8168),(9591,8169),(9592,8170),(9593,8172),(9594,8173),(9595,8174),(9596,8175),(9597,8177),(9598,8178),(9600,8179),(9601,8180),(9602,8181),(9603,8182),(9604,8183),(9606,8184),(9607,8185),(9609,8187),(9610,8188),(9611,8189),(9612,8190),(9613,8191),(9614,8192),(9616,8193),(9618,8194),(9619,8195),(9620,8196),(9621,8198),(9622,8199),(9623,8200),(9624,8201),(9625,8203),(9626,8204),(9627,8205),(9628,8206),(9629,8207),(9630,8208),(9631,8209),(9632,8210),(9634,8213),(9635,8214),(9636,8216),(9637,8217),(9639,8220),(9640,8221),(9642,8224),(9643,8226),(9644,8229),(9645,8230),(9646,8231),(9647,8232),(9648,8233),(9649,8235),(9650,8239),(9651,8240),(9652,8241),(9653,8242),(9655,8243),(9656,8244),(9657,8245),(9658,8246),(9660,8247),(9661,8248),(9662,8249),(9663,8250),(9665,8251),(9669,8253),(9672,8254),(9675,8255),(9677,8260),(9678,8261),(9679,8262),(9680,8263),(9681,8264),(9682,8265),(9683,8267),(9684,8268),(9685,8269),(9687,8270),(9690,8271),(9691,8273),(9693,8275),(9694,8276),(9695,8277),(9697,8278),(9700,8279),(9701,8282),(9702,8283),(9703,8284),(9704,8285),(9705,8288),(9706,8289),(9707,8290),(9708,8291),(9709,8292),(9710,8293),(9711,8294),(9712,8295),(9713,8296),(9714,8297),(9715,8298),(9716,8299),(9717,8300),(9718,8301),(9719,8302),(9725,8304),(9726,8305),(9728,8307),(9729,8308),(9730,8309),(9731,8310),(9732,8311),(9733,8313),(9734,8314),(9735,8315),(9736,8316),(9737,8318),(9738,8319),(9739,8321),(9740,8322),(9741,8325),(9742,8326),(9743,8327),(9744,8328),(9745,8329),(9746,8330),(9747,8331),(9748,8332),(9749,8334),(9750,8337),(9751,8338),(9752,8339),(9753,8340),(9754,8341),(9755,8342),(9757,8344),(9758,8345),(9759,8347),(9760,8348),(9761,8349),(9762,8350),(9763,8351),(9764,8352),(9765,8353),(9766,8354),(9767,8355),(9768,8356),(9770,8357),(9773,8358),(9774,8360),(9775,8362),(9776,8363),(9777,8364),(9778,8365),(9780,8366),(9783,8367),(9784,8369),(9785,8371),(9786,8372),(9788,8374),(9789,8375),(9790,8376),(9792,8377),(9794,8379),(9795,8380),(9798,8381),(9799,8383),(9800,8384),(9803,8385),(9804,8386),(9807,8387),(9808,8388),(9810,8392),(9811,8393),(9812,8394),(9813,8395),(9814,8396),(9816,8397),(9817,8398),(9818,8400),(9819,8403),(9820,8404),(9821,8405),(9822,8406),(9823,8407),(9824,8408),(9825,8409),(9827,8410),(9830,8411),(9831,8413),(9832,8415),(9833,8416),(9834,8417),(9835,8418),(9837,8419),(9840,8420),(9841,8422),(9842,8424),(9843,8427),(9844,8428),(9845,8429),(9847,8430),(9848,8434),(9855,8435),(9859,8436),(9865,8437),(9870,8438),(9881,8439),(9889,8440),(9892,8441),(9898,8442),(9901,8443),(9907,8444),(9910,8445),(9914,8446),(9925,8447),(9927,8448),(9932,8449),(9934,8450),(9938,8451),(9945,8452),(9950,8453),(9956,8454),(9958,8455)]
if __name__ == '__main__':
    _run_main(main, 2)
