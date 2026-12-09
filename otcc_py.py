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
            if fmt[i + 1] == '%':
                out.append('%')
                i += 2
                continue
            j = i + 1
            flags = ''
            while j < n and fmt[j] in '-+ #0':
                flags += fmt[j]
                j += 1
            w = None
            if j < n and fmt[j] == '*':
                w = _int(args[ai]); ai += 1; j += 1
                if w < 0: flags += '-'; w = -w
            else:
                ws = j
                while j < n and '0' <= fmt[j] <= '9': j += 1
                if j > ws: w = _int(fmt[ws:j])
            pr = None
            if j < n and fmt[j] == '.':
                j += 1
                if j < n and fmt[j] == '*':
                    pr = _int(args[ai]); ai += 1; j += 1
                    if pr < 0: pr = None
                else:
                    ps = j
                    while j < n and '0' <= fmt[j] <= '9': j += 1
                    pr = _int(fmt[ps:j]) if j > ps else 0
            ls = j
            while j < n and fmt[j] in 'hlLzj': j += 1
            lm = fmt[ls:j]
            if j < n:
                c = fmt[j]
                if c in 'diuxXo':
                    val = _int(args[ai]); ai += 1
                    if lm == 'hh':
                        val &= 255
                        if c in 'di' and val >= 128: val -= 256
                    elif lm == 'h':
                        val &= 65535
                        if c in 'di' and val >= 32768: val -= 65536
                    elif lm == 'll' or lm == 'j':
                        val &= 18446744073709551615
                        if c in 'di' and val >= 9223372036854775808: val -= 18446744073709551616
                    else:
                        val &= 4294967295
                        if c in 'di' and val >= 2147483648: val -= 4294967296
                    sp = '%' + flags + (_str_t(w) if w is not None else '') + ('.' + _str_t(pr) if pr is not None else '') + ('d' if c == 'i' else c)
                    out.append(sp % val); i = j + 1; continue
                if c == 's':
                    s = _cstr(args[ai]); ai += 1
                    if pr is not None: s = s[:pr]
                    if w is not None and _len(s) < w: s = (s + ' ' * (w - _len(s))) if '-' in flags else (' ' * (w - _len(s)) + s)
                    out.append(s); i = j + 1; continue
                if c == 'c':
                    s = _chr(_int(args[ai]) & 255); ai += 1
                    if w is not None and _len(s) < w: s = (s + ' ' * (w - _len(s))) if '-' in flags else (' ' * (w - _len(s)) + s)
                    out.append(s); i = j + 1; continue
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
inc_stdint = 0
inc_inttypes = 0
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
    nb = _cast(_malloc(new_cap * 4, 382), _I32)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 384)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _cast(_malloc(new_cap, 393), 'B')
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 395)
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
    if_raw = _cast(_malloc(rcap * 4, 1745), _I32)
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
    if_exp_buf = _cast(_malloc(if_exp_cap * 4, 1796), _I32)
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
    _free(if_raw, 1817)
    _free(if_exp_buf, 1818)
    if_exp_buf = _cast(0, _I32)
    return v != 0

def pool_eq_cstr(a, b):
    i = 0
    while b[i] != 0:
        if pool[_i0 if (_i0 := a + i) >= 0 else _neg(pool, _i0)] != b[i] & 255:
            return 0
        i += 1
    return 1 if pool[_i0 if (_i0 := a + i) >= 0 else _neg(pool, _i0)] == 0 else 0

def add_td_cstr(nm, bt):
    noff = pool_len
    i = 0
    while nm[i] != 0:
        pool_push(nm[i] & 255)
        i += 1
    pool_push(0)
    add_td(id_off[_i0 if (_i0 := intern_existing(noff)) >= 0 else _neg(id_off, _i0)], bt, 0)

def load_stdint_h():
    global inc_stdint
    if inc_stdint:
        return
    inc_stdint = 1
    add_td_cstr(_str(b"int8_t"), 2)
    add_td_cstr(_str(b"int_least8_t"), 2)
    add_td_cstr(_str(b"uint8_t"), 3)
    add_td_cstr(_str(b"uint_least8_t"), 3)
    add_td_cstr(_str(b"int16_t"), 4)
    add_td_cstr(_str(b"int_least16_t"), 4)
    add_td_cstr(_str(b"uint16_t"), 5)
    add_td_cstr(_str(b"uint_least16_t"), 5)
    add_td_cstr(_str(b"int32_t"), 1)
    add_td_cstr(_str(b"int_least32_t"), 1)
    add_td_cstr(_str(b"uint32_t"), 6)
    add_td_cstr(_str(b"uint_least32_t"), 6)
    add_td_cstr(_str(b"int64_t"), 1064)
    add_td_cstr(_str(b"int_least64_t"), 1064)
    add_td_cstr(_str(b"int_fast64_t"), 1064)
    add_td_cstr(_str(b"intmax_t"), 1064)
    add_td_cstr(_str(b"uint64_t"), 2064)
    add_td_cstr(_str(b"uint_least64_t"), 2064)
    add_td_cstr(_str(b"uint_fast64_t"), 2064)
    add_td_cstr(_str(b"uintmax_t"), 2064)
    add_td_cstr(_str(b"int_fast8_t"), 1031)
    add_td_cstr(_str(b"int_fast16_t"), 1031)
    add_td_cstr(_str(b"uint_fast8_t"), 2030)
    add_td_cstr(_str(b"uint_fast16_t"), 2030)
    add_td_cstr(_str(b"int_fast32_t"), 1061)
    add_td_cstr(_str(b"uint_fast32_t"), 2060)
    def_mac_cstr(_str(b"INT8_MIN"), _str(b"(-128)"))
    def_mac_cstr(_str(b"INT8_MAX"), _str(b"127"))
    def_mac_cstr(_str(b"UINT8_MAX"), _str(b"255"))
    def_mac_cstr(_str(b"INT16_MIN"), _str(b"(-32768)"))
    def_mac_cstr(_str(b"INT16_MAX"), _str(b"32767"))
    def_mac_cstr(_str(b"UINT16_MAX"), _str(b"65535"))
    def_mac_cstr(_str(b"INT32_MIN"), _str(b"(-2147483647-1)"))
    def_mac_cstr(_str(b"INT32_MAX"), _str(b"2147483647"))
    def_mac_cstr(_str(b"UINT32_MAX"), _str(b"4294967295u"))
    def_mac_cstr(_str(b"INT64_MIN"), _str(b"(-9223372036854775807wb-1wb)"))
    def_mac_cstr(_str(b"INT64_MAX"), _str(b"9223372036854775807wb"))
    def_mac_cstr(_str(b"UINT64_MAX"), _str(b"18446744073709551615uwb"))
    def_mac_cstr(_str(b"INT_LEAST8_MIN"), _str(b"(-128)"))
    def_mac_cstr(_str(b"INT_LEAST8_MAX"), _str(b"127"))
    def_mac_cstr(_str(b"UINT_LEAST8_MAX"), _str(b"255"))
    def_mac_cstr(_str(b"INT_LEAST16_MIN"), _str(b"(-32768)"))
    def_mac_cstr(_str(b"INT_LEAST16_MAX"), _str(b"32767"))
    def_mac_cstr(_str(b"UINT_LEAST16_MAX"), _str(b"65535"))
    def_mac_cstr(_str(b"INT_LEAST32_MIN"), _str(b"(-2147483647-1)"))
    def_mac_cstr(_str(b"INT_LEAST32_MAX"), _str(b"2147483647"))
    def_mac_cstr(_str(b"UINT_LEAST32_MAX"), _str(b"4294967295u"))
    def_mac_cstr(_str(b"INT_LEAST64_MIN"), _str(b"(-9223372036854775807wb-1wb)"))
    def_mac_cstr(_str(b"INT_LEAST64_MAX"), _str(b"9223372036854775807wb"))
    def_mac_cstr(_str(b"UINT_LEAST64_MAX"), _str(b"18446744073709551615uwb"))
    def_mac_cstr(_str(b"INT_FAST8_MIN"), _str(b"(-1073741823-1)"))
    def_mac_cstr(_str(b"INT_FAST8_MAX"), _str(b"1073741823"))
    def_mac_cstr(_str(b"UINT_FAST8_MAX"), _str(b"1073741823u"))
    def_mac_cstr(_str(b"INT_FAST16_MIN"), _str(b"(-1073741823-1)"))
    def_mac_cstr(_str(b"INT_FAST16_MAX"), _str(b"1073741823"))
    def_mac_cstr(_str(b"UINT_FAST16_MAX"), _str(b"1073741823u"))
    def_mac_cstr(_str(b"INT_FAST32_MIN"), _str(b"(-1152921504606846975wb-1wb)"))
    def_mac_cstr(_str(b"INT_FAST32_MAX"), _str(b"1152921504606846975wb"))
    def_mac_cstr(_str(b"UINT_FAST32_MAX"), _str(b"1152921504606846975uwb"))
    def_mac_cstr(_str(b"INT_FAST64_MIN"), _str(b"(-9223372036854775807wb-1wb)"))
    def_mac_cstr(_str(b"INT_FAST64_MAX"), _str(b"9223372036854775807wb"))
    def_mac_cstr(_str(b"UINT_FAST64_MAX"), _str(b"18446744073709551615uwb"))
    def_mac_cstr(_str(b"INTMAX_MIN"), _str(b"(-9223372036854775807wb-1wb)"))
    def_mac_cstr(_str(b"INTMAX_MAX"), _str(b"9223372036854775807wb"))
    def_mac_cstr(_str(b"UINTMAX_MAX"), _str(b"18446744073709551615uwb"))
    def_mac_cstr(_str(b"SIZE_MAX"), _str(b"4294967295u"))

def def_pri_one(conv, suf, lenmod):
    noff = pool_len
    pool_push(80)
    pool_push(82)
    pool_push(73)
    pool_push(conv)
    i = 0
    while suf[i] != 0:
        pool_push(suf[i] & 255)
        i += 1
    pool_push(0)
    boff = pool_len
    pool_push(34)
    i = 0
    while lenmod[i] != 0:
        pool_push(lenmod[i] & 255)
        i += 1
    pool_push(conv)
    pool_push(34)
    blen = pool_len - boff
    pool_push(0)
    def_mac_text(noff, boff, blen)

def load_inttypes_h():
    global inc_inttypes
    load_stdint_h()
    if inc_inttypes:
        return
    inc_inttypes = 1
    convs = _str(b"diuxXo")
    ci = 0
    while convs[ci] != 0:
        c = convs[ci] & 255
        def_pri_one(c, _str(b"8"), _str(b"hh"))
        def_pri_one(c, _str(b"LEAST8"), _str(b"hh"))
        def_pri_one(c, _str(b"16"), _str(b"h"))
        def_pri_one(c, _str(b"LEAST16"), _str(b"h"))
        def_pri_one(c, _str(b"32"), _str(b""))
        def_pri_one(c, _str(b"LEAST32"), _str(b""))
        def_pri_one(c, _str(b"FAST8"), _str(b""))
        def_pri_one(c, _str(b"FAST16"), _str(b""))
        def_pri_one(c, _str(b"64"), _str(b"ll"))
        def_pri_one(c, _str(b"LEAST64"), _str(b"ll"))
        def_pri_one(c, _str(b"FAST32"), _str(b"ll"))
        def_pri_one(c, _str(b"FAST64"), _str(b"ll"))
        def_pri_one(c, _str(b"MAX"), _str(b"ll"))
        ci += 1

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
                fname = _cast(_malloc(256, 2080), 'B')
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
                pbuf = _cast(_malloc(512, 2117), 'B')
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
                _free(pbuf, 2148)
                _free(fname, 2149)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _cast(_malloc(hcap * 4, 2158), _I32)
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
                _free(hbuf, 2184)
                return
            elif 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 60 else 0:
                src_pos += 1
                hstart = pool_len
                while 1 if (1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 62 else 0) and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] != 10 else 0:
                    pool_push(src[src_pos if src_pos >= 0 else _neg(src, src_pos)])
                    src_pos += 1
                pool_push(0)
                if 1 if src_pos < src_len and src[src_pos if src_pos >= 0 else _neg(src, src_pos)] == 62 else 0:
                    src_pos += 1
                pp_skip_line()
                if pool_eq_cstr(hstart, _str(b"stdint.h")):
                    load_stdint_h()
                elif pool_eq_cstr(hstart, _str(b"inttypes.h")):
                    load_inttypes_h()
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
            v_v_ovf = 0
            if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia6 := src_pos + 1), pool[_i0 if (_i0 := _ia6) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia6) >= 0 else _neg(src, _i0)])[-1] == 120 or ((_ia7 := src_pos + 1), pool[_i0 if (_i0 := _ia7) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia7) >= 0 else _neg(src, _i0)])[-1] == 88 else 0) else 0:
                pool_push(48)
                pool_push(120)
                src_pos += 2
                while 1 if src_pos < src_len and is_hex(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) else 0:
                    pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    if v < 134217728:
                        v = v * 16 + hex_val(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    else:
                        v_v_ovf = 1
                    src_pos += 1
            elif 1 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and ((_ia8 := src_pos + 1), pool[_i0 if (_i0 := _ia8) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia8) >= 0 else _neg(src, _i0)])[-1] >= 48 else 0) and ((_ia9 := src_pos + 1), pool[_i0 if (_i0 := _ia9) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := _ia9) >= 0 else _neg(src, _i0)])[-1] <= 55 else 0:
                pool_push(48)
                pool_push(111)
                src_pos += 1
                while 1 if (1 if src_pos < src_len and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) >= 48 else 0) and (pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) <= 55 else 0:
                    pool_push(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)])
                    if v < 268435456:
                        v = v * 8 + ((pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) - 48)
                    else:
                        v_v_ovf = 1
                    src_pos += 1
            else:
                while src_pos < src_len:
                    dc = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                    if ch_cls[dc & 255] != 2:
                        break
                    pool_push(dc)
                    if v < 214748364:
                        v = v * 10 + (dc - 48)
                    else:
                        v_v_ovf = 1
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
                if v_v_ovf:
                    bw = 64
                else:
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
                if 1 if (1 if src_pos < src_len and ch_cls[(pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]) & 255] == 3 else 0) and in_sp < 32 else 0:
                    sp0 = src_pos
                    st0 = pool_len
                    h0 = 0
                    while src_pos < src_len:
                        mch = pool[_i0 if (_i0 := src_pos) >= 0 else _neg(pool, _i0)] if cur_in_pool else src[_i0 if (_i0 := src_pos) >= 0 else _neg(src, _i0)]
                        if ch_cls[mch & 255] < 2:
                            break
                        pool_push(mch)
                        h0 = h0 * 31 + mch & 4095
                        src_pos += 1
                    ml0 = pool_len - st0
                    pool_push(0)
                    ii = id_hhead[h0 if h0 >= 0 else _neg(id_hhead, h0)]
                    mfound = -1
                    while ii >= 0:
                        if 1 if (1 if id_len[ii if ii >= 0 else _neg(id_len, ii)] == ml0 and pool[_i0 if (_i0 := id_off[ii if ii >= 0 else _neg(id_off, ii)]) >= 0 else _neg(pool, _i0)] == pool[st0 if st0 >= 0 else _neg(pool, st0)] else 0) and pool_eq(id_off[ii if ii >= 0 else _neg(id_off, ii)], st0) else 0:
                            midx = id_mac[ii if ii >= 0 else _neg(id_mac, ii)]
                            if 1 if (1 if midx >= 0 and mac_def[midx if midx >= 0 else _neg(mac_def, midx)] else 0) and (0 if mac_busy[midx if midx >= 0 else _neg(mac_busy, midx)] else 1) else 0:
                                bp = mac_body[midx if midx >= 0 else _neg(mac_body, midx)]
                                be = bp + mac_blen[midx if midx >= 0 else _neg(mac_blen, midx)]
                                while 1 if bp < be and (1 if pool[bp if bp >= 0 else _neg(pool, bp)] == 32 or pool[bp if bp >= 0 else _neg(pool, bp)] == 9 else 0) else 0:
                                    bp += 1
                                if 1 if bp < be and pool[bp if bp >= 0 else _neg(pool, bp)] == 34 else 0:
                                    mfound = midx
                                    break
                            break
                        ii = id_hnext[ii if ii >= 0 else _neg(id_hnext, ii)]
                    pool_len = st0
                    if mfound >= 0:
                        in_is_pool[in_sp if in_sp >= 0 else _neg(in_is_pool, in_sp)] = cur_in_pool
                        in_pos[in_sp if in_sp >= 0 else _neg(in_pos, in_sp)] = src_pos
                        in_end[in_sp if in_sp >= 0 else _neg(in_end, in_sp)] = src_len
                        in_mac[in_sp if in_sp >= 0 else _neg(in_mac, in_sp)] = cur_mac
                        in_sp += 1
                        mac_busy[mfound if mfound >= 0 else _neg(mac_busy, mfound)] = 1
                        cur_in_pool = 1
                        src_pos = mac_body[mfound if mfound >= 0 else _neg(mac_body, mfound)]
                        src_len = src_pos + mac_blen[mfound if mfound >= 0 else _neg(mac_blen, mfound)]
                        cur_mac = mfound
                        while 1 if src_pos < src_len and (1 if pool[src_pos if src_pos >= 0 else _neg(pool, src_pos)] == 32 or pool[src_pos if src_pos >= 0 else _neg(pool, src_pos)] == 9 else 0) else 0:
                            src_pos += 1
                        src_pos += 1
                        continue
                    src_pos = sp0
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
            _L4_midx = id_mac[id if id >= 0 else _neg(id_mac, id)]
            if 1 if (1 if _L4_midx >= 0 and mac_def[_L4_midx if _L4_midx >= 0 else _neg(mac_def, _L4_midx)] else 0) and (0 if mac_busy[_L4_midx if _L4_midx >= 0 else _neg(mac_busy, _L4_midx)] else 1) else 0:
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
                mac_busy[_L4_midx if _L4_midx >= 0 else _neg(mac_busy, _L4_midx)] = 1
                cur_in_pool = 1
                src_pos = mac_body[_L4_midx if _L4_midx >= 0 else _neg(mac_body, _L4_midx)]
                src_len = mac_body[_L4_midx if _L4_midx >= 0 else _neg(mac_body, _L4_midx)] + mac_blen[_L4_midx if _L4_midx >= 0 else _neg(mac_blen, _L4_midx)]
                cur_mac = _L4_midx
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
    name
    bt
    pk
    arr_n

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
    floc = _cast(_malloc(floc_cap * 4, 4087), _I32)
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
    _free(floc, 4232)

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
    nm = _cast(_malloc(cap * 4, 4285), _I32)
    hnext = _cast(_malloc(cap * 4, 4286), _I32)
    nn_seen = _cast(_malloc(cap * 4, 4287), _I32)
    cok = _cast(_malloc(cap * 4, 4288), _I32)
    ssa_seen = _cast(_malloc(cap * 4, 4289), _I32)
    wcnt = _cast(_malloc(cap * 4, 4290), _I32)
    wpos = _cast(_malloc(cap * 4, 4291), _I32)
    wstmt = _cast(_malloc(cap * 4, 4292), _I32)
    fpos = _cast(_malloc(cap * 4, 4293), _I32)
    bad = _cast(_malloc(cap * 4, 4294), _I32)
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
    _free(nm, 4497)
    _free(hnext, 4497)
    _free(nn_seen, 4497)
    _free(cok, 4497)
    _free(ssa_seen, 4498)
    _free(wcnt, 4498)
    _free(wpos, 4498)
    _free(wstmt, 4498)
    _free(fpos, 4498)
    _free(bad, 4498)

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
    global src_pos, src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, has_float, has_fp, inl_sp, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_dim, sub_pta, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, n_eu_calls, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, cg_from, cg_to, n_cg, cg_cap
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
        if 1 if (1 if tok == 40 and inc_stdint else 0) and (1 if pool[name if name >= 0 else _neg(pool, name)] == 73 or pool[name if name >= 0 else _neg(pool, name)] == 85 else 0) else 0:
            c_bt = 0
            if 1 if (1 if pool_eq_cstr(name, _str(b"INT8_C")) or pool_eq_cstr(name, _str(b"INT16_C")) else 0) or pool_eq_cstr(name, _str(b"INT32_C")) else 0:
                c_bt = 1
            elif 1 if pool_eq_cstr(name, _str(b"INT64_C")) or pool_eq_cstr(name, _str(b"INTMAX_C")) else 0:
                c_bt = 1064
            elif 1 if (1 if pool_eq_cstr(name, _str(b"UINT8_C")) or pool_eq_cstr(name, _str(b"UINT16_C")) else 0) or pool_eq_cstr(name, _str(b"UINT32_C")) else 0:
                c_bt = 6
            elif 1 if pool_eq_cstr(name, _str(b"UINT64_C")) or pool_eq_cstr(name, _str(b"UINTMAX_C")) else 0:
                c_bt = 2064
            if c_bt != 0:
                next_tok()
                s = 0
                neg_lit = 0
                if tok == 45:
                    sv_pos = src_pos
                    sv_line = src_line
                    sv_tk = tok
                    sv_ft = cur_tok_pos()
                    next_tok()
                    if tok == 1:
                        neg_lit = 1
                    else:
                        if 1 if inl_sp > 0 or ft_mode else 0:
                            tok_restore(sv_ft)
                        else:
                            src_pos = sv_pos
                            src_line = sv_line
                            tok = sv_tk
                if tok == 1:
                    s = epos
                    if neg_lit:
                        ech(45)
                    if tok_num_str >= 0:
                        epool(tok_num_str)
                    else:
                        e_int(tok_num)
                    eend()
                    next_tok()
                    expect(41)
                    expr_prec = 12 if neg_lit else 100
                    if 1 if bt_is_uns(c_bt) and neg_lit else 0:
                        s = e_conv_to(s, expr_prec, 1064, 0, 0, 0, 0, c_bt)
                else:
                    arg = parse_assign()
                    aprec = expr_prec
                    abt = expr_bt
                    adir = expr_dirty
                    ahr = expr_has_rng
                    alo = expr_lo
                    ahi = expr_hi
                    expect(41)
                    s = e_conv_to(arg, aprec, abt, adir, ahr, alo, ahi, c_bt)
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                expr_bt = c_bt
                expr_sz = bt_size(c_bt)
                expr_dirty = 0
                expr_dmul = 0
                expr_is_const = 0
                expr_cval = 0
                set_expr_bt_rng(c_bt)
                expr_nonneg = bt_is_uns(c_bt)
                expr_is_var = 0
                return s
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
                _L49_s = epos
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
                return _L49_s
            inl_fi = find_fn(name)
            if 1 if (1 if (1 if (1 if (1 if (1 if (0 if opt_no_inline else 1) and (0 if in_sizeof else 1) else 0) and inl_fi >= 0 else 0) and fn_is_inl[inl_fi if inl_fi >= 0 else _neg(fn_is_inl, inl_fi)] else 0) and (0 if fn_inl_busy[inl_fi if inl_fi >= 0 else _neg(fn_inl_busy, inl_fi)] else 1) else 0) and nargs == fn_inl_np[inl_fi if inl_fi >= 0 else _neg(fn_inl_np, inl_fi)] else 0) and inl_sp < 16 else 0:
                pbase = fn_inl_pbase[inl_fi if inl_fi >= 0 else _neg(fn_inl_pbase, inl_fi)]
                ipos = fn_inl_pos[inl_fi if inl_fi >= 0 else _neg(fn_inl_pos, inl_fi)]
                iend = fn_inl_end[inl_fi if inl_fi >= 0 else _neg(fn_inl_end, inl_fi)]
                sbase = sub_len
                bind_names = _cast(_malloc(32 * 4, 5180), _I32)
                bind_exprs = _cast(_malloc(32 * 4, 5181), _I32)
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
                    _L50_aprec = ca_prec[_i0 if (_i0 := abase + k) >= 0 else _neg(ca_prec, _i0)]
                    if need_pconv:
                        we = epos
                        e_wrap_bt(ae, _L50_aprec, pb)
                        eend()
                        ae = we
                        _L50_aprec = expr_prec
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
                        sub_prec[sub_len if sub_len >= 0 else _neg(sub_prec, sub_len)] = _L50_aprec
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
                        _L51_tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        bind_names[nbind] = _L51_tname
                        bind_exprs[nbind] = ae
                        nbind += 1
                        sub_ebuf[sub_len if sub_len >= 0 else _neg(sub_ebuf, sub_len)] = _L51_tname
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
                _L52_sv_line = src_line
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
                src_line = _L52_sv_line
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
                _free(bind_names, 5337)
                _free(bind_exprs, 5337)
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
            _L53_s = epos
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
            return _L53_s
        if 1 if tok == 28 or tok == 29 else 0:
            _L54_is_inc = tok == 28
            eu_note_mod(name)
            next_tok()
            vpk = is_sym_ptr(name)
            vdim = get_sym_dim(name)
            vpta = get_sym_pta(name)
            vbt = get_sym_bt(name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            do_t = 1 if (1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) and (0 if bt_is_fp(vbt) else 1) else 0) else 0
            _L55_cur = -1
            _L56_ip = vpk
            _L57_idim = vdim
            _L58_ipta = vpta
            _L59_ibt = 1 if vpk else vbt
            _L60_isz = 8 if vpk else bt_size(vbt)
            _L61_iprec = 8 if vu else 100
            _L62_inn = vu
            _L63_ihr = 0
            _L64_ilo = 0
            _L65_ihi = 0
            if is_loc_esc(name):
                na = epos
                e_py_ident(name)
                eend()
                _L55_cur = e_mem_inc(na, -1, vbt, _L54_is_inc, 0)
                _L56_ip = expr_is_ptr
                _L57_idim = expr_dim
                _L58_ipta = expr_pta
                _L59_ibt = expr_bt
                _L60_isz = expr_sz
                _L61_iprec = expr_prec
                _L62_inn = expr_nonneg
                _L63_ihr = expr_has_rng
                _L64_ilo = expr_lo
                _L65_ihi = expr_hi
            else:
                _L66_s = epos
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
                    if 0 if _L54_is_inc else 1:
                        ech(45)
                    e_int(vst)
                    ech(41)
                    e_s6(41, 41, 91, 48, 93, 0)
                elif bt_is_fp(vbt):
                    _L67_pid_n = ((inl_uid := inl_uid + 1) - 1)
                    ech(40)
                    ech(40)
                    ech(95)
                    ech(105)
                    e_int(_L67_pid_n)
                    e_s4(32, 58, 61, 32)
                    e_py_ident(name)
                    e_s4(41, 44, 32, 40)
                    e_py_ident(name)
                    e_s4(32, 58, 61, 32)
                    e_py_ident(name)
                    if _L54_is_inc:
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
                    if _L54_is_inc:
                        e_s4(32, 43, 32, 49)
                    else:
                        e_s4(32, 45, 32, 49)
                    e_s4(41, 32, 38, 32)
                    e_mask(vn)
                    ech(41)
                    if _L54_is_inc:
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
                    if _L54_is_inc:
                        e_s4(32, 43, 32, 49)
                    else:
                        e_s4(32, 45, 32, 49)
                    if vn != 32:
                        ech(44)
                        ech(32)
                        e_int(vn)
                    ech(41)
                    ech(41)
                    if _L54_is_inc:
                        e_s6(32, 45, 32, 49, 41, 0)
                    else:
                        e_s6(32, 43, 32, 49, 41, 0)
                else:
                    ech(40)
                    ech(40)
                    e_py_ident(name)
                    e_s4(32, 58, 61, 32)
                    e_py_ident(name)
                    if _L54_is_inc:
                        e_s6(32, 43, 32, 49, 41, 32)
                    else:
                        e_s6(32, 45, 32, 49, 41, 32)
                    if _L54_is_inc:
                        e_s4(45, 32, 49, 41)
                    else:
                        e_s4(43, 32, 49, 41)
                eend()
                _L55_cur = _L66_s
                if 1 if vpk == 0 and bt_has_safe_rng(vbt) else 0:
                    _L63_ihr = 1
                    _L64_ilo = bt_rng_lo(vbt)
                    _L65_ihi = bt_rng_hi(vbt)
            while tok == 91:
                next_tok()
                _L68_idx = parse_expr()
                _L68_idx = e_mat_cur(_L68_idx)
                _L69_idx_p = expr_is_ptr
                _L70_idx_dim = expr_dim
                _L71_idx_pta = expr_pta
                _L72_idx_nn = expr_nonneg
                _L73_idx_prec = expr_prec
                expect(93)
                _L74_base = _L55_cur
                _L75_base_p = _L56_ip
                _L76_base_prec = _L61_iprec
                _L77_bdim = _L57_idim
                _L78_bpta = _L58_ipta
                _L79_sub = _L68_idx
                _L80_ix_prec = _L73_idx_prec
                _L81_ix_nn = _L72_idx_nn
                if 1 if _L56_ip == 0 and _L69_idx_p != 0 else 0:
                    _L74_base = _L68_idx
                    _L75_base_p = _L69_idx_p
                    _L76_base_prec = _L73_idx_prec
                    _L77_bdim = _L70_idx_dim
                    _L78_bpta = _L71_idx_pta
                    _L79_sub = _L55_cur
                    _L80_ix_prec = _L61_iprec
                    _L81_ix_nn = _L62_inn
                if 1 if _L77_bdim > 0 and (1 if _L78_bpta != 0 or dim_next[_L77_bdim if _L77_bdim >= 0 else _neg(dim_next, _L77_bdim)] > 0 else 0) else 0:
                    _L82_st = ptr_elem_stride(_L77_bdim, _L78_bpta)
                    _L83_nxt = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(_L74_base)
                    ech(44)
                    ech(32)
                    e_mul_stride(_L79_sub, _L80_ix_prec, _L82_st)
                    ech(41)
                    eend()
                    _L55_cur = _L83_nxt
                    _L56_ip = _L75_base_p
                    _L57_idim = _L77_bdim if _L78_bpta else dim_next[_L77_bdim if _L77_bdim >= 0 else _neg(dim_next, _L77_bdim)]
                    _L58_ipta = 0
                    _L59_ibt = 1
                    _L60_isz = dim_total(_L57_idim) * bt_size(_L75_base_p)
                    _L61_iprec = 100
                    _L63_ihr = 0
                    _L64_ilo = 0
                    _L65_ihi = 0
                    _L62_inn = 0
                    continue
                if 1 if tok == 28 or tok == 29 else 0:
                    is_inc2 = tok == 28
                    next_tok()
                    _L84_ebt = _L75_base_p if (1 if _L75_base_p != 0 and _L75_base_p != 7 else 0) else 1
                    return e_mem_inc(_L74_base, _L79_sub, _L84_ebt, is_inc2, 0)
                _L85_elem_bt = bt_promote(_L75_base_p) if (1 if _L75_base_p > 0 and _L75_base_p != 7 else 0) else 1
                _L86_nxt = epos
                if 1 if _L85_elem_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                    e_s4(95, 102, 51, 50)
                    ech(40)
                if 1 if (0 if opt_no_asan else 1) and (0 if _L81_ix_nn else 1) else 0:
                    e_s4(95, 114, 100, 40)
                    ecopy(_L74_base)
                    ech(44)
                    ech(32)
                    ecopy(_L79_sub)
                    ech(41)
                else:
                    ecopy_p(_L74_base, _L76_base_prec, 100)
                    ech(91)
                    ecopy(_L79_sub)
                    ech(93)
                if 1 if _L85_elem_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                    ech(41)
                eend()
                _L55_cur = _L86_nxt
                _L61_iprec = 100
                _L60_isz = bt_size(_L75_base_p) if (1 if _L75_base_p > 0 and _L75_base_p != 7 else 0) else 4
                _L59_ibt = _L85_elem_bt
                if 1 if (1 if _L75_base_p > 0 and _L75_base_p != 7 else 0) and bt_has_safe_rng(_L75_base_p) else 0:
                    _L63_ihr = 1
                    _L64_ilo = bt_rng_lo(_L75_base_p)
                    _L65_ihi = bt_rng_hi(_L75_base_p)
                else:
                    _L63_ihr = 0
                    _L64_ilo = 0
                    _L65_ihi = 0
                _L62_inn = 1 if (1 if (1 if _L75_base_p > 0 and _L75_base_p != 7 else 0) and bt_is_uns(_L75_base_p) else 0) else 0
                _L56_ip = 0
                _L57_idim = 0
                _L58_ipta = 0
            expr_is_ptr = _L56_ip
            expr_dim = _L57_idim
            expr_pta = _L58_ipta
            expr_bt = _L59_ibt
            expr_sz = _L60_isz
            expr_prec = _L61_iprec
            expr_nonneg = _L62_inn
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            expr_has_rng = _L63_ihr
            expr_lo = _L64_ilo
            expr_hi = _L65_ihi
            expr_is_var = 0
            return _L55_cur
        if tok == 91:
            apk = is_sym_ptr(name)
            aparr = is_sym_parr(name)
            adim = get_sym_dim(name)
            apta = get_sym_pta(name)
            was_md = 1 if adim > 0 else 0
            _L87_cur = -1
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
                            _L87_cur = sub_first[sk if sk >= 0 else _neg(sub_first, sk)]
                            sub_first[sk if sk >= 0 else _neg(sub_first, sk)] = -1
                        else:
                            _L87_cur = sub_ebuf[sk if sk >= 0 else _neg(sub_ebuf, sk)]
                        break
                    si += 1
            if _L87_cur < 0:
                _L87_cur = epos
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
                _L88_idx = parse_expr()
                _L88_idx = e_mat_cur(_L88_idx)
                _L89_idx_p = expr_is_ptr
                _L90_idx_dim = expr_dim
                _L91_idx_pta = expr_pta
                _L92_idx_nn = expr_nonneg
                idx_var = expr_is_var
                _L93_idx_prec = expr_prec
                expect(93)
                depth += 1
                _L94_base = _L87_cur
                _L95_sub = _L88_idx
                _L96_ix_prec = _L93_idx_prec
                _L97_ix_nn = _L92_idx_nn
                sub_var = idx_var
                _L98_base_prec = 100
                if 1 if (1 if depth == 1 and apk == 0 else 0) and _L89_idx_p != 0 else 0:
                    _L94_base = _L88_idx
                    _L98_base_prec = _L93_idx_prec
                    _L95_sub = _L87_cur
                    _L96_ix_prec = 100
                    _L97_ix_nn = 0
                    sub_var = 0 if is_loc_esc(name) else 1
                    apk = _L89_idx_p
                    adim = _L90_idx_dim
                    apta = _L91_idx_pta
                    if adim > 0:
                        was_md = 1
                if 1 if adim > 0 and (1 if apta != 0 or dim_next[adim if adim >= 0 else _neg(dim_next, adim)] > 0 else 0) else 0:
                    _L99_st = ptr_elem_stride(adim, apta)
                    _L100_nxt = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(_L94_base)
                    ech(44)
                    ech(32)
                    e_mul_stride(_L95_sub, _L96_ix_prec, _L99_st)
                    ech(41)
                    eend()
                    _L87_cur = _L100_nxt
                    adim = adim if apta else dim_next[adim if adim >= 0 else _neg(dim_next, adim)]
                    apta = 0
                    continue
                if 1 if tok == 28 or tok == 29 else 0:
                    _L101_is_inc = tok == 28
                    next_tok()
                    _L102_ebt = apk if (1 if (1 if (1 if depth == 1 or was_md else 0) and apk != 0 else 0) and apk != 7 else 0) else 1
                    return e_mem_inc(_L94_base, _L95_sub, _L102_ebt, _L101_is_inc, 0)
                _L103_nxt = epos
                if 1 if (0 if opt_no_asan else 1) and (0 if _L97_ix_nn else 1) else 0:
                    if 1 if (1 if depth == 1 and (0 if opt_no_inline else 1) else 0) and _L98_base_prec == 100 else 0:
                        ecopy(_L94_base)
                        ech(91)
                        if sub_var:
                            ecopy(_L95_sub)
                            e_s6(32, 105, 102, 32, 0, 0)
                            ecopy(_L95_sub)
                            e_s6(32, 62, 61, 32, 48, 32)
                            e_s6(101, 108, 115, 101, 32, 95)
                            e_s4(110, 101, 103, 40)
                            ecopy(_L94_base)
                            ech(44)
                            ech(32)
                            ecopy(_L95_sub)
                            ech(41)
                        else:
                            e_s6(95, 105, 48, 32, 105, 102)
                            e_s6(32, 40, 95, 105, 48, 32)
                            e_s4(58, 61, 32, 0)
                            ecopy(_L95_sub)
                            e_s6(41, 32, 62, 61, 32, 48)
                            e_s6(32, 101, 108, 115, 101, 32)
                            e_s6(95, 110, 101, 103, 40, 0)
                            ecopy(_L94_base)
                            e_s6(44, 32, 95, 105, 48, 41)
                        ech(93)
                    else:
                        e_s4(95, 114, 100, 40)
                        ecopy(_L94_base)
                        ech(44)
                        ech(32)
                        ecopy(_L95_sub)
                        ech(41)
                else:
                    ecopy_p(_L94_base, _L98_base_prec, 100)
                    ech(91)
                    ecopy(_L95_sub)
                    ech(93)
                eend()
                _L87_cur = _L103_nxt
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
                return _L87_cur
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
                return _L87_cur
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
                ecopy(_L87_cur)
                ech(41)
                eend()
                _L87_cur = fcur
            expr_sz = bt_size(expr_bt)
            expr_prec = 100
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            set_expr_bt_rng(expr_bt)
            expr_is_var = 0
            return _L87_cur
        if inl_sp > 0:
            _L104_sb = inl_sbase_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_sbase_st, _i0)]
            _L105_snp = inl_np_st[_i0 if (_i0 := inl_sp - 1) >= 0 else _neg(inl_np_st, _i0)]
            _L106_si = 0
            while _L106_si < _L105_snp:
                if sub_name[_i0 if (_i0 := _L104_sb + _L106_si) >= 0 else _neg(sub_name, _i0)] == name:
                    _L107_k = _L104_sb + _L106_si
                    expr_is_ptr = sub_ptr[_L107_k if _L107_k >= 0 else _neg(sub_ptr, _L107_k)]
                    expr_dim = sub_dim[_L107_k if _L107_k >= 0 else _neg(sub_dim, _L107_k)]
                    expr_pta = sub_pta[_L107_k if _L107_k >= 0 else _neg(sub_pta, _L107_k)]
                    expr_bt = sub_bt[_L107_k if _L107_k >= 0 else _neg(sub_bt, _L107_k)]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = sub_prec[_L107_k if _L107_k >= 0 else _neg(sub_prec, _L107_k)]
                    expr_nonneg = sub_nn[_L107_k if _L107_k >= 0 else _neg(sub_nn, _L107_k)]
                    expr_is_const = sub_c[_L107_k if _L107_k >= 0 else _neg(sub_c, _L107_k)]
                    expr_cval = sub_cv[_L107_k if _L107_k >= 0 else _neg(sub_cv, _L107_k)]
                    expr_has_rng = sub_hr[_L107_k if _L107_k >= 0 else _neg(sub_hr, _L107_k)]
                    expr_lo = sub_rlo[_L107_k if _L107_k >= 0 else _neg(sub_rlo, _L107_k)]
                    expr_hi = sub_rhi[_L107_k if _L107_k >= 0 else _neg(sub_rhi, _L107_k)]
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_is_var = 0
                    if sub_first[_L107_k if _L107_k >= 0 else _neg(sub_first, _L107_k)] >= 0:
                        _L108_fe = sub_first[_L107_k if _L107_k >= 0 else _neg(sub_first, _L107_k)]
                        sub_first[_L107_k if _L107_k >= 0 else _neg(sub_first, _L107_k)] = -1
                        return _L108_fe
                    return sub_ebuf[_L107_k if _L107_k >= 0 else _neg(sub_ebuf, _L107_k)]
                _L106_si += 1
        eu_note_read(name)
        _L109_s = epos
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
        return _L109_s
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
            a_is_ptr = expr_is_ptr
            aprec = expr_prec
            ann = expr_nonneg
            abt = expr_bt
            ac = expr_is_const
            acv = expr_cval
            ahr = expr_has_rng
            alo = expr_lo
            ahi = expr_hi
            adir = expr_dirty
            if 1 if (1 if (0 if _L4_is_p else 1) and _L3_bt != 7 else 0) and a_is_ptr != 0 else 0:
                err_loc()
                _fprintf(stderr, "cannot cast pointer to non-pointer type\n")
                err_count += 1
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
            snr = 1 if (1 if (1 if (0 if lu else 1) and lpk == 0 else 0) and needs_conv(bt_uac(lbt, _L32_rbt), lbt) else 0) else 0
            val_e = 0
            if _L30_op == 61:
                if 1 if (1 if lpk != 0 and lpk != 7 else 0) and expr_is_ptr != lpk else 0:
                    val_e = epos
                    e_s6(95, 99, 97, 115, 116, 40)
                    ecopy(_L31_rhs)
                    ech(44)
                    ech(32)
                    e_fmt_tok(lpk)
                    ech(41)
                    eend()
                elif lpk == 0:
                    val_e = e_conv_to(_L31_rhs, _L33_rprec, _L32_rbt, _L37_rdir, _L34_rhr, _L35_rlo, _L36_rhi, lbt)
                else:
                    val_e = e_mat(_L31_rhs, _L33_rprec, _L32_rbt, _L37_rdir)
            else:
                lhs_e = epos
                e_py_ident(name)
                if lesc:
                    ech(91)
                    ech(48)
                    ech(93)
                eend()
                if 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L32_rbt) else 0) else 0) and (1 if _L30_op >= 30 and _L30_op <= 33 else 0) else 0:
                    ubt = bt_uac(lbt, _L32_rbt)
                    le = lhs_e
                    if 1 if (1 if lesc and lbt == 8 else 0) and (0 if opt_float_eval_double else 1) else 0:
                        le = epos
                        e_s4(95, 102, 51, 50)
                        ech(40)
                        ecopy(lhs_e)
                        ech(41)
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
                    val_e = e_conv_to(raw, rawp, ubt, 0, 0, 0, 0, lbt)
                elif 1 if _L30_op == 30 and lpk != 0 else 0:
                    lst = ptr_elem_stride(_L38_ldim, _L39_lpta)
                    val_e = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(lhs_e)
                    ech(44)
                    ech(32)
                    e_mul_stride(_L31_rhs, _L33_rprec, lst)
                    ech(41)
                    eend()
                elif 1 if _L30_op == 31 and lpk != 0 else 0:
                    _L40_lst = ptr_elem_stride(_L38_ldim, _L39_lpta)
                    val_e = epos
                    e_s6(95, 112, 97, 100, 100, 40)
                    ecopy(lhs_e)
                    e_s4(44, 32, 45, 40)
                    e_mul_stride(_L31_rhs, _L33_rprec, _L40_lst)
                    ech(41)
                    ech(41)
                    eend()
                elif 1 if do_t and (1 if (1 if (1 if (1 if (1 if _L30_op == 30 or _L30_op == 31 else 0) or _L30_op == 32 else 0) or _L30_op == 33 else 0) or _L30_op == 35 else 0) or _L30_op == 36 else 0) else 0:
                    is_bi_t = 1 if lbt >= 1000 else 0
                    raw_t = epos
                    if _L30_op == 35:
                        if 0 if is_bi_t else 1:
                            e_s6(95, 115, 104, 108, 51, 50)
                            ech(40)
                        else:
                            e_s6(95, 115, 104, 108, 115, 40)
                        ecopy(lhs_e)
                        ech(44)
                        ech(32)
                        ecopy(_L31_rhs)
                        if is_bi_t:
                            ech(44)
                            ech(32)
                            e_int(ln)
                        ech(41)
                    elif _L30_op == 36:
                        if 0 if is_bi_t else 1:
                            e_s6(95, 115, 104, 114, 51, 50)
                            ech(40)
                        else:
                            e_s6(95, 115, 104, 114, 115, 40)
                        ecopy(lhs_e)
                        ech(44)
                        ech(32)
                        ecopy(_L31_rhs)
                        if is_bi_t:
                            ech(44)
                            ech(32)
                            e_int(ln)
                        ech(41)
                    else:
                        if 0 if is_bi_t else 1:
                            e_s6(95, 99, 104, 107, 51, 50)
                            ech(40)
                        else:
                            e_s6(95, 99, 104, 107, 115, 40)
                        if _L30_op == 33:
                            e_s6(95, 99, 100, 105, 118, 40)
                            ecopy(lhs_e)
                            ech(44)
                            ech(32)
                            ecopy(_L31_rhs)
                            ech(41)
                        else:
                            ecopy(lhs_e)
                            if _L30_op == 30:
                                e_s4(32, 43, 32, 0)
                            elif _L30_op == 31:
                                e_s4(32, 45, 32, 0)
                            else:
                                e_s4(32, 42, 32, 0)
                            ecopy_p(_L31_rhs, _L33_rprec, 12 if _L30_op == 32 else 11)
                        if is_bi_t:
                            ech(44)
                            ech(32)
                            e_int(ln)
                        ech(41)
                    eend()
                    if 1 if snr and (0 if is_bi_t else 1) else 0:
                        val_e = epos
                        e_wrap_bt(raw_t, 100, lbt)
                        eend()
                    else:
                        val_e = raw_t
                elif 1 if (1 if lu and opt_trap else 0) and (1 if _L30_op == 35 or _L30_op == 36 else 0) else 0:
                    is_bi_u = 1 if lbt >= 1000 else 0
                    raw_u = epos
                    if _L30_op == 35:
                        e_s6(95, 115, 104, 108, 117, 40)
                    else:
                        e_s6(95, 115, 104, 114, 117, 40)
                    ecopy(lhs_e)
                    ech(44)
                    ech(32)
                    ecopy(_L31_rhs)
                    ech(44)
                    ech(32)
                    e_int(ln if is_bi_u else 32)
                    ech(41)
                    eend()
                    if 1 if (0 if is_bi_u else 1) and ln < 32 else 0:
                        val_e = epos
                        e_wrap_bt(raw_u, 100, lbt)
                        eend()
                    else:
                        val_e = raw_u
                else:
                    _L41_raw = epos
                    _L42_rawp = 10
                    if _L30_op == 30:
                        ecopy(lhs_e)
                        e_s4(32, 43, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 11)
                        _L42_rawp = 10
                    elif _L30_op == 31:
                        ecopy(lhs_e)
                        e_s4(32, 45, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 11)
                        _L42_rawp = 10
                    elif _L30_op == 32:
                        ecopy(lhs_e)
                        e_s4(32, 42, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 12)
                        _L42_rawp = 11
                    elif _L30_op == 33:
                        e_s6(95, 99, 100, 105, 118, 40)
                        ecopy(lhs_e)
                        ech(44)
                        ech(32)
                        ecopy(_L31_rhs)
                        ech(41)
                        _L42_rawp = 100
                    elif _L30_op == 34:
                        e_s6(95, 99, 109, 111, 100, 40)
                        ecopy(lhs_e)
                        ech(44)
                        ech(32)
                        ecopy(_L31_rhs)
                        ech(41)
                        _L42_rawp = 100
                    elif _L30_op == 35:
                        ecopy(lhs_e)
                        e_s4(32, 60, 60, 32)
                        ecopy_p(_L31_rhs, _L33_rprec, 10)
                        _L42_rawp = 9
                    elif _L30_op == 36:
                        ecopy(lhs_e)
                        e_s4(32, 62, 62, 32)
                        ecopy_p(_L31_rhs, _L33_rprec, 10)
                        _L42_rawp = 9
                    elif _L30_op == 141:
                        ecopy(lhs_e)
                        e_s4(32, 38, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 8)
                        _L42_rawp = 8
                    elif _L30_op == 142:
                        ecopy(lhs_e)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 6)
                        _L42_rawp = 6
                    else:
                        ecopy(lhs_e)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(_L31_rhs, _L33_rprec, 7)
                        _L42_rawp = 7
                    eend()
                    if 1 if (1 if lu and _L30_op != 141 else 0) or snr else 0:
                        val_e = epos
                        e_wrap_bt(_L41_raw, _L42_rawp, lbt)
                        eend()
                    else:
                        val_e = _L41_raw
            _L43_s = epos
            if lesc:
                e_s6(95, 97, 115, 101, 116, 40)
                e_py_ident(name)
                e_s4(44, 32, 48, 44)
                ech(32)
                ecopy(val_e)
                ech(41)
            else:
                ech(40)
                e_py_ident(name)
                e_s4(32, 58, 61, 32)
                ecopy(val_e)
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
            return _L43_s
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
    ce = _cast(_malloc(cap * 4, 7920), _I32)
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
    _free(ce, 7941)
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
                _L21_raw = epos
                e_s6(95, 99, 100, 105, 118, 40)
                e_py_ident(name)
                if _L18_lesc:
                    ech(91)
                    ech(48)
                    ech(93)
                ech(44)
                ech(32)
                ecopy(_L11_rhs)
                ech(41)
                eend()
                if _L19_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_ebuf(_L21_raw)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                elif 1 if lu or snr else 0:
                    o_str(_str(b" = "))
                    o_wrap_bt(_L21_raw, 100, lbt)
                else:
                    o_str(_str(b" = "))
                    print_ebuf(_L21_raw)
            elif op == 34:
                _L22_raw = epos
                e_s6(95, 99, 109, 111, 100, 40)
                e_py_ident(name)
                if _L18_lesc:
                    ech(91)
                    ech(48)
                    ech(93)
                ech(44)
                ech(32)
                ecopy(_L11_rhs)
                ech(41)
                eend()
                if 1 if lu or snr else 0:
                    o_str(_str(b" = "))
                    o_wrap_bt(_L22_raw, 100, lbt)
                else:
                    o_str(_str(b" = "))
                    print_ebuf(_L22_raw)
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
                elif snr:
                    o_str(_str(b" = (("))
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
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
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
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" >> "))
                    if _L13_rprec < 10:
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
                    o_str(_str(b" >>= "))
                    print_ebuf(_L11_rhs)
            elif op == 141:
                if snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    if _L18_lesc:
                        o_str(_str(b"[0]"))
                    o_str(_str(b" & "))
                    if _L13_rprec < 8:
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
            _L23_p = ft_pos
            n_br = 0
            while 1:
                _L24_depth = 1
                while 1 if _L23_p < n_ft and _L24_depth > 0 else 0:
                    if ft_tok[_L23_p if _L23_p >= 0 else _neg(ft_tok, _L23_p)] == 91:
                        _L24_depth += 1
                    elif ft_tok[_L23_p if _L23_p >= 0 else _neg(ft_tok, _L23_p)] == 93:
                        _L24_depth -= 1
                    _L23_p += 1
                n_br += 1
                if 1 if _L23_p < n_ft and ft_tok[_L23_p if _L23_p >= 0 else _neg(ft_tok, _L23_p)] == 91 else 0:
                    _L23_p += 1
                    continue
                break
            if 1 if (1 if _L23_p < n_ft and ft_tok[_L23_p if _L23_p >= 0 else _neg(ft_tok, _L23_p)] == 61 else 0) and n_br > 1 else 0:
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
                _L25_sub_nn = 0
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
                            _L26_nxt = epos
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
                            cur = _L26_nxt
                            if aparr != 0:
                                apk = aparr
                                aparr = 0
                    else:
                        sub = idx
                        _L25_sub_nn = idx_nn
                    bi += 1
                expect(61)
                _L27_rhs = parse_assign()
                _L28_rbt = expr_bt
                _L29_rprec = expr_prec
                _L30_rhr = expr_has_rng
                _L31_rlo = expr_lo
                _L32_rhi = expr_hi
                _L33_rdir = expr_dirty
                if 1 if (0 if opt_no_asan else 1) and (0 if _L25_sub_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_ebuf(cur)
                    o_str(_str(b", "))
                    print_ebuf(sub)
                    o_str(_str(b", "))
                    o_conv_to(_L27_rhs, _L29_rprec, _L28_rbt, _L33_rdir, _L30_rhr, _L31_rlo, _L32_rhi, apk)
                    o_ch(41)
                    return
                print_ebuf(cur)
                o_ch(91)
                print_ebuf(sub)
                o_str(_str(b"] = "))
                o_conv_to(_L27_rhs, _L29_rprec, _L28_rbt, _L33_rdir, _L30_rhr, _L31_rlo, _L32_rhi, apk)
                return
            if 1 if (1 if _L23_p < n_ft and ft_tok[_L23_p if _L23_p >= 0 else _neg(ft_tok, _L23_p)] == 61 else 0) and n_br == 1 else 0:
                next_tok()
                _L34_idx = parse_expr()
                _L34_idx = e_mat_cur(_L34_idx)
                idx_p = expr_is_ptr
                _L35_idx_nn = expr_nonneg
                idx_var = expr_is_var
                _L36_idx_prec = expr_prec
                expect(93)
                expect(61)
                _L37_rhs = parse_assign()
                _L38_rbt = expr_bt
                _L39_rprec = expr_prec
                _L40_rhr = expr_has_rng
                _L41_rlo = expr_lo
                _L42_rhi = expr_hi
                _L43_rdir = expr_dirty
                rp = expr_is_ptr
                _L44_apk = is_sym_ptr(name)
                _L45_aparr = is_sym_parr(name)
                if 1 if _L44_apk == 0 and idx_p != 0 else 0:
                    _L46_n_e = epos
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
                        print_ebuf(_L34_idx)
                        o_str(_str(b", "))
                        print_ebuf(_L46_n_e)
                        o_str(_str(b", "))
                        o_conv_to(_L37_rhs, _L39_rprec, _L38_rbt, _L43_rdir, _L40_rhr, _L41_rlo, _L42_rhi, idx_p)
                        o_ch(41)
                        return
                    if _L36_idx_prec < 100:
                        o_ch(40)
                        print_ebuf(_L34_idx)
                        o_ch(41)
                    else:
                        print_ebuf(_L34_idx)
                    o_ch(91)
                    print_ebuf(_L46_n_e)
                    o_str(_str(b"] = "))
                    o_conv_to(_L37_rhs, _L39_rprec, _L38_rbt, _L43_rdir, _L40_rhr, _L41_rlo, _L42_rhi, idx_p)
                    return
                if 1 if (1 if opt_no_inline and (0 if opt_no_asan else 1) else 0) and (0 if _L35_idx_nn else 1) else 0:
                    o_str(_str(b"_wr("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L34_idx)
                    o_str(_str(b", "))
                    if _L45_aparr != 0:
                        _L37_rhs = e_mat(_L37_rhs, _L39_rprec, _L38_rbt, _L43_rdir)
                        if 1 if (1 if _L45_aparr != 7 and rp != 0 else 0) and rp != _L45_aparr else 0:
                            o_str(_str(b"_cast("))
                            print_ebuf(_L37_rhs)
                            o_str(_str(b", "))
                            print_fmt_tok(_L45_aparr)
                            o_ch(41)
                        else:
                            print_ebuf(_L37_rhs)
                    else:
                        o_conv_to(_L37_rhs, _L39_rprec, _L38_rbt, _L43_rdir, _L40_rhr, _L41_rlo, _L42_rhi, _L44_apk)
                    o_ch(41)
                    return
                print_py_ident(name)
                o_ch(91)
                if 1 if (0 if opt_no_asan else 1) and (0 if _L35_idx_nn else 1) else 0:
                    if idx_var:
                        print_ebuf(_L34_idx)
                        o_str(_str(b" if "))
                        print_ebuf(_L34_idx)
                        o_str(_str(b" >= 0 else _neg("))
                        print_py_ident(name)
                        o_str(_str(b", "))
                        print_ebuf(_L34_idx)
                        o_ch(41)
                    else:
                        o_str(_str(b"_i0 if (_i0 := "))
                        print_ebuf(_L34_idx)
                        o_str(_str(b") >= 0 else _neg("))
                        print_py_ident(name)
                        o_str(_str(b", _i0)"))
                else:
                    print_ebuf(_L34_idx)
                o_str(_str(b"] = "))
                if _L45_aparr != 0:
                    _L37_rhs = e_mat(_L37_rhs, _L39_rprec, _L38_rbt, _L43_rdir)
                    if 1 if (1 if _L45_aparr != 7 and rp != 0 else 0) and rp != _L45_aparr else 0:
                        o_str(_str(b"_cast("))
                        print_ebuf(_L37_rhs)
                        o_str(_str(b", "))
                        print_fmt_tok(_L45_aparr)
                        o_ch(41)
                    else:
                        print_ebuf(_L37_rhs)
                else:
                    o_conv_to(_L37_rhs, _L39_rprec, _L38_rbt, _L43_rdir, _L40_rhr, _L41_rlo, _L42_rhi, _L44_apk)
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
        cond_save = _cast(_malloc((clen + 1) * 4, 9412), _I32)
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
        _free(cond_save, 9525)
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
        cvals = _cast(_malloc(cval_cap * 4, 9637), _I32)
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
                g_vals = _cast(_malloc(g_cap * 4, 9732), _I32)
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
                _free(g_vals, 9815)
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
        _free(cvals, 9844)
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
                pnames = _cast(_malloc(32 * 4, 9958), _I32)
                pptr = _cast(_malloc(32 * 4, 9959), _I32)
                pbt_arr = _cast(_malloc(32 * 4, 9960), _I32)
                pdim = _cast(_malloc(32 * 4, 9961), _I32)
                ppta = _cast(_malloc(32 * 4, 9962), _I32)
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
                    _free(pnames, 10105)
                    _free(pptr, 10106)
                    _free(pbt_arr, 10107)
                    _free(pdim, 10108)
                    _free(ppta, 10109)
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
                _free(pnames, 10370)
                _free(pptr, 10371)
                _free(pbt_arr, 10372)
                _free(pdim, 10373)
                _free(ppta, 10374)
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
    _printf("            ls = j\n")
    _printf("            while j < n and fmt[j] in 'hlLzj': j += 1\n")
    _printf("            lm = fmt[ls:j]\n")
    _printf("            if j < n:\n")
    _printf("                c = fmt[j]\n")
    _printf("                if c in 'diuxXo':\n")
    _printf("                    val = _int(args[ai]); ai += 1\n")
    _printf("                    if lm == 'hh':\n")
    _printf("                        val &= 255\n")
    _printf("                        if c in 'di' and val >= 128: val -= 256\n")
    _printf("                    elif lm == 'h':\n")
    _printf("                        val &= 65535\n")
    _printf("                        if c in 'di' and val >= 32768: val -= 65536\n")
    _printf("                    elif lm == 'll' or lm == 'j':\n")
    _printf("                        val &= 18446744073709551615\n")
    _printf("                        if c in 'di' and val >= 9223372036854775808: val -= 18446744073709551616\n")
    _printf("                    else:\n")
    _printf("                        val &= 4294967295\n")
    _printf("                        if c in 'di' and val >= 2147483648: val -= 4294967296\n")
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
    _printf("            if fmt[i + 1] == '%%':\n")
    _printf("                out.append('%%')\n")
    _printf("                i += 2\n")
    _printf("                continue\n")
    _printf("            j = i + 1\n")
    _printf("            flags = ''\n")
    _printf("            while j < n and fmt[j] in '-+ #0':\n")
    _printf("                flags += fmt[j]\n")
    _printf("                j += 1\n")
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
    _printf("            ls = j\n")
    _printf("            while j < n and fmt[j] in 'hlLzj': j += 1\n")
    _printf("            lm = fmt[ls:j]\n")
    _printf("            if j < n:\n")
    _printf("                c = fmt[j]\n")
    _printf("                if c in 'diuxXo':\n")
    _printf("                    val = _int(args[ai]); ai += 1\n")
    _printf("                    if lm == 'hh':\n")
    _printf("                        val &= 255\n")
    _printf("                        if c in 'di' and val >= 128: val -= 256\n")
    _printf("                    elif lm == 'h':\n")
    _printf("                        val &= 65535\n")
    _printf("                        if c in 'di' and val >= 32768: val -= 65536\n")
    _printf("                    elif lm == 'll' or lm == 'j':\n")
    _printf("                        val &= 18446744073709551615\n")
    _printf("                        if c in 'di' and val >= 9223372036854775808: val -= 18446744073709551616\n")
    _printf("                    else:\n")
    _printf("                        val &= 4294967295\n")
    _printf("                        if c in 'di' and val >= 2147483648: val -= 4294967296\n")
    _printf("                    sp = '%%' + flags + (_str_t(w) if w is not None else '') + ('.' + _str_t(pr) if pr is not None else '') + ('d' if c == 'i' else c)\n")
    _printf("                    out.append(sp %% val); i = j + 1; continue\n")
    _printf("                if c == 's':\n")
    _printf("                    s = _cstr(args[ai]); ai += 1\n")
    _printf("                    if pr is not None: s = s[:pr]\n")
    _printf("                    if w is not None and _len(s) < w: s = (s + ' ' * (w - _len(s))) if '-' in flags else (' ' * (w - _len(s)) + s)\n")
    _printf("                    out.append(s); i = j + 1; continue\n")
    _printf("                if c == 'c':\n")
    _printf("                    s = _chr(_int(args[ai]) & 255); ai += 1\n")
    _printf("                    if w is not None and _len(s) < w: s = (s + ' ' * (w - _len(s))) if '-' in flags else (' ' * (w - _len(s)) + s)\n")
    _printf("                    out.append(s); i = j + 1; continue\n")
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
        _free(dead_to, 11486)
    dead_to = _cast(_malloc((out_len + 1) * 4, 11487), _I32)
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
        _free(dead_to, 11568)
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
        _printf("def _fmt_c(f,a):\n if not _isinstance(f,_str_t):f=_cstr(f)\n ai=0;i=0;n=_len(f);o=[]\n while i<n:\n  if f[i]=='%%' and i+1<n:\n   if f[i+1]=='%%':o.append('%%');i+=2;continue\n   j=i+1;fl=''\n   while j<n and f[j] in '-+ #0':fl+=f[j];j+=1\n   w=None\n   if j<n and f[j]=='*':\n    w=_int(a[ai]);ai+=1;j+=1\n    if w<0:fl+='-';w=-w\n   else:\n    ws=j\n    while j<n and '0'<=f[j]<='9':j+=1\n    if j>ws:w=_int(f[ws:j])\n   pr=None\n   if j<n and f[j]=='.':\n    j+=1\n    if j<n and f[j]=='*':\n     pr=_int(a[ai]);ai+=1;j+=1\n     if pr<0:pr=None\n    else:\n     ps=j\n     while j<n and '0'<=f[j]<='9':j+=1\n     pr=_int(f[ps:j]) if j>ps else 0\n   ls=j\n   while j<n and f[j] in 'hlLzj':j+=1\n   lm=f[ls:j]\n   if j<n:\n    c=f[j]\n    if c in 'diuxXo':\n     v=_int(a[ai]);ai+=1\n     if lm=='hh':\n      v&=255\n      if c in 'di' and v>=128:v-=256\n     elif lm=='h':\n      v&=65535\n      if c in 'di' and v>=32768:v-=65536\n     elif lm=='ll' or lm=='j':\n      v&=18446744073709551615\n      if c in 'di' and v>=9223372036854775808:v-=18446744073709551616\n     else:\n      v&=4294967295\n      if c in 'di' and v>=2147483648:v-=4294967296\n     sp='%%'+fl+(_str_t(w) if w is not None else '')+('.'+_str_t(pr) if pr is not None else '')+('d' if c=='i' else c)\n     o.append(sp%%v);i=j+1;continue\n    if c=='s':\n     s=_cstr(a[ai]);ai+=1\n     if pr is not None:s=s[:pr]\n     if w is not None and _len(s)<w:s=(s+' '*(w-_len(s))) if '-' in fl else (' '*(w-_len(s))+s)\n     o.append(s);i=j+1;continue\n    if c=='c':\n     s=_chr(_int(a[ai])&255);ai+=1\n     if w is not None and _len(s)<w:s=(s+' '*(w-_len(s))) if '-' in fl else (' '*(w-_len(s))+s)\n     o.append(s);i=j+1;continue\n  o.append(f[i]);i+=1\n return''.join(o).encode('latin1')\n")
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_parr, loc_dim, loc_pta, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, stat_loc_uid, last_decl_stat, block_depth, sl_buf, sl_len, sl_cap, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_len, id_tok, id_mac, ch_cls, scan_hhead, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_parr, glb_dim, glb_pta, glb_file, glb_line, glb_stat, glb_written, glb_esc, gesc_name, n_gesc, gesc_cap, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, td_name, td_bt, td_ptr, td_dim, td_pta, n_td, td_cap, last_td_ptr, last_td_dim, last_td_pta, dim_len, dim_stride, dim_next, n_dim, dim_cap, iv_buf, iv_len, iv_cap, stmt_elided, fn_cap, opt_no_inline, opt_float_eval_double, has_float, has_fp, inc_stdint, inc_inttypes, f32_lit_off, n_f32_lit, f32_lit_cap, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_pdim, inl_ppta, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_dim, sub_pta, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, sw_st, sw_has_c, sw_sp, sw_inner_loop, sw_uid, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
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
    inc_stdint = 0
    inc_inttypes = 0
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
    src = _cast(_malloc(src_cap * 4, 11744), _I32)
    pool_cap = 262144
    pool = _cast(_malloc(pool_cap * 4, 11746), _I32)
    ebuf_cap = 262144
    ebuf = _cast(_malloc(ebuf_cap * 4, 11748), _I32)
    str_cap = 16384
    str_buf = _cast(_malloc(str_cap * 4, 11750), _I32)
    loc_cap = 512
    loc_name = _cast(_malloc(loc_cap * 4, 11752), _I32)
    loc_ptr = _cast(_malloc(loc_cap * 4, 11753), _I32)
    loc_bt = _cast(_malloc(loc_cap * 4, 11754), _I32)
    loc_arr = _cast(_malloc(loc_cap * 4, 11755), _I32)
    loc_parr = _cast(_malloc(loc_cap * 4, 11756), _I32)
    loc_dim = _cast(_malloc(loc_cap * 4, 11757), _I32)
    loc_pta = _cast(_malloc(loc_cap * 4, 11758), _I32)
    loc_esc = _cast(_malloc(loc_cap * 4, 11759), _I32)
    loc_py = _cast(_malloc(loc_cap * 4, 11760), _I32)
    loc_has_rng = _cast(_malloc(loc_cap * 4, 11761), _I32)
    loc_rlo = _cast(_malloc(loc_cap * 4, 11762), _I32)
    loc_rhi = _cast(_malloc(loc_cap * 4, 11763), _I32)
    ssa_loc_cap = 128
    ssa_loc_name = _cast(_malloc(ssa_loc_cap * 4, 11765), _I32)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _cast(_malloc(seen_loc_cap * 4, 11768), _I32)
    n_seen_loc = 0
    loc_uid = 0
    stat_loc_uid = 0
    last_decl_stat = 0
    block_depth = 0
    sl_cap = 1024
    sl_len = 0
    sl_buf = _cast(_malloc(sl_cap, 11775), 'B')
    glb_cap = 512
    glb_name = _cast(_malloc(glb_cap * 4, 11777), _I32)
    glb_hnext = _cast(_malloc(glb_cap * 4, 11778), _I32)
    glb_hhead = _cast(_malloc(4096 * 4, 11779), _I32)
    fn_hhead = _cast(_malloc(4096 * 4, 11780), _I32)
    id_hhead = _cast(_malloc(4096 * 4, 11781), _I32)
    hi = 0
    while hi < 4096:
        glb_hhead[hi] = -1
        fn_hhead[hi] = -1
        id_hhead[hi] = -1
        hi += 1
    id_cap = 1024
    n_id = 0
    id_hnext = _cast(_malloc(id_cap * 4, 11784), _I32)
    id_off = _cast(_malloc(id_cap * 4, 11785), _I32)
    id_len = _cast(_malloc(id_cap * 4, 11786), _I32)
    id_tok = _cast(_malloc(id_cap * 4, 11787), _I32)
    id_mac = _cast(_malloc(id_cap * 4, 11788), _I32)
    ca_cap = 512
    ca_sp = 0
    ca_e = _cast(_malloc(ca_cap * 4, 11790), _I32)
    ca_prec = _cast(_malloc(ca_cap * 4, 11790), _I32)
    ca_bt = _cast(_malloc(ca_cap * 4, 11790), _I32)
    ca_ptr = _cast(_malloc(ca_cap * 4, 11790), _I32)
    ca_c = _cast(_malloc(ca_cap * 4, 11791), _I32)
    ca_cv = _cast(_malloc(ca_cap * 4, 11791), _I32)
    ca_hr = _cast(_malloc(ca_cap * 4, 11791), _I32)
    ca_rlo = _cast(_malloc(ca_cap * 4, 11792), _I32)
    ca_rhi = _cast(_malloc(ca_cap * 4, 11792), _I32)
    ca_nn = _cast(_malloc(ca_cap * 4, 11792), _I32)
    ca_var = _cast(_malloc(ca_cap * 4, 11792), _I32)
    scan_hhead = _cast(_malloc(256 * 4, 11793), _I32)
    _L1_hi = 0
    while _L1_hi < 256:
        scan_hhead[_L1_hi] = -1
        _L1_hi += 1
    ch_cls = _cast(_malloc(256 * 4, 11795), _I32)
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
    glb_ptr = _cast(_malloc(glb_cap * 4, 11806), _I32)
    glb_bt = _cast(_malloc(glb_cap * 4, 11807), _I32)
    glb_arr = _cast(_malloc(glb_cap * 4, 11808), _I32)
    glb_parr = _cast(_malloc(glb_cap * 4, 11809), _I32)
    glb_dim = _cast(_malloc(glb_cap * 4, 11810), _I32)
    glb_pta = _cast(_malloc(glb_cap * 4, 11811), _I32)
    glb_file = _cast(_malloc(glb_cap * 4, 11812), _I32)
    glb_line = _cast(_malloc(glb_cap * 4, 11813), _I32)
    glb_stat = _cast(_malloc(glb_cap * 4, 11814), _I32)
    glb_written = _cast(_malloc(glb_cap * 4, 11815), _I32)
    glb_esc = _cast(_malloc(glb_cap * 4, 11816), _I32)
    gesc_cap = 64
    n_gesc = 0
    gesc_name = _cast(_malloc(gesc_cap * 4, 11818), _I32)
    fn_cap = 512
    fn_name = _cast(_malloc(fn_cap * 4, 11820), _I32)
    fn_hnext = _cast(_malloc(fn_cap * 4, 11821), _I32)
    fn_ret = _cast(_malloc(fn_cap * 4, 11822), _I32)
    fn_ret_bt = _cast(_malloc(fn_cap * 4, 11823), _I32)
    fn_def = _cast(_malloc(fn_cap * 4, 11824), _I32)
    fn_file = _cast(_malloc(fn_cap * 4, 11825), _I32)
    fn_line = _cast(_malloc(fn_cap * 4, 11826), _I32)
    fn_stat = _cast(_malloc(fn_cap * 4, 11827), _I32)
    fn_called = _cast(_malloc(fn_cap * 4, 11828), _I32)
    fn_cfile = _cast(_malloc(fn_cap * 4, 11829), _I32)
    fn_cline = _cast(_malloc(fn_cap * 4, 11830), _I32)
    fn_is_inl = _cast(_malloc(fn_cap * 4, 11831), _I32)
    fn_inl_pos = _cast(_malloc(fn_cap * 4, 11832), _I32)
    fn_inl_end = _cast(_malloc(fn_cap * 4, 11833), _I32)
    fn_inl_np = _cast(_malloc(fn_cap * 4, 11834), _I32)
    fn_inl_pbase = _cast(_malloc(fn_cap * 4, 11835), _I32)
    fn_inl_busy = _cast(_malloc(fn_cap * 4, 11836), _I32)
    fn_has_rng = _cast(_malloc(fn_cap * 4, 11837), _I32)
    fn_rlo = _cast(_malloc(fn_cap * 4, 11838), _I32)
    fn_rhi = _cast(_malloc(fn_cap * 4, 11839), _I32)
    fn_is_empty = _cast(_malloc(fn_cap * 4, 11840), _I32)
    f32_lit_cap = 64
    n_f32_lit = 0
    f32_lit_off = _cast(_malloc(f32_lit_cap * 4, 11842), _I32)
    td_cap = 128
    n_td = 0
    td_name = _cast(_malloc(td_cap * 4, 11844), _I32)
    td_bt = _cast(_malloc(td_cap * 4, 11845), _I32)
    td_ptr = _cast(_malloc(td_cap * 4, 11846), _I32)
    td_dim = _cast(_malloc(td_cap * 4, 11847), _I32)
    td_pta = _cast(_malloc(td_cap * 4, 11848), _I32)
    last_td_ptr = 0
    last_td_dim = 0
    last_td_pta = 0
    dim_cap = 256
    dim_len = _cast(_malloc(dim_cap * 4, 11853), _I32)
    dim_stride = _cast(_malloc(dim_cap * 4, 11854), _I32)
    dim_next = _cast(_malloc(dim_cap * 4, 11855), _I32)
    dim_len[0] = 0
    dim_stride[0] = 1
    dim_next[0] = 0
    n_dim = 1
    iv_cap = 256
    iv_len = 0
    iv_buf = _cast(_malloc(iv_cap * 4, 11859), _I32)
    stmt_elided = 0
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _cast(_malloc(inl_cap * 4, 11864), _I32)
    inl_num = _cast(_malloc(inl_cap * 4, 11865), _I32)
    inl_id = _cast(_malloc(inl_cap * 4, 11866), _I32)
    inl_uns = _cast(_malloc(inl_cap * 4, 11867), _I32)
    inl_nstr = _cast(_malloc(inl_cap * 4, 11868), _I32)
    inl_line = _cast(_malloc(inl_cap * 4, 11869), _I32)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _cast(_malloc(inl_pcap * 4, 11872), _I32)
    inl_pptr = _cast(_malloc(inl_pcap * 4, 11873), _I32)
    inl_pbt = _cast(_malloc(inl_pcap * 4, 11874), _I32)
    inl_pdim = _cast(_malloc(inl_pcap * 4, 11875), _I32)
    inl_ppta = _cast(_malloc(inl_pcap * 4, 11876), _I32)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _cast(_malloc(16 * 4, 11879), _I32)
    inl_end_st = _cast(_malloc(16 * 4, 11880), _I32)
    inl_sbase_st = _cast(_malloc(16 * 4, 11881), _I32)
    inl_np_st = _cast(_malloc(16 * 4, 11882), _I32)
    inl_uid = 0
    sub_cap = 128
    sub_name = _cast(_malloc(sub_cap * 4, 11885), _I32)
    sub_ebuf = _cast(_malloc(sub_cap * 4, 11886), _I32)
    sub_first = _cast(_malloc(sub_cap * 4, 11887), _I32)
    sub_prec = _cast(_malloc(sub_cap * 4, 11888), _I32)
    sub_bt = _cast(_malloc(sub_cap * 4, 11889), _I32)
    sub_ptr = _cast(_malloc(sub_cap * 4, 11890), _I32)
    sub_dim = _cast(_malloc(sub_cap * 4, 11891), _I32)
    sub_pta = _cast(_malloc(sub_cap * 4, 11892), _I32)
    sub_nn = _cast(_malloc(sub_cap * 4, 11893), _I32)
    sub_c = _cast(_malloc(sub_cap * 4, 11894), _I32)
    sub_cv = _cast(_malloc(sub_cap * 4, 11895), _I32)
    sub_hr = _cast(_malloc(sub_cap * 4, 11896), _I32)
    sub_rlo = _cast(_malloc(sub_cap * 4, 11897), _I32)
    sub_rhi = _cast(_malloc(sub_cap * 4, 11898), _I32)
    sub_len = 0
    esc_name = _cast(_malloc(esc_cap * 4, 11900), _I32)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _cast(_malloc(nn_loc_cap * 4, 11903), _I32)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _cast(_malloc(mac_cap * 4, 11906), _I32)
    mac_body = _cast(_malloc(mac_cap * 4, 11907), _I32)
    mac_blen = _cast(_malloc(mac_cap * 4, 11908), _I32)
    mac_def = _cast(_malloc(mac_cap * 4, 11909), _I32)
    mac_busy = _cast(_malloc(mac_cap * 4, 11910), _I32)
    n_mac = 0
    pp_active = _cast(_malloc(64 * 4, 11912), _I32)
    pp_taken = _cast(_malloc(64 * 4, 11913), _I32)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _cast(_malloc(32 * 4, 11917), _I32)
    in_pos = _cast(_malloc(32 * 4, 11918), _I32)
    in_end = _cast(_malloc(32 * 4, 11919), _I32)
    in_mac = _cast(_malloc(32 * 4, 11920), _I32)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _cast(_malloc(ft_cap * 4, 11924), _I32)
    ft_num = _cast(_malloc(ft_cap * 4, 11925), _I32)
    ft_id = _cast(_malloc(ft_cap * 4, 11926), _I32)
    ft_uns = _cast(_malloc(ft_cap * 4, 11927), _I32)
    ft_nstr = _cast(_malloc(ft_cap * 4, 11928), _I32)
    ft_line = _cast(_malloc(ft_cap * 4, 11929), _I32)
    ft_scap = 131072
    ft_sbuf = _cast(_malloc(ft_scap * 4, 11931), _I32)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = _cast(0, _I32)
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _cast(_malloc(ext_cap * 4, 11939), _I32)
    ext_mod = _cast(_malloc(ext_cap * 4, 11940), _I32)
    ext_ptr = _cast(_malloc(ext_cap * 4, 11941), _I32)
    ext_bt = _cast(_malloc(ext_cap * 4, 11942), _I32)
    n_ext = 0
    imp_mod = _cast(_malloc(64 * 4, 11944), _I32)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _cast(_malloc(lmap_cap * 4, 11947), _I32)
    lmap_c = _cast(_malloc(lmap_cap * 4, 11948), _I32)
    n_lmap = 0
    inc_dirs = _cast(_malloc(64 * 4, 11950), _I32)
    n_inc = 0
    eu_calls = _cast(_malloc(128 * 4, 11952), _I32)
    eu_mod = _cast(_malloc(128 * 4, 11953), _I32)
    eu_read = _cast(_malloc(128 * 4, 11954), _I32)
    sw_st = _cast(_malloc(64 * 4, 11955), _I32)
    sw_has_c = _cast(_malloc(64 * 4, 11956), _I32)
    sw_sp = 0
    sw_inner_loop = 0
    sw_uid = 0
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"8"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"907"))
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
        out_buf = _cast(_malloc(out_cap, 12155), 'B')
        fn_out_s = _cast(_malloc(fn_cap * 4, 12156), _I32)
        fn_out_e = _cast(_malloc(fn_cap * 4, 12157), _I32)
        fn_live = _cast(_malloc(fn_cap * 4, 12158), _I32)
        cg_cap = 8192
        cg_from = _cast(_malloc(cg_cap * 4, 12160), _I32)
        cg_to = _cast(_malloc(cg_cap * 4, 12161), _I32)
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
        _free(dead_to, 12312)
        dead_ready = 0
    if opt_compact:
        _free(out_buf, 12313)
        _free(fn_out_s, 12313)
        _free(fn_out_e, 12313)
        _free(fn_live, 12313)
        _free(cg_from, 12313)
        _free(cg_to, 12313)
    _free(src, 12314)
    _free(pool, 12314)
    _free(ebuf, 12314)
    _free(str_buf, 12314)
    _free(loc_name, 12315)
    _free(loc_ptr, 12315)
    _free(loc_bt, 12315)
    _free(loc_arr, 12315)
    _free(loc_parr, 12315)
    _free(loc_dim, 12315)
    _free(loc_pta, 12315)
    _free(loc_esc, 12315)
    _free(loc_py, 12315)
    _free(loc_has_rng, 12316)
    _free(loc_rlo, 12316)
    _free(loc_rhi, 12316)
    _free(ssa_loc_name, 12316)
    _free(seen_loc, 12316)
    _free(glb_name, 12317)
    _free(glb_hnext, 12317)
    _free(glb_hhead, 12317)
    _free(fn_hhead, 12317)
    _free(id_hhead, 12318)
    _free(id_hnext, 12318)
    _free(id_off, 12318)
    _free(id_len, 12318)
    _free(id_tok, 12318)
    _free(id_mac, 12318)
    _free(ch_cls, 12318)
    _free(scan_hhead, 12318)
    _free(ca_e, 12319)
    _free(ca_prec, 12319)
    _free(ca_bt, 12319)
    _free(ca_ptr, 12319)
    _free(ca_c, 12319)
    _free(ca_cv, 12319)
    _free(ca_hr, 12319)
    _free(ca_rlo, 12319)
    _free(ca_rhi, 12319)
    _free(ca_nn, 12319)
    _free(ca_var, 12319)
    _free(sl_buf, 12320)
    _free(glb_ptr, 12320)
    _free(glb_bt, 12320)
    _free(glb_arr, 12320)
    _free(glb_parr, 12320)
    _free(glb_dim, 12320)
    _free(glb_pta, 12320)
    _free(glb_file, 12320)
    _free(glb_line, 12320)
    _free(glb_stat, 12320)
    _free(glb_written, 12320)
    _free(glb_esc, 12320)
    _free(gesc_name, 12320)
    _free(sw_st, 12321)
    _free(sw_has_c, 12321)
    _free(fn_name, 12322)
    _free(fn_hnext, 12322)
    _free(fn_ret, 12322)
    _free(fn_ret_bt, 12322)
    _free(fn_def, 12322)
    _free(fn_file, 12322)
    _free(fn_line, 12322)
    _free(fn_stat, 12322)
    _free(fn_called, 12323)
    _free(fn_cfile, 12323)
    _free(fn_cline, 12323)
    _free(fn_is_inl, 12324)
    _free(fn_inl_pos, 12324)
    _free(fn_inl_end, 12324)
    _free(fn_inl_np, 12324)
    _free(fn_inl_pbase, 12324)
    _free(fn_inl_busy, 12324)
    _free(fn_has_rng, 12325)
    _free(fn_rlo, 12325)
    _free(fn_rhi, 12325)
    _free(fn_is_empty, 12325)
    _free(f32_lit_off, 12326)
    _free(td_name, 12327)
    _free(td_bt, 12327)
    _free(td_ptr, 12327)
    _free(td_dim, 12327)
    _free(td_pta, 12327)
    _free(dim_len, 12328)
    _free(dim_stride, 12328)
    _free(dim_next, 12328)
    _free(iv_buf, 12328)
    _free(inl_tok, 12329)
    _free(inl_num, 12329)
    _free(inl_id, 12329)
    _free(inl_uns, 12329)
    _free(inl_nstr, 12329)
    _free(inl_line, 12329)
    _free(inl_pname, 12330)
    _free(inl_pptr, 12330)
    _free(inl_pbt, 12330)
    _free(inl_pdim, 12330)
    _free(inl_ppta, 12330)
    _free(inl_pos_st, 12331)
    _free(inl_end_st, 12331)
    _free(inl_sbase_st, 12331)
    _free(inl_np_st, 12331)
    _free(sub_name, 12332)
    _free(sub_ebuf, 12332)
    _free(sub_first, 12332)
    _free(sub_prec, 12332)
    _free(sub_bt, 12332)
    _free(sub_ptr, 12332)
    _free(sub_dim, 12332)
    _free(sub_pta, 12332)
    _free(sub_nn, 12332)
    _free(sub_c, 12332)
    _free(sub_cv, 12332)
    _free(sub_hr, 12332)
    _free(sub_rlo, 12332)
    _free(sub_rhi, 12332)
    _free(esc_name, 12333)
    _free(nn_loc_name, 12333)
    _free(mac_name, 12334)
    _free(mac_body, 12334)
    _free(mac_blen, 12334)
    _free(mac_def, 12334)
    _free(mac_busy, 12334)
    _free(pp_active, 12335)
    _free(pp_taken, 12335)
    _free(in_is_pool, 12336)
    _free(in_pos, 12336)
    _free(in_end, 12336)
    _free(in_mac, 12336)
    _free(ft_tok, 12337)
    _free(ft_num, 12337)
    _free(ft_id, 12337)
    _free(ft_uns, 12337)
    _free(ft_nstr, 12337)
    _free(ft_line, 12337)
    _free(ft_sbuf, 12337)
    _free(ext_name, 12338)
    _free(ext_mod, 12338)
    _free(ext_ptr, 12338)
    _free(ext_bt, 12338)
    _free(imp_mod, 12338)
    _free(lmap_py, 12339)
    _free(lmap_c, 12339)
    _free(inc_dirs, 12339)
    _free(eu_calls, 12339)
    _free(eu_mod, 12339)
    _free(eu_read, 12339)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(304,377),(305,378),(306,379),(307,380),(308,382),(309,383),(311,384),(312,385),(314,388),(315,389),(316,390),(317,391),(318,393),(319,394),(321,395),(322,396),(324,399),(326,400),(327,401),(328,402),(329,404),(331,407),(333,408),(334,409),(335,410),(336,412),(338,415),(340,416),(341,417),(342,418),(343,420),(345,424),(346,425),(348,426),(349,427),(350,428),(352,429),(354,430),(355,432),(357,435),(358,436),(360,439),(361,440),(363,441),(365,442),(367,443),(369,444),(371,445),(373,446),(375,447),(377,448),(379,449),(381,450),(383,451),(385,452),(387,453),(389,454),(391,455),(393,456),(395,457),(397,460),(398,461),(399,462),(400,463),(402,464),(404,465),(406,466),(407,468),(408,469),(410,470),(412,471),(413,473),(414,474),(416,475),(418,476),(420,477),(422,478),(423,480),(424,481),(426,482),(428,483),(430,484),(431,486),(432,487),(434,488),(436,489),(438,490),(440,491),(442,492),(443,494),(447,495),(451,496),(452,497),(454,498),(456,499),(457,501),(461,502),(465,503),(469,504),(473,505),(477,506),(481,507),(483,510),(485,511),(486,512),(487,513),(488,514),(489,515),(490,516),(491,518),(492,520),(493,521),(494,522),(495,523),(496,524),(497,525),(498,526),(499,528),(500,529),(501,530),(502,531),(503,532),(504,533),(505,534),(506,535),(508,538),(510,539),(511,540),(512,541),(513,542),(514,543),(515,545),(516,546),(517,547),(518,548),(520,549),(521,551),(522,552),(523,553),(524,554),(525,555),(526,556),(527,557),(528,559),(529,560),(530,561),(531,562),(532,563),(533,564),(534,565),(535,566),(537,569),(539,570),(540,571),(541,572),(542,574),(543,575),(545,578),(546,579),(548,582),(550,583),(551,584),(552,585),(555,586),(556,587),(558,591),(560,592),(561,593),(562,594),(565,595),(566,596),(568,600),(569,601),(570,602),(571,603),(572,604),(577,605),(582,606),(583,608),(584,610),(586,611),(588,614),(589,615),(590,616),(593,619),(594,620),(595,621),(597,622),(599,623),(602,626),(603,627),(604,628),(606,629),(608,630),(610,631),(612,632),(615,635),(617,636),(618,637),(619,638),(620,639),(621,641),(622,642),(624,644),(626,648),(627,649),(628,650),(629,651),(630,652),(632,656),(633,657),(634,658),(635,659),(638,660),(639,662),(641,663),(643,666),(644,667),(645,668),(646,669),(647,670),(649,674),(650,675),(651,676),(652,677),(653,678),(655,682),(656,683),(657,686),(659,687),(661,688),(663,689),(665,690),(667,691),(669,692),(671,693),(673,694),(675,695),(677,696),(679,697),(681,698),(683,699),(685,700),(687,701),(689,702),(691,703),(693,704),(695,705),(697,706),(699,713),(700,714),(701,715),(702,716),(704,717),(705,719),(707,722),(709,723),(710,724),(713,726),(714,727),(716,731),(718,732),(719,733),(720,734),(721,735),(722,736),(723,738),(724,739),(725,740),(727,744),(728,745),(729,746),(730,747),(731,748),(733,752),(734,753),(735,754),(737,757),(739,758),(740,759),(741,760),(742,761),(744,763),(746,767),(748,768),(749,769),(750,770),(752,773),(753,774),(754,775),(755,776),(757,777),(758,779),(760,782),(762,783),(764,784),(765,785),(766,786),(767,787),(768,788),(769,790),(770,791),(772,795),(774,796),(776,797),(777,798),(778,799),(779,800),(780,801),(781,803),(782,804),(784,808),(785,809),(787,810),(789,811),(791,812),(795,813),(797,814),(799,815),(801,816),(803,817),(805,818),(807,819),(809,820),(811,821),(813,822),(815,823),(817,824),(819,825),(821,826),(823,827),(825,828),(827,829),(829,830),(831,831),(833,832),(835,833),(837,834),(839,835),(841,836),(843,837),(845,838),(848,839),(850,842),(852,843),(854,844),(855,845),(856,846),(857,847),(858,848),(859,849),(860,851),(861,852),(862,853),(863,854),(864,855),(866,858),(868,859),(869,860),(870,861),(872,862),(873,864),(874,865),(875,866),(876,867),(877,869),(878,870),(879,871),(880,872),(881,873),(883,876),(884,877),(885,878),(886,879),(887,880),(888,881),(889,882),(890,884),(892,887),(893,888),(894,889),(895,890),(896,891),(897,892),(898,893),(899,894),(901,895),(902,897),(903,898),(904,899),(905,900),(906,901),(907,904),(908,905),(909,907),(910,908),(911,909),(912,910),(913,912),(914,913),(915,915),(916,916),(917,917),(918,918),(919,919),(920,922),(922,925),(923,926),(924,927),(925,928),(926,929),(927,930),(928,932),(930,933),(931,934),(932,936),(933,937),(934,938),(935,939),(936,940),(937,943),(939,944),(941,947),(942,948),(943,949),(944,950),(945,951),(946,952),(948,956),(949,957),(950,958),(951,959),(952,960),(954,962),(956,966),(957,967),(958,968),(959,969),(960,970),(962,971),(963,973),(965,976),(966,977),(967,978),(968,979),(969,980),(970,981),(973,982),(976,983),(979,984),(982,985),(985,986),(986,987),(987,988),(988,989),(990,990),(991,991),(993,993),(994,995),(995,997),(997,1000),(998,1001),(999,1002),(1000,1003),(1002,1007),(1003,1008),(1005,1009),(1007,1010),(1009,1011),(1011,1014),(1012,1015),(1014,1016),(1016,1019),(1017,1020),(1019,1021),(1021,1022),(1023,1023),(1025,1026),(1026,1027),(1028,1028),(1030,1029),(1032,1032),(1033,1033),(1035,1036),(1037,1037),(1038,1038),(1039,1039),(1041,1040),(1043,1041),(1045,1042),(1047,1043),(1049,1044),(1051,1045),(1053,1046),(1054,1047),(1055,1048),(1056,1049),(1057,1050),(1058,1051),(1059,1052),(1060,1054),(1061,1056),(1062,1057),(1063,1058),(1064,1059),(1065,1060),(1066,1062),(1067,1064),(1069,1068),(1070,1069),(1071,1070),(1072,1071),(1074,1072),(1075,1074),(1077,1077),(1078,1078),(1079,1079),(1081,1080),(1083,1083),(1085,1084),(1086,1085),(1087,1086),(1088,1087),(1089,1088),(1090,1089),(1091,1091),(1092,1092),(1093,1093),(1094,1094),(1095,1095),(1096,1096),(1097,1097),(1098,1099),(1099,1100),(1100,1101),(1101,1102),(1102,1103),(1103,1104),(1104,1105),(1105,1106),(1107,1109),(1108,1110),(1109,1111),(1110,1112),(1113,1113),(1114,1114),(1115,1115),(1116,1116),(1119,1117),(1120,1118),(1122,1121),(1123,1122),(1124,1123),(1127,1126),(1129,1127),(1132,1130),(1134,1131),(1136,1132),(1137,1133),(1138,1134),(1140,1138),(1142,1139),(1143,1140),(1144,1141),(1145,1142),(1146,1144),(1147,1145),(1149,1148),(1151,1149),(1153,1150),(1154,1151),(1155,1152),(1156,1153),(1157,1154),(1159,1158),(1161,1159),(1162,1160),(1163,1161),(1164,1162),(1165,1163),(1166,1165),(1167,1166),(1168,1167),(1169,1168),(1170,1170),(1171,1171),(1172,1172),(1173,1173),(1174,1175),(1175,1176),(1176,1177),(1177,1178),(1179,1179),(1180,1181),(1181,1182),(1183,1184),(1184,1185),(1185,1186),(1186,1188),(1187,1190),(1189,1194),(1190,1195),(1192,1196),(1193,1197),(1195,1198),(1197,1199),(1199,1204),(1201,1205),(1202,1206),(1204,1207),(1205,1208),(1206,1209),(1207,1211),(1208,1212),(1209,1213),(1210,1214),(1211,1215),(1213,1216),(1214,1217),(1215,1218),(1216,1219),(1217,1221),(1218,1222),(1219,1224),(1220,1225),(1221,1226),(1222,1227),(1223,1228),(1224,1230),(1225,1231),(1226,1232),(1227,1233),(1228,1234),(1229,1235),(1230,1237),(1232,1239),(1233,1240),(1234,1242),(1235,1243),(1236,1244),(1237,1246),(1238,1247),(1240,1248),(1241,1249),(1242,1251),(1243,1252),(1244,1253),(1245,1254),(1246,1255),(1247,1256),(1248,1257),(1249,1258),(1250,1259),(1251,1260),(1252,1262),(1253,1263),(1254,1264),(1255,1265),(1256,1267),(1258,1268),(1259,1269),(1260,1270),(1261,1271),(1262,1272),(1263,1273),(1264,1275),(1265,1276),(1266,1277),(1267,1279),(1270,1281),(1271,1282),(1272,1283),(1273,1284),(1274,1287),(1275,1288),(1276,1289),(1277,1290),(1280,1291),(1281,1292),(1282,1294),(1283,1295),(1284,1296),(1285,1298),(1286,1299),(1287,1300),(1288,1302),(1289,1303),(1290,1305),(1291,1306),(1292,1307),(1293,1308),(1294,1309),(1295,1310),(1296,1311),(1297,1312),(1298,1313),(1299,1314),(1300,1315),(1301,1317),(1302,1318),(1303,1319),(1304,1321),(1305,1322),(1306,1323),(1307,1324),(1308,1325),(1309,1326),(1310,1327),(1311,1328),(1312,1330),(1313,1332),(1314,1333),(1315,1335),(1316,1336),(1317,1337),(1318,1339),(1319,1340),(1321,1343),(1323,1344),(1324,1345),(1326,1346),(1327,1347),(1328,1348),(1329,1350),(1330,1351),(1331,1352),(1332,1353),(1333,1354),(1335,1355),(1336,1357),(1339,1358),(1342,1359),(1347,1360),(1349,1363),(1351,1364),(1352,1365),(1353,1366),(1354,1367),(1355,1368),(1357,1369),(1358,1370),(1359,1371),(1360,1372),(1361,1373),(1362,1374),(1364,1375),(1365,1376),(1366,1377),(1369,1378),(1371,1380),(1372,1381),(1373,1382),(1374,1383),(1375,1385),(1376,1386),(1377,1387),(1378,1388),(1379,1389),(1381,1391),(1382,1394),(1384,1396),(1385,1399),(1386,1400),(1388,1403),(1390,1404),(1391,1405),(1392,1406),(1393,1407),(1394,1408),(1396,1409),(1397,1410),(1398,1411),(1399,1412),(1400,1413),(1401,1414),(1403,1415),(1404,1416),(1405,1417),(1407,1419),(1408,1421),(1410,1423),(1411,1426),(1412,1427),(1414,1430),(1416,1431),(1417,1432),(1418,1433),(1419,1434),(1420,1435),(1422,1436),(1423,1437),(1424,1438),(1425,1439),(1426,1440),(1427,1441),(1429,1442),(1432,1443),(1433,1444),(1434,1445),(1435,1446),(1436,1447),(1438,1448),(1441,1449),(1443,1451),(1444,1454),(1445,1455),(1447,1458),(1449,1459),(1450,1460),(1451,1461),(1452,1462),(1453,1463),(1455,1464),(1456,1465),(1457,1466),(1458,1467),(1461,1468),(1464,1469),(1467,1470),(1471,1471),(1472,1472),(1473,1473),(1474,1474),(1475,1475),(1477,1476),(1479,1477),(1482,1478),(1484,1480),(1486,1481),(1488,1482),(1491,1483),(1492,1485),(1493,1487),(1494,1488),(1496,1491),(1498,1492),(1499,1493),(1500,1494),(1501,1495),(1502,1496),(1504,1497),(1505,1498),(1506,1499),(1507,1500),(1508,1501),(1509,1502),(1510,1503),(1511,1504),(1512,1505),(1513,1506),(1514,1507),(1515,1508),(1517,1510),(1518,1513),(1519,1514),(1521,1517),(1523,1518),(1524,1519),(1525,1520),(1526,1521),(1527,1522),(1529,1523),(1530,1524),(1531,1525),(1532,1526),(1533,1527),(1534,1528),(1535,1529),(1537,1531),(1538,1534),(1539,1535),(1541,1538),(1543,1539),(1544,1540),(1545,1541),(1546,1542),(1547,1543),(1549,1544),(1550,1545),(1551,1546),(1552,1547),(1553,1548),(1555,1550),(1556,1553),(1557,1554),(1559,1557),(1561,1558),(1562,1559),(1563,1560),(1564,1561),(1565,1562),(1567,1563),(1568,1564),(1569,1565),(1570,1566),(1571,1567),(1572,1568),(1573,1569),(1575,1571),(1576,1574),(1577,1575),(1579,1578),(1581,1579),(1582,1580),(1583,1581),(1584,1582),(1585,1583),(1587,1584),(1588,1585),(1589,1586),(1590,1587),(1591,1588),(1592,1589),(1594,1590),(1595,1591),(1596,1592),(1597,1593),(1599,1595),(1600,1598),(1601,1599),(1603,1602),(1605,1603),(1606,1604),(1607,1605),(1608,1606),(1609,1607),(1611,1608),(1612,1609),(1613,1610),(1614,1611),(1615,1612),(1616,1613),(1618,1614),(1619,1615),(1620,1616),(1621,1617),(1623,1619),(1624,1622),(1625,1623),(1627,1626),(1629,1627),(1630,1628),(1631,1629),(1633,1630),(1634,1631),(1635,1632),(1636,1633),(1637,1634),(1639,1635),(1640,1636),(1641,1637),(1642,1638),(1644,1639),(1645,1640),(1646,1641),(1647,1642),(1648,1644),(1649,1645),(1651,1646),(1652,1647),(1653,1648),(1654,1649),(1655,1650),(1656,1652),(1657,1653),(1659,1656),(1661,1657),(1662,1658),(1663,1659),(1664,1661),(1666,1664),(1668,1665),(1669,1666),(1670,1667),(1671,1668),(1672,1669),(1673,1670),(1674,1671),(1675,1672),(1676,1673),(1677,1674),(1678,1675),(1679,1676),(1680,1677),(1681,1678),(1682,1679),(1683,1680),(1684,1681),(1685,1684),(1686,1686),(1687,1687),(1688,1688),(1689,1689),(1690,1690),(1691,1691),(1693,1692),(1694,1693),(1695,1695),(1696,1696),(1697,1697),(1698,1698),(1699,1699),(1702,1700),(1703,1701),(1704,1702),(1706,1703),(1707,1704),(1708,1706),(1709,1707),(1710,1708),(1711,1709),(1712,1710),(1713,1711),(1715,1712),(1716,1713),(1717,1716),(1718,1717),(1719,1718),(1721,1719),(1722,1720),(1723,1722),(1724,1724),(1725,1725),(1726,1726),(1727,1727),(1728,1728),(1730,1729),(1731,1730),(1732,1731),(1734,1733),(1735,1734),(1738,1736),(1739,1738),(1740,1739),(1742,1743),(1744,1744),(1745,1745),(1746,1746),(1747,1747),(1748,1748),(1749,1749),(1750,1750),(1751,1751),(1752,1752),(1753,1753),(1756,1755),(1757,1756),(1760,1758),(1761,1759),(1762,1760),(1763,1761),(1765,1762),(1766,1764),(1767,1765),(1768,1766),(1771,1767),(1773,1769),(1774,1770),(1775,1772),(1776,1774),(1777,1775),(1778,1776),(1781,1777),(1783,1778),(1784,1779),(1785,1780),(1788,1781),(1789,1782),(1790,1783),(1793,1784),(1794,1785),(1795,1786),(1796,1789),(1797,1791),(1800,1792),(1801,1793),(1802,1795),(1803,1796),(1804,1797),(1805,1798),(1806,1799),(1807,1801),(1811,1802),(1815,1803),(1816,1804),(1817,1805),(1818,1806),(1819,1807),(1820,1808),(1821,1809),(1822,1810),(1823,1811),(1824,1812),(1825,1816),(1829,1817),(1830,1818),(1831,1819),(1832,1820),(1834,1825),(1835,1826),(1836,1827),(1837,1828),(1839,1829),(1840,1831),(1842,1834),(1843,1835),(1844,1836),(1845,1837),(1848,1838),(1849,1839),(1851,1842),(1853,1843),(1855,1844),(1856,1845),(1858,1846),(1860,1847),(1862,1848),(1864,1849),(1866,1850),(1868,1851),(1870,1852),(1872,1853),(1874,1854),(1876,1855),(1878,1856),(1880,1857),(1881,1858),(1882,1860),(1883,1861),(1884,1862),(1885,1863),(1886,1864),(1887,1865),(1888,1866),(1889,1867),(1890,1868),(1891,1869),(1892,1870),(1893,1871),(1894,1873),(1895,1874),(1896,1875),(1897,1876),(1898,1877),(1899,1878),(1900,1879),(1901,1880),(1902,1881),(1903,1882),(1904,1883),(1905,1884),(1906,1886),(1907,1887),(1908,1888),(1909,1889),(1910,1890),(1911,1891),(1912,1892),(1913,1893),(1914,1894),(1915,1895),(1916,1896),(1917,1897),(1918,1899),(1919,1900),(1920,1901),(1921,1902),(1923,1905),(1924,1906),(1925,1907),(1929,1908),(1930,1909),(1933,1910),(1934,1911),(1935,1912),(1936,1913),(1937,1914),(1940,1915),(1941,1916),(1942,1917),(1943,1918),(1944,1919),(1946,1922),(1948,1923),(1949,1924),(1951,1925),(1952,1926),(1953,1927),(1954,1928),(1955,1929),(1956,1930),(1957,1931),(1958,1932),(1959,1933),(1960,1934),(1961,1935),(1962,1936),(1963,1937),(1964,1938),(1965,1939),(1966,1940),(1967,1941),(1968,1942),(1969,1943),(1971,1947),(1973,1948),(1974,1949),(1975,1950),(1976,1951),(1977,1952),(1978,1953),(1979,1954),(1980,1955),(1981,1956),(1982,1957),(1983,1958),(1984,1959),(1985,1961),(1986,1962),(1987,1963),(1988,1964),(1989,1965),(1990,1966),(1991,1967),(1992,1968),(1993,1969),(1994,1970),(1995,1971),(1996,1973),(1997,1974),(1998,1975),(1999,1976),(2000,1977),(2001,1978),(2003,1979),(2004,1980),(2005,1981),(2006,1982),(2007,1983),(2008,1985),(2009,1986),(2010,1987),(2011,1988),(2012,1989),(2013,1990),(2014,1991),(2015,1992),(2016,1993),(2017,1994),(2020,1996),(2021,1999),(2022,2000),(2023,2001),(2024,2002),(2025,2003),(2026,2005),(2027,2006),(2029,2007),(2030,2008),(2031,2009),(2032,2010),(2033,2011),(2034,2012),(2035,2013),(2037,2015),(2038,2016),(2039,2017),(2040,2018),(2041,2019),(2042,2020),(2043,2021),(2045,2023),(2046,2024),(2047,2025),(2048,2026),(2049,2027),(2050,2028),(2051,2029),(2052,2030),(2055,2032),(2056,2033),(2059,2035),(2060,2036),(2061,2037),(2062,2038),(2064,2039),(2065,2041),(2069,2042),(2071,2043),(2072,2045),(2073,2046),(2074,2047),(2076,2048),(2077,2049),(2078,2050),(2079,2051),(2080,2052),(2081,2053),(2082,2054),(2083,2057),(2084,2059),(2085,2060),(2086,2062),(2088,2063),(2089,2064),(2090,2065),(2092,2069),(2093,2070),(2094,2071),(2095,2072),(2096,2073),(2097,2075),(2098,2076),(2099,2077),(2100,2078),(2101,2079),(2102,2080),(2103,2081),(2104,2082),(2105,2083),(2106,2084),(2107,2085),(2108,2087),(2109,2088),(2110,2089),(2112,2090),(2113,2093),(2114,2094),(2115,2095),(2116,2096),(2118,2097),(2119,2099),(2120,2100),(2121,2101),(2122,2102),(2123,2103),(2124,2105),(2125,2107),(2126,2108),(2127,2109),(2128,2110),(2129,2111),(2130,2113),(2131,2116),(2132,2117),(2133,2118),(2134,2119),(2135,2120),(2136,2121),(2138,2122),(2139,2124),(2140,2125),(2141,2126),(2142,2127),(2145,2128),(2146,2129),(2148,2130),(2149,2131),(2150,2133),(2151,2134),(2152,2136),(2153,2137),(2154,2138),(2155,2139),(2156,2140),(2158,2141),(2160,2142),(2161,2143),(2163,2144),(2164,2145),(2165,2146),(2166,2148),(2167,2149),(2168,2150),(2169,2151),(2170,2152),(2171,2153),(2172,2154),(2173,2155),(2174,2157),(2175,2158),(2176,2159),(2177,2160),(2178,2161),(2179,2162),(2181,2163),(2182,2164),(2183,2165),(2184,2167),(2185,2168),(2186,2170),(2187,2171),(2191,2172),(2194,2173),(2196,2174),(2198,2175),(2202,2176),(2204,2177),(2205,2178),(2206,2179),(2207,2180),(2211,2181),(2214,2182),(2216,2183),(2218,2184),(2219,2185),(2220,2186),(2221,2187),(2222,2188),(2223,2189),(2224,2190),(2225,2191),(2226,2193),(2227,2194),(2229,2195),(2230,2196),(2231,2197),(2232,2198),(2233,2199),(2234,2201),(2235,2205),(2237,2208),(2238,2209),(2240,2210),(2242,2211),(2244,2212),(2246,2215),(2247,2216),(2249,2217),(2251,2218),(2253,2219),(2255,2220),(2257,2223),(2259,2224),(2260,2225),(2265,2226),(2266,2228),(2267,2229),(2268,2230),(2269,2231),(2270,2232),(2271,2233),(2272,2234),(2273,2235),(2274,2237),(2275,2238),(2278,2239),(2279,2240),(2280,2241),(2281,2242),(2283,2244),(2284,2245),(2285,2246),(2286,2247),(2288,2251),(2290,2252),(2291,2253),(2292,2254),(2293,2255),(2294,2256),(2295,2257),(2297,2260),(2299,2261),(2300,2262),(2303,2263),(2309,2266),(2310,2267),(2312,2268),(2314,2271),(2315,2272),(2317,2273),(2319,2276),(2320,2277),(2322,2278),(2324,2281),(2325,2282),(2326,2283),(2327,2284),(2329,2286),(2331,2290),(2332,2291),(2334,2294),(2336,2295),(2337,2296),(2338,2297),(2339,2298),(2340,2299),(2342,2301),(2343,2303),(2344,2305),(2345,2306),(2346,2307),(2347,2308),(2348,2309),(2349,2310),(2350,2311),(2351,2312),(2352,2313),(2353,2314),(2354,2315),(2355,2317),(2357,2319),(2358,2321),(2359,2323),(2360,2324),(2361,2325),(2362,2326),(2363,2327),(2365,2328),(2367,2329),(2368,2331),(2369,2332),(2370,2333),(2371,2334),(2372,2335),(2373,2336),(2374,2337),(2375,2338),(2376,2339),(2377,2341),(2378,2342),(2379,2344),(2380,2345),(2381,2346),(2382,2348),(2383,2349),(2384,2350),(2385,2352),(2386,2353),(2388,2354),(2389,2356),(2390,2357),(2391,2358),(2392,2359),(2394,2360),(2395,2362),(2397,2363),(2398,2365),(2399,2368),(2400,2371),(2401,2372),(2402,2373),(2403,2374),(2404,2375),(2405,2376),(2406,2377),(2407,2378),(2408,2379),(2410,2380),(2412,2382),(2413,2383),(2414,2384),(2415,2385),(2416,2387),(2417,2388),(2418,2389),(2419,2390),(2420,2391),(2421,2392),(2422,2395),(2423,2396),(2424,2397),(2425,2398),(2426,2399),(2427,2400),(2428,2402),(2429,2403),(2430,2404),(2431,2407),(2432,2408),(2433,2409),(2434,2410),(2435,2411),(2438,2412),(2440,2414),(2441,2415),(2442,2416),(2443,2417),(2444,2418),(2445,2420),(2446,2421),(2447,2422),(2448,2423),(2449,2424),(2450,2425),(2451,2426),(2452,2427),(2455,2428),(2456,2429),(2457,2431),(2458,2432),(2459,2433),(2460,2434),(2461,2435),(2462,2436),(2463,2437),(2466,2438),(2467,2439),(2469,2442),(2470,2443),(2471,2444),(2473,2445),(2474,2446),(2477,2447),(2478,2448),(2479,2451),(2480,2452),(2481,2453),(2482,2454),(2483,2455),(2484,2456),(2485,2457),(2488,2458),(2491,2459),(2492,2460),(2495,2461),(2496,2463),(2497,2464),(2498,2465),(2499,2466),(2500,2468),(2501,2469),(2502,2470),(2503,2471),(2504,2472),(2505,2473),(2507,2475),(2508,2476),(2511,2477),(2515,2478),(2518,2479),(2520,2481),(2522,2483),(2523,2485),(2524,2486),(2525,2490),(2526,2491),(2527,2492),(2528,2493),(2529,2494),(2530,2495),(2532,2497),(2533,2498),(2534,2500),(2536,2501),(2538,2502),(2539,2503),(2540,2504),(2541,2505),(2542,2506),(2543,2510),(2544,2511),(2545,2512),(2546,2513),(2547,2514),(2548,2515),(2549,2516),(2550,2517),(2551,2518),(2552,2519),(2554,2520),(2555,2522),(2556,2523),(2557,2524),(2559,2525),(2560,2527),(2561,2528),(2563,2530),(2564,2531),(2566,2532),(2567,2534),(2568,2536),(2570,2537),(2571,2538),(2572,2539),(2573,2540),(2575,2541),(2577,2542),(2578,2544),(2579,2545),(2580,2546),(2581,2547),(2582,2548),(2583,2549),(2584,2550),(2585,2551),(2586,2553),(2587,2554),(2589,2555),(2590,2557),(2591,2558),(2592,2559),(2593,2560),(2595,2561),(2596,2563),(2598,2564),(2599,2566),(2600,2568),(2601,2569),(2602,2570),(2603,2572),(2604,2573),(2605,2574),(2606,2575),(2607,2576),(2608,2577),(2609,2578),(2611,2579),(2612,2580),(2613,2581),(2614,2583),(2615,2584),(2616,2585),(2617,2586),(2618,2587),(2619,2588),(2620,2589),(2621,2590),(2622,2591),(2623,2592),(2624,2593),(2626,2594),(2629,2596),(2630,2598),(2631,2600),(2632,2601),(2633,2602),(2634,2603),(2635,2604),(2636,2605),(2637,2606),(2638,2607),(2639,2608),(2640,2609),(2641,2610),(2642,2611),(2643,2612),(2645,2613),(2646,2614),(2647,2616),(2648,2618),(2649,2620),(2650,2621),(2651,2625),(2652,2626),(2653,2627),(2654,2628),(2655,2629),(2656,2630),(2658,2631),(2661,2632),(2662,2633),(2663,2634),(2664,2636),(2665,2637),(2666,2638),(2667,2639),(2668,2640),(2669,2641),(2670,2642),(2671,2643),(2672,2644),(2673,2645),(2676,2646),(2679,2648),(2681,2649),(2682,2650),(2683,2651),(2684,2654),(2687,2655),(2688,2656),(2689,2657),(2690,2660),(2691,2661),(2692,2662),(2693,2663),(2694,2664),(2695,2665),(2696,2666),(2697,2667),(2698,2669),(2699,2670),(2700,2671),(2701,2672),(2702,2673),(2703,2674),(2704,2675),(2705,2676),(2706,2677),(2707,2678),(2708,2679),(2709,2682),(2710,2683),(2711,2684),(2712,2688),(2713,2689),(2715,2690),(2719,2691),(2723,2692),(2727,2693),(2731,2694),(2735,2695),(2739,2696),(2740,2697),(2742,2698),(2746,2699),(2750,2700),(2754,2701),(2758,2702),(2762,2703),(2766,2704),(2770,2705),(2774,2706),(2778,2707),(2782,2708),(2786,2709),(2790,2710),(2794,2711),(2798,2713),(2799,2714),(2800,2715),(2802,2719),(2803,2720),(2804,2721),(2805,2722),(2806,2723),(2807,2724),(2808,2725),(2809,2726),(2810,2727),(2811,2729),(2813,2735),(2814,2736),(2815,2737),(2816,2738),(2818,2739),(2819,2741),(2821,2744),(2823,2745),(2824,2746),(2825,2747),(2826,2748),(2827,2749),(2828,2750),(2829,2751),(2830,2753),(2831,2754),(2832,2755),(2833,2756),(2834,2757),(2835,2758),(2837,2761),(2839,2762),(2840,2763),(2841,2764),(2842,2765),(2843,2766),(2844,2768),(2845,2769),(2846,2770),(2847,2771),(2848,2772),(2850,2775),(2851,2776),(2853,2777),(2855,2780),(2856,2781),(2857,2782),(2858,2783),(2859,2784),(2860,2785),(2861,2787),(2863,2790),(2864,2791),(2866,2792),(2868,2793),(2870,2796),(2871,2797),(2872,2798),(2874,2800),(2875,2801),(2876,2802),(2878,2806),(2879,2807),(2880,2808),(2882,2810),(2887,2811),(2888,2812),(2889,2813),(2891,2817),(2893,2818),(2894,2819),(2895,2820),(2896,2822),(2898,2825),(2899,2826),(2901,2827),(2903,2828),(2905,2829),(2907,2830),(2909,2833),(2910,2834),(2912,2835),(2914,2836),(2916,2839),(2917,2840),(2919,2843),(2920,2844),(2922,2847),(2923,2848),(2925,2849),(2927,2850),(2929,2853),(2930,2854),(2932,2855),(2934,2856),(2936,2857),(2938,2858),(2940,2859),(2942,2860),(2944,2863),(2945,2864),(2947,2865),(2949,2866),(2950,2867),(2952,2868),(2954,2869),(2956,2870),(2958,2871),(2960,2874),(2961,2875),(2963,2878),(2965,2879),(2966,2880),(2967,2881),(2969,2882),(2970,2884),(2971,2885),(2972,2886),(2973,2888),(2974,2889),(2975,2890),(2977,2893),(2979,2894),(2980,2895),(2981,2896),(2984,2897),(2985,2898),(2986,2899),(2988,2900),(2990,2903),(2991,2904),(2992,2905),(2993,2906),(2994,2908),(2995,2909),(2996,2910),(3000,2912),(3005,2916),(3006,2917),(3009,2918),(3010,2919),(3011,2920),(3014,2922),(3016,2926),(3017,2927),(3020,2928),(3021,2929),(3022,2930),(3026,2932),(3029,2937),(3030,2938),(3032,2939),(3034,2940),(3036,2944),(3037,2945),(3039,2946),(3041,2947),(3042,2948),(3043,2949),(3045,2950),(3046,2951),(3047,2952),(3048,2953),(3049,2954),(3050,2955),(3051,2956),(3053,2957),(3055,2958),(3056,2960),(3057,2961),(3058,2962),(3059,2963),(3060,2964),(3061,2965),(3062,2966),(3064,2967),(3066,2969),(3068,2972),(3069,2973),(3071,2974),(3073,2975),(3074,2976),(3075,2977),(3076,2978),(3077,2979),(3078,2980),(3080,2981),(3081,2983),(3083,2984),(3085,2985),(3087,2989),(3088,2990),(3090,2993),(3091,2994),(3093,2995),(3095,2998),(3096,2999),(3098,3000),(3099,3001),(3101,3002),(3103,3005),(3104,3006),(3105,3007),(3106,3008),(3108,3009),(3110,3010),(3111,3012),(3113,3013),(3115,3016),(3116,3017),(3118,3018),(3119,3019),(3120,3020),(3122,3021),(3124,3022),(3125,3024),(3127,3025),(3128,3026),(3130,3029),(3131,3030),(3133,3031),(3135,3032),(3137,3035),(3138,3036),(3140,3037),(3142,3038),(3144,3041),(3145,3042),(3147,3043),(3149,3044),(3151,3047),(3152,3048),(3154,3049),(3156,3052),(3157,3053),(3158,3054),(3160,3055),(3162,3056),(3164,3059),(3166,3060),(3167,3061),(3168,3062),(3169,3063),(3171,3065),(3172,3066),(3173,3067),(3175,3071),(3176,3072),(3177,3073),(3178,3074),(3179,3075),(3180,3076),(3181,3077),(3182,3078),(3183,3080),(3185,3084),(3186,3085),(3187,3086),(3188,3087),(3189,3088),(3190,3089),(3191,3090),(3192,3091),(3193,3093),(3195,3097),(3196,3098),(3201,3099),(3204,3100),(3206,3101),(3207,3102),(3208,3103),(3210,3105),(3211,3106),(3212,3107),(3214,3111),(3215,3112),(3218,3113),(3221,3114),(3222,3115),(3223,3116),(3224,3117),(3226,3119),(3227,3120),(3228,3121),(3230,3125),(3231,3126),(3236,3127),(3239,3128),(3241,3129),(3242,3130),(3243,3131),(3245,3133),(3246,3134),(3247,3135),(3249,3139),(3250,3140),(3253,3141),(3256,3142),(3257,3143),(3258,3144),(3259,3145),(3261,3147),(3262,3148),(3263,3149),(3265,3154),(3267,3155),(3268,3156),(3269,3157),(3270,3158),(3274,3159),(3275,3160),(3276,3161),(3282,3162),(3284,3164),(3285,3165),(3286,3166),(3287,3167),(3289,3170),(3290,3171),(3294,3172),(3295,3173),(3296,3174),(3299,3175),(3300,3176),(3301,3177),(3306,3178),(3310,3179),(3312,3181),(3313,3182),(3314,3183),(3315,3184),(3316,3185),(3317,3186),(3318,3187),(3319,3188),(3320,3189),(3322,3194),(3323,3195),(3324,3196),(3325,3197),(3326,3198),(3329,3199),(3330,3200),(3336,3202),(3341,3203),(3342,3204),(3345,3207),(3346,3208),(3349,3209),(3350,3210),(3353,3211),(3354,3212),(3362,3214),(3363,3215),(3368,3216),(3369,3217),(3371,3218),(3373,3219),(3376,3225),(3378,3226),(3379,3227),(3380,3228),(3381,3230),(3382,3231),(3383,3232),(3384,3233),(3386,3236),(3388,3237),(3390,3238),(3391,3239),(3392,3240),(3393,3241),(3395,3242),(3397,3243),(3399,3247),(3401,3248),(3402,3249),(3403,3250),(3404,3252),(3405,3253),(3408,3254),(3411,3255),(3412,3256),(3414,3257),(3415,3258),(3418,3259),(3419,3260),(3421,3261),(3424,3262),(3425,3263),(3426,3265),(3427,3266),(3429,3267),(3432,3268),(3433,3269),(3434,3271),(3435,3272),(3436,3273),(3439,3274),(3440,3275),(3442,3276),(3445,3277),(3446,3278),(3447,3280),(3448,3281),(3453,3282),(3456,3283),(3457,3284),(3458,3285),(3463,3287),(3464,3289),(3465,3290),(3466,3291),(3467,3293),(3468,3294),(3470,3295),(3471,3296),(3472,3297),(3473,3298),(3474,3299),(3475,3301),(3476,3302),(3477,3303),(3478,3304),(3483,3305),(3484,3307),(3485,3308),(3486,3309),(3487,3310),(3488,3311),(3489,3313),(3490,3314),(3492,3317),(3493,3318),(3494,3319),(3497,3320),(3498,3321),(3499,3323),(3500,3324),(3501,3325),(3502,3326),(3503,3328),(3504,3329),(3506,3330),(3507,3331),(3508,3332),(3509,3334),(3510,3335),(3511,3336),(3516,3337),(3517,3339),(3518,3340),(3520,3342),(3522,3347),(3524,3348),(3526,3349),(3527,3350),(3528,3351),(3531,3352),(3534,3353),(3535,3354),(3538,3355),(3542,3356),(3544,3357),(3546,3358),(3547,3359),(3548,3360),(3550,3361),(3551,3362),(3554,3363),(3556,3364),(3559,3365),(3564,3366),(3565,3367),(3566,3369),(3567,3370),(3568,3371),(3569,3372),(3570,3373),(3573,3374),(3574,3375),(3576,3376),(3579,3377),(3583,3378),(3585,3379),(3590,3380),(3594,3381),(3595,3382),(3598,3383),(3599,3384),(3601,3385),(3604,3386),(3608,3387),(3610,3388),(3615,3389),(3619,3390),(3620,3391),(3623,3392),(3624,3393),(3626,3394),(3629,3395),(3633,3396),(3635,3397),(3640,3398),(3643,3399),(3648,3401),(3651,3402),(3652,3403),(3655,3404),(3659,3405),(3661,3406),(3666,3407),(3667,3409),(3668,3410),(3669,3411),(3671,3412),(3672,3413),(3673,3414),(3674,3415),(3675,3416),(3676,3417),(3678,3418),(3679,3419),(3680,3420),(3682,3425),(3684,3426),(3686,3427),(3687,3428),(3688,3429),(3689,3430),(3690,3432),(3691,3433),(3692,3434),(3693,3437),(3694,3438),(3695,3439),(3696,3440),(3699,3441),(3700,3443),(3701,3444),(3702,3445),(3703,3446),(3706,3447),(3707,3451),(3708,3452),(3709,3453),(3713,3454),(3714,3455),(3715,3456),(3722,3458),(3724,3459),(3727,3460),(3729,3461),(3735,3462),(3737,3465),(3741,3467),(3742,3469),(3743,3470),(3744,3471),(3750,3472),(3751,3474),(3753,3475),(3755,3476),(3756,3477),(3757,3478),(3762,3479),(3767,3480),(3772,3481),(3773,3482),(3774,3483),(3782,3485),(3786,3488),(3787,3489),(3788,3490),(3789,3491),(3790,3492),(3792,3493),(3797,3494),(3800,3495),(3801,3497),(3802,3498),(3805,3499),(3809,3500),(3811,3501),(3812,3502),(3813,3503),(3815,3504),(3816,3505),(3819,3506),(3821,3507),(3824,3508),(3829,3509),(3830,3510),(3831,3514),(3832,3515),(3833,3516),(3834,3517),(3835,3518),(3839,3519),(3840,3520),(3843,3521),(3847,3522),(3850,3524),(3854,3526),(3855,3527),(3856,3528),(3860,3529),(3861,3530),(3864,3531),(3868,3532),(3871,3534),(3875,3536),(3876,3537),(3877,3538),(3881,3539),(3882,3540),(3885,3541),(3889,3542),(3892,3544),(3896,3546),(3897,3547),(3903,3548),(3909,3549),(3915,3550),(3916,3551),(3917,3552),(3923,3553),(3924,3554),(3925,3555),(3926,3556),(3935,3557),(3936,3558),(3937,3559),(3941,3560),(3942,3561),(3946,3562),(3950,3563),(3953,3565),(3957,3567),(3958,3568),(3959,3569),(3968,3570),(3969,3571),(3970,3572),(3974,3573),(3975,3574),(3979,3575),(3983,3576),(3986,3578),(3990,3580),(3991,3581),(3995,3582),(3996,3583),(4001,3585),(4005,3587),(4006,3590),(4007,3591),(4008,3592),(4010,3593),(4011,3594),(4013,3597),(4014,3598),(4015,3599),(4016,3600),(4017,3601),(4018,3604),(4019,3605),(4020,3606),(4022,3607),(4027,3608),(4030,3609),(4031,3611),(4032,3612),(4035,3613),(4039,3614),(4041,3615),(4042,3616),(4043,3617),(4044,3618),(4045,3620),(4046,3621),(4047,3622),(4049,3623),(4050,3624),(4051,3625),(4052,3626),(4053,3627),(4054,3628),(4056,3629),(4057,3630),(4058,3631),(4060,3634),(4062,3635),(4063,3636),(4064,3637),(4065,3638),(4066,3639),(4067,3640),(4068,3641),(4069,3642),(4070,3643),(4071,3644),(4072,3645),(4073,3646),(4074,3647),(4075,3648),(4076,3649),(4077,3650),(4078,3651),(4079,3652),(4080,3653),(4081,3654),(4082,3655),(4083,3657),(4086,3658),(4088,3659),(4090,3660),(4092,3661),(4095,3662),(4098,3663),(4101,3664),(4106,3665),(4110,3666),(4113,3667),(4114,3668),(4115,3669),(4116,3670),(4117,3671),(4118,3672),(4119,3673),(4120,3674),(4121,3676),(4122,3678),(4124,3679),(4125,3680),(4126,3681),(4127,3682),(4128,3684),(4129,3685),(4130,3686),(4131,3687),(4132,3688),(4133,3689),(4134,3690),(4135,3691),(4136,3692),(4137,3693),(4138,3694),(4139,3695),(4140,3696),(4141,3697),(4142,3698),(4143,3699),(4144,3701),(4145,3703),(4147,3704),(4149,3705),(4151,3706),(4153,3707),(4155,3708),(4157,3711),(4158,3712),(4163,3715),(4164,3716),(4169,3717),(4174,3718),(4175,3719),(4176,3720),(4180,3721),(4184,3722),(4190,3723),(4194,3726),(4195,3727),(4198,3728),(4201,3729),(4202,3730),(4203,3731),(4205,3732),(4207,3733),(4210,3734),(4212,3738),(4213,3739),(4214,3740),(4215,3741),(4217,3742),(4218,3744),(4220,3747),(4221,3748),(4222,3749),(4223,3750),(4225,3751),(4226,3753),(4228,3756),(4229,3757),(4230,3758),(4231,3759),(4233,3760),(4234,3762),(4236,3765),(4238,3766),(4240,3767),(4241,3768),(4242,3769),(4243,3771),(4245,3774),(4249,3775),(4250,3776),(4251,3777),(4252,3778),(4253,3779),(4254,3780),(4255,3781),(4256,3782),(4259,3783),(4262,3784),(4263,3785),(4264,3786),(4265,3787),(4266,3788),(4267,3789),(4268,3791),(4269,3792),(4273,3795),(4277,3796),(4278,3797),(4279,3798),(4280,3799),(4281,3800),(4282,3801),(4283,3802),(4284,3803),(4287,3804),(4290,3805),(4291,3806),(4292,3807),(4293,3808),(4294,3809),(4295,3810),(4296,3812),(4297,3813),(4301,3816),(4303,3817),(4304,3818),(4305,3819),(4306,3821),(4308,3824),(4309,3825),(4310,3826),(4314,3829),(4317,3830),(4320,3831),(4323,3832),(4325,3833),(4328,3834),(4334,3837),(4335,3838),(4336,3839),(4340,3842),(4341,3843),(4342,3844),(4346,3847),(4347,3848),(4350,3849),(4353,3850),(4354,3851),(4355,3852),(4357,3853),(4359,3854),(4362,3855),(4364,3858),(4366,3859),(4367,3860),(4368,3861),(4369,3862),(4371,3863),(4373,3864),(4375,3865),(4377,3866),(4379,3868),(4380,3869),(4381,3870),(4382,3871),(4383,3872),(4384,3873),(4385,3874),(4386,3875),(4387,3876),(4388,3877),(4389,3878),(4390,3879),(4391,3880),(4392,3881),(4393,3882),(4394,3884),(4395,3885),(4396,3886),(4397,3887),(4398,3888),(4399,3889),(4400,3890),(4401,3891),(4402,3892),(4403,3893),(4404,3894),(4405,3895),(4406,3896),(4408,3898),(4409,3899),(4410,3900),(4411,3902),(4412,3903),(4415,3906),(4416,3907),(4418,3910),(4419,3911),(4420,3912),(4421,3913),(4423,3914),(4424,3916),(4426,3919),(4427,3920),(4428,3921),(4429,3922),(4431,3923),(4432,3925),(4434,3928),(4436,3929),(4437,3930),(4438,3931),(4439,3932),(4440,3933),(4441,3934),(4442,3935),(4444,3936),(4445,3938),(4446,3939),(4447,3940),(4449,3941),(4451,3942),(4452,3944),(4453,3945),(4454,3946),(4455,3947),(4456,3948),(4459,3949),(4460,3951),(4462,3952),(4463,3953),(4464,3955),(4465,3956),(4466,3957),(4467,3958),(4468,3959),(4469,3960),(4471,3961),(4472,3962),(4473,3963),(4474,3964),(4475,3965),(4476,3966),(4477,3967),(4478,3968),(4479,3969),(4480,3970),(4481,3972),(4482,3973),(4483,3974),(4485,3975),(4486,3976),(4487,3977),(4488,3978),(4489,3979),(4490,3980),(4491,3981),(4492,3983),(4494,3986),(4495,3988),(4496,3989),(4497,3990),(4498,3993),(4502,3994),(4503,3995),(4504,3996),(4505,3998),(4507,3999),(4509,4003),(4510,4004),(4511,4005),(4512,4006),(4514,4008),(4515,4009),(4517,4010),(4519,4013),(4520,4014),(4521,4015),(4522,4016),(4523,4017),(4525,4019),(4526,4020),(4528,4021),(4529,4022),(4531,4023),(4533,4026),(4534,4027),(4535,4028),(4537,4029),(4538,4030),(4540,4031),(4542,4034),(4544,4035),(4545,4036),(4546,4037),(4547,4038),(4548,4039),(4549,4040),(4550,4041),(4551,4042),(4552,4043),(4553,4044),(4554,4045),(4555,4046),(4556,4048),(4557,4049),(4558,4050),(4559,4051),(4560,4052),(4561,4053),(4562,4055),(4563,4056),(4564,4057),(4565,4058),(4566,4059),(4567,4060),(4568,4061),(4570,4064),(4571,4065),(4572,4066),(4573,4067),(4574,4069),(4575,4070),(4577,4071),(4578,4072),(4579,4073),(4581,4075),(4582,4077),(4584,4080),(4586,4081),(4587,4082),(4588,4083),(4589,4084),(4590,4085),(4593,4086),(4594,4087),(4595,4088),(4596,4089),(4597,4090),(4598,4091),(4599,4092),(4600,4093),(4601,4094),(4602,4095),(4603,4096),(4604,4097),(4605,4098),(4606,4099),(4607,4100),(4608,4101),(4609,4102),(4610,4103),(4611,4104),(4612,4105),(4613,4106),(4614,4107),(4615,4108),(4616,4110),(4617,4111),(4618,4112),(4619,4113),(4620,4114),(4621,4116),(4622,4117),(4624,4118),(4625,4119),(4626,4120),(4627,4122),(4628,4123),(4630,4124),(4631,4125),(4632,4126),(4633,4128),(4634,4129),(4637,4130),(4638,4131),(4639,4132),(4640,4134),(4641,4135),(4643,4136),(4644,4137),(4645,4138),(4646,4140),(4647,4141),(4648,4142),(4651,4143),(4652,4145),(4653,4146),(4654,4147),(4655,4149),(4656,4150),(4658,4151),(4661,4152),(4662,4153),(4663,4154),(4664,4155),(4666,4156),(4667,4157),(4669,4158),(4671,4159),(4672,4162),(4673,4164),(4674,4165),(4675,4166),(4676,4167),(4677,4168),(4678,4169),(4679,4170),(4680,4171),(4681,4172),(4682,4174),(4683,4175),(4684,4178),(4685,4179),(4686,4180),(4687,4182),(4688,4183),(4689,4184),(4690,4186),(4691,4187),(4692,4188),(4693,4189),(4694,4190),(4695,4191),(4696,4192),(4697,4193),(4698,4194),(4699,4195),(4700,4196),(4701,4198),(4702,4199),(4703,4200),(4704,4201),(4705,4202),(4706,4204),(4708,4207),(4709,4208),(4710,4209),(4711,4210),(4712,4211),(4713,4212),(4716,4213),(4717,4215),(4718,4216),(4719,4217),(4720,4218),(4721,4219),(4723,4221),(4725,4225),(4726,4226),(4727,4227),(4728,4229),(4729,4230),(4730,4232),(4732,4235),(4733,4236),(4734,4237),(4735,4238),(4737,4239),(4738,4241),(4740,4245),(4741,4246),(4742,4247),(4745,4248),(4747,4249),(4748,4250),(4749,4251),(4751,4252),(4753,4254),(4755,4255),(4757,4259),(4758,4260),(4760,4261),(4761,4262),(4762,4263),(4763,4266),(4765,4269),(4766,4270),(4767,4271),(4768,4272),(4770,4273),(4771,4275),(4773,4281),(4775,4282),(4776,4283),(4777,4284),(4778,4285),(4779,4286),(4780,4287),(4781,4288),(4782,4289),(4783,4290),(4784,4291),(4785,4292),(4786,4293),(4787,4294),(4788,4295),(4789,4296),(4790,4298),(4791,4299),(4792,4300),(4793,4301),(4794,4302),(4795,4303),(4796,4304),(4797,4305),(4798,4306),(4799,4307),(4800,4308),(4801,4309),(4802,4310),(4803,4311),(4804,4312),(4805,4313),(4806,4314),(4807,4316),(4808,4317),(4809,4318),(4810,4319),(4811,4320),(4812,4322),(4813,4323),(4814,4324),(4815,4325),(4816,4326),(4817,4328),(4818,4329),(4819,4330),(4820,4331),(4821,4332),(4822,4333),(4823,4334),(4824,4335),(4825,4336),(4826,4337),(4828,4338),(4830,4340),(4831,4341),(4833,4343),(4834,4344),(4835,4345),(4836,4346),(4838,4347),(4839,4348),(4841,4349),(4843,4350),(4844,4353),(4845,4355),(4846,4356),(4847,4357),(4848,4358),(4849,4359),(4850,4360),(4852,4361),(4853,4363),(4854,4364),(4855,4365),(4856,4366),(4861,4368),(4862,4371),(4863,4372),(4864,4373),(4865,4374),(4867,4375),(4868,4376),(4869,4377),(4870,4378),(4871,4379),(4872,4380),(4873,4381),(4874,4382),(4875,4383),(4876,4384),(4877,4385),(4878,4386),(4879,4387),(4880,4389),(4881,4390),(4882,4391),(4884,4392),(4886,4393),(4892,4394),(4893,4395),(4896,4397),(4899,4400),(4901,4402),(4903,4403),(4904,4404),(4906,4405),(4908,4406),(4910,4407),(4913,4408),(4916,4409),(4918,4413),(4919,4414),(4920,4415),(4921,4416),(4922,4417),(4923,4418),(4924,4419),(4925,4420),(4926,4421),(4927,4422),(4928,4423),(4929,4424),(4930,4425),(4931,4426),(4932,4428),(4933,4429),(4934,4430),(4936,4431),(4938,4432),(4944,4433),(4945,4434),(4947,4436),(4948,4438),(4949,4439),(4952,4440),(4953,4441),(4954,4442),(4955,4443),(4956,4445),(4957,4446),(4958,4447),(4959,4448),(4960,4450),(4961,4451),(4962,4452),(4963,4453),(4964,4454),(4965,4455),(4966,4456),(4967,4457),(4968,4458),(4969,4459),(4973,4460),(4974,4461),(4975,4462),(4977,4464),(4979,4465),(4981,4469),(4982,4470),(4983,4471),(4984,4473),(4985,4474),(4986,4477),(4987,4478),(4988,4479),(4989,4480),(4990,4481),(4991,4482),(4992,4484),(4993,4486),(4994,4487),(4995,4488),(4996,4489),(4997,4491),(4998,4493),(4999,4495),(5000,4496),(5003,4497),(5007,4498),(5014,4501),(5015,4502),(5016,4503),(5017,4504),(5018,4505),(5020,4506),(5021,4508),(5023,4511),(5025,4512),(5026,4513),(5027,4514),(5028,4515),(5029,4516),(5030,4517),(5031,4518),(5032,4519),(5033,4520),(5034,4521),(5035,4522),(5036,4523),(5037,4524),(5039,4526),(5040,4527),(5041,4528),(5042,4529),(5043,4531),(5044,4532),(5045,4534),(5046,4536),(5047,4537),(5048,4538),(5049,4539),(5050,4540),(5051,4541),(5052,4542),(5053,4543),(5054,4544),(5055,4545),(5056,4546),(5057,4547),(5058,4548),(5059,4549),(5060,4550),(5061,4551),(5062,4552),(5063,4553),(5064,4554),(5065,4555),(5066,4556),(5067,4557),(5068,4558),(5069,4559),(5070,4560),(5071,4561),(5072,4562),(5073,4563),(5074,4564),(5075,4565),(5080,4568),(5081,4569),(5084,4570),(5085,4571),(5086,4572),(5087,4573),(5088,4574),(5089,4575),(5090,4576),(5091,4577),(5092,4578),(5093,4579),(5094,4580),(5095,4581),(5096,4582),(5097,4583),(5098,4584),(5099,4585),(5100,4586),(5101,4587),(5102,4588),(5103,4589),(5104,4590),(5106,4593),(5107,4594),(5109,4595),(5111,4596),(5113,4597),(5115,4598),(5117,4599),(5119,4600),(5120,4601),(5122,4602),(5124,4605),(5125,4606),(5126,4607),(5128,4608),(5130,4611),(5131,4612),(5132,4613),(5133,4614),(5134,4615),(5136,4617),(5137,4618),(5139,4619),(5140,4620),(5142,4621),(5144,4624),(5145,4625),(5146,4626),(5147,4627),(5148,4628),(5150,4630),(5151,4631),(5153,4632),(5155,4635),(5156,4636),(5157,4637),(5158,4638),(5159,4639),(5161,4641),(5162,4642),(5164,4643),(5166,4646),(5167,4647),(5168,4648),(5169,4649),(5170,4650),(5172,4652),(5173,4653),(5175,4654),(5177,4657),(5178,4658),(5179,4659),(5180,4660),(5182,4661),(5184,4662),(5186,4663),(5187,4665),(5188,4666),(5190,4667),(5192,4668),(5194,4669),(5195,4671),(5196,4672),(5198,4673),(5200,4674),(5201,4676),(5202,4677),(5204,4678),(5206,4679),(5208,4680),(5210,4681),(5211,4683),(5212,4684),(5214,4685),(5215,4687),(5216,4688),(5218,4689),(5220,4690),(5221,4692),(5222,4693),(5224,4694),(5225,4696),(5226,4697),(5228,4698),(5230,4699),(5232,4700),(5233,4702),(5234,4703),(5236,4704),(5238,4705),(5239,4707),(5241,4710),(5242,4711),(5244,4712),(5246,4713),(5248,4714),(5250,4715),(5252,4716),(5254,4717),(5256,4718),(5258,4719),(5260,4720),(5262,4721),(5264,4722),(5266,4723),(5268,4724),(5270,4725),(5272,4726),(5274,4727),(5276,4728),(5278,4735),(5280,4736),(5281,4737),(5282,4738),(5283,4739),(5284,4740),(5285,4741),(5286,4742),(5287,4743),(5289,4745),(5290,4747),(5291,4748),(5292,4749),(5295,4750),(5296,4751),(5297,4752),(5298,4753),(5299,4754),(5301,4755),(5304,4756),(5306,4757),(5307,4758),(5308,4760),(5309,4761),(5310,4762),(5313,4763),(5314,4764),(5315,4765),(5316,4766),(5318,4767),(5319,4768),(5320,4769),(5321,4770),(5322,4771),(5323,4772),(5324,4773),(5327,4774),(5331,4775),(5332,4776),(5333,4777),(5334,4778),(5335,4779),(5336,4780),(5337,4781),(5339,4782),(5340,4783),(5341,4784),(5342,4785),(5345,4786),(5347,4787),(5350,4788),(5351,4789),(5354,4790),(5356,4791),(5359,4793),(5360,4794),(5361,4795),(5362,4796),(5363,4797),(5366,4798),(5367,4799),(5368,4800),(5369,4801),(5370,4802),(5371,4803),(5372,4804),(5373,4805),(5374,4806),(5375,4807),(5382,4808),(5383,4810),(5384,4811),(5385,4812),(5386,4813),(5387,4814),(5388,4816),(5389,4817),(5390,4818),(5393,4819),(5394,4820),(5395,4821),(5401,4823),(5402,4824),(5405,4826),(5407,4827),(5408,4828),(5409,4829),(5410,4830),(5411,4831),(5412,4832),(5414,4833),(5419,4834),(5422,4835),(5423,4836),(5426,4838),(5427,4839),(5429,4840),(5430,4841),(5431,4842),(5432,4843),(5433,4844),(5434,4845),(5435,4846),(5437,4847),(5440,4848),(5441,4849),(5442,4851),(5443,4852),(5444,4853),(5445,4854),(5446,4855),(5447,4856),(5448,4857),(5449,4858),(5450,4859),(5451,4860),(5454,4861),(5455,4862),(5456,4863),(5457,4864),(5458,4865),(5459,4866),(5460,4867),(5461,4868),(5462,4869),(5463,4870),(5464,4871),(5470,4873),(5471,4874),(5474,4876),(5475,4877),(5476,4878),(5477,4879),(5478,4880),(5479,4881),(5484,4882),(5487,4883),(5488,4884),(5489,4886),(5490,4887),(5492,4888),(5493,4889),(5496,4890),(5499,4891),(5500,4892),(5501,4893),(5502,4894),(5503,4895),(5504,4897),(5505,4898),(5506,4899),(5507,4900),(5508,4901),(5509,4902),(5510,4903),(5511,4904),(5512,4905),(5513,4906),(5514,4907),(5515,4908),(5516,4909),(5517,4910),(5518,4913),(5519,4914),(5520,4916),(5521,4917),(5522,4918),(5524,4919),(5525,4920),(5527,4921),(5530,4922),(5532,4923),(5533,4924),(5534,4925),(5535,4926),(5536,4927),(5537,4928),(5538,4929),(5539,4930),(5540,4931),(5541,4932),(5542,4933),(5544,4934),(5545,4935),(5546,4936),(5547,4937),(5550,4938),(5552,4939),(5555,4940),(5556,4941),(5559,4942),(5561,4943),(5564,4945),(5565,4946),(5566,4947),(5567,4948),(5568,4949),(5571,4950),(5572,4951),(5573,4952),(5574,4953),(5575,4954),(5576,4955),(5577,4956),(5578,4957),(5579,4958),(5580,4959),(5589,4960),(5590,4962),(5591,4963),(5592,4964),(5593,4965),(5594,4966),(5595,4968),(5596,4969),(5597,4970),(5600,4971),(5601,4972),(5602,4973),(5603,4974),(5605,4975),(5606,4976),(5608,4978),(5609,4979),(5610,4980),(5611,4981),(5612,4983),(5614,4984),(5615,4985),(5616,4986),(5617,4987),(5618,4988),(5619,4989),(5622,4990),(5627,4991),(5630,4992),(5631,4993),(5632,4994),(5635,4996),(5636,4997),(5638,4998),(5639,4999),(5641,5000),(5644,5001),(5646,5002),(5647,5003),(5648,5004),(5649,5005),(5650,5006),(5651,5008),(5652,5009),(5653,5010),(5654,5013),(5655,5014),(5656,5015),(5658,5016),(5660,5017),(5662,5018),(5664,5019),(5665,5020),(5666,5021),(5667,5022),(5668,5023),(5669,5024),(5672,5025),(5673,5026),(5674,5027),(5677,5029),(5680,5030),(5683,5033),(5684,5034),(5685,5035),(5687,5036),(5690,5037),(5691,5038),(5692,5039),(5693,5040),(5694,5041),(5695,5042),(5698,5044),(5699,5045),(5702,5046),(5705,5047),(5706,5048),(5707,5050),(5710,5051),(5712,5052),(5714,5053),(5716,5054),(5717,5055),(5718,5056),(5719,5057),(5720,5061),(5721,5062),(5722,5063),(5723,5064),(5724,5065),(5725,5066),(5726,5067),(5727,5068),(5728,5069),(5729,5070),(5730,5071),(5731,5072),(5732,5073),(5733,5074),(5734,5075),(5735,5076),(5736,5077),(5737,5078),(5738,5080),(5739,5081),(5740,5082),(5741,5083),(5742,5084),(5743,5085),(5744,5086),(5745,5087),(5746,5088),(5747,5089),(5748,5090),(5749,5091),(5750,5092),(5751,5093),(5753,5094),(5755,5095),(5758,5096),(5760,5097),(5761,5098),(5762,5099),(5765,5100),(5766,5103),(5767,5104),(5768,5105),(5769,5106),(5770,5108),(5771,5109),(5772,5110),(5773,5111),(5774,5112),(5775,5113),(5776,5114),(5777,5115),(5778,5116),(5779,5117),(5780,5118),(5781,5119),(5782,5120),(5783,5121),(5784,5122),(5787,5123),(5788,5126),(5789,5127),(5790,5128),(5791,5129),(5792,5130),(5793,5131),(5794,5132),(5795,5134),(5796,5135),(5797,5136),(5798,5137),(5799,5138),(5800,5140),(5801,5141),(5802,5142),(5803,5144),(5804,5145),(5805,5146),(5806,5147),(5807,5148),(5808,5150),(5810,5152),(5811,5153),(5812,5154),(5813,5155),(5814,5156),(5815,5157),(5816,5158),(5817,5159),(5818,5160),(5819,5161),(5820,5162),(5821,5163),(5822,5164),(5824,5165),(5828,5166),(5831,5167),(5832,5168),(5833,5169),(5834,5170),(5835,5171),(5836,5174),(5837,5175),(5838,5176),(5839,5177),(5840,5178),(5841,5179),(5842,5180),(5843,5181),(5844,5182),(5845,5183),(5846,5184),(5847,5185),(5848,5186),(5849,5187),(5850,5188),(5851,5189),(5852,5190),(5853,5191),(5854,5192),(5855,5193),(5857,5194),(5858,5196),(5859,5197),(5860,5198),(5861,5199),(5862,5200),(5863,5201),(5864,5202),(5865,5203),(5866,5204),(5867,5206),(5868,5207),(5869,5208),(5870,5209),(5871,5210),(5872,5211),(5874,5212),(5876,5213),(5877,5215),(5878,5216),(5880,5217),(5882,5218),(5884,5220),(5885,5221),(5886,5222),(5887,5223),(5888,5224),(5889,5225),(5890,5226),(5891,5227),(5892,5228),(5893,5229),(5894,5230),(5895,5231),(5896,5232),(5897,5233),(5898,5234),(5899,5235),(5900,5237),(5901,5238),(5902,5239),(5903,5240),(5904,5241),(5905,5242),(5906,5243),(5907,5244),(5908,5245),(5909,5246),(5910,5247),(5911,5248),(5912,5249),(5913,5250),(5918,5251),(5919,5252),(5920,5253),(5921,5254),(5922,5255),(5923,5256),(5925,5258),(5926,5259),(5927,5260),(5928,5261),(5929,5262),(5930,5263),(5931,5264),(5932,5265),(5933,5266),(5934,5267),(5935,5268),(5936,5270),(5937,5271),(5938,5272),(5939,5273),(5940,5274),(5941,5275),(5942,5276),(5945,5277),(5946,5278),(5950,5280),(5953,5282),(5954,5283),(5955,5287),(5958,5288),(5961,5289),(5962,5290),(5963,5291),(5964,5292),(5965,5293),(5966,5294),(5967,5295),(5968,5296),(5969,5297),(5970,5298),(5971,5299),(5972,5300),(5973,5301),(5974,5302),(5977,5303),(5978,5304),(5979,5305),(5980,5306),(5981,5307),(5984,5308),(5987,5310),(5988,5311),(5989,5312),(5990,5313),(5991,5314),(5992,5315),(5993,5316),(5994,5317),(5995,5318),(6000,5319),(6001,5322),(6002,5323),(6003,5324),(6004,5325),(6005,5326),(6006,5327),(6007,5328),(6008,5329),(6013,5330),(6014,5332),(6015,5333),(6016,5334),(6017,5335),(6018,5337),(6020,5338),(6021,5339),(6022,5340),(6024,5341),(6025,5342),(6026,5343),(6027,5344),(6028,5345),(6030,5346),(6032,5347),(6033,5348),(6034,5349),(6035,5350),(6036,5351),(6037,5354),(6038,5355),(6039,5356),(6040,5357),(6041,5358),(6042,5359),(6043,5360),(6044,5361),(6047,5362),(6049,5363),(6051,5365),(6053,5366),(6054,5367),(6055,5368),(6056,5369),(6057,5370),(6058,5371),(6059,5372),(6060,5373),(6063,5375),(6064,5377),(6065,5378),(6066,5379),(6067,5380),(6070,5381),(6071,5382),(6073,5383),(6076,5385),(6077,5387),(6078,5389),(6079,5390),(6082,5391),(6083,5393),(6084,5395),(6085,5396),(6086,5397),(6087,5398),(6089,5399),(6090,5400),(6091,5401),(6092,5402),(6094,5403),(6095,5404),(6096,5405),(6099,5406),(6100,5407),(6102,5409),(6105,5411),(6106,5412),(6107,5413),(6108,5414),(6109,5418),(6110,5419),(6111,5420),(6112,5421),(6113,5422),(6114,5423),(6115,5424),(6116,5425),(6117,5426),(6118,5427),(6119,5428),(6120,5429),(6121,5430),(6122,5431),(6124,5432),(6125,5433),(6126,5434),(6127,5435),(6128,5436),(6131,5437),(6132,5438),(6135,5439),(6136,5440),(6139,5441),(6143,5442),(6147,5444),(6148,5445),(6149,5446),(6150,5447),(6151,5448),(6156,5449),(6158,5450),(6159,5451),(6161,5452),(6163,5453),(6165,5454),(6167,5455),(6169,5456),(6170,5457),(6171,5458),(6172,5459),(6177,5460),(6179,5461),(6180,5462),(6182,5463),(6183,5464),(6186,5465),(6187,5466),(6190,5467),(6191,5468),(6192,5469),(6193,5470),(6195,5471),(6196,5472),(6197,5473),(6199,5474),(6202,5475),(6203,5476),(6205,5477),(6206,5478),(6209,5479),(6210,5480),(6212,5481),(6213,5482),(6215,5483),(6216,5484),(6217,5485),(6221,5486),(6222,5487),(6223,5488),(6226,5489),(6227,5490),(6231,5491),(6233,5492),(6236,5493),(6238,5495),(6240,5496),(6241,5497),(6242,5498),(6243,5499),(6246,5500),(6247,5501),(6250,5502),(6251,5504),(6252,5505),(6253,5506),(6257,5508),(6258,5509),(6259,5510),(6260,5511),(6261,5512),(6262,5513),(6264,5514),(6265,5515),(6266,5516),(6267,5517),(6270,5518),(6272,5519),(6275,5520),(6276,5521),(6279,5522),(6281,5523),(6284,5525),(6285,5526),(6286,5527),(6287,5528),(6288,5529),(6291,5530),(6292,5531),(6293,5532),(6294,5533),(6295,5534),(6296,5535),(6297,5536),(6298,5537),(6299,5538),(6300,5539),(6305,5540),(6306,5542),(6307,5543),(6308,5544),(6309,5545),(6310,5546),(6311,5548),(6312,5549),(6313,5550),(6316,5551),(6317,5552),(6318,5553),(6319,5554),(6321,5555),(6322,5556),(6324,5558),(6325,5559),(6326,5560),(6327,5561),(6328,5563),(6330,5564),(6331,5565),(6332,5566),(6333,5567),(6334,5568),(6335,5569),(6340,5570),(6343,5571),(6344,5572),(6347,5574),(6348,5575),(6350,5576),(6351,5577),(6352,5578),(6353,5579),(6354,5580),(6355,5581),(6357,5582),(6360,5583),(6361,5584),(6362,5588),(6363,5589),(6364,5590),(6365,5591),(6366,5592),(6367,5593),(6368,5594),(6369,5595),(6370,5596),(6371,5597),(6372,5598),(6373,5599),(6374,5600),(6375,5601),(6376,5602),(6377,5603),(6378,5604),(6379,5605),(6380,5606),(6381,5607),(6385,5608),(6386,5609),(6387,5611),(6388,5614),(6389,5615),(6390,5616),(6391,5617),(6396,5619),(6397,5621),(6398,5623),(6399,5624),(6400,5625),(6401,5626),(6402,5627),(6403,5628),(6404,5629),(6406,5630),(6407,5631),(6408,5632),(6409,5633),(6410,5634),(6411,5635),(6412,5636),(6413,5637),(6414,5638),(6415,5639),(6416,5640),(6417,5641),(6418,5642),(6420,5643),(6424,5644),(6425,5645),(6427,5646),(6429,5648),(6430,5649),(6431,5650),(6432,5651),(6433,5652),(6436,5653),(6437,5654),(6438,5655),(6439,5656),(6440,5657),(6441,5658),(6442,5659),(6443,5662),(6444,5663),(6445,5664),(6446,5665),(6447,5666),(6448,5668),(6449,5669),(6450,5670),(6451,5671),(6452,5672),(6453,5673),(6454,5674),(6455,5675),(6456,5676),(6457,5677),(6458,5678),(6459,5679),(6460,5680),(6461,5681),(6463,5682),(6464,5683),(6466,5685),(6467,5686),(6468,5687),(6469,5688),(6470,5689),(6471,5690),(6472,5691),(6473,5692),(6474,5693),(6475,5695),(6477,5697),(6478,5698),(6479,5699),(6481,5700),(6482,5701),(6484,5704),(6485,5705),(6486,5706),(6487,5707),(6488,5709),(6489,5710),(6490,5711),(6492,5713),(6493,5714),(6494,5715),(6496,5716),(6497,5717),(6498,5718),(6499,5719),(6500,5720),(6501,5721),(6503,5722),(6506,5723),(6507,5724),(6508,5726),(6509,5727),(6510,5728),(6512,5729),(6513,5730),(6514,5731),(6515,5732),(6516,5733),(6517,5734),(6519,5735),(6522,5736),(6523,5737),(6524,5739),(6525,5740),(6527,5741),(6530,5742),(6531,5743),(6532,5744),(6533,5745),(6537,5746),(6538,5747),(6539,5749),(6540,5750),(6541,5751),(6542,5752),(6543,5753),(6545,5754),(6546,5755),(6547,5756),(6548,5760),(6549,5761),(6550,5762),(6551,5763),(6552,5764),(6553,5765),(6554,5766),(6555,5767),(6556,5768),(6558,5769),(6559,5770),(6560,5771),(6561,5772),(6562,5773),(6563,5774),(6564,5775),(6567,5776),(6569,5777),(6570,5778),(6571,5779),(6572,5780),(6573,5781),(6574,5783),(6575,5785),(6576,5790),(6577,5791),(6578,5792),(6579,5793),(6580,5794),(6581,5795),(6584,5796),(6585,5797),(6588,5798),(6591,5800),(6592,5802),(6593,5803),(6594,5804),(6595,5805),(6596,5806),(6597,5807),(6598,5808),(6599,5809),(6601,5810),(6602,5811),(6604,5812),(6607,5813),(6608,5814),(6609,5815),(6610,5816),(6612,5817),(6613,5818),(6614,5819),(6617,5820),(6618,5821),(6620,5823),(6623,5825),(6624,5826),(6625,5827),(6626,5830),(6627,5831),(6628,5832),(6629,5833),(6630,5834),(6631,5835),(6633,5838),(6635,5839),(6636,5840),(6637,5841),(6638,5842),(6639,5843),(6640,5844),(6643,5845),(6647,5846),(6648,5847),(6649,5848),(6650,5849),(6652,5850),(6653,5851),(6658,5852),(6659,5853),(6660,5854),(6666,5855),(6667,5857),(6668,5858),(6669,5859),(6670,5860),(6672,5861),(6673,5863),(6674,5864),(6676,5865),(6679,5866),(6681,5868),(6684,5869),(6691,5870),(6692,5871),(6693,5872),(6694,5873),(6695,5874),(6696,5875),(6698,5878),(6699,5879),(6700,5880),(6701,5881),(6702,5882),(6703,5883),(6704,5885),(6705,5886),(6706,5887),(6707,5888),(6708,5889),(6710,5890),(6711,5891),(6713,5892),(6716,5893),(6718,5894),(6719,5895),(6720,5896),(6721,5897),(6722,5898),(6723,5900),(6724,5901),(6725,5902),(6726,5903),(6727,5904),(6728,5905),(6729,5906),(6734,5907),(6735,5908),(6736,5909),(6737,5910),(6738,5911),(6739,5912),(6740,5913),(6742,5914),(6745,5915),(6746,5916),(6747,5917),(6748,5918),(6749,5919),(6750,5921),(6751,5922),(6752,5923),(6753,5924),(6754,5925),(6755,5926),(6756,5927),(6757,5928),(6759,5929),(6760,5930),(6761,5931),(6763,5933),(6764,5934),(6765,5936),(6766,5937),(6767,5938),(6769,5939),(6770,5940),(6773,5941),(6776,5942),(6777,5943),(6778,5944),(6779,5946),(6780,5947),(6781,5948),(6782,5949),(6784,5950),(6785,5951),(6786,5952),(6788,5953),(6791,5954),(6792,5955),(6793,5956),(6794,5957),(6795,5958),(6796,5960),(6797,5961),(6798,5962),(6800,5963),(6801,5964),(6802,5965),(6803,5966),(6804,5967),(6809,5968),(6810,5971),(6811,5972),(6812,5973),(6814,5974),(6816,5976),(6817,5977),(6818,5978),(6819,5979),(6821,5981),(6822,5983),(6823,5984),(6824,5985),(6826,5986),(6827,5987),(6828,5988),(6830,5989),(6831,5990),(6835,5992),(6836,5994),(6837,5995),(6838,5996),(6839,5997),(6840,5998),(6842,6000),(6843,6001),(6849,6002),(6852,6003),(6855,6004),(6856,6005),(6857,6008),(6858,6009),(6860,6011),(6861,6012),(6862,6013),(6863,6016),(6864,6017),(6865,6018),(6866,6019),(6867,6020),(6868,6021),(6869,6022),(6870,6023),(6872,6024),(6873,6025),(6874,6026),(6875,6027),(6881,6028),(6882,6029),(6883,6030),(6884,6031),(6885,6032),(6886,6033),(6887,6034),(6888,6035),(6889,6036),(6890,6037),(6891,6038),(6892,6039),(6895,6040),(6896,6041),(6897,6042),(6898,6043),(6899,6044),(6900,6045),(6903,6046),(6904,6049),(6905,6050),(6906,6051),(6907,6052),(6911,6053),(6914,6054),(6915,6055),(6916,6056),(6917,6057),(6918,6058),(6919,6060),(6920,6061),(6921,6062),(6922,6063),(6923,6064),(6924,6065),(6925,6066),(6926,6067),(6927,6068),(6928,6069),(6929,6070),(6930,6071),(6931,6072),(6932,6073),(6933,6074),(6934,6075),(6935,6079),(6936,6080),(6937,6081),(6938,6082),(6939,6084),(6940,6085),(6941,6086),(6945,6087),(6947,6089),(6951,6090),(6954,6091),(6955,6092),(6956,6093),(6957,6095),(6958,6096),(6959,6097),(6960,6098),(6961,6099),(6965,6100),(6968,6101),(6969,6103),(6970,6104),(6971,6105),(6972,6107),(6973,6108),(6974,6109),(6975,6110),(6976,6111),(6977,6112),(6978,6113),(6979,6114),(6981,6115),(6984,6116),(6985,6117),(6986,6118),(6987,6120),(6989,6121),(6990,6122),(6992,6123),(6995,6124),(6996,6125),(7003,6126),(7010,6127),(7011,6128),(7013,6129),(7018,6130),(7022,6132),(7023,6133),(7024,6134),(7025,6135),(7027,6136),(7032,6137),(7035,6139),(7036,6140),(7037,6141),(7039,6142),(7040,6143),(7041,6144),(7042,6145),(7043,6146),(7044,6147),(7045,6148),(7046,6150),(7047,6151),(7048,6152),(7049,6153),(7050,6154),(7051,6155),(7052,6157),(7053,6158),(7054,6159),(7055,6160),(7056,6161),(7057,6162),(7058,6163),(7059,6164),(7060,6165),(7061,6166),(7062,6167),(7063,6168),(7064,6169),(7066,6170),(7067,6171),(7068,6172),(7069,6173),(7070,6174),(7071,6175),(7074,6176),(7076,6177),(7077,6178),(7078,6180),(7079,6181),(7080,6182),(7081,6183),(7082,6184),(7083,6185),(7084,6186),(7085,6187),(7086,6188),(7087,6189),(7088,6190),(7089,6191),(7090,6192),(7091,6193),(7093,6194),(7094,6195),(7095,6196),(7096,6197),(7097,6198),(7098,6199),(7099,6200),(7102,6201),(7103,6202),(7104,6204),(7105,6205),(7106,6206),(7107,6207),(7108,6208),(7109,6209),(7110,6210),(7111,6211),(7112,6212),(7113,6213),(7114,6214),(7115,6215),(7116,6216),(7117,6217),(7118,6218),(7119,6219),(7120,6220),(7121,6221),(7122,6222),(7124,6223),(7127,6224),(7128,6225),(7129,6227),(7130,6228),(7131,6229),(7134,6230),(7135,6231),(7138,6232),(7140,6233),(7141,6234),(7142,6235),(7144,6236),(7145,6237),(7146,6238),(7147,6239),(7148,6240),(7149,6241),(7151,6242),(7152,6243),(7153,6244),(7154,6246),(7155,6247),(7156,6248),(7157,6250),(7158,6251),(7159,6252),(7160,6253),(7161,6254),(7162,6256),(7163,6257),(7164,6258),(7165,6259),(7166,6260),(7167,6261),(7168,6262),(7169,6263),(7170,6266),(7171,6267),(7172,6268),(7173,6269),(7174,6270),(7175,6271),(7176,6272),(7177,6273),(7178,6274),(7181,6275),(7182,6278),(7185,6280),(7186,6281),(7187,6282),(7188,6284),(7189,6285),(7190,6286),(7191,6287),(7192,6288),(7195,6289),(7196,6290),(7197,6291),(7198,6292),(7199,6293),(7200,6294),(7201,6295),(7202,6296),(7203,6297),(7204,6298),(7205,6299),(7208,6300),(7209,6301),(7210,6302),(7211,6303),(7212,6304),(7213,6305),(7214,6306),(7215,6308),(7216,6311),(7217,6312),(7218,6313),(7219,6314),(7220,6315),(7221,6316),(7222,6317),(7223,6318),(7224,6319),(7227,6320),(7228,6321),(7229,6322),(7230,6323),(7231,6324),(7232,6325),(7233,6326),(7234,6327),(7235,6328),(7237,6329),(7239,6330),(7241,6331),(7242,6332),(7243,6333),(7244,6334),(7245,6335),(7246,6336),(7248,6337),(7251,6338),(7252,6339),(7254,6340),(7255,6341),(7256,6342),(7257,6343),(7258,6344),(7259,6345),(7260,6346),(7263,6347),(7264,6348),(7267,6349),(7268,6350),(7269,6351),(7270,6352),(7271,6353),(7272,6354),(7273,6355),(7277,6356),(7278,6357),(7279,6358),(7282,6359),(7283,6360),(7287,6361),(7290,6363),(7291,6364),(7292,6365),(7293,6366),(7294,6367),(7297,6368),(7298,6369),(7299,6371),(7300,6372),(7301,6373),(7303,6374),(7304,6375),(7305,6376),(7306,6377),(7307,6378),(7308,6379),(7310,6380),(7316,6381),(7317,6382),(7318,6384),(7320,6388),(7322,6389),(7323,6390),(7325,6391),(7326,6392),(7327,6393),(7328,6394),(7329,6396),(7330,6398),(7331,6399),(7332,6400),(7333,6401),(7334,6403),(7335,6404),(7337,6407),(7339,6408),(7340,6409),(7341,6410),(7343,6411),(7344,6412),(7345,6413),(7346,6414),(7347,6415),(7349,6416),(7352,6417),(7354,6418),(7355,6419),(7357,6420),(7358,6421),(7359,6422),(7360,6423),(7361,6424),(7362,6425),(7363,6426),(7365,6427),(7368,6428),(7370,6429),(7371,6430),(7372,6431),(7374,6432),(7376,6433),(7377,6434),(7378,6435),(7381,6436),(7383,6438),(7384,6439),(7385,6440),(7390,6441),(7392,6443),(7395,6444),(7396,6447),(7397,6448),(7401,6449),(7409,6450),(7410,6451),(7411,6453),(7412,6454),(7413,6457),(7414,6458),(7416,6459),(7417,6460),(7421,6461),(7427,6463),(7428,6464),(7432,6465),(7439,6468),(7440,6469),(7444,6470),(7450,6472),(7451,6473),(7455,6474),(7461,6479),(7464,6480),(7465,6481),(7466,6482),(7468,6483),(7470,6484),(7477,6485),(7484,6486),(7486,6488),(7487,6489),(7488,6490),(7491,6491),(7492,6492),(7496,6495),(7497,6496),(7498,6497),(7499,6498),(7500,6499),(7501,6500),(7504,6504),(7505,6505),(7507,6506),(7508,6507),(7509,6508),(7512,6509),(7513,6510),(7514,6511),(7517,6513),(7520,6515),(7521,6516),(7525,6517),(7526,6518),(7529,6519),(7533,6520),(7536,6522),(7539,6523),(7540,6525),(7541,6526),(7542,6527),(7546,6528),(7547,6530),(7548,6531),(7551,6532),(7552,6533),(7554,6534),(7557,6535),(7558,6536),(7559,6537),(7560,6538),(7564,6539),(7565,6541),(7567,6543),(7568,6544),(7571,6545),(7572,6546),(7574,6547),(7577,6548),(7578,6549),(7579,6550),(7580,6552),(7581,6553),(7582,6554),(7583,6555),(7584,6556),(7585,6557),(7588,6558),(7590,6559),(7591,6560),(7593,6561),(7594,6563),(7595,6564),(7597,6565),(7598,6566),(7599,6567),(7600,6568),(7601,6569),(7603,6570),(7606,6571),(7608,6572),(7610,6575),(7612,6576),(7613,6577),(7614,6578),(7616,6579),(7617,6580),(7618,6581),(7619,6582),(7620,6583),(7622,6584),(7625,6585),(7627,6586),(7628,6587),(7629,6588),(7630,6589),(7631,6590),(7632,6591),(7634,6592),(7635,6593),(7636,6594),(7637,6595),(7640,6596),(7642,6597),(7643,6598),(7647,6599),(7648,6600),(7649,6601),(7650,6602),(7651,6603),(7653,6604),(7654,6605),(7660,6606),(7663,6608),(7664,6610),(7665,6611),(7666,6612),(7667,6613),(7668,6614),(7669,6615),(7670,6617),(7671,6618),(7672,6619),(7673,6620),(7674,6621),(7676,6622),(7681,6623),(7682,6624),(7686,6625),(7687,6626),(7688,6627),(7689,6628),(7690,6629),(7692,6630),(7693,6631),(7694,6632),(7695,6633),(7696,6634),(7697,6635),(7698,6636),(7699,6637),(7701,6639),(7703,6641),(7704,6642),(7705,6643),(7706,6644),(7707,6645),(7709,6646),(7714,6647),(7715,6648),(7716,6649),(7717,6650),(7718,6651),(7719,6652),(7726,6653),(7732,6654),(7733,6655),(7738,6656),(7740,6657),(7744,6658),(7746,6659),(7750,6660),(7752,6661),(7756,6662),(7758,6663),(7761,6664),(7762,6665),(7763,6666),(7764,6667),(7767,6668),(7768,6669),(7769,6670),(7770,6671),(7771,6672),(7773,6673),(7779,6675),(7780,6676),(7781,6677),(7783,6678),(7785,6679),(7786,6680),(7791,6681),(7792,6682),(7798,6683),(7807,6684),(7808,6685),(7809,6687),(7810,6688),(7811,6689),(7813,6690),(7814,6691),(7818,6692),(7824,6694),(7825,6695),(7829,6696),(7835,6698),(7838,6699),(7839,6700),(7840,6701),(7843,6702),(7844,6703),(7847,6706),(7848,6707),(7850,6708),(7851,6709),(7856,6710),(7857,6711),(7858,6712),(7861,6714),(7864,6716),(7865,6717),(7869,6718),(7870,6719),(7875,6720),(7879,6721),(7882,6723),(7887,6724),(7888,6726),(7889,6727),(7890,6728),(7893,6729),(7894,6730),(7895,6731),(7898,6732),(7900,6733),(7901,6734),(7903,6735),(7904,6738),(7905,6739),(7907,6740),(7908,6741),(7909,6742),(7910,6743),(7911,6744),(7913,6745),(7916,6746),(7918,6747),(7920,6750),(7922,6751),(7923,6752),(7924,6753),(7926,6754),(7927,6755),(7928,6756),(7929,6757),(7930,6758),(7932,6759),(7935,6760),(7937,6761),(7938,6762),(7940,6763),(7941,6764),(7942,6765),(7943,6767),(7944,6768),(7945,6769),(7947,6770),(7948,6771),(7949,6772),(7950,6774),(7951,6775),(7952,6776),(7956,6777),(7962,6779),(7965,6780),(7966,6781),(7967,6782),(7968,6783),(7972,6786),(7975,6789),(7976,6790),(7978,6791),(7979,6792),(7980,6793),(7981,6794),(7984,6795),(7985,6796),(7992,6798),(7995,6799),(7996,6800),(8005,6803),(8008,6804),(8009,6805),(8017,6807),(8018,6808),(8023,6810),(8024,6811),(8027,6812),(8028,6813),(8029,6814),(8030,6815),(8031,6816),(8035,6817),(8038,6818),(8039,6819),(8042,6822),(8043,6823),(8044,6824),(8045,6825),(8046,6826),(8047,6827),(8050,6828),(8052,6829),(8053,6830),(8055,6831),(8056,6833),(8057,6834),(8059,6835),(8060,6836),(8061,6837),(8062,6838),(8063,6839),(8065,6840),(8068,6841),(8070,6842),(8072,6845),(8074,6846),(8075,6847),(8076,6848),(8078,6849),(8079,6850),(8080,6851),(8081,6852),(8082,6853),(8084,6854),(8087,6855),(8089,6856),(8090,6857),(8092,6858),(8093,6859),(8094,6860),(8095,6861),(8096,6862),(8097,6863),(8098,6864),(8099,6866),(8104,6867),(8108,6868),(8109,6869),(8110,6870),(8112,6871),(8114,6872),(8115,6873),(8116,6874),(8117,6875),(8119,6876),(8121,6877),(8124,6878),(8125,6879),(8126,6880),(8127,6881),(8129,6882),(8130,6883),(8135,6884),(8143,6885),(8144,6887),(8145,6888),(8146,6889),(8147,6890),(8148,6891),(8149,6892),(8150,6893),(8151,6894),(8152,6897),(8153,6898),(8154,6899),(8155,6900),(8156,6901),(8158,6903),(8159,6905),(8161,6906),(8163,6907),(8166,6908),(8167,6909),(8168,6910),(8169,6911),(8170,6912),(8172,6914),(8173,6916),(8174,6917),(8175,6918),(8176,6919),(8177,6920),(8178,6921),(8179,6922),(8182,6923),(8187,6925),(8188,6926),(8190,6927),(8191,6928),(8192,6929),(8193,6930),(8194,6931),(8196,6932),(8199,6933),(8201,6934),(8204,6935),(8206,6938),(8208,6939),(8209,6940),(8210,6941),(8212,6942),(8213,6943),(8214,6944),(8215,6945),(8216,6946),(8218,6947),(8221,6948),(8223,6949),(8224,6950),(8226,6951),(8227,6952),(8228,6953),(8229,6954),(8230,6955),(8231,6956),(8232,6957),(8233,6958),(8238,6959),(8242,6960),(8243,6961),(8244,6962),(8246,6963),(8248,6964),(8249,6965),(8250,6966),(8251,6967),(8254,6968),(8255,6969),(8256,6970),(8257,6971),(8259,6972),(8260,6973),(8265,6974),(8273,6975),(8274,6977),(8275,6978),(8276,6979),(8277,6980),(8278,6981),(8279,6982),(8280,6983),(8281,6984),(8282,6987),(8283,6988),(8284,6989),(8285,6990),(8286,6991),(8288,6993),(8289,6995),(8292,6996),(8293,6997),(8294,6998),(8295,6999),(8296,7000),(8298,7002),(8299,7004),(8300,7005),(8301,7006),(8302,7007),(8303,7008),(8304,7009),(8305,7010),(8308,7011),(8313,7013),(8314,7014),(8316,7015),(8317,7016),(8318,7017),(8319,7018),(8320,7019),(8322,7020),(8325,7021),(8327,7022),(8330,7023),(8332,7026),(8334,7027),(8335,7028),(8336,7029),(8338,7030),(8339,7031),(8340,7032),(8341,7033),(8342,7034),(8344,7035),(8347,7036),(8349,7037),(8350,7038),(8352,7039),(8353,7040),(8354,7041),(8355,7042),(8356,7043),(8357,7044),(8359,7045),(8362,7046),(8364,7047),(8365,7048),(8366,7050),(8367,7051),(8368,7052),(8371,7053),(8372,7054),(8376,7056),(8377,7057),(8381,7059),(8382,7060),(8385,7061),(8386,7062),(8387,7063),(8390,7064),(8391,7065),(8392,7066),(8395,7067),(8397,7068),(8398,7069),(8403,7070),(8404,7071),(8410,7073),(8411,7074),(8412,7075),(8413,7076),(8414,7077),(8417,7078),(8418,7079),(8421,7080),(8422,7081),(8425,7082),(8426,7083),(8429,7087),(8430,7088),(8431,7089),(8432,7090),(8433,7091),(8434,7092),(8437,7093),(8439,7094),(8440,7095),(8442,7096),(8443,7098),(8444,7099),(8446,7100),(8447,7101),(8448,7102),(8449,7103),(8450,7104),(8452,7105),(8455,7106),(8457,7107),(8459,7110),(8461,7111),(8462,7112),(8463,7113),(8465,7114),(8466,7115),(8467,7116),(8468,7117),(8469,7118),(8471,7119),(8474,7120),(8476,7121),(8477,7122),(8479,7123),(8480,7124),(8481,7125),(8482,7126),(8483,7127),(8484,7128),(8487,7129),(8489,7130),(8490,7131),(8491,7132),(8494,7133),(8495,7134),(8499,7136),(8500,7137),(8504,7139),(8505,7140),(8508,7141),(8509,7142),(8510,7143),(8513,7144),(8514,7145),(8515,7146),(8516,7147),(8517,7148),(8520,7149),(8521,7150),(8522,7151),(8523,7152),(8526,7153),(8527,7154),(8530,7157),(8531,7158),(8532,7159),(8533,7160),(8534,7161),(8535,7162),(8538,7163),(8540,7164),(8541,7165),(8543,7166),(8544,7168),(8545,7169),(8547,7170),(8548,7171),(8549,7172),(8550,7173),(8551,7174),(8553,7175),(8556,7176),(8558,7177),(8560,7180),(8562,7181),(8563,7182),(8564,7183),(8566,7184),(8567,7185),(8568,7186),(8569,7187),(8570,7188),(8572,7189),(8575,7190),(8577,7191),(8578,7192),(8580,7193),(8581,7194),(8582,7195),(8583,7196),(8584,7197),(8585,7198),(8588,7199),(8590,7200),(8591,7201),(8592,7202),(8595,7203),(8596,7204),(8600,7206),(8601,7207),(8605,7209),(8606,7210),(8609,7211),(8610,7212),(8611,7213),(8614,7214),(8615,7215),(8616,7216),(8617,7217),(8618,7218),(8621,7219),(8622,7220),(8623,7221),(8624,7222),(8627,7223),(8628,7224),(8631,7227),(8632,7228),(8633,7229),(8634,7230),(8635,7231),(8636,7232),(8639,7233),(8641,7234),(8642,7235),(8644,7236),(8645,7238),(8646,7239),(8648,7240),(8649,7241),(8650,7242),(8651,7243),(8652,7244),(8654,7245),(8657,7246),(8659,7247),(8661,7250),(8663,7251),(8664,7252),(8665,7253),(8667,7254),(8668,7255),(8669,7256),(8670,7257),(8671,7258),(8673,7259),(8676,7260),(8678,7261),(8679,7262),(8681,7263),(8686,7264),(8687,7265),(8688,7266),(8689,7267),(8690,7268),(8691,7269),(8692,7270),(8693,7271),(8694,7272),(8695,7273),(8696,7274),(8697,7275),(8698,7276),(8699,7277),(8700,7278),(8701,7279),(8702,7280),(8703,7281),(8704,7282),(8707,7283),(8712,7284),(8713,7286),(8714,7287),(8716,7288),(8717,7289),(8718,7290),(8719,7291),(8720,7292),(8722,7293),(8725,7294),(8727,7295),(8729,7298),(8731,7299),(8732,7300),(8733,7301),(8735,7302),(8736,7303),(8737,7304),(8738,7305),(8739,7306),(8741,7307),(8744,7308),(8746,7309),(8747,7310),(8749,7311),(8754,7312),(8755,7313),(8756,7314),(8757,7315),(8758,7316),(8759,7317),(8760,7318),(8761,7319),(8762,7320),(8763,7321),(8764,7322),(8765,7323),(8766,7324),(8767,7325),(8768,7326),(8769,7327),(8770,7328),(8771,7329),(8772,7330),(8775,7331),(8780,7332),(8781,7334),(8782,7335),(8784,7336),(8785,7337),(8786,7338),(8787,7339),(8788,7340),(8790,7341),(8793,7342),(8795,7343),(8797,7346),(8799,7347),(8800,7348),(8801,7349),(8803,7350),(8804,7351),(8805,7352),(8806,7353),(8807,7354),(8809,7355),(8812,7356),(8814,7357),(8815,7358),(8820,7359),(8821,7360),(8822,7361),(8823,7362),(8824,7363),(8825,7364),(8827,7365),(8828,7366),(8829,7367),(8830,7368),(8833,7369),(8834,7370),(8835,7371),(8836,7372),(8837,7373),(8838,7374),(8839,7375),(8840,7376),(8843,7377),(8844,7378),(8845,7379),(8846,7380),(8848,7381),(8850,7383),(8851,7384),(8854,7385),(8855,7386),(8856,7387),(8857,7388),(8858,7389),(8861,7390),(8862,7391),(8863,7392),(8864,7393),(8866,7394),(8867,7395),(8868,7396),(8869,7397),(8871,7398),(8872,7399),(8873,7400),(8874,7401),(8875,7402),(8876,7403),(8878,7405),(8881,7407),(8882,7408),(8883,7409),(8884,7410),(8885,7412),(8886,7413),(8888,7414),(8889,7415),(8890,7416),(8891,7417),(8892,7418),(8894,7419),(8897,7420),(8899,7421),(8901,7424),(8903,7425),(8904,7426),(8905,7427),(8906,7428),(8907,7429),(8908,7430),(8909,7431),(8910,7432),(8911,7433),(8912,7434),(8913,7435),(8914,7436),(8916,7437),(8919,7438),(8920,7439),(8921,7440),(8923,7441),(8924,7443),(8925,7444),(8926,7445),(8927,7446),(8928,7447),(8929,7448),(8930,7449),(8931,7450),(8932,7451),(8933,7452),(8934,7453),(8936,7454),(8937,7455),(8938,7456),(8939,7457),(8940,7458),(8943,7459),(8944,7460),(8945,7461),(8946,7463),(8947,7464),(8948,7466),(8949,7467),(8950,7468),(8951,7469),(8952,7470),(8955,7471),(8956,7472),(8957,7473),(8958,7474),(8959,7475),(8960,7476),(8961,7477),(8962,7478),(8963,7479),(8964,7480),(8966,7481),(8968,7482),(8969,7484),(8970,7485),(8971,7486),(8972,7487),(8973,7488),(8974,7489),(8975,7490),(8976,7491),(8977,7492),(8978,7493),(8980,7494),(8983,7495),(8984,7496),(8985,7497),(8987,7498),(8988,7500),(8989,7501),(8990,7502),(8991,7503),(8999,7504),(9000,7505),(9001,7506),(9003,7507),(9004,7508),(9005,7509),(9006,7510),(9007,7511),(9010,7512),(9011,7513),(9012,7514),(9013,7517),(9014,7518),(9015,7520),(9016,7521),(9017,7522),(9018,7523),(9019,7524),(9020,7525),(9021,7526),(9022,7527),(9024,7528),(9026,7529),(9027,7531),(9028,7532),(9029,7533),(9030,7534),(9031,7535),(9032,7536),(9033,7537),(9035,7538),(9037,7539),(9038,7541),(9039,7543),(9040,7544),(9041,7545),(9042,7546),(9043,7547),(9047,7548),(9048,7549),(9052,7550),(9054,7551),(9055,7552),(9056,7553),(9057,7554),(9058,7555),(9059,7556),(9062,7557),(9064,7558),(9065,7559),(9066,7560),(9067,7561),(9071,7562),(9074,7564),(9075,7565),(9076,7566),(9077,7567),(9078,7568),(9081,7569),(9082,7570),(9083,7571),(9084,7572),(9085,7573),(9089,7575),(9091,7577),(9092,7579),(9093,7580),(9094,7581),(9095,7582),(9097,7583),(9100,7584),(9101,7585),(9102,7586),(9104,7587),(9105,7589),(9106,7590),(9107,7591),(9108,7592),(9116,7593),(9117,7594),(9118,7595),(9120,7596),(9121,7597),(9122,7598),(9123,7599),(9124,7600),(9127,7601),(9128,7602),(9129,7603),(9130,7606),(9131,7607),(9132,7609),(9133,7610),(9134,7611),(9135,7612),(9136,7615),(9137,7616),(9138,7617),(9139,7618),(9140,7619),(9141,7620),(9142,7621),(9143,7622),(9144,7623),(9145,7625),(9147,7626),(9148,7627),(9149,7628),(9152,7629),(9153,7630),(9157,7631),(9158,7632),(9159,7633),(9160,7634),(9161,7635),(9162,7636),(9163,7637),(9164,7638),(9165,7639),(9166,7640),(9167,7641),(9168,7642),(9169,7643),(9170,7644),(9171,7645),(9176,7646),(9177,7647),(9178,7648),(9180,7650),(9182,7653),(9183,7654),(9184,7655),(9188,7656),(9189,7657),(9190,7658),(9191,7659),(9192,7660),(9193,7661),(9199,7663),(9201,7664),(9203,7665),(9205,7666),(9210,7667),(9215,7668),(9221,7670),(9222,7671),(9230,7673),(9234,7676),(9235,7677),(9236,7678),(9237,7679),(9238,7680),(9239,7681),(9245,7682),(9246,7683),(9247,7684),(9248,7685),(9249,7686),(9255,7687),(9256,7688),(9257,7689),(9258,7690),(9259,7691),(9260,7692),(9264,7693),(9265,7694),(9269,7695),(9273,7696),(9274,7697),(9275,7698),(9279,7699),(9280,7700),(9284,7701),(9288,7702),(9290,7704),(9294,7705),(9295,7706),(9296,7707),(9303,7709),(9304,7710),(9306,7711),(9309,7712),(9310,7713),(9311,7715),(9315,7716),(9316,7718),(9317,7719),(9318,7720),(9319,7721),(9320,7722),(9322,7724),(9323,7726),(9324,7727),(9325,7728),(9326,7729),(9329,7730),(9330,7731),(9338,7732),(9339,7733),(9340,7734),(9344,7736),(9346,7739),(9348,7740),(9353,7741),(9358,7742),(9363,7743),(9371,7744),(9379,7745),(9384,7746),(9389,7747),(9394,7748),(9400,7749),(9404,7750),(9405,7751),(9406,7752),(9407,7753),(9408,7754),(9410,7756),(9411,7760),(9412,7761),(9413,7762),(9414,7763),(9415,7764),(9416,7765),(9417,7766),(9418,7767),(9420,7769),(9421,7770),(9422,7771),(9423,7772),(9424,7773),(9425,7775),(9426,7776),(9427,7777),(9429,7778),(9430,7779),(9431,7780),(9432,7781),(9433,7782),(9436,7783),(9442,7784),(9443,7785),(9444,7789),(9445,7790),(9446,7791),(9447,7792),(9448,7793),(9449,7794),(9450,7795),(9451,7796),(9453,7797),(9455,7798),(9456,7800),(9457,7801),(9460,7802),(9461,7804),(9462,7805),(9463,7806),(9464,7807),(9465,7808),(9466,7809),(9467,7810),(9473,7811),(9474,7812),(9475,7813),(9477,7814),(9480,7815),(9481,7816),(9482,7817),(9483,7818),(9484,7819),(9485,7820),(9488,7821),(9490,7822),(9491,7823),(9492,7824),(9493,7825),(9494,7826),(9496,7827),(9500,7828),(9504,7830),(9505,7831),(9506,7832),(9507,7833),(9508,7834),(9509,7835),(9512,7836),(9513,7837),(9514,7838),(9515,7839),(9517,7840),(9518,7841),(9520,7843),(9521,7844),(9522,7845),(9529,7847),(9533,7849),(9534,7850),(9536,7851),(9540,7854),(9543,7856),(9544,7858),(9545,7859),(9546,7860),(9547,7861),(9549,7862),(9552,7863),(9553,7864),(9554,7865),(9555,7866),(9557,7867),(9558,7869),(9559,7870),(9560,7871),(9562,7873),(9563,7875),(9564,7876),(9565,7877),(9566,7878),(9568,7879),(9569,7880),(9571,7881),(9572,7882),(9579,7884),(9580,7886),(9581,7887),(9582,7888),(9583,7889),(9584,7890),(9586,7891),(9589,7892),(9593,7893),(9597,7894),(9598,7896),(9599,7897),(9601,7898),(9602,7899),(9603,7900),(9604,7901),(9605,7902),(9608,7903),(9609,7904),(9610,7905),(9611,7910),(9612,7912),(9614,7915),(9616,7916),(9617,7917),(9619,7918),(9620,7919),(9621,7920),(9622,7921),(9623,7922),(9624,7923),(9625,7924),(9626,7925),(9627,7926),(9628,7927),(9629,7928),(9632,7929),(9633,7931),(9634,7932),(9635,7933),(9636,7934),(9637,7935),(9640,7936),(9641,7937),(9642,7939),(9643,7940),(9644,7941),(9645,7942),(9646,7943),(9647,7944),(9649,7945),(9650,7946),(9652,7950),(9654,7951),(9655,7952),(9656,7953),(9657,7954),(9658,7955),(9659,7956),(9660,7957),(9661,7958),(9662,7959),(9663,7960),(9664,7961),(9666,7962),(9669,7963),(9670,7964),(9675,7965),(9676,7966),(9677,7967),(9678,7968),(9679,7970),(9680,7971),(9681,7973),(9682,7974),(9683,7975),(9684,7976),(9685,7977),(9688,7978),(9689,7979),(9690,7980),(9691,7981),(9692,7982),(9693,7983),(9694,7984),(9695,7985),(9696,7986),(9698,7987),(9700,7988),(9701,7990),(9702,7991),(9703,7992),(9704,7993),(9705,7994),(9706,7995),(9707,7996),(9708,7997),(9709,7998),(9710,7999),(9712,8000),(9715,8001),(9716,8002),(9717,8003),(9722,8004),(9723,8005),(9724,8006),(9725,8008),(9730,8009),(9731,8010),(9734,8011),(9735,8012),(9736,8015),(9737,8016),(9738,8018),(9739,8019),(9740,8020),(9741,8021),(9742,8024),(9743,8025),(9744,8026),(9747,8028),(9748,8029),(9750,8031),(9751,8033),(9752,8034),(9753,8035),(9754,8036),(9756,8037),(9758,8038),(9759,8040),(9760,8041),(9761,8042),(9762,8043),(9763,8044),(9764,8045),(9765,8046),(9766,8047),(9767,8048),(9768,8049),(9769,8050),(9770,8051),(9771,8052),(9774,8053),(9777,8054),(9778,8056),(9779,8057),(9781,8058),(9782,8059),(9783,8060),(9784,8062),(9787,8063),(9788,8066),(9789,8067),(9791,8068),(9792,8074),(9793,8075),(9794,8076),(9795,8077),(9796,8078),(9797,8079),(9798,8080),(9799,8081),(9800,8082),(9801,8083),(9802,8084),(9803,8085),(9804,8086),(9805,8087),(9807,8088),(9808,8089),(9809,8090),(9810,8091),(9811,8092),(9813,8093),(9814,8094),(9816,8095),(9817,8096),(9818,8097),(9819,8098),(9820,8099),(9821,8100),(9823,8101),(9826,8102),(9827,8103),(9828,8104),(9829,8105),(9830,8106),(9832,8107),(9833,8108),(9835,8109),(9837,8110),(9840,8111),(9841,8112),(9842,8113),(9843,8114),(9846,8116),(9847,8118),(9848,8119),(9851,8120),(9852,8121),(9853,8122),(9855,8123),(9858,8124),(9859,8125),(9862,8126),(9864,8128),(9867,8129),(9868,8131),(9869,8136),(9870,8137),(9871,8138),(9872,8139),(9873,8140),(9874,8141),(9875,8142),(9876,8143),(9877,8144),(9878,8146),(9880,8147),(9883,8148),(9884,8149),(9888,8150),(9889,8151),(9890,8152),(9892,8153),(9893,8154),(9894,8155),(9895,8156),(9896,8157),(9897,8158),(9898,8159),(9899,8160),(9900,8161),(9901,8162),(9902,8163),(9907,8164),(9908,8165),(9909,8166),(9910,8168),(9911,8169),(9912,8170),(9913,8171),(9914,8172),(9915,8173),(9916,8174),(9917,8175),(9918,8176),(9919,8177),(9921,8179),(9923,8183),(9925,8186),(9926,8187),(9927,8188),(9928,8189),(9931,8190),(9936,8191),(9938,8192),(9939,8193),(9941,8194),(9943,8195),(9945,8196),(9950,8197),(9955,8198),(9961,8200),(9962,8201),(9970,8203),(9974,8206),(9975,8207),(9976,8208),(9977,8210),(9978,8211),(9987,8212),(10001,8213),(10019,8214),(10034,8215),(10036,8217),(10037,8218),(10046,8219),(10060,8220),(10078,8221),(10093,8222),(10095,8224),(10096,8225),(10110,8226),(10128,8227),(10143,8228),(10145,8230),(10146,8231),(10158,8232),(10159,8233),(10163,8234),(10168,8235),(10169,8236),(10172,8238),(10174,8241),(10175,8242),(10187,8243),(10191,8244),(10193,8246),(10194,8247),(10204,8248),(10218,8249),(10232,8250),(10251,8251),(10253,8253),(10254,8254),(10264,8255),(10278,8256),(10297,8257),(10299,8259),(10300,8260),(10319,8261),(10321,8263),(10322,8264),(10336,8265),(10355,8266),(10358,8269),(10372,8270),(10391,8271),(10393,8273),(10394,8277),(10395,8278),(10396,8279),(10397,8280),(10398,8281),(10399,8282),(10400,8283),(10402,8284),(10404,8285),(10405,8287),(10406,8288),(10409,8289),(10410,8291),(10411,8292),(10412,8293),(10413,8294),(10414,8295),(10415,8296),(10416,8297),(10422,8298),(10423,8299),(10424,8300),(10426,8301),(10427,8302),(10428,8303),(10429,8304),(10430,8305),(10431,8306),(10433,8307),(10434,8308),(10435,8309),(10436,8310),(10437,8311),(10438,8312),(10439,8313),(10442,8314),(10443,8315),(10444,8316),(10445,8317),(10446,8318),(10447,8319),(10449,8321),(10450,8322),(10451,8323),(10458,8325),(10462,8327),(10463,8328),(10464,8329),(10468,8332),(10470,8334),(10471,8336),(10472,8337),(10473,8338),(10475,8339),(10478,8340),(10479,8341),(10480,8342),(10485,8343),(10486,8344),(10487,8345),(10488,8347),(10492,8348),(10493,8349),(10494,8351),(10495,8352),(10496,8353),(10497,8354),(10498,8355),(10499,8356),(10500,8357),(10501,8358),(10502,8359),(10503,8360),(10504,8361),(10505,8362),(10507,8363),(10510,8364),(10511,8365),(10512,8366),(10513,8367),(10514,8368),(10515,8369),(10516,8370),(10522,8371),(10523,8372),(10524,8373),(10525,8374),(10530,8375),(10531,8376),(10532,8377),(10533,8379),(10538,8380),(10539,8381),(10542,8382),(10543,8383),(10544,8385),(10545,8386),(10546,8387),(10547,8388),(10548,8389),(10549,8390),(10550,8391),(10551,8392),(10552,8393),(10559,8394),(10561,8396),(10562,8398),(10563,8399),(10564,8401),(10565,8402),(10566,8403),(10567,8404),(10568,8405),(10569,8406),(10570,8407),(10571,8408),(10572,8409),(10573,8410),(10574,8411),(10575,8412),(10577,8414),(10578,8415),(10579,8416),(10580,8417),(10581,8418),(10583,8421),(10584,8423),(10585,8424),(10586,8425),(10587,8426),(10594,8427),(10596,8429),(10597,8431),(10598,8436),(10599,8439),(10600,8440),(10601,8441),(10603,8444),(10605,8445),(10606,8446),(10607,8447),(10608,8448),(10609,8449),(10610,8450),(10611,8451),(10612,8452),(10613,8453),(10615,8455),(10616,8456),(10617,8458),(10618,8459),(10619,8460),(10620,8461),(10621,8462),(10622,8463),(10623,8465),(10624,8467),(10625,8468),(10626,8469),(10627,8470),(10628,8471),(10630,8473),(10632,8481),(10633,8482),(10634,8483),(10635,8484),(10636,8485),(10637,8486),(10638,8488),(10640,8489),(10641,8490),(10642,8491),(10644,8494),(10645,8495),(10648,8496),(10651,8497),(10654,8498),(10657,8499),(10659,8502),(10660,8503),(10661,8504),(10662,8505),(10664,8506),(10665,8507),(10667,8508),(10669,8510),(10671,8513),(10672,8514),(10673,8515),(10674,8516),(10676,8517),(10677,8518),(10678,8520),(10680,8523),(10681,8524),(10682,8525),(10683,8526),(10685,8527),(10686,8528),(10687,8530),(10689,8533),(10690,8534),(10691,8535),(10692,8536),(10694,8537),(10695,8538),(10697,8539),(10700,8540),(10701,8542),(10703,8546),(10704,8547),(10705,8548),(10706,8549),(10709,8550),(10710,8551),(10711,8552),(10712,8553),(10713,8554),(10714,8555),(10715,8556),(10716,8557),(10718,8559),(10719,8560),(10720,8561),(10721,8562),(10724,8563),(10725,8564),(10726,8566),(10727,8568),(10728,8569),(10729,8570),(10730,8571),(10731,8572),(10732,8573),(10734,8574),(10737,8575),(10738,8576),(10739,8578),(10742,8579),(10744,8581),(10745,8582),(10748,8583),(10749,8584),(10750,8586),(10755,8587),(10756,8589),(10757,8590),(10758,8591),(10761,8595),(10764,8596),(10765,8597),(10766,8598),(10767,8599),(10768,8600),(10769,8601),(10770,8602),(10775,8603),(10776,8604),(10777,8605),(10778,8606),(10784,8607),(10786,8608),(10787,8609),(10788,8610),(10790,8612),(10792,8613),(10793,8614),(10794,8616),(10795,8617),(10796,8618),(10797,8619),(10798,8620),(10799,8621),(10801,8622),(10802,8623),(10804,8624),(10805,8626),(10806,8627),(10807,8628),(10808,8629),(10809,8631),(10812,8632),(10813,8634),(10817,8637),(10818,8638),(10819,8639),(10820,8640),(10821,8641),(10823,8642),(10825,8643),(10827,8647),(10831,8648),(10832,8649),(10833,8650),(10834,8651),(10835,8652),(10836,8653),(10837,8654),(10838,8655),(10839,8656),(10840,8657),(10841,8658),(10846,8659),(10847,8660),(10848,8661),(10849,8662),(10855,8663),(10857,8664),(10858,8665),(10859,8666),(10861,8668),(10863,8669),(10864,8670),(10865,8672),(10866,8673),(10867,8674),(10868,8675),(10869,8676),(10872,8677),(10873,8679),(10874,8680),(10875,8681),(10876,8682),(10877,8683),(10878,8684),(10879,8685),(10883,8686),(10884,8687),(10885,8688),(10887,8690),(10888,8691),(10889,8692),(10890,8693),(10891,8694),(10892,8695),(10893,8696),(10894,8697),(10895,8698),(10896,8699),(10897,8700),(10898,8701),(10899,8702),(10901,8703),(10902,8704),(10903,8705),(10905,8706),(10906,8707),(10907,8708),(10908,8709),(10909,8711),(10910,8712),(10911,8713),(10912,8715),(10913,8716),(10914,8717),(10915,8718),(10916,8719),(10917,8720),(10918,8721),(10919,8722),(10920,8723),(10921,8724),(10922,8725),(10923,8726),(10924,8727),(10925,8728),(10926,8729),(10927,8730),(10928,8731),(10929,8732),(10930,8733),(10931,8734),(10932,8735),(10933,8736),(10935,8737),(10937,8738),(10942,8739),(10943,8740),(10944,8741),(10948,8742),(10949,8743),(10951,8744),(10953,8745),(10954,8747),(10955,8748),(10956,8749),(10957,8750),(10958,8751),(10959,8752),(10960,8753),(10962,8754),(10965,8755),(10966,8756),(10968,8757),(10969,8758),(10970,8759),(10972,8761),(10973,8763),(10974,8765),(10979,8766),(10984,8767),(10985,8768),(10986,8769),(10987,8770),(10991,8771),(10993,8773),(10995,8777),(10997,8778),(11002,8779),(11008,8782),(11009,8783),(11010,8784),(11011,8785),(11012,8786),(11013,8787),(11014,8788),(11015,8789),(11016,8790),(11018,8791),(11021,8792),(11022,8793),(11023,8794),(11024,8795),(11025,8796),(11026,8797),(11029,8798),(11030,8801),(11031,8802),(11032,8803),(11033,8804),(11034,8805),(11035,8806),(11036,8808),(11037,8809),(11038,8810),(11039,8811),(11040,8812),(11042,8814),(11043,8817),(11044,8818),(11047,8819),(11050,8820),(11051,8821),(11052,8822),(11053,8823),(11054,8824),(11057,8825),(11060,8827),(11064,8830),(11066,8831),(11069,8832),(11070,8835),(11071,8836),(11074,8837),(11075,8839),(11076,8840),(11077,8841),(11078,8842),(11079,8843),(11080,8844),(11081,8845),(11082,8846),(11083,8847),(11085,8848),(11087,8849),(11091,8850),(11096,8851),(11097,8852),(11098,8853),(11099,8854),(11100,8855),(11105,8856),(11106,8857),(11108,8858),(11110,8859),(11111,8861),(11112,8862),(11113,8863),(11114,8864),(11115,8865),(11116,8866),(11117,8867),(11119,8868),(11122,8869),(11123,8870),(11125,8871),(11126,8872),(11127,8873),(11129,8875),(11130,8877),(11131,8879),(11132,8880),(11134,8881),(11139,8883),(11143,8884),(11148,8885),(11149,8887),(11150,8888),(11151,8889),(11152,8890),(11153,8891),(11158,8892),(11160,8894),(11162,8898),(11164,8899),(11165,8900),(11167,8901),(11168,8902),(11169,8903),(11170,8904),(11172,8907),(11175,8908),(11176,8909),(11177,8910),(11178,8911),(11179,8912),(11181,8914),(11182,8917),(11183,8919),(11184,8920),(11185,8921),(11186,8922),(11187,8923),(11189,8924),(11192,8925),(11193,8926),(11194,8927),(11195,8928),(11196,8929),(11197,8930),(11198,8931),(11199,8932),(11200,8933),(11202,8935),(11203,8937),(11205,8939),(11206,8940),(11207,8941),(11208,8942),(11209,8943),(11210,8944),(11212,8946),(11213,8948),(11214,8950),(11215,8951),(11216,8952),(11217,8953),(11218,8954),(11220,8955),(11223,8956),(11224,8957),(11225,8958),(11226,8959),(11227,8960),(11228,8961),(11229,8962),(11230,8963),(11231,8964),(11232,8965),(11233,8966),(11234,8967),(11235,8968),(11236,8969),(11237,8970),(11238,8971),(11241,8972),(11242,8973),(11246,8975),(11248,8979),(11249,8980),(11250,8981),(11252,8984),(11255,8985),(11258,8986),(11259,8987),(11260,8989),(11261,8990),(11264,8991),(11265,8993),(11267,8994),(11271,8997),(11273,8998),(11274,8999),(11275,9000),(11276,9001),(11277,9002),(11278,9003),(11279,9004),(11282,9005),(11283,9006),(11286,9007),(11289,9008),(11290,9009),(11292,9011),(11293,9012),(11294,9013),(11295,9014),(11296,9016),(11297,9017),(11298,9018),(11299,9019),(11301,9022),(11302,9023),(11304,9024),(11306,9025),(11307,9026),(11308,9027),(11309,9028),(11310,9029),(11312,9030),(11314,9031),(11316,9032),(11317,9034),(11319,9037),(11320,9038),(11321,9039),(11322,9040),(11323,9041),(11324,9042),(11326,9043),(11328,9044),(11329,9046),(11330,9048),(11332,9049),(11333,9050),(11334,9051),(11335,9052),(11336,9053),(11338,9054),(11340,9055),(11342,9056),(11344,9057),(11345,9059),(11347,9062),(11348,9063),(11349,9064),(11350,9065),(11351,9066),(11352,9067),(11353,9068),(11354,9069),(11355,9070),(11356,9071),(11358,9072),(11359,9073),(11360,9074),(11361,9076),(11362,9077),(11363,9078),(11364,9080),(11365,9081),(11366,9082),(11367,9083),(11369,9084),(11370,9085),(11371,9086),(11373,9089),(11374,9090),(11375,9091),(11376,9093),(11377,9094),(11378,9096),(11380,9099),(11381,9100),(11382,9101),(11383,9102),(11384,9103),(11385,9104),(11386,9105),(11387,9106),(11393,9107),(11399,9108),(11403,9109),(11404,9110),(11405,9111),(11406,9112),(11407,9113),(11408,9115),(11409,9116),(11410,9117),(11411,9119),(11412,9120),(11413,9121),(11414,9122),(11415,9123),(11416,9125),(11417,9126),(11418,9127),(11419,9128),(11420,9129),(11421,9130),(11422,9131),(11425,9132),(11428,9133),(11429,9135),(11431,9137),(11432,9139),(11435,9141),(11436,9143),(11438,9146),(11439,9147),(11441,9148),(11442,9149),(11443,9150),(11444,9151),(11446,9152),(11448,9153),(11450,9157),(11451,9158),(11452,9159),(11453,9160),(11454,9161),(11455,9162),(11457,9163),(11459,9164),(11460,9166),(11461,9168),(11464,9169),(11465,9170),(11468,9171),(11471,9172),(11472,9174),(11473,9175),(11476,9176),(11477,9178),(11478,9179),(11480,9180),(11483,9181),(11485,9182),(11486,9184),(11488,9185),(11491,9188),(11493,9189),(11494,9190),(11495,9191),(11496,9192),(11497,9193),(11498,9194),(11501,9196),(11502,9197),(11503,9198),(11504,9199),(11505,9200),(11507,9201),(11509,9206),(11511,9207),(11512,9208),(11513,9209),(11516,9210),(11519,9211),(11520,9213),(11521,9214),(11522,9215),(11523,9216),(11524,9217),(11525,9218),(11526,9219),(11527,9220),(11528,9221),(11529,9222),(11530,9223),(11532,9224),(11533,9225),(11534,9226),(11535,9227),(11536,9228),(11537,9229),(11538,9230),(11539,9231),(11540,9232),(11541,9233),(11542,9234),(11543,9235),(11544,9236),(11545,9237),(11546,9238),(11547,9239),(11548,9240),(11549,9241),(11550,9242),(11552,9243),(11553,9244),(11554,9245),(11555,9246),(11557,9248),(11558,9249),(11560,9250),(11561,9251),(11562,9252),(11563,9253),(11564,9256),(11565,9259),(11566,9260),(11567,9261),(11568,9262),(11569,9263),(11570,9264),(11571,9265),(11572,9266),(11573,9267),(11574,9268),(11575,9269),(11577,9270),(11578,9271),(11579,9272),(11581,9273),(11582,9274),(11583,9275),(11584,9276),(11585,9277),(11586,9278),(11587,9279),(11588,9280),(11589,9281),(11590,9284),(11591,9285),(11592,9286),(11593,9287),(11594,9288),(11595,9289),(11596,9292),(11597,9293),(11598,9294),(11599,9295),(11600,9296),(11603,9297),(11604,9298),(11605,9299),(11606,9300),(11607,9301),(11610,9303),(11612,9305),(11614,9306),(11615,9307),(11619,9308),(11622,9309),(11623,9310),(11626,9311),(11631,9312),(11632,9314),(11636,9315),(11640,9316),(11644,9317),(11647,9318),(11648,9319),(11651,9320),(11656,9321),(11657,9323),(11661,9324),(11662,9325),(11663,9326),(11664,9327),(11668,9328),(11669,9329),(11670,9330),(11672,9331),(11673,9332),(11674,9333),(11678,9334),(11679,9335),(11680,9336),(11684,9337),(11688,9338),(11693,9339),(11695,9340),(11696,9342),(11700,9343),(11701,9344),(11702,9345),(11704,9346),(11706,9347),(11707,9348),(11709,9349),(11711,9352),(11712,9353),(11714,9354),(11715,9355),(11716,9356),(11717,9357),(11718,9358),(11719,9359),(11720,9360),(11723,9361),(11725,9363),(11728,9364),(11729,9365),(11730,9366),(11733,9367),(11734,9369),(11736,9370),(11737,9371),(11739,9372),(11740,9373),(11741,9374),(11742,9375),(11743,9376),(11744,9377),(11745,9378),(11746,9379),(11747,9380),(11748,9381),(11749,9382),(11750,9384),(11751,9386),(11752,9387),(11753,9388),(11754,9389),(11755,9390),(11756,9391),(11758,9393),(11759,9396),(11760,9397),(11761,9398),(11762,9399),(11763,9400),(11764,9401),(11765,9402),(11766,9403),(11767,9405),(11768,9408),(11769,9409),(11770,9410),(11772,9412),(11773,9413),(11774,9414),(11775,9415),(11778,9416),(11779,9418),(11780,9421),(11781,9422),(11782,9423),(11783,9424),(11784,9425),(11785,9426),(11787,9427),(11789,9428),(11790,9430),(11791,9432),(11792,9433),(11793,9434),(11794,9435),(11795,9436),(11796,9437),(11800,9438),(11801,9439),(11803,9440),(11804,9441),(11805,9442),(11809,9443),(11810,9444),(11811,9445),(11815,9446),(11816,9447),(11817,9448),(11819,9449),(11820,9451),(11821,9452),(11822,9453),(11823,9454),(11824,9455),(11825,9456),(11826,9457),(11827,9458),(11828,9459),(11829,9460),(11830,9461),(11831,9462),(11832,9463),(11835,9464),(11837,9466),(11838,9467),(11840,9468),(11841,9469),(11842,9470),(11843,9471),(11844,9472),(11845,9473),(11846,9474),(11847,9475),(11848,9476),(11849,9477),(11850,9478),(11851,9479),(11852,9480),(11853,9481),(11856,9482),(11859,9484),(11861,9486),(11862,9487),(11864,9488),(11865,9489),(11866,9490),(11867,9491),(11868,9492),(11869,9493),(11870,9494),(11871,9496),(11872,9497),(11873,9498),(11874,9499),(11875,9500),(11876,9501),(11877,9502),(11879,9504),(11880,9505),(11881,9506),(11882,9507),(11883,9508),(11884,9509),(11887,9510),(11890,9512),(11892,9514),(11893,9515),(11895,9516),(11896,9517),(11897,9518),(11898,9519),(11899,9520),(11900,9521),(11901,9522),(11902,9523),(11903,9525),(11904,9526),(11905,9527),(11906,9528),(11907,9531),(11908,9532),(11909,9533),(11910,9534),(11911,9535),(11912,9536),(11913,9537),(11916,9539),(11917,9540),(11919,9541),(11922,9542),(11923,9543),(11924,9544),(11925,9545),(11926,9546),(11927,9548),(11930,9549),(11931,9550),(11934,9551),(11935,9552),(11938,9554),(11939,9555),(11944,9556),(11949,9558),(11951,9561),(11952,9562),(11953,9563),(11954,9565),(11955,9567),(11956,9568),(11957,9571),(11958,9572),(11959,9573),(11960,9574),(11961,9575),(11962,9576),(11963,9577),(11964,9578),(11965,9579),(11966,9580),(11967,9581),(11968,9582),(11969,9583),(11970,9584),(11971,9585),(11972,9586),(11973,9587),(11977,9588),(11978,9589),(11981,9590),(11982,9591),(11984,9592),(11985,9593),(11986,9594),(11987,9595),(11991,9596),(11992,9597),(11994,9598),(11995,9599),(11996,9600),(11997,9601),(11998,9602),(11999,9603),(12000,9604),(12001,9605),(12002,9606),(12003,9607),(12004,9610),(12005,9611),(12006,9612),(12007,9613),(12008,9616),(12009,9617),(12010,9618),(12011,9619),(12012,9620),(12013,9621),(12014,9622),(12015,9623),(12016,9624),(12017,9625),(12018,9626),(12019,9627),(12022,9628),(12024,9629),(12025,9630),(12026,9631),(12027,9632),(12028,9635),(12029,9636),(12030,9637),(12031,9638),(12032,9639),(12033,9640),(12034,9641),(12035,9642),(12036,9643),(12037,9644),(12038,9645),(12039,9646),(12042,9647),(12043,9648),(12044,9650),(12045,9651),(12046,9652),(12047,9653),(12048,9655),(12049,9656),(12050,9657),(12051,9658),(12052,9660),(12053,9661),(12054,9662),(12055,9663),(12056,9664),(12057,9665),(12058,9666),(12059,9667),(12060,9668),(12063,9669),(12065,9670),(12066,9672),(12067,9673),(12068,9675),(12069,9677),(12070,9678),(12071,9679),(12072,9680),(12073,9681),(12074,9682),(12077,9683),(12078,9684),(12079,9685),(12080,9686),(12081,9688),(12082,9690),(12083,9691),(12084,9693),(12088,9694),(12093,9695),(12095,9696),(12096,9698),(12097,9700),(12098,9701),(12099,9702),(12100,9703),(12101,9704),(12102,9705),(12106,9706),(12107,9707),(12108,9708),(12109,9711),(12110,9712),(12113,9713),(12116,9714),(12119,9716),(12120,9719),(12121,9720),(12122,9721),(12126,9722),(12127,9723),(12128,9724),(12132,9726),(12133,9727),(12135,9728),(12136,9729),(12137,9730),(12138,9731),(12139,9732),(12140,9733),(12141,9734),(12142,9735),(12143,9736),(12144,9737),(12145,9738),(12146,9739),(12147,9740),(12148,9741),(12151,9742),(12153,9744),(12154,9745),(12155,9746),(12156,9749),(12157,9750),(12158,9751),(12159,9753),(12160,9754),(12161,9755),(12162,9756),(12163,9757),(12164,9758),(12169,9759),(12171,9760),(12172,9762),(12173,9763),(12175,9765),(12176,9766),(12180,9767),(12182,9768),(12183,9769),(12184,9770),(12185,9771),(12186,9772),(12187,9773),(12188,9774),(12193,9775),(12196,9776),(12197,9778),(12199,9780),(12200,9781),(12201,9782),(12202,9783),(12203,9784),(12204,9785),(12205,9786),(12210,9787),(12211,9788),(12213,9789),(12214,9790),(12215,9792),(12216,9794),(12218,9798),(12219,9799),(12223,9800),(12225,9801),(12226,9802),(12230,9804),(12231,9805),(12232,9806),(12233,9807),(12235,9808),(12236,9809),(12237,9811),(12238,9814),(12239,9815),(12240,9816),(12241,9817),(12242,9818),(12246,9819),(12247,9820),(12250,9821),(12251,9822),(12254,9823),(12257,9824),(12258,9826),(12259,9827),(12260,9829),(12261,9830),(12263,9831),(12264,9832),(12265,9833),(12266,9834),(12269,9835),(12270,9836),(12274,9838),(12275,9840),(12276,9843),(12277,9844),(12278,9845),(12279,9846),(12280,9847),(12281,9848),(12282,9849),(12283,9850),(12284,9853),(12285,9854),(12286,9855),(12287,9856),(12288,9857),(12289,9858),(12291,9859),(12292,9862),(12293,9863),(12294,9864),(12295,9865),(12296,9866),(12297,9867),(12298,9868),(12303,9870),(12305,9872),(12306,9875),(12307,9876),(12309,9880),(12310,9881),(12311,9882),(12312,9883),(12313,9884),(12314,9885),(12315,9886),(12316,9887),(12318,9888),(12319,9890),(12320,9891),(12321,9892),(12322,9893),(12323,9894),(12325,9896),(12326,9898),(12327,9900),(12328,9902),(12331,9905),(12335,9906),(12336,9907),(12339,9908),(12340,9909),(12341,9910),(12342,9912),(12343,9913),(12344,9914),(12345,9915),(12346,9916),(12348,9917),(12350,9918),(12352,9919),(12353,9921),(12354,9922),(12355,9923),(12356,9924),(12357,9925),(12358,9926),(12359,9927),(12360,9929),(12361,9930),(12363,9932),(12364,9933),(12365,9934),(12366,9935),(12367,9936),(12368,9938),(12369,9939),(12370,9940),(12371,9941),(12376,9942),(12377,9943),(12378,9944),(12379,9945),(12385,9946),(12387,9947),(12388,9948),(12389,9949),(12391,9951),(12393,9952),(12394,9953),(12395,9956),(12396,9957),(12397,9958),(12398,9959),(12399,9960),(12400,9961),(12401,9962),(12402,9963),(12403,9964),(12404,9965),(12405,9966),(12406,9967),(12407,9968),(12408,9969),(12409,9970),(12410,9971),(12411,9972),(12412,9973),(12413,9974),(12414,9976),(12419,9977),(12420,9978),(12421,9979),(12422,9980),(12428,9981),(12431,9982),(12432,9983),(12433,9984),(12434,9985),(12435,9987),(12436,9988),(12437,9989),(12438,9990),(12439,9991),(12440,9992),(12442,9993),(12443,9994),(12445,9995),(12446,9997),(12447,9998),(12448,9999),(12449,10000),(12450,10001),(12451,10002),(12452,10003),(12453,10004),(12454,10005),(12455,10007),(12456,10008),(12457,10009),(12458,10010),(12459,10011),(12460,10013),(12461,10014),(12462,10015),(12463,10016),(12464,10017),(12465,10018),(12466,10020),(12469,10021),(12470,10024),(12471,10027),(12472,10028),(12473,10029),(12474,10030),(12475,10031),(12476,10032),(12477,10033),(12478,10034),(12479,10035),(12484,10036),(12485,10037),(12486,10038),(12487,10039),(12493,10040),(12495,10041),(12496,10042),(12497,10043),(12499,10045),(12501,10046),(12502,10047),(12503,10049),(12504,10050),(12505,10051),(12506,10052),(12507,10053),(12508,10054),(12510,10055),(12511,10056),(12513,10057),(12514,10059),(12515,10060),(12516,10061),(12517,10062),(12518,10063),(12519,10064),(12520,10065),(12521,10066),(12522,10068),(12523,10069),(12524,10070),(12525,10071),(12526,10072),(12527,10073),(12528,10074),(12529,10075),(12530,10076),(12531,10078),(12532,10080),(12535,10081),(12536,10083),(12537,10087),(12538,10088),(12539,10089),(12540,10090),(12541,10091),(12542,10092),(12543,10093),(12544,10094),(12545,10095),(12546,10096),(12547,10097),(12548,10098),(12549,10099),(12550,10100),(12553,10101),(12555,10103),(12556,10105),(12557,10106),(12558,10107),(12559,10108),(12560,10109),(12561,10110),(12563,10111),(12564,10112),(12565,10113),(12570,10114),(12572,10115),(12573,10116),(12574,10117),(12575,10118),(12576,10119),(12577,10120),(12578,10121),(12579,10122),(12580,10123),(12583,10124),(12586,10125),(12591,10127),(12593,10130),(12596,10131),(12597,10132),(12598,10133),(12601,10134),(12602,10135),(12603,10136),(12605,10137),(12606,10139),(12608,10140),(12609,10141),(12610,10142),(12611,10143),(12612,10144),(12613,10145),(12614,10146),(12615,10147),(12616,10148),(12617,10149),(12618,10150),(12619,10151),(12620,10152),(12621,10153),(12622,10154),(12623,10155),(12624,10157),(12625,10158),(12628,10159),(12632,10160),(12634,10161),(12637,10162),(12638,10163),(12639,10164),(12640,10165),(12641,10166),(12642,10167),(12647,10168),(12653,10169),(12654,10170),(12659,10172),(12661,10176),(12664,10177),(12665,10179),(12666,10180),(12667,10183),(12668,10184),(12669,10185),(12670,10186),(12671,10187),(12673,10188),(12675,10189),(12676,10190),(12677,10191),(12678,10192),(12679,10193),(12680,10194),(12681,10195),(12684,10196),(12687,10197),(12688,10198),(12689,10199),(12690,10200),(12693,10201),(12696,10203),(12697,10204),(12698,10205),(12699,10206),(12702,10207),(12703,10209),(12704,10211),(12705,10212),(12706,10213),(12708,10214),(12709,10216),(12710,10217),(12711,10218),(12712,10220),(12713,10221),(12714,10222),(12715,10223),(12720,10224),(12721,10225),(12722,10226),(12724,10227),(12725,10229),(12726,10230),(12727,10231),(12728,10232),(12729,10233),(12730,10234),(12731,10235),(12732,10236),(12733,10237),(12734,10238),(12735,10239),(12736,10240),(12737,10242),(12738,10243),(12739,10244),(12740,10245),(12741,10246),(12742,10247),(12743,10248),(12744,10249),(12745,10251),(12746,10252),(12747,10253),(12748,10254),(12749,10255),(12750,10256),(12751,10257),(12752,10258),(12753,10259),(12754,10260),(12755,10262),(12756,10263),(12757,10264),(12758,10265),(12759,10266),(12760,10267),(12761,10268),(12762,10270),(12763,10271),(12764,10272),(12765,10273),(12766,10274),(12767,10277),(12768,10278),(12769,10279),(12770,10280),(12772,10282),(12776,10284),(12777,10285),(12778,10286),(12779,10287),(12780,10288),(12781,10289),(12782,10290),(12783,10291),(12784,10292),(12786,10293),(12787,10294),(12788,10295),(12789,10296),(12790,10297),(12791,10298),(12792,10300),(12794,10301),(12795,10302),(12796,10303),(12797,10304),(12798,10305),(12802,10306),(12806,10307),(12807,10308),(12809,10309),(12810,10311),(12811,10312),(12812,10313),(12813,10314),(12814,10315),(12815,10316),(12816,10317),(12817,10318),(12818,10319),(12819,10320),(12820,10321),(12821,10322),(12822,10323),(12823,10324),(12824,10325),(12825,10326),(12826,10327),(12827,10328),(12828,10329),(12829,10330),(12830,10331),(12831,10332),(12832,10333),(12833,10334),(12835,10336),(12836,10337),(12837,10338),(12838,10339),(12839,10340),(12840,10341),(12841,10342),(12842,10343),(12843,10345),(12844,10347),(12845,10349),(12846,10350),(12847,10351),(12848,10352),(12849,10353),(12850,10354),(12851,10355),(12852,10356),(12853,10357),(12854,10358),(12855,10359),(12856,10360),(12857,10361),(12858,10362),(12861,10364),(12863,10367),(12864,10370),(12865,10371),(12866,10372),(12867,10373),(12868,10374),(12869,10375),(12873,10376),(12874,10377),(12875,10378),(12876,10379),(12877,10380),(12878,10381),(12879,10383),(12880,10384),(12881,10385),(12884,10386),(12887,10388),(12888,10389),(12889,10390),(12890,10391),(12892,10392),(12893,10393),(12897,10394),(12901,10395),(12902,10397),(12903,10398),(12904,10399),(12905,10400),(12906,10401),(12909,10402),(12910,10403),(12911,10405),(12913,10406),(12915,10409),(12916,10410),(12917,10411),(12918,10412),(12919,10413),(12920,10414),(12921,10415),(12926,10416),(12927,10417),(12928,10418),(12934,10419),(12936,10420),(12937,10421),(12938,10422),(12940,10424),(12942,10425),(12943,10426),(12944,10429),(12945,10430),(12946,10431),(12947,10432),(12948,10433),(12949,10434),(12950,10435),(12951,10436),(12954,10437),(12957,10438),(12962,10440),(12963,10442),(12966,10443),(12967,10445),(12968,10446),(12969,10447),(12970,10448),(12971,10449),(12972,10450),(12973,10451),(12977,10452),(12978,10453),(12979,10454),(12981,10456),(12982,10457),(12983,10458),(12984,10459),(12985,10460),(12986,10461),(12987,10462),(12988,10463),(12989,10464),(12990,10465),(12991,10466),(12992,10467),(12993,10468),(12995,10469),(12996,10470),(12997,10471),(12999,10472),(13000,10473),(13001,10474),(13002,10475),(13003,10477),(13004,10478),(13005,10479),(13006,10481),(13007,10482),(13008,10483),(13011,10484),(13015,10485),(13017,10486),(13018,10487),(13019,10488),(13020,10489),(13021,10490),(13022,10491),(13023,10492),(13024,10493),(13025,10494),(13026,10495),(13027,10496),(13029,10497),(13032,10498),(13033,10499),(13035,10500),(13036,10501),(13038,10503),(13039,10506),(13040,10507),(13041,10508),(13042,10509),(13044,10510),(13046,10512),(13047,10513),(13048,10514),(13049,10515),(13052,10516),(13053,10519),(13055,10520),(13056,10521),(13057,10522),(13058,10523),(13059,10524),(13060,10525),(13061,10526),(13062,10527),(13063,10528),(13066,10529),(13067,10530),(13068,10531),(13069,10532),(13070,10533),(13071,10534),(13072,10535),(13073,10536),(13074,10537),(13075,10538),(13076,10539),(13077,10540),(13079,10542),(13080,10543),(13081,10544),(13082,10545),(13083,10546),(13084,10547),(13085,10548),(13086,10549),(13087,10550),(13088,10551),(13089,10552),(13090,10553),(13091,10554),(13092,10555),(13093,10556),(13094,10558),(13095,10559),(13098,10560),(13099,10561),(13100,10562),(13101,10563),(13102,10564),(13103,10565),(13104,10566),(13105,10567),(13106,10568),(13107,10569),(13108,10570),(13109,10571),(13110,10572),(13111,10573),(13112,10574),(13113,10575),(13117,10577),(13120,10578),(13121,10579),(13123,10581),(13124,10582),(13125,10583),(13126,10584),(13130,10585),(13131,10586),(13133,10587),(13135,10588),(13136,10590),(13137,10591),(13138,10592),(13139,10593),(13140,10594),(13144,10595),(13146,10597),(13147,10600),(13148,10601),(13151,10602),(13152,10603),(13154,10605),(13155,10607),(13158,10609),(13159,10610),(13160,10611),(13162,10612),(13165,10613),(13166,10614),(13167,10615),(13169,10617),(13170,10618),(13171,10620),(13172,10624),(13175,10625),(13176,10627),(13177,10630),(13178,10631),(13179,10632),(13180,10633),(13183,10634),(13184,10635),(13186,10636),(13190,10642),(13191,10643),(13193,10644),(13195,10645),(13196,10646),(13199,10647),(13200,10649),(13201,10650),(13202,10651),(13206,10652),(13207,10661),(13208,10662),(13209,10663),(13214,10664),(13215,10668),(13216,10670),(13218,10673),(13220,10674),(13221,10675),(13222,10676),(13223,10677),(13224,10678),(13226,10679),(13227,10681),(13228,10682),(13229,10683),(13231,10684),(13233,10685),(13234,10687),(13235,10688),(13237,10689),(13238,10690),(13241,10691),(13242,10693),(13244,10694),(13245,10696),(13246,10697),(13247,10698),(13249,10699),(13250,10700),(13253,10701),(13255,10702),(13256,10704),(13257,10705),(13258,10706),(13259,10707),(13261,10708),(13262,10710),(13264,10711),(13265,10712),(13266,10713),(13268,10714),(13270,10716),(13271,10717),(13273,10718),(13275,10719),(13277,10721),(13278,10722),(13279,10723),(13282,10725),(13283,10727),(13285,10731),(13286,10732),(13288,10733),(13289,10734),(13290,10735),(13291,10736),(13292,10737),(13293,10738),(13294,10739),(13295,10740),(13296,10741),(13297,10742),(13298,10743),(13299,10744),(13301,10746),(13302,10749),(13303,10750),(13304,10751),(13305,10752),(13306,10753),(13307,10754),(13308,10755),(13309,10756),(13310,10757),(13311,10758),(13312,10759),(13313,10760),(13314,10761),(13315,10762),(13316,10763),(13317,10764),(13318,10765),(13319,10766),(13320,10767),(13321,10768),(13322,10769),(13323,10770),(13324,10771),(13325,10772),(13326,10773),(13327,10774),(13328,10775),(13329,10776),(13330,10777),(13331,10778),(13332,10779),(13333,10780),(13334,10781),(13335,10782),(13336,10783),(13337,10784),(13338,10785),(13339,10786),(13340,10787),(13341,10788),(13342,10789),(13343,10790),(13344,10791),(13345,10792),(13346,10793),(13347,10794),(13348,10795),(13349,10796),(13350,10797),(13351,10798),(13352,10799),(13353,10800),(13354,10801),(13355,10802),(13356,10803),(13357,10804),(13358,10805),(13359,10806),(13360,10807),(13361,10808),(13362,10809),(13363,10810),(13364,10811),(13365,10812),(13366,10813),(13367,10814),(13368,10815),(13369,10816),(13370,10817),(13371,10818),(13372,10819),(13373,10820),(13374,10821),(13375,10822),(13376,10823),(13377,10824),(13378,10825),(13379,10826),(13380,10827),(13381,10828),(13382,10829),(13383,10830),(13384,10831),(13385,10832),(13386,10833),(13387,10834),(13388,10835),(13389,10836),(13390,10837),(13391,10838),(13392,10839),(13393,10840),(13394,10841),(13395,10842),(13396,10843),(13397,10844),(13398,10845),(13399,10846),(13400,10847),(13401,10848),(13402,10849),(13403,10850),(13404,10851),(13405,10852),(13406,10853),(13407,10854),(13408,10855),(13409,10856),(13410,10857),(13411,10858),(13412,10859),(13413,10860),(13414,10861),(13415,10862),(13416,10863),(13417,10864),(13418,10865),(13419,10866),(13420,10867),(13421,10868),(13422,10869),(13423,10870),(13424,10871),(13425,10872),(13426,10873),(13427,10874),(13428,10875),(13429,10876),(13430,10877),(13431,10878),(13432,10879),(13433,10880),(13435,10883),(13436,10884),(13437,10885),(13438,10886),(13439,10887),(13440,10888),(13441,10889),(13442,10890),(13443,10891),(13444,10892),(13445,10893),(13446,10894),(13447,10895),(13448,10896),(13449,10897),(13450,10898),(13451,10899),(13452,10900),(13453,10901),(13454,10902),(13455,10903),(13456,10905),(13457,10906),(13458,10908),(13459,10909),(13460,10911),(13461,10912),(13462,10913),(13464,10915),(13465,10918),(13466,10919),(13467,10920),(13468,10921),(13469,10922),(13470,10923),(13471,10924),(13472,10925),(13473,10926),(13474,10927),(13475,10928),(13476,10929),(13477,10930),(13478,10931),(13479,10932),(13480,10933),(13481,10935),(13482,10936),(13483,10937),(13484,10938),(13485,10940),(13486,10941),(13487,10942),(13488,10943),(13490,10945),(13491,10946),(13492,10947),(13493,10948),(13494,10951),(13495,10952),(13496,10953),(13497,10954),(13498,10957),(13499,10958),(13500,10959),(13501,10960),(13502,10961),(13503,10962),(13504,10963),(13505,10964),(13506,10965),(13507,10966),(13508,10967),(13509,10968),(13510,10969),(13511,10971),(13512,10973),(13513,10974),(13514,10975),(13515,10976),(13516,10977),(13517,10978),(13518,10979),(13519,10980),(13520,10981),(13521,10983),(13522,10984),(13523,10986),(13524,10987),(13525,10989),(13526,10990),(13527,10991),(13528,10992),(13529,10994),(13530,10995),(13531,10996),(13532,10997),(13533,10998),(13534,10999),(13535,11000),(13536,11001),(13537,11002),(13538,11004),(13539,11005),(13540,11006),(13541,11007),(13542,11008),(13543,11009),(13544,11010),(13545,11011),(13546,11012),(13547,11013),(13548,11014),(13549,11015),(13550,11016),(13551,11017),(13552,11018),(13553,11019),(13554,11020),(13555,11021),(13556,11022),(13557,11023),(13558,11024),(13559,11025),(13560,11026),(13561,11027),(13562,11028),(13563,11029),(13564,11030),(13565,11031),(13566,11032),(13567,11033),(13568,11035),(13569,11036),(13570,11037),(13571,11038),(13572,11039),(13573,11041),(13574,11042),(13575,11043),(13576,11044),(13577,11045),(13578,11047),(13579,11048),(13580,11049),(13581,11050),(13582,11052),(13583,11053),(13584,11055),(13585,11056),(13586,11057),(13587,11058),(13588,11060),(13589,11062),(13590,11063),(13591,11065),(13592,11066),(13593,11068),(13594,11069),(13595,11070),(13596,11071),(13597,11073),(13598,11074),(13599,11075),(13600,11077),(13601,11078),(13602,11079),(13603,11080),(13604,11082),(13605,11083),(13606,11084),(13607,11086),(13608,11087),(13609,11088),(13610,11089),(13611,11091),(13612,11092),(13613,11093),(13614,11095),(13615,11096),(13616,11097),(13617,11098),(13618,11100),(13619,11101),(13620,11102),(13621,11104),(13622,11105),(13623,11106),(13624,11107),(13625,11109),(13626,11110),(13627,11111),(13628,11113),(13629,11114),(13630,11115),(13631,11116),(13632,11118),(13633,11119),(13634,11120),(13635,11122),(13636,11123),(13637,11124),(13638,11125),(13639,11127),(13640,11128),(13641,11129),(13642,11131),(13643,11132),(13644,11133),(13645,11134),(13646,11136),(13647,11137),(13648,11138),(13649,11140),(13650,11141),(13651,11143),(13652,11144),(13653,11145),(13654,11146),(13655,11148),(13656,11149),(13657,11150),(13658,11151),(13659,11152),(13660,11153),(13661,11154),(13662,11156),(13663,11157),(13664,11159),(13665,11160),(13666,11161),(13667,11162),(13668,11163),(13669,11164),(13670,11165),(13671,11166),(13672,11167),(13673,11168),(13674,11169),(13675,11170),(13676,11171),(13677,11172),(13678,11173),(13679,11174),(13680,11175),(13681,11176),(13682,11177),(13683,11178),(13684,11180),(13685,11181),(13686,11182),(13687,11183),(13688,11184),(13689,11185),(13690,11186),(13691,11187),(13692,11188),(13694,11190),(13695,11191),(13696,11193),(13697,11194),(13698,11196),(13699,11197),(13700,11200),(13701,11201),(13702,11202),(13703,11203),(13704,11204),(13705,11205),(13706,11206),(13707,11207),(13708,11208),(13709,11209),(13710,11211),(13711,11212),(13712,11213),(13713,11214),(13714,11215),(13715,11216),(13716,11217),(13717,11218),(13718,11220),(13719,11221),(13720,11222),(13721,11223),(13722,11224),(13723,11225),(13724,11226),(13725,11227),(13726,11229),(13727,11230),(13728,11231),(13729,11232),(13730,11233),(13731,11234),(13732,11236),(13733,11237),(13734,11238),(13735,11239),(13736,11240),(13737,11241),(13738,11242),(13739,11243),(13740,11244),(13741,11245),(13742,11246),(13743,11247),(13744,11248),(13745,11249),(13746,11251),(13747,11252),(13748,11253),(13749,11254),(13750,11255),(13751,11256),(13752,11257),(13753,11258),(13754,11259),(13755,11260),(13756,11261),(13757,11263),(13758,11264),(13759,11265),(13760,11266),(13761,11267),(13762,11268),(13763,11269),(13764,11270),(13765,11271),(13766,11272),(13767,11274),(13768,11275),(13769,11276),(13770,11278),(13771,11279),(13772,11281),(13773,11282),(13774,11283),(13775,11285),(13776,11286),(13777,11287),(13778,11288),(13779,11289),(13780,11290),(13781,11291),(13782,11292),(13783,11293),(13784,11294),(13785,11295),(13786,11296),(13787,11297),(13788,11298),(13789,11299),(13790,11300),(13791,11302),(13792,11303),(13793,11304),(13794,11305),(13795,11306),(13796,11307),(13797,11309),(13798,11310),(13799,11311),(13800,11312),(13801,11313),(13802,11314),(13803,11315),(13804,11316),(13805,11317),(13806,11319),(13807,11320),(13808,11321),(13809,11322),(13810,11323),(13811,11324),(13812,11325),(13813,11326),(13814,11327),(13815,11328),(13816,11329),(13817,11330),(13818,11331),(13819,11332),(13820,11333),(13821,11334),(13822,11335),(13823,11336),(13824,11337),(13825,11338),(13826,11339),(13827,11340),(13828,11341),(13829,11342),(13830,11343),(13831,11344),(13832,11345),(13833,11346),(13834,11347),(13835,11348),(13836,11349),(13837,11350),(13838,11351),(13839,11352),(13840,11353),(13841,11354),(13842,11355),(13843,11356),(13844,11357),(13845,11358),(13846,11359),(13847,11360),(13848,11361),(13849,11362),(13850,11363),(13851,11364),(13852,11365),(13853,11366),(13854,11367),(13855,11368),(13856,11369),(13857,11370),(13858,11371),(13859,11372),(13860,11373),(13861,11374),(13862,11375),(13863,11376),(13864,11377),(13865,11378),(13866,11379),(13867,11380),(13868,11381),(13869,11382),(13870,11383),(13871,11384),(13872,11385),(13873,11386),(13874,11387),(13875,11389),(13876,11390),(13877,11391),(13878,11392),(13879,11393),(13880,11394),(13881,11396),(13882,11397),(13883,11398),(13884,11399),(13885,11400),(13886,11401),(13887,11402),(13888,11403),(13889,11404),(13890,11405),(13891,11407),(13892,11408),(13893,11409),(13894,11410),(13895,11411),(13896,11413),(13897,11415),(13898,11416),(13899,11417),(13900,11418),(13901,11419),(13902,11420),(13903,11422),(13904,11423),(13905,11424),(13906,11425),(13907,11426),(13908,11427),(13909,11428),(13910,11429),(13911,11430),(13912,11431),(13913,11432),(13914,11433),(13915,11434),(13916,11435),(13917,11436),(13918,11437),(13919,11438),(13920,11439),(13921,11440),(13922,11441),(13923,11442),(13924,11443),(13925,11444),(13926,11445),(13927,11446),(13928,11447),(13929,11448),(13930,11449),(13931,11450),(13932,11451),(13933,11452),(13934,11453),(13935,11454),(13936,11455),(13937,11456),(13938,11457),(13939,11458),(13940,11459),(13941,11460),(13942,11461),(13943,11462),(13944,11463),(13945,11464),(13946,11465),(13947,11466),(13948,11467),(13949,11468),(13950,11469),(13951,11470),(13952,11471),(13953,11472),(13954,11473),(13955,11474),(13956,11475),(13958,11477),(13959,11478),(13961,11485),(13963,11486),(13965,11487),(13966,11488),(13967,11489),(13970,11490),(13971,11491),(13972,11492),(13973,11493),(13974,11494),(13977,11496),(13978,11498),(13980,11501),(13981,11502),(13983,11503),(13985,11504),(13987,11507),(13988,11508),(13989,11509),(13991,11510),(13992,11511),(13993,11512),(13994,11513),(13997,11514),(13998,11515),(13999,11516),(14001,11517),(14003,11518),(14004,11519),(14005,11520),(14006,11521),(14009,11522),(14010,11524),(14012,11527),(14013,11529),(14015,11532),(14016,11533),(14017,11534),(14018,11535),(14019,11536),(14022,11537),(14023,11538),(14025,11542),(14027,11543),(14028,11544),(14031,11545),(14032,11546),(14033,11547),(14034,11548),(14037,11550),(14039,11552),(14040,11554),(14041,11555),(14042,11556),(14043,11557),(14044,11558),(14045,11559),(14046,11560),(14047,11561),(14048,11562),(14049,11563),(14050,11565),(14051,11568),(14055,11571),(14056,11572),(14057,11573),(14058,11574),(14059,11575),(14060,11576),(14061,11577),(14062,11578),(14063,11579),(14064,11580),(14065,11581),(14066,11582),(14067,11583),(14068,11584),(14069,11585),(14070,11586),(14071,11587),(14072,11588),(14073,11589),(14074,11590),(14075,11591),(14076,11592),(14077,11593),(14078,11594),(14079,11595),(14080,11596),(14081,11597),(14082,11598),(14083,11599),(14084,11600),(14085,11601),(14086,11602),(14087,11603),(14088,11604),(14089,11605),(14090,11606),(14091,11607),(14092,11608),(14093,11609),(14094,11611),(14095,11612),(14096,11613),(14097,11614),(14098,11615),(14099,11616),(14100,11617),(14101,11619),(14103,11620),(14105,11621),(14107,11622),(14110,11623),(14113,11624),(14117,11625),(14119,11626),(14121,11627),(14123,11629),(14124,11630),(14127,11631),(14128,11632),(14129,11633),(14130,11634),(14131,11635),(14132,11636),(14133,11638),(14135,11639),(14137,11640),(14139,11641),(14141,11642),(14143,11643),(14145,11644),(14147,11645),(14149,11646),(14150,11647),(14151,11648),(14152,11650),(14153,11651),(14154,11653),(14155,11654),(14156,11656),(14158,11657),(14160,11658),(14162,11659),(14164,11660),(14166,11661),(14168,11662),(14170,11663),(14172,11664),(14174,11665),(14176,11666),(14178,11667),(14180,11668),(14182,11669),(14184,11670),(14186,11671),(14188,11672),(14190,11673),(14192,11674),(14194,11675),(14195,11676),(14196,11678),(14198,11679),(14200,11680),(14202,11681),(14203,11682),(14204,11684),(14205,11685),(14206,11686),(14208,11687),(14209,11689),(14211,11690),(14213,11691),(14215,11692),(14217,11693),(14219,11694),(14221,11695),(14222,11696),(14223,11698),(14225,11699),(14227,11700),(14229,11701),(14230,11702),(14232,11703),(14233,11705),(14235,11708),(14237,11709),(14238,11710),(14239,11711),(14240,11712),(14241,11713),(14242,11714),(14243,11715),(14244,11716),(14245,11717),(14246,11718),(14247,11719),(14248,11720),(14249,11721),(14250,11723),(14251,11724),(14252,11725),(14253,11726),(14254,11727),(14255,11728),(14257,11729),(14258,11730),(14259,11731),(14260,11732),(14261,11733),(14262,11734),(14263,11735),(14264,11736),(14266,11737),(14267,11739),(14268,11740),(14269,11743),(14270,11744),(14271,11745),(14272,11746),(14273,11747),(14274,11748),(14275,11749),(14276,11750),(14277,11751),(14278,11752),(14279,11753),(14280,11754),(14281,11755),(14282,11756),(14283,11757),(14284,11758),(14285,11759),(14286,11760),(14287,11761),(14288,11762),(14289,11763),(14290,11764),(14291,11765),(14292,11766),(14293,11767),(14294,11768),(14295,11769),(14296,11770),(14297,11771),(14298,11772),(14299,11773),(14300,11774),(14302,11775),(14303,11776),(14304,11777),(14305,11778),(14306,11779),(14307,11780),(14308,11781),(14309,11782),(14315,11783),(14317,11784),(14318,11785),(14319,11786),(14320,11787),(14321,11788),(14322,11789),(14324,11790),(14328,11791),(14331,11792),(14335,11793),(14336,11794),(14340,11795),(14341,11797),(14342,11798),(14343,11799),(14345,11800),(14347,11801),(14350,11802),(14351,11803),(14352,11806),(14353,11807),(14354,11808),(14355,11809),(14356,11810),(14357,11811),(14358,11812),(14359,11813),(14360,11814),(14361,11815),(14362,11816),(14363,11817),(14365,11818),(14366,11819),(14367,11820),(14368,11821),(14369,11822),(14370,11823),(14371,11824),(14372,11825),(14373,11826),(14374,11827),(14375,11828),(14376,11829),(14377,11830),(14378,11831),(14379,11832),(14380,11833),(14381,11834),(14382,11835),(14383,11836),(14384,11837),(14385,11838),(14386,11839),(14387,11840),(14388,11841),(14390,11842),(14391,11843),(14393,11844),(14394,11845),(14395,11846),(14396,11847),(14397,11848),(14398,11849),(14399,11850),(14400,11851),(14401,11852),(14402,11853),(14403,11854),(14404,11855),(14405,11856),(14408,11857),(14409,11858),(14411,11859),(14412,11860),(14413,11861),(14414,11862),(14415,11863),(14416,11864),(14417,11865),(14418,11866),(14419,11867),(14420,11868),(14421,11869),(14422,11870),(14423,11871),(14424,11872),(14425,11873),(14426,11874),(14427,11875),(14428,11876),(14429,11877),(14430,11878),(14431,11879),(14432,11880),(14433,11881),(14434,11882),(14435,11883),(14436,11884),(14437,11885),(14438,11886),(14439,11887),(14440,11888),(14441,11889),(14442,11890),(14443,11891),(14444,11892),(14445,11893),(14446,11894),(14447,11895),(14448,11896),(14449,11897),(14450,11898),(14451,11899),(14452,11900),(14453,11901),(14454,11902),(14455,11903),(14456,11904),(14457,11905),(14458,11906),(14459,11907),(14460,11908),(14461,11909),(14462,11910),(14463,11911),(14464,11912),(14465,11913),(14466,11914),(14467,11915),(14468,11916),(14469,11917),(14470,11918),(14471,11919),(14472,11920),(14473,11921),(14474,11922),(14475,11923),(14476,11924),(14477,11925),(14478,11926),(14479,11927),(14480,11928),(14481,11929),(14482,11930),(14483,11931),(14484,11932),(14485,11933),(14486,11934),(14487,11935),(14488,11936),(14489,11937),(14490,11938),(14491,11939),(14492,11940),(14493,11941),(14494,11942),(14495,11943),(14496,11944),(14497,11945),(14498,11946),(14499,11947),(14500,11948),(14501,11949),(14502,11950),(14503,11951),(14504,11952),(14505,11953),(14506,11954),(14507,11955),(14508,11956),(14509,11957),(14510,11958),(14511,11959),(14512,11960),(14513,11963),(14514,11964),(14515,11965),(14516,11966),(14517,11968),(14518,11969),(14519,11970),(14520,11971),(14521,11972),(14522,11973),(14523,11974),(14524,11975),(14525,11976),(14528,11977),(14529,11978),(14530,11979),(14531,11980),(14534,11981),(14535,11982),(14536,11983),(14537,11984),(14538,11985),(14539,11986),(14540,11987),(14541,11988),(14542,11989),(14543,11990),(14544,11991),(14545,11992),(14546,11993),(14547,11994),(14548,11995),(14549,11996),(14550,11997),(14551,11998),(14552,11999),(14553,12000),(14554,12001),(14555,12002),(14556,12003),(14557,12004),(14558,12006),(14559,12007),(14560,12008),(14561,12010),(14562,12011),(14563,12012),(14564,12014),(14566,12016),(14567,12017),(14568,12019),(14569,12020),(14570,12021),(14571,12022),(14572,12023),(14573,12024),(14574,12025),(14575,12026),(14576,12027),(14577,12029),(14578,12030),(14579,12031),(14580,12033),(14581,12034),(14582,12035),(14583,12036),(14584,12038),(14585,12039),(14587,12040),(14588,12041),(14589,12042),(14590,12043),(14591,12044),(14593,12045),(14594,12046),(14596,12048),(14597,12049),(14598,12050),(14599,12051),(14600,12052),(14601,12053),(14603,12054),(14605,12055),(14606,12056),(14607,12057),(14608,12059),(14609,12060),(14610,12061),(14611,12062),(14612,12064),(14613,12065),(14614,12066),(14615,12067),(14616,12068),(14617,12069),(14618,12070),(14619,12071),(14621,12074),(14622,12075),(14623,12077),(14624,12078),(14626,12081),(14627,12082),(14629,12085),(14630,12087),(14631,12090),(14632,12091),(14633,12092),(14634,12093),(14635,12094),(14636,12096),(14637,12100),(14638,12101),(14639,12102),(14640,12103),(14642,12104),(14643,12105),(14644,12106),(14645,12107),(14647,12108),(14648,12109),(14649,12110),(14650,12111),(14652,12112),(14656,12114),(14659,12115),(14662,12116),(14664,12121),(14665,12122),(14666,12123),(14667,12124),(14668,12125),(14669,12126),(14670,12128),(14671,12129),(14672,12130),(14674,12131),(14677,12132),(14678,12134),(14680,12136),(14681,12137),(14682,12138),(14684,12139),(14687,12140),(14688,12143),(14689,12144),(14690,12145),(14691,12146),(14692,12149),(14693,12150),(14694,12151),(14695,12152),(14696,12153),(14697,12154),(14698,12155),(14699,12156),(14700,12157),(14701,12158),(14702,12159),(14703,12160),(14704,12161),(14705,12162),(14706,12163),(14712,12165),(14713,12166),(14714,12167),(14716,12169),(14717,12170),(14718,12171),(14719,12172),(14720,12173),(14721,12175),(14723,12176),(14724,12177),(14725,12178),(14726,12179),(14727,12181),(14728,12182),(14729,12184),(14730,12185),(14731,12186),(14732,12189),(14733,12190),(14734,12191),(14735,12192),(14736,12193),(14737,12194),(14738,12195),(14739,12196),(14740,12198),(14741,12201),(14742,12202),(14743,12203),(14744,12204),(14745,12205),(14748,12206),(14749,12208),(14750,12209),(14751,12210),(14752,12211),(14753,12215),(14754,12216),(14755,12217),(14756,12218),(14757,12219),(14758,12220),(14760,12222),(14761,12223),(14762,12225),(14763,12226),(14764,12227),(14765,12228),(14766,12229),(14767,12230),(14768,12231),(14769,12232),(14770,12233),(14771,12234),(14773,12235),(14776,12236),(14777,12238),(14778,12240),(14779,12241),(14780,12242),(14781,12243),(14783,12244),(14786,12245),(14787,12247),(14788,12249),(14789,12250),(14791,12252),(14792,12253),(14793,12254),(14795,12255),(14797,12257),(14798,12258),(14801,12259),(14802,12261),(14803,12262),(14806,12263),(14807,12264),(14810,12265),(14811,12266),(14813,12270),(14814,12271),(14815,12272),(14816,12273),(14817,12274),(14819,12275),(14820,12276),(14821,12278),(14822,12281),(14823,12282),(14824,12283),(14825,12284),(14826,12285),(14827,12286),(14828,12287),(14830,12288),(14833,12289),(14834,12291),(14835,12293),(14836,12294),(14837,12295),(14838,12296),(14840,12297),(14843,12298),(14844,12300),(14845,12302),(14846,12305),(14847,12306),(14848,12307),(14850,12308),(14851,12312),(14854,12313),(14861,12314),(14865,12315),(14874,12316),(14879,12317),(14883,12318),(14891,12319),(14902,12320),(14915,12321),(14917,12322),(14925,12323),(14928,12324),(14934,12325),(14938,12326),(14939,12327),(14944,12328),(14948,12329),(14954,12330),(14959,12331),(14963,12332),(14977,12333),(14979,12334),(14984,12335),(14986,12336),(14990,12337),(14997,12338),(15002,12339),(15008,12340),(15010,12341)]
if __name__ == '__main__':
    _run_main(main, 2)
