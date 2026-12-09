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
TILE = 64
WLOG = 12
W = 4096
NSYM = 11
RANS_L = 8388608
rs = 0
obuf = 0
opos = 0
ibuf = 0
ipos = 0
iend = 0
BWT = 0
def bw_init():
    global BWT
    v = 0
    n = 0
    BWT = _cast(_malloc(8192 * 1, 51), 'B')
    BWT[0] = 0
    v = 1
    n = 1
    while v < 8192:
        if v == 1 << n:
            n = n + 1
        BWT[v] = n & 255
        v = v + 1

def bit_width(v):
    return (v & 4294967295).bit_length()

def asr2(v):
    if v >= 0:
        return v >> 2
    return -(-v - 1 >> 2) - 1

def min_int(a, b):
    if a < b:
        return a
    return b

def enc_emit(b):
    global opos
    opos = opos - 1
    obuf[opos if opos >= 0 else _neg(obuf, opos)] = b & 255

def enc_raw(v, n):
    global rs
    x = 0
    if n == 0:
        return
    x = rs
    while x >> 31 - n != 0:
        enc_emit(x & 255)
        x = x >> 8
    rs = x << n | v

def enc_sym(freq, start):
    global rs
    x = 0
    x = rs
    while x >> 19 >= freq:
        enc_emit(x & 255)
        x = x >> 8
    rs = _cdiv(x, freq) * W + _cmod(x, freq) + start

def enc_value(s, z, freq, start):
    if s > 1:
        enc_raw(z - (1 << s - 1), s - 1)
    enc_sym(freq[s if s >= 0 else _neg(freq, s)], start[s if s >= 0 else _neg(start, s)])

def enc_split(v, m):
    kk = 0
    u = 0
    is_long = 0
    t = 0
    code = 0
    kk = bit_width(m) - 1
    u = (2 << kk) - m
    is_long = 0
    if v >= u:
        is_long = 1
    t = v + u
    code = v
    if is_long:
        code = t >> 1 | (t & 1) << kk
    enc_raw(code, kk + is_long)

def enc_histogram(freq, start):
    m = 0
    i = 0
    f = 0
    left = 0
    m = 0
    while 1 if m < NSYM - 1 and start[m] < W else 0:
        m = m + 1
    i = m - 1
    while i >= 0:
        f = freq[i if i >= 0 else _neg(freq, i)]
        left = W - start[i if i >= 0 else _neg(start, i)]
        if f:
            enc_raw(f, bit_width(left))
        if f == 0:
            enc_raw(1, 1)
        else:
            enc_raw(0, 1)
        i = i - 1

def encode_plane(zz, n, split):
    global rs
    nwin = 0
    win = 0
    base = 0
    count = 0
    i = 0
    s = 0
    c = 0
    val = 0
    sym = 0
    spl = 0
    freq = 0
    start = 0
    x = 0
    j = 0
    val = _cast(_malloc(W * 2, 180), 'H')
    sym = _cast(_malloc(W * 1, 181), 'B')
    spl = _cast(_malloc(W * 2, 182), 'H')
    freq = _cast(_malloc(16 * 2, 183), 'H')
    start = _cast(_malloc(16 * 2, 184), 'H')
    rs = RANS_L
    nwin = _cdiv(n + W - 1, W)
    win = nwin - 1
    while win >= 0:
        base = win * W
        count = min_int(W, n - base)
        i = 0
        while i < W:
            if i < count:
                val[i] = zz[_i0 if (_i0 := base + i) >= 0 else _neg(zz, _i0)]
                if split:
                    spl[i] = split[_i0 if (_i0 := base + i) >= 0 else _neg(split, _i0)]
                else:
                    spl[i] = 0
            else:
                val[i] = 0
                spl[i] = 0
            sym[i] = bit_width(val[i])
            i = i + 1
        _memset(freq, 0, 16 * 2)
        _memset(start, 0, 16 * 2)
        i = 0
        while i < W:
            freq[sym[i]] = freq[sym[i]] + 1 & 65535
            i = i + 1
        c = 0
        s = 0
        while s < NSYM:
            start[s] = c & 65535
            c = c + freq[s]
            s = s + 1
        j = W - 1
        while j >= 0:
            if split:
                enc_split(spl[j if j >= 0 else _neg(spl, j)], val[j if j >= 0 else _neg(val, j)] + 1)
            enc_value(sym[j if j >= 0 else _neg(sym, j)], val[j if j >= 0 else _neg(val, j)], freq, start)
            j = j - 1
        enc_histogram(freq, start)
        win = win - 1
    x = rs
    enc_emit(x & 255)
    enc_emit(x >> 8 & 255)
    enc_emit(x >> 16 & 255)
    enc_emit(x >> 24)
    _free(val, 237)
    _free(sym, 238)
    _free(spl, 239)
    _free(freq, 240)
    _free(start, 241)

def rd():
    global ipos
    b = 0
    if ipos >= iend:
        return 0
    b = ibuf[ipos if ipos >= 0 else _neg(ibuf, ipos)]
    ipos = ipos + 1
    return b

def dec_raw(n):
    global rs
    x = 0
    v = 0
    if n == 0:
        return 0
    x = rs
    v = x & (1 << n) - 1
    x = x >> n
    while x < RANS_L:
        x = x << 8 | rd()
    rs = x
    return v

def dec_histogram(freq, start):
    left = 0
    cum = 0
    i = 0
    f = 0
    left = W
    cum = 0
    i = 0
    while i < NSYM - 1:
        start[i] = cum & 65535
        f = 0
        if left:
            if dec_raw(1) == 0:
                f = dec_raw(bit_width(left))
        freq[i] = f & 65535
        cum = cum + f
        left = left - f
        i = i + 1
    start[_i0 if (_i0 := NSYM - 1) >= 0 else _neg(start, _i0)] = cum & 65535
    freq[_i0 if (_i0 := NSYM - 1) >= 0 else _neg(freq, _i0)] = left & 65535
    start[NSYM if NSYM >= 0 else _neg(start, NSYM)] = W & 65535

def dec_value(freq, start, dst, sp, di):
    global rs
    x = 0
    r = 0
    s = 0
    z = 0
    m = 0
    kk = 0
    u = 0
    prefix = 0
    is_long = 0
    t = 0
    x = rs
    r = x & W - 1
    s = 0
    while 1 if s < NSYM - 1 and start[s + 1] <= r else 0:
        s = s + 1
    x = freq[s] * (x >> WLOG) + r - start[s]
    while x < RANS_L:
        x = x << 8 | rd()
    rs = x
    z = s
    if s > 1:
        z = (1 << s - 1) + dec_raw(s - 1)
    dst[di if di >= 0 else _neg(dst, di)] = z & 65535
    if sp:
        m = z + 1
        kk = bit_width(m) - 1
        u = (2 << kk) - m
        x = rs
        prefix = x & (1 << kk) - 1
        is_long = 0
        if prefix >= u:
            is_long = 1
        t = prefix << 1 | x >> kk & 1
        if is_long:
            sp[di if di >= 0 else _neg(sp, di)] = t - u & 65535
        else:
            sp[di if di >= 0 else _neg(sp, di)] = prefix & 65535
        x = x >> kk + is_long
        while x < RANS_L:
            x = x << 8 | rd()
        rs = x

def decode_plane(n, zz, split):
    global rs
    nwin = 0
    win = 0
    i = 0
    freq = 0
    start = 0
    freq = _cast(_malloc(16 * 2, 345), 'H')
    start = _cast(_malloc(16 * 2, 346), 'H')
    rs = rd() << 24
    rs = rs | rd() << 16
    rs = rs | rd() << 8
    rs = rs | rd()
    nwin = _cdiv(n + W - 1, W)
    win = 0
    while win < nwin:
        dec_histogram(freq, start)
        i = 0
        while i < W:
            dec_value(freq, start, zz, split, win * W + i)
            i = i + 1
        win = win + 1
    _free(freq, 362)
    _free(start, 363)

def seg_pos(y, x0, width, height):
    ty = 0
    yy = 0
    th = 0
    tw = 0
    ty = _cdiv(y, TILE)
    yy = _cmod(y, TILE)
    th = min_int(TILE, height - ty * TILE)
    tw = min_int(TILE, width - x0)
    return ty * TILE * width + x0 * th + yy * tw

def med(a, b, c):
    lo = 0
    hi = 0
    p = 0
    lo = a
    hi = b
    if b < a:
        lo = b
        hi = a
    p = a + b - c
    if p < lo:
        p = lo
    if p > hi:
        p = hi
    return p

def zz9(e):
    r = 0
    r = (e + 1280 & 511) - 256
    if r >= 0:
        return r + r
    return -r - r - 1

def zz8(e):
    r = 0
    r = e + 512 & 255
    if r > 127:
        r = r - 256
    if r >= 0:
        return r + r
    return -r - r - 1

def unzz(q):
    if q & 1:
        return -(q + 1 >> 1)
    return q >> 1

inb = 0
inlen = 0
def read_all():
    global inb, inlen
    cap = 0
    c = 0
    nb = 0
    cap = 1 << 16
    inb = _cast(_malloc(cap, 435), 'B')
    inlen = 0
    c = _getchar()
    while c != -1:
        if inlen == cap:
            nb = _cast(_malloc(cap * 2, 440), 'B')
            _memcpy(nb, inb, cap)
            _free(inb, 442)
            inb = nb
            cap = cap * 2
        inb[inlen if inlen >= 0 else _neg(inb, inlen)] = c & 255
        inlen = inlen + 1
        c = _getchar()

hpos = 0
def is_space(c):
    return 1 if (1 if (1 if (1 if (1 if c == 32 or c == 9 else 0) or c == 10 else 0) or c == 13 else 0) or c == 11 else 0) or c == 12 else 0

def header_num():
    global hpos
    v = 0
    c = 0
    while hpos < inlen:
        c = inb[hpos if hpos >= 0 else _neg(inb, hpos)]
        if c == 35:
            while 1 if hpos < inlen and inb[hpos if hpos >= 0 else _neg(inb, hpos)] != 10 else 0:
                hpos = hpos + 1
        elif is_space(c):
            hpos = hpos + 1
        else:
            v = 0
            while 1 if (1 if hpos < inlen and inb[hpos if hpos >= 0 else _neg(inb, hpos)] >= 48 else 0) and inb[hpos if hpos >= 0 else _neg(inb, hpos)] <= 57 else 0:
                v = v * 10 + inb[hpos if hpos >= 0 else _neg(inb, hpos)] - 48
                hpos = hpos + 1
            return v
    return -1

def put_le(v, nbytes):
    i = 0
    i = 0
    while i < nbytes:
        _putchar(v & 255)
        v = v >> 8
        i = i + 1

def get_le(at, nbytes):
    v = 0
    i = 0
    v = 0
    i = nbytes - 1
    while i >= 0:
        v = v << 8 | inb[_i0 if (_i0 := at + i) >= 0 else _neg(inb, _i0)]
        i = i - 1
    return v

def compress():
    global obuf, opos, hpos
    width = 0
    height = 0
    maxval = 0
    n = 0
    npad = 0
    S = 0
    ZU = 0
    ZY = 0
    zu = 0
    zv = 0
    zl = 0
    cu = 0
    cv = 0
    cy = 0
    pu = 0
    pv = 0
    py = 0
    tmps = 0
    tmpb = 0
    y = 0
    x = 0
    x0 = 0
    len = 0
    pos = 0
    i = 0
    R = 0
    G = 0
    B = 0
    U = 0
    V = 0
    cap = 0
    clen = 0
    cstart = 0
    cbytes = 0
    hpos = 2
    width = header_num()
    height = header_num()
    maxval = header_num()
    hpos = hpos + 1
    if 1 if (1 if (1 if (1 if width < 1 or height < 1 else 0) or width > 65535 else 0) or height > 65535 else 0) or maxval != 255 else 0:
        _printf("palic89: bad PPM header\n")
        return 1
    if height > _cdiv(40000000, width):
        _printf("palic89: image too large\n")
        return 1
    n = width * height
    if inlen - hpos < n * 3:
        _printf("palic89: truncated PPM\n")
        return 1
    npad = n + W
    S = _cast(_malloc(npad * 2, 564), 'H')
    ZU = _cast(_malloc(npad * 2, 565), 'H')
    ZY = _cast(_malloc(npad * 2, 566), 'H')
    zu = _cast(_malloc(width * 2, 567), 'H')
    zv = _cast(_malloc(width * 2, 568), 'H')
    zl = _cast(_malloc(width * 1, 569), 'B')
    cu = _cast(_malloc(width * 2, 570), 'h')
    cv = _cast(_malloc(width * 2, 571), 'h')
    cy = _cast(_malloc(width * 1, 572), 'B')
    pu = _cast(_malloc(width * 2, 573), 'h')
    pv = _cast(_malloc(width * 2, 574), 'h')
    py = _cast(_malloc(width * 1, 575), 'B')
    y = 0
    while y < height:
        x = 0
        while x < width:
            i = hpos + (y * width + x) * 3
            R = inb[i if i >= 0 else _neg(inb, i)]
            G = inb[_i0 if (_i0 := i + 1) >= 0 else _neg(inb, _i0)]
            B = inb[_i0 if (_i0 := i + 2) >= 0 else _neg(inb, _i0)]
            U = R - G
            V = B - G
            cu[x] = U
            cv[x] = (V - asr2(U) & 65535 ^ 32768) - 32768
            cy[x] = G + asr2(U + V + 2) & 255
            x = x + 1
        if y == 0:
            zu[0] = zz9(cu[0]) & 65535
            zv[0] = zz9(cv[0]) & 65535
            zl[0] = zz8(cy[0]) & 255
            x = 1
            while x < width:
                zu[x] = zz9(cu[x] - cu[_i0 if (_i0 := x - 1) >= 0 else _neg(cu, _i0)]) & 65535
                zv[x] = zz9(cv[x] - cv[_i0 if (_i0 := x - 1) >= 0 else _neg(cv, _i0)]) & 65535
                zl[x] = zz8(cy[x] - cy[_i0 if (_i0 := x - 1) >= 0 else _neg(cy, _i0)]) & 255
                x = x + 1
        else:
            zu[0] = zz9(cu[0] - pu[0]) & 65535
            zv[0] = zz9(cv[0] - pv[0]) & 65535
            zl[0] = zz8(cy[0] - py[0]) & 255
            x = 1
            while x < width:
                zu[x] = zz9(cu[x] - med(cu[_i0 if (_i0 := x - 1) >= 0 else _neg(cu, _i0)], pu[x], pu[_i0 if (_i0 := x - 1) >= 0 else _neg(pu, _i0)])) & 65535
                zv[x] = zz9(cv[x] - med(cv[_i0 if (_i0 := x - 1) >= 0 else _neg(cv, _i0)], pv[x], pv[_i0 if (_i0 := x - 1) >= 0 else _neg(pv, _i0)])) & 65535
                zl[x] = zz8(cy[x] - med(cy[_i0 if (_i0 := x - 1) >= 0 else _neg(cy, _i0)], py[x], py[_i0 if (_i0 := x - 1) >= 0 else _neg(py, _i0)])) & 255
                x = x + 1
        x0 = 0
        while x0 < width:
            len = min_int(TILE, width - x0)
            pos = seg_pos(y, x0, width, height)
            i = 0
            while i < len:
                S[_i0 if (_i0 := pos + i) >= 0 else _neg(S, _i0)] = zu[_i0 if (_i0 := x0 + i) >= 0 else _neg(zu, _i0)] + zv[_i0 if (_i0 := x0 + i) >= 0 else _neg(zv, _i0)] & 65535
                ZU[_i0 if (_i0 := pos + i) >= 0 else _neg(ZU, _i0)] = zu[_i0 if (_i0 := x0 + i) >= 0 else _neg(zu, _i0)]
                ZY[_i0 if (_i0 := pos + i) >= 0 else _neg(ZY, _i0)] = zl[_i0 if (_i0 := x0 + i) >= 0 else _neg(zl, _i0)]
                i = i + 1
            x0 = x0 + TILE
        tmps = cu
        cu = pu
        pu = tmps
        tmps = cv
        cv = pv
        pv = tmps
        tmpb = cy
        cy = py
        py = tmpb
        y = y + 1
    cap = 5 * npad + 64 * (_cdiv(npad, W) + 1) + 64
    obuf = _cast(_malloc(cap, 640), 'B')
    opos = cap
    encode_plane(S, n, ZU)
    clen = cap - opos
    cstart = opos
    cbytes = obuf
    obuf = _cast(_malloc(cap, 646), 'B')
    opos = cap
    encode_plane(ZY, n, 0)
    _putchar(80)
    _putchar(56)
    _putchar(57)
    _putchar(0)
    put_le(width, 2)
    put_le(height, 2)
    put_le(clen, 4)
    i = cstart
    while i < cap:
        _putchar(cbytes[i if i >= 0 else _neg(cbytes, i)])
        i = i + 1
    i = opos
    while i < cap:
        _putchar(obuf[i if i >= 0 else _neg(obuf, i)])
        i = i + 1
    return 0

def decompress():
    global ibuf, ipos, iend
    width = 0
    height = 0
    n = 0
    npad = 0
    clen = 0
    S = 0
    ZU = 0
    ZY = 0
    cu = 0
    cv = 0
    cy = 0
    pu = 0
    pv = 0
    py = 0
    tmps = 0
    tmpb = 0
    y = 0
    x = 0
    x0 = 0
    len = 0
    pos = 0
    i = 0
    eu = 0
    ev = 0
    el = 0
    u = 0
    v = 0
    l = 0
    V = 0
    g = 0
    if inlen < 12:
        _printf("palic89: truncated stream\n")
        return 1
    width = get_le(4, 2)
    height = get_le(6, 2)
    clen = get_le(8, 4)
    n = width * height
    npad = n + W
    S = _cast(_malloc(npad * 2, 709), 'H')
    ZU = _cast(_malloc(npad * 2, 710), 'H')
    ZY = _cast(_malloc(npad * 2, 711), 'H')
    ibuf = inb
    ipos = 12
    iend = 12 + clen
    decode_plane(n, S, ZU)
    ipos = 12 + clen
    iend = inlen
    decode_plane(n, ZY, 0)
    cu = _cast(_malloc(width * 2, 721), 'h')
    cv = _cast(_malloc(width * 2, 722), 'h')
    cy = _cast(_malloc(width * 1, 723), 'B')
    pu = _cast(_malloc(width * 2, 724), 'h')
    pv = _cast(_malloc(width * 2, 725), 'h')
    py = _cast(_malloc(width * 1, 726), 'B')
    _printf("P6\n%d %d\n255\n", width, height)
    y = 0
    while y < height:
        x0 = 0
        while x0 < width:
            len = min_int(TILE, width - x0)
            pos = seg_pos(y, x0, width, height)
            i = 0
            while i < len:
                x = x0 + i
                eu = unzz(ZU[_i0 if (_i0 := pos + i) >= 0 else _neg(ZU, _i0)])
                ev = unzz(S[_i0 if (_i0 := pos + i) >= 0 else _neg(S, _i0)] - ZU[_i0 if (_i0 := pos + i) >= 0 else _neg(ZU, _i0)])
                el = unzz(ZY[_i0 if (_i0 := pos + i) >= 0 else _neg(ZY, _i0)])
                if y == 0:
                    if x == 0:
                        u = eu
                        v = ev
                        l = el
                    else:
                        u = cu[_i0 if (_i0 := x - 1) >= 0 else _neg(cu, _i0)] + eu
                        v = cv[_i0 if (_i0 := x - 1) >= 0 else _neg(cv, _i0)] + ev
                        l = cy[_i0 if (_i0 := x - 1) >= 0 else _neg(cy, _i0)] + el
                elif x == 0:
                    u = pu[0] + eu
                    v = pv[0] + ev
                    l = py[0] + el
                else:
                    u = med(cu[_i0 if (_i0 := x - 1) >= 0 else _neg(cu, _i0)], pu[x if x >= 0 else _neg(pu, x)], pu[_i0 if (_i0 := x - 1) >= 0 else _neg(pu, _i0)]) + eu
                    v = med(cv[_i0 if (_i0 := x - 1) >= 0 else _neg(cv, _i0)], pv[x if x >= 0 else _neg(pv, x)], pv[_i0 if (_i0 := x - 1) >= 0 else _neg(pv, _i0)]) + ev
                    l = med(cy[_i0 if (_i0 := x - 1) >= 0 else _neg(cy, _i0)], py[x if x >= 0 else _neg(py, x)], py[_i0 if (_i0 := x - 1) >= 0 else _neg(py, _i0)]) + el
                cu[x if x >= 0 else _neg(cu, x)] = (u + 1280 & 511) - 256
                cv[x if x >= 0 else _neg(cv, x)] = (v + 1280 & 511) - 256
                cy[x if x >= 0 else _neg(cy, x)] = l + 512 & 255
                i = i + 1
            x0 = x0 + TILE
        x = 0
        while x < width:
            V = cv[x if x >= 0 else _neg(cv, x)] + asr2(cu[x if x >= 0 else _neg(cu, x)])
            g = cy[x if x >= 0 else _neg(cy, x)] - asr2(cu[x if x >= 0 else _neg(cu, x)] + V + 2)
            _putchar(cu[x if x >= 0 else _neg(cu, x)] + g)
            _putchar(g)
            _putchar(V + g)
            x = x + 1
        tmps = cu
        cu = pu
        pu = tmps
        tmps = cv
        cv = pv
        pv = tmps
        tmpb = cy
        cy = py
        py = tmpb
        y = y + 1
    return 0

def main():
    bw_init()
    read_all()
    if 1 if (1 if inlen >= 2 and inb[0] == 80 else 0) and inb[1] == 54 else 0:
        return compress()
    if 1 if (1 if (1 if (1 if inlen >= 4 and inb[0] == 80 else 0) and inb[1] == 56 else 0) and inb[2] == 57 else 0) and inb[3] == 0 else 0:
        return decompress()
    _printf("palic89: input is neither PPM P6 nor P89\n")
    return 1

_LMAP = [(13,48),(15,49),(16,50),(17,51),(18,52),(19,53),(20,54),(21,55),(22,56),(24,57),(25,58),(27,64),(28,66),(30,74),(31,75),(33,76),(35,80),(36,81),(38,82),(40,88),(42,89),(43,90),(45,95),(47,96),(48,97),(50,98),(51,99),(52,100),(53,101),(54,103),(56,108),(58,109),(59,110),(60,111),(61,112),(62,113),(63,115),(65,119),(66,120),(68,121),(70,126),(71,127),(72,128),(73,129),(74,130),(75,131),(76,132),(77,133),(78,134),(79,135),(81,136),(82,137),(83,138),(85,139),(87,143),(88,144),(89,145),(90,146),(91,147),(92,148),(93,149),(95,150),(96,151),(97,152),(98,153),(99,154),(101,155),(104,156),(105,157),(107,164),(109,165),(110,166),(111,167),(112,168),(113,169),(114,170),(115,171),(116,172),(117,173),(118,174),(119,175),(120,176),(121,177),(122,178),(123,180),(124,181),(125,182),(126,183),(127,184),(128,185),(129,187),(130,188),(131,189),(132,190),(133,191),(134,192),(135,193),(136,194),(137,195),(138,196),(141,197),(143,199),(144,200),(145,202),(146,203),(147,205),(148,206),(149,207),(150,208),(151,209),(152,210),(153,212),(154,213),(155,214),(156,215),(157,216),(158,217),(159,221),(160,222),(161,223),(163,224),(164,225),(165,227),(166,228),(167,232),(168,233),(169,234),(170,235),(171,236),(172,237),(173,238),(174,239),(175,240),(176,241),(178,247),(180,248),(181,249),(183,250),(184,251),(185,252),(187,256),(189,257),(190,258),(191,259),(193,260),(194,261),(195,262),(196,263),(198,264),(199,265),(201,269),(202,270),(203,271),(204,272),(205,273),(206,274),(207,275),(208,276),(209,277),(210,278),(211,279),(212,280),(213,281),(215,283),(216,284),(217,285),(218,286),(219,288),(220,289),(221,290),(223,295),(225,296),(226,297),(227,298),(228,299),(229,300),(230,301),(231,302),(232,303),(233,304),(234,305),(235,307),(236,308),(237,309),(238,310),(240,311),(241,312),(243,313),(244,315),(245,316),(247,317),(248,319),(249,320),(250,321),(251,322),(252,323),(253,324),(254,325),(255,326),(257,327),(258,328),(261,329),(262,330),(263,331),(265,332),(267,338),(269,339),(270,340),(271,341),(272,342),(273,343),(274,345),(275,346),(276,347),(277,348),(278,349),(279,350),(280,351),(281,352),(282,353),(283,354),(284,355),(285,356),(286,357),(287,358),(288,360),(289,362),(290,363),(292,370),(293,371),(294,372),(295,373),(296,374),(297,375),(298,376),(299,377),(300,378),(301,379),(303,383),(304,384),(305,385),(306,386),(307,387),(308,388),(309,389),(310,390),(311,391),(312,393),(313,394),(315,395),(317,396),(319,401),(320,402),(321,403),(322,404),(324,405),(326,410),(327,411),(328,412),(329,413),(331,414),(333,415),(335,419),(336,420),(338,421),(342,430),(344,431),(345,432),(346,433),(347,434),(348,435),(349,436),(350,437),(351,438),(352,439),(353,440),(354,441),(355,442),(356,443),(357,444),(358,446),(359,447),(360,448),(363,455),(364,456),(366,461),(368,462),(369,463),(370,464),(371,465),(372,466),(373,467),(375,468),(376,469),(378,471),(379,472),(380,473),(381,474),(382,476),(383,479),(385,483),(386,484),(387,485),(388,486),(389,487),(390,488),(391,489),(393,494),(394,495),(395,496),(396,497),(397,498),(398,499),(399,500),(400,501),(401,503),(403,509),(405,510),(406,511),(407,512),(408,513),(409,514),(410,515),(411,516),(412,517),(413,518),(414,519),(415,520),(416,521),(417,522),(418,523),(419,524),(420,525),(421,526),(422,527),(423,528),(424,529),(425,530),(426,531),(427,532),(428,533),(429,534),(430,535),(431,536),(432,537),(433,538),(434,539),(435,540),(436,541),(437,542),(438,543),(439,545),(440,546),(441,547),(442,548),(443,549),(444,550),(445,551),(446,552),(447,554),(448,555),(449,556),(450,558),(451,559),(452,560),(453,561),(454,563),(455,564),(456,565),(457,566),(458,567),(459,568),(460,569),(461,570),(462,571),(463,572),(464,573),(465,574),(466,575),(467,577),(468,578),(469,580),(470,581),(471,582),(472,583),(473,584),(474,585),(475,586),(476,587),(477,588),(478,589),(479,590),(480,591),(481,594),(482,595),(483,596),(484,597),(485,598),(486,599),(487,600),(488,601),(489,602),(490,603),(492,606),(493,607),(494,608),(495,609),(496,610),(497,611),(498,612),(499,613),(500,614),(501,618),(502,619),(503,620),(504,621),(505,622),(506,623),(507,624),(508,625),(509,626),(510,627),(511,629),(512,632),(515,633),(518,634),(521,635),(522,639),(523,640),(524,641),(525,642),(526,643),(527,644),(528,645),(529,646),(530,647),(531,648),(532,650),(536,651),(537,652),(538,653),(539,654),(540,655),(541,656),(542,657),(543,659),(544,660),(545,661),(546,662),(547,664),(549,668),(551,669),(552,670),(553,671),(554,672),(555,673),(556,674),(557,675),(558,676),(559,677),(560,678),(561,679),(562,680),(563,681),(564,682),(565,683),(566,684),(567,685),(568,686),(569,687),(570,688),(571,689),(572,690),(573,691),(574,692),(575,693),(576,694),(577,695),(578,696),(579,697),(580,698),(581,700),(582,701),(583,702),(584,704),(585,705),(586,706),(587,707),(588,708),(589,709),(590,710),(591,711),(592,713),(593,714),(594,715),(595,716),(596,717),(597,718),(598,719),(599,721),(600,722),(601,723),(602,724),(603,725),(604,726),(605,728),(606,729),(607,730),(608,731),(609,732),(610,733),(611,734),(612,735),(613,736),(614,737),(615,738),(616,739),(617,740),(618,741),(619,742),(620,743),(621,744),(622,745),(624,747),(625,748),(626,749),(627,751),(628,752),(629,753),(630,754),(632,756),(633,757),(634,758),(635,760),(636,761),(637,762),(638,763),(639,765),(640,768),(641,769),(642,770),(643,771),(644,772),(645,773),(646,774),(647,775),(648,777),(651,778),(654,779),(657,780),(658,782),(660,786),(661,787),(662,788),(663,789),(665,790),(667,791),(668,792)]
if __name__ == '__main__':
    _run_main(main, 0)
