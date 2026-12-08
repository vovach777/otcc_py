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
    BWT = _cast(_malloc(8192 * 1, 61), 'B')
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
    val = _cast(_malloc(W * 2, 190), 'H')
    sym = _cast(_malloc(W * 1, 191), 'B')
    spl = _cast(_malloc(W * 2, 192), 'H')
    freq = _cast(_malloc(16 * 2, 193), 'H')
    start = _cast(_malloc(16 * 2, 194), 'H')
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
    _free(val, 247)
    _free(sym, 248)
    _free(spl, 249)
    _free(freq, 250)
    _free(start, 251)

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
    freq = _cast(_malloc(16 * 2, 355), 'H')
    start = _cast(_malloc(16 * 2, 356), 'H')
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
    _free(freq, 372)
    _free(start, 373)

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
    return ((e & 0x1ff) << 1 ^ -((e & 0x1ff) >> 8)) & 0x1ff

def zz8(e):
    return ((e & 255) << 1 ^ -((e & 255) >> 7)) & 255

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
    inb = _cast(_malloc(cap, 438), 'B')
    inlen = 0
    c = _getchar()
    while c != -1:
        if inlen == cap:
            nb = _cast(_malloc(cap * 2, 443), 'B')
            _memcpy(nb, inb, cap)
            _free(inb, 445)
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
    S = _cast(_malloc(npad * 2, 567), 'H')
    ZU = _cast(_malloc(npad * 2, 568), 'H')
    ZY = _cast(_malloc(npad * 2, 569), 'H')
    zu = _cast(_malloc(width * 2, 570), 'H')
    zv = _cast(_malloc(width * 2, 571), 'H')
    zl = _cast(_malloc(width * 1, 572), 'B')
    cu = _cast(_malloc(width * 2, 573), 'h')
    cv = _cast(_malloc(width * 2, 574), 'h')
    cy = _cast(_malloc(width * 1, 575), 'B')
    pu = _cast(_malloc(width * 2, 576), 'h')
    pv = _cast(_malloc(width * 2, 577), 'h')
    py = _cast(_malloc(width * 1, 578), 'B')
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
            zu[0] = ((_ia0 := cu[0]), ((_ia0 & 0x1ff) << 1 ^ -((_ia0 & 0x1ff) >> 8)) & 0x1ff)[-1]
            zv[0] = ((_ia1 := cv[0]), ((_ia1 & 0x1ff) << 1 ^ -((_ia1 & 0x1ff) >> 8)) & 0x1ff)[-1]
            zl[0] = ((_ia2 := cy[0]), (_ia2 << 1 ^ -(_ia2 >> 7)) & 255)[-1]
            x = 1
            while x < width:
                zu[x] = ((_ia3 := cu[x] - cu[_i0 if (_i0 := x - 1) >= 0 else _neg(cu, _i0)]), ((_ia3 & 0x1ff) << 1 ^ -((_ia3 & 0x1ff) >> 8)) & 0x1ff)[-1]
                zv[x] = ((_ia4 := cv[x] - cv[_i0 if (_i0 := x - 1) >= 0 else _neg(cv, _i0)]), ((_ia4 & 0x1ff) << 1 ^ -((_ia4 & 0x1ff) >> 8)) & 0x1ff)[-1]
                zl[x] = ((_ia5 := cy[x] - cy[_i0 if (_i0 := x - 1) >= 0 else _neg(cy, _i0)]), ((_ia5 & 255) << 1 ^ -((_ia5 & 255) >> 7)) & 255)[-1]
                x = x + 1
        else:
            zu[0] = ((_ia6 := cu[0] - pu[0]), ((_ia6 & 0x1ff) << 1 ^ -((_ia6 & 0x1ff) >> 8)) & 0x1ff)[-1]
            zv[0] = ((_ia7 := cv[0] - pv[0]), ((_ia7 & 0x1ff) << 1 ^ -((_ia7 & 0x1ff) >> 8)) & 0x1ff)[-1]
            zl[0] = ((_ia8 := cy[0] - py[0]), ((_ia8 & 255) << 1 ^ -((_ia8 & 255) >> 7)) & 255)[-1]
            x = 1
            while x < width:
                zu[x] = ((_ia9 := cu[x] - med(cu[_i0 if (_i0 := x - 1) >= 0 else _neg(cu, _i0)], pu[x], pu[_i0 if (_i0 := x - 1) >= 0 else _neg(pu, _i0)])), ((_ia9 & 0x1ff) << 1 ^ -((_ia9 & 0x1ff) >> 8)) & 0x1ff)[-1]
                zv[x] = ((_ia10 := cv[x] - med(cv[_i0 if (_i0 := x - 1) >= 0 else _neg(cv, _i0)], pv[x], pv[_i0 if (_i0 := x - 1) >= 0 else _neg(pv, _i0)])), ((_ia10 & 0x1ff) << 1 ^ -((_ia10 & 0x1ff) >> 8)) & 0x1ff)[-1]
                zl[x] = ((_ia11 := cy[x] - med(cy[_i0 if (_i0 := x - 1) >= 0 else _neg(cy, _i0)], py[x], py[_i0 if (_i0 := x - 1) >= 0 else _neg(py, _i0)])), ((_ia11 & 255) << 1 ^ -((_ia11 & 255) >> 7)) & 255)[-1]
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
    obuf = _cast(_malloc(cap, 643), 'B')
    opos = cap
    encode_plane(S, n, ZU)
    clen = cap - opos
    cstart = opos
    cbytes = obuf
    obuf = _cast(_malloc(cap, 649), 'B')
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
    S = _cast(_malloc(npad * 2, 712), 'H')
    ZU = _cast(_malloc(npad * 2, 713), 'H')
    ZY = _cast(_malloc(npad * 2, 714), 'H')
    ibuf = inb
    ipos = 12
    iend = 12 + clen
    decode_plane(n, S, ZU)
    ipos = 12 + clen
    iend = inlen
    decode_plane(n, ZY, 0)
    cu = _cast(_malloc(width * 2, 724), 'h')
    cv = _cast(_malloc(width * 2, 725), 'h')
    cy = _cast(_malloc(width * 1, 726), 'B')
    pu = _cast(_malloc(width * 2, 727), 'h')
    pv = _cast(_malloc(width * 2, 728), 'h')
    py = _cast(_malloc(width * 1, 729), 'B')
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

_LMAP = [(13,58),(15,59),(16,60),(17,61),(18,62),(19,63),(20,64),(21,65),(22,66),(24,67),(25,68),(27,74),(28,76),(30,84),(31,85),(33,86),(35,90),(36,91),(38,92),(40,98),(42,99),(43,100),(45,105),(47,106),(48,107),(50,108),(51,109),(52,110),(53,111),(54,113),(56,118),(58,119),(59,120),(60,121),(61,122),(62,123),(63,125),(65,129),(66,130),(68,131),(70,136),(71,137),(72,138),(73,139),(74,140),(75,141),(76,142),(77,143),(78,144),(79,145),(81,146),(82,147),(83,148),(85,149),(87,153),(88,154),(89,155),(90,156),(91,157),(92,158),(93,159),(95,160),(96,161),(97,162),(98,163),(99,164),(101,165),(104,166),(105,167),(107,174),(109,175),(110,176),(111,177),(112,178),(113,179),(114,180),(115,181),(116,182),(117,183),(118,184),(119,185),(120,186),(121,187),(122,188),(123,190),(124,191),(125,192),(126,193),(127,194),(128,195),(129,197),(130,198),(131,199),(132,200),(133,201),(134,202),(135,203),(136,204),(137,205),(138,206),(141,207),(143,209),(144,210),(145,212),(146,213),(147,215),(148,216),(149,217),(150,218),(151,219),(152,220),(153,222),(154,223),(155,224),(156,225),(157,226),(158,227),(159,231),(160,232),(161,233),(163,234),(164,235),(165,237),(166,238),(167,242),(168,243),(169,244),(170,245),(171,246),(172,247),(173,248),(174,249),(175,250),(176,251),(178,257),(180,258),(181,259),(183,260),(184,261),(185,262),(187,266),(189,267),(190,268),(191,269),(193,270),(194,271),(195,272),(196,273),(198,274),(199,275),(201,279),(202,280),(203,281),(204,282),(205,283),(206,284),(207,285),(208,286),(209,287),(210,288),(211,289),(212,290),(213,291),(215,293),(216,294),(217,295),(218,296),(219,298),(220,299),(221,300),(223,305),(225,306),(226,307),(227,308),(228,309),(229,310),(230,311),(231,312),(232,313),(233,314),(234,315),(235,317),(236,318),(237,319),(238,320),(240,321),(241,322),(243,323),(244,325),(245,326),(247,327),(248,329),(249,330),(250,331),(251,332),(252,333),(253,334),(254,335),(255,336),(257,337),(258,338),(261,339),(262,340),(263,341),(265,342),(267,348),(269,349),(270,350),(271,351),(272,352),(273,353),(274,355),(275,356),(276,357),(277,358),(278,359),(279,360),(280,361),(281,362),(282,363),(283,364),(284,365),(285,366),(286,367),(287,368),(288,370),(289,372),(290,373),(292,380),(293,381),(294,382),(295,383),(296,384),(297,385),(298,386),(299,387),(300,388),(301,389),(303,393),(304,394),(305,395),(306,396),(307,397),(308,398),(309,399),(310,400),(311,401),(312,403),(313,404),(315,405),(317,406),(319,411),(320,412),(322,417),(323,418),(325,422),(326,423),(328,424),(332,433),(334,434),(335,435),(336,436),(337,437),(338,438),(339,439),(340,440),(341,441),(342,442),(343,443),(344,444),(345,445),(346,446),(347,447),(348,449),(349,450),(350,451),(353,458),(354,459),(356,464),(358,465),(359,466),(360,467),(361,468),(362,469),(363,470),(365,471),(366,472),(368,474),(369,475),(370,476),(371,477),(372,479),(373,482),(375,486),(376,487),(377,488),(378,489),(379,490),(380,491),(381,492),(383,497),(384,498),(385,499),(386,500),(387,501),(388,502),(389,503),(390,504),(391,506),(393,512),(395,513),(396,514),(397,515),(398,516),(399,517),(400,518),(401,519),(402,520),(403,521),(404,522),(405,523),(406,524),(407,525),(408,526),(409,527),(410,528),(411,529),(412,530),(413,531),(414,532),(415,533),(416,534),(417,535),(418,536),(419,537),(420,538),(421,539),(422,540),(423,541),(424,542),(425,543),(426,544),(427,545),(428,546),(429,548),(430,549),(431,550),(432,551),(433,552),(434,553),(435,554),(436,555),(437,557),(438,558),(439,559),(440,561),(441,562),(442,563),(443,564),(444,566),(445,567),(446,568),(447,569),(448,570),(449,571),(450,572),(451,573),(452,574),(453,575),(454,576),(455,577),(456,578),(457,580),(458,581),(459,583),(460,584),(461,585),(462,586),(463,587),(464,588),(465,589),(466,590),(467,591),(468,592),(469,593),(470,594),(471,597),(472,598),(473,599),(474,600),(475,601),(476,602),(477,603),(478,604),(479,605),(480,606),(482,609),(483,610),(484,611),(485,612),(486,613),(487,614),(488,615),(489,616),(490,617),(491,621),(492,622),(493,623),(494,624),(495,625),(496,626),(497,627),(498,628),(499,629),(500,630),(501,632),(502,635),(505,636),(508,637),(511,638),(512,642),(513,643),(514,644),(515,645),(516,646),(517,647),(518,648),(519,649),(520,650),(521,651),(522,653),(526,654),(527,655),(528,656),(529,657),(530,658),(531,659),(532,660),(533,662),(534,663),(535,664),(536,665),(537,667),(539,671),(541,672),(542,673),(543,674),(544,675),(545,676),(546,677),(547,678),(548,679),(549,680),(550,681),(551,682),(552,683),(553,684),(554,685),(555,686),(556,687),(557,688),(558,689),(559,690),(560,691),(561,692),(562,693),(563,694),(564,695),(565,696),(566,697),(567,698),(568,699),(569,700),(570,701),(571,703),(572,704),(573,705),(574,707),(575,708),(576,709),(577,710),(578,711),(579,712),(580,713),(581,714),(582,716),(583,717),(584,718),(585,719),(586,720),(587,721),(588,722),(589,724),(590,725),(591,726),(592,727),(593,728),(594,729),(595,731),(596,732),(597,733),(598,734),(599,735),(600,736),(601,737),(602,738),(603,739),(604,740),(605,741),(606,742),(607,743),(608,744),(609,745),(610,746),(611,747),(612,748),(614,750),(615,751),(616,752),(617,754),(618,755),(619,756),(620,757),(622,759),(623,760),(624,761),(625,763),(626,764),(627,765),(628,766),(629,768),(630,771),(631,772),(632,773),(633,774),(634,775),(635,776),(636,777),(637,778),(638,780),(641,781),(644,782),(647,783),(648,785),(650,789),(651,790),(652,791),(653,792),(655,793),(657,794),(658,795)]
if __name__ == '__main__':
    _run_main(main, 0)
