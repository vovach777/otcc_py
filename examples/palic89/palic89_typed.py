#!/usr/bin/env python3
import os, sys
sys.setrecursionlimit(20000)
_I32 = 'i' if memoryview(bytearray(4)).cast('i').itemsize == 4 else 'l'
_U32 = 'I' if memoryview(bytearray(4)).cast('I').itemsize == 4 else 'L'

_IN = None
_INLEN = 0
_IPOS = 0
_OUT = bytearray()
_ARGV = [memoryview(bytearray(a.encode('latin1') + b'\x00')) for a in sys.argv]

_LIVE = {}

class _Ptr:
    __slots__ = ('b', 'o')
    def __init__(self, b, o):
        self.b = b
        self.o = o
    def __getitem__(self, i):
        idx = self.o + i
        if idx < 0:
            raise IndexError('[ASan] negative out-of-bounds pointer read')
        return self.b[idx]
    def __setitem__(self, i, v):
        idx = self.o + i
        if idx < 0:
            raise IndexError('[ASan] negative out-of-bounds pointer write')
        self.b[idx] = v

def _padd(p, k):
    if isinstance(p, _Ptr):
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
    ent = _LIVE.get(id(mv.obj))
    if ent is not None:
        ent[1].append(nmv)
    return nmv

def _cast(p, fmt):
    if isinstance(p, _Ptr):
        mv = p.b
        bo = p.o * mv.itemsize
        nmv = _mv_cast(mv, fmt)
        return _Ptr(nmv, bo // nmv.itemsize)
    if isinstance(p, memoryview):
        return _mv_cast(p, fmt)
    return p

def _u32(v):
    return v & 4294967295

def _i32(v):
    return ((v & 4294967295) ^ 2147483648) - 2147483648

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
    a[i] = v
    return v

def _ainc(a, i, d):
    old = a[i]
    a[i] = old + d
    return old

def _malloc(n, _ln=0):
    sz = (n + 3) & ~3 if n > 0 else 0
    buf = bytearray(sz)
    mv = memoryview(buf).cast(_I32)
    _LIVE[id(buf)] = [buf, [mv], n if n > 0 else 0, _ln]
    return mv

def _calloc(n, sz, _ln=0):
    return _malloc(n * sz, _ln)

def _free(p, _ln=0):
    if p == 0 or p is None:
        return
    if isinstance(p, _Ptr):
        if p.o != 0:
            raise RuntimeError(f'[ASan] invalid free of interior pointer (offset {p.o}) at C line {_ln}')
        mv = p.b
    elif isinstance(p, memoryview):
        mv = p
    else:
        raise RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')
    try:
        bid = id(mv.obj)
    except ValueError:
        raise RuntimeError(f'[ASan] double free detected at C line {_ln}')
    ent = _LIVE.pop(bid, None)
    if ent is None:
        raise RuntimeError(f'[ASan] double or invalid free detected at C line {_ln}')
    for v in ent[1]:
        v.release()

def _check_leaks():
    if not _LIVE or os.environ.get('OTCC_LSAN') == '0':
        return
    items = list(_LIVE.values())
    tot = sum(e[2] for e in items)
    parts = [f'line {e[3]} ({e[2]} B)' for e in items[:16]]
    if len(items) > 16:
        parts.append(f'... +{len(items) - 16} more')
    sys.stderr.write(f'[ASan/LSan] leaked {len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\n')

def _bview(p):
    if isinstance(p, _Ptr):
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
        db[do:do + n] = bytes(sb[so:so + n])
        if dr: db.release()
        if sr: sb.release()
    return dst

def _memset(dst, c, n):
    if n > 0:
        db, do, dr = _bview(dst)
        db[do:do + n] = bytes([c & 255]) * n
        if dr: db.release()
    return dst

def _getchar():
    global _IN, _INLEN, _IPOS
    if _IN is None:
        _IN = sys.stdin.buffer.read()
        _INLEN = len(_IN)
    if _IPOS >= _INLEN:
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
    bs = bytearray()
    i = 0
    while p[i] != 0:
        bs.append(p[i])
        i += 1
    try:
        return open(bs.decode('latin1'), 'rb')
    except OSError:
        return 0

def ___fgetc(f):
    b = f.read(1)
    return b[0] if b else -1

def ___fclose(f):
    f.close()

def _putchar(c):
    _OUT.append(c & 255)
    return c & 255

def _printf(fmt, *args):
    ai = 0
    i = 0
    n = len(fmt)
    out = []
    while i < n:
        if fmt[i] == '%' and i + 1 < n:
            c = fmt[i + 1]
            if c == '%':
                out.append('%')
                i += 2
                continue
            if c == 'd' or c == 'i':
                out.append(str(int(args[ai])))
                ai += 1
                i += 2
                continue
            if c == 's':
                out.append(str(args[ai]))
                ai += 1
                i += 2
                continue
            if c == 'c':
                out.append(chr(int(args[ai]) & 255))
                ai += 1
                i += 2
                continue
        out.append(fmt[i])
        i += 1
    data = ''.join(out).encode('latin1')
    _OUT.extend(data)
    return len(data)

def _exit(code):
    sys.stdout.buffer.write(_OUT)
    _check_leaks()
    sys.exit(int(code))

__all__ = ['_I32','_U32','_OUT','_ARGV','_LIVE','_Ptr','_padd','_mv_cast','_cast','_u32','_i32','_cdiv','_cmod','_aset','_ainc','_malloc','_calloc','_free','_check_leaks','_bview','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_printf','_exit']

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
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    v = 0
    n = 0
    BWT = _cast(_malloc((8192 * 1), 51), 'B')
    BWT[0] = 0
    v = 1
    n = 1
    while (v < 8192):
        if (v == ((1 << n))):
            n = (n + 1)
        BWT[v] = n
        v = (v + 1)

def bit_width(v):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    return ((v) & 4294967295).bit_length()

def asr2(v):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    if (v >= 0):
        return (v >> 2)
    return ((-(((((-v) - 1)) >> 2))) - 1)

def min_int(a, b):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    if (a < b):
        return a
    return b

def enc_emit(b):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    opos = (opos - 1)
    obuf[opos] = b

def enc_raw(v, n):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    x = 0
    if (n == 0):
        return
    x = rs
    while (((x >> ((31 - n)))) != 0):
        enc_emit((x & 255))
        x = (x >> 8)
    rs = (((x << n)) | v)

def enc_sym(freq, start):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    x = 0
    x = rs
    while (((x >> 19)) >= freq):
        enc_emit((x & 255))
        x = (x >> 8)
    rs = ((((_cdiv(x, freq)) * W) + _cmod(x, freq)) + start)

def enc_value(s, z, freq, start):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    if (s > 1):
        enc_raw((z - ((1 << ((s - 1))))), (s - 1))
    enc_sym(freq[s], start[s])

def enc_split(v, m):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    kk = 0
    u = 0
    is_long = 0
    t = 0
    code = 0
    kk = (bit_width(m) - 1)
    u = (((2 << kk)) - m)
    is_long = 0
    if (v >= u):
        is_long = 1
    t = (v + u)
    code = v
    if is_long:
        code = (((t >> 1)) | ((((t & 1)) << kk)))
    enc_raw(code, (kk + is_long))

def enc_histogram(freq, start):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    m = 0
    i = 0
    f = 0
    left = 0
    m = 0
    while (1 if ((m < (NSYM - 1)) and (start[m] < W)) else 0):
        m = (m + 1)
    i = (m - 1)
    while (i >= 0):
        f = freq[i]
        left = (W - start[i])
        if f:
            enc_raw(f, bit_width(left))
        if (f == 0):
            enc_raw(1, 1)
        else:
            enc_raw(0, 1)
        i = (i - 1)

def encode_plane(zz, n, split):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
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
    val = _cast(_malloc((W * 2), 180), 'H')
    sym = _cast(_malloc((W * 1), 181), 'B')
    spl = _cast(_malloc((W * 2), 182), 'H')
    freq = _cast(_malloc((16 * 2), 183), 'H')
    start = _cast(_malloc((16 * 2), 184), 'H')
    rs = RANS_L
    nwin = _cdiv((((n + W) - 1)), W)
    win = (nwin - 1)
    while (win >= 0):
        base = (win * W)
        count = min_int(W, (n - base))
        i = 0
        while (i < W):
            if (i < count):
                val[i] = zz[(base + i)]
                if split:
                    spl[i] = split[(base + i)]
                else:
                    spl[i] = 0
            else:
                val[i] = 0
                spl[i] = 0
            sym[i] = bit_width(val[i])
            i = (i + 1)
        _memset(freq, 0, (16 * 2))
        _memset(start, 0, (16 * 2))
        i = 0
        while (i < W):
            freq[sym[i]] = (freq[sym[i]] + 1)
            i = (i + 1)
        c = 0
        s = 0
        while (s < NSYM):
            start[s] = c
            c = (c + freq[s])
            s = (s + 1)
        j = (W - 1)
        while (j >= 0):
            if split:
                enc_split(spl[j], (val[j] + 1))
            enc_value(sym[j], val[j], freq, start)
            j = (j - 1)
        enc_histogram(freq, start)
        win = (win - 1)
    x = rs
    enc_emit((x & 255))
    enc_emit((((x >> 8)) & 255))
    enc_emit((((x >> 16)) & 255))
    enc_emit((x >> 24))
    _free(val, 237)
    _free(sym, 238)
    _free(spl, 239)
    _free(freq, 240)
    _free(start, 241)

def rd():
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    b = 0
    if (ipos >= iend):
        return 0
    b = ibuf[ipos]
    ipos = (ipos + 1)
    return b

def dec_raw(n):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    x = 0
    v = 0
    if (n == 0):
        return 0
    x = rs
    v = (x & ((((1 << n)) - 1)))
    x = (x >> n)
    while (x < RANS_L):
        x = (((x << 8)) | rd())
    rs = x
    return v

def dec_histogram(freq, start):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    left = 0
    cum = 0
    i = 0
    f = 0
    left = W
    cum = 0
    i = 0
    while (i < (NSYM - 1)):
        start[i] = cum
        f = 0
        if left:
            if (dec_raw(1) == 0):
                f = dec_raw(bit_width(left))
        freq[i] = f
        cum = (cum + f)
        left = (left - f)
        i = (i + 1)
    start[(NSYM - 1)] = cum
    freq[(NSYM - 1)] = left
    start[NSYM] = W

def dec_value(freq, start, dst, sp, di):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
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
    r = (x & ((W - 1)))
    s = 0
    while (1 if ((s < (NSYM - 1)) and (start[(s + 1)] <= r)) else 0):
        s = (s + 1)
    x = (((freq[s] * ((x >> WLOG))) + r) - start[s])
    while (x < RANS_L):
        x = (((x << 8)) | rd())
    rs = x
    z = s
    if (s > 1):
        z = (((1 << ((s - 1)))) + dec_raw((s - 1)))
    dst[di] = z
    if sp:
        m = (z + 1)
        kk = (bit_width(m) - 1)
        u = (((2 << kk)) - m)
        x = rs
        prefix = (x & ((((1 << kk)) - 1)))
        is_long = 0
        if (prefix >= u):
            is_long = 1
        t = (((prefix << 1)) | ((((x >> kk)) & 1)))
        if is_long:
            sp[di] = (t - u)
        else:
            sp[di] = prefix
        x = (x >> ((kk + is_long)))
        while (x < RANS_L):
            x = (((x << 8)) | rd())
        rs = x

def decode_plane(n, zz, split):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    nwin = 0
    win = 0
    i = 0
    freq = 0
    start = 0
    freq = _cast(_malloc((16 * 2), 345), 'H')
    start = _cast(_malloc((16 * 2), 346), 'H')
    rs = (rd() << 24)
    rs = (rs | ((rd() << 16)))
    rs = (rs | ((rd() << 8)))
    rs = (rs | rd())
    nwin = _cdiv((((n + W) - 1)), W)
    win = 0
    while (win < nwin):
        dec_histogram(freq, start)
        i = 0
        while (i < W):
            dec_value(freq, start, zz, split, ((win * W) + i))
            i = (i + 1)
        win = (win + 1)
    _free(freq, 362)
    _free(start, 363)

def seg_pos(y, x0, width, height):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    ty = 0
    yy = 0
    th = 0
    tw = 0
    ty = _cdiv(y, TILE)
    yy = _cmod(y, TILE)
    th = min_int(TILE, (height - (ty * TILE)))
    tw = min_int(TILE, (width - x0))
    return ((((ty * TILE) * width) + (x0 * th)) + (yy * tw))

def med(a, b, c):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    lo = 0
    hi = 0
    p = 0
    lo = a
    hi = b
    if (b < a):
        lo = b
        hi = a
    p = ((a + b) - c)
    if (p < lo):
        p = lo
    if (p > hi):
        p = hi
    return p

def zz9(e):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    r = 0
    r = (((((e + 1280)) & 511)) - 256)
    if (r >= 0):
        return (r + r)
    return (((-r) - r) - 1)

def zz8(e):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    r = 0
    r = (((e + 512)) & 255)
    if (r > 127):
        r = (r - 256)
    if (r >= 0):
        return (r + r)
    return (((-r) - r) - 1)

def unzz(q):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT
    if (q & 1):
        return (-((((q + 1)) >> 1)))
    return (q >> 1)

inb = 0
inlen = 0
def read_all():
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT, inb, inlen
    cap = 0
    c = 0
    nb = 0
    cap = (1 << 16)
    inb = _cast(_malloc(cap, 435), 'B')
    inlen = 0
    c = _getchar()
    while (c != (-1)):
        if (inlen == cap):
            nb = _cast(_malloc((cap * 2), 440), 'B')
            _memcpy(nb, inb, cap)
            _free(inb, 442)
            inb = nb
            cap = (cap * 2)
        inb[inlen] = c
        inlen = (inlen + 1)
        c = _getchar()

hpos = 0
def is_space(c):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT, inb, inlen, hpos
    return (1 if ((1 if ((1 if ((1 if ((1 if ((c == 32) or (c == 9)) else 0) or (c == 10)) else 0) or (c == 13)) else 0) or (c == 11)) else 0) or (c == 12)) else 0)

def header_num():
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT, inb, inlen, hpos
    v = 0
    c = 0
    while (hpos < inlen):
        c = inb[hpos]
        if (c == 35):
            while (1 if ((hpos < inlen) and (inb[hpos] != 10)) else 0):
                hpos = (hpos + 1)
        elif is_space(c):
            hpos = (hpos + 1)
        else:
            v = 0
            while (1 if ((1 if ((hpos < inlen) and (inb[hpos] >= 48)) else 0) and (inb[hpos] <= 57)) else 0):
                v = (((v * 10) + inb[hpos]) - 48)
                hpos = (hpos + 1)
            return v
    return (-1)

def put_le(v, nbytes):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT, inb, inlen, hpos
    i = 0
    i = 0
    while (i < nbytes):
        _putchar((v & 255))
        v = (v >> 8)
        i = (i + 1)

def get_le(at, nbytes):
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT, inb, inlen, hpos
    v = 0
    i = 0
    v = 0
    i = (nbytes - 1)
    while (i >= 0):
        v = (((v << 8)) | inb[(at + i)])
        i = (i - 1)
    return v

def compress():
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT, inb, inlen, hpos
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
    hpos = (hpos + 1)
    if (1 if ((1 if ((1 if ((1 if ((width < 1) or (height < 1)) else 0) or (width > 65535)) else 0) or (height > 65535)) else 0) or (maxval != 255)) else 0):
        _printf("palic89: bad PPM header\n")
        return 1
    if (height > _cdiv(40000000, width)):
        _printf("palic89: image too large\n")
        return 1
    n = (width * height)
    if ((inlen - hpos) < (n * 3)):
        _printf("palic89: truncated PPM\n")
        return 1
    npad = (n + W)
    S = _cast(_malloc((npad * 2), 564), 'H')
    ZU = _cast(_malloc((npad * 2), 565), 'H')
    ZY = _cast(_malloc((npad * 2), 566), 'H')
    zu = _cast(_malloc((width * 2), 567), 'H')
    zv = _cast(_malloc((width * 2), 568), 'H')
    zl = _cast(_malloc((width * 1), 569), 'B')
    cu = _cast(_malloc((width * 2), 570), 'h')
    cv = _cast(_malloc((width * 2), 571), 'h')
    cy = _cast(_malloc((width * 1), 572), 'B')
    pu = _cast(_malloc((width * 2), 573), 'h')
    pv = _cast(_malloc((width * 2), 574), 'h')
    py = _cast(_malloc((width * 1), 575), 'B')
    y = 0
    while (y < height):
        x = 0
        while (x < width):
            i = (hpos + ((((y * width) + x)) * 3))
            R = inb[i]
            G = inb[(i + 1)]
            B = inb[(i + 2)]
            U = (R - G)
            V = (B - G)
            cu[x] = U
            cv[x] = (V - asr2(U))
            cy[x] = (G + asr2(((U + V) + 2)))
            x = (x + 1)
        if (y == 0):
            zu[0] = zz9(cu[0])
            zv[0] = zz9(cv[0])
            zl[0] = zz8(cy[0])
            x = 1
            while (x < width):
                zu[x] = zz9((cu[x] - cu[(x - 1)]))
                zv[x] = zz9((cv[x] - cv[(x - 1)]))
                zl[x] = zz8((cy[x] - cy[(x - 1)]))
                x = (x + 1)
        else:
            zu[0] = zz9((cu[0] - pu[0]))
            zv[0] = zz9((cv[0] - pv[0]))
            zl[0] = zz8((cy[0] - py[0]))
            x = 1
            while (x < width):
                zu[x] = zz9((cu[x] - med(cu[(x - 1)], pu[x], pu[(x - 1)])))
                zv[x] = zz9((cv[x] - med(cv[(x - 1)], pv[x], pv[(x - 1)])))
                zl[x] = zz8((cy[x] - med(cy[(x - 1)], py[x], py[(x - 1)])))
                x = (x + 1)
        x0 = 0
        while (x0 < width):
            len = min_int(TILE, (width - x0))
            pos = seg_pos(y, x0, width, height)
            i = 0
            while (i < len):
                S[(pos + i)] = (zu[(x0 + i)] + zv[(x0 + i)])
                ZU[(pos + i)] = zu[(x0 + i)]
                ZY[(pos + i)] = zl[(x0 + i)]
                i = (i + 1)
            x0 = (x0 + TILE)
        tmps = cu
        cu = pu
        pu = tmps
        tmps = cv
        cv = pv
        pv = tmps
        tmpb = cy
        cy = py
        py = tmpb
        y = (y + 1)
    cap = (((5 * npad) + (64 * ((_cdiv(npad, W) + 1)))) + 64)
    obuf = _cast(_malloc(cap, 640), 'B')
    opos = cap
    encode_plane(S, n, ZU)
    clen = (cap - opos)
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
    while (i < cap):
        _putchar(cbytes[i])
        i = (i + 1)
    i = opos
    while (i < cap):
        _putchar(obuf[i])
        i = (i + 1)
    return 0

def decompress():
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT, inb, inlen, hpos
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
    if (inlen < 12):
        _printf("palic89: truncated stream\n")
        return 1
    width = get_le(4, 2)
    height = get_le(6, 2)
    clen = get_le(8, 4)
    n = (width * height)
    npad = (n + W)
    S = _cast(_malloc((npad * 2), 709), 'H')
    ZU = _cast(_malloc((npad * 2), 710), 'H')
    ZY = _cast(_malloc((npad * 2), 711), 'H')
    ibuf = inb
    ipos = 12
    iend = (12 + clen)
    decode_plane(n, S, ZU)
    ipos = (12 + clen)
    iend = inlen
    decode_plane(n, ZY, 0)
    cu = _cast(_malloc((width * 2), 721), 'h')
    cv = _cast(_malloc((width * 2), 722), 'h')
    cy = _cast(_malloc((width * 1), 723), 'B')
    pu = _cast(_malloc((width * 2), 724), 'h')
    pv = _cast(_malloc((width * 2), 725), 'h')
    py = _cast(_malloc((width * 1), 726), 'B')
    _printf("P6\n%d %d\n255\n", width, height)
    y = 0
    while (y < height):
        x0 = 0
        while (x0 < width):
            len = min_int(TILE, (width - x0))
            pos = seg_pos(y, x0, width, height)
            i = 0
            while (i < len):
                x = (x0 + i)
                eu = unzz(ZU[(pos + i)])
                ev = unzz((S[(pos + i)] - ZU[(pos + i)]))
                el = unzz(ZY[(pos + i)])
                if (y == 0):
                    if (x == 0):
                        u = eu
                        v = ev
                        l = el
                    else:
                        u = (cu[(x - 1)] + eu)
                        v = (cv[(x - 1)] + ev)
                        l = (cy[(x - 1)] + el)
                elif (x == 0):
                    u = (pu[0] + eu)
                    v = (pv[0] + ev)
                    l = (py[0] + el)
                else:
                    u = (med(cu[(x - 1)], pu[x], pu[(x - 1)]) + eu)
                    v = (med(cv[(x - 1)], pv[x], pv[(x - 1)]) + ev)
                    l = (med(cy[(x - 1)], py[x], py[(x - 1)]) + el)
                cu[x] = (((((u + 1280)) & 511)) - 256)
                cv[x] = (((((v + 1280)) & 511)) - 256)
                cy[x] = (((l + 512)) & 255)
                i = (i + 1)
            x0 = (x0 + TILE)
        x = 0
        while (x < width):
            V = (cv[x] + asr2(cu[x]))
            g = (cy[x] - asr2(((cu[x] + V) + 2)))
            _putchar((cu[x] + g))
            _putchar(g)
            _putchar((V + g))
            x = (x + 1)
        tmps = cu
        cu = pu
        pu = tmps
        tmps = cv
        cv = pv
        pv = tmps
        tmpb = cy
        cy = py
        py = tmpb
        y = (y + 1)
    return 0

def main():
    global TILE, WLOG, W, NSYM, RANS_L, rs, obuf, opos, ibuf, ipos, iend, BWT, inb, inlen, hpos
    bw_init()
    read_all()
    if (1 if ((1 if ((inlen >= 2) and (inb[0] == 80)) else 0) and (inb[1] == 54)) else 0):
        return compress()
    if (1 if ((1 if ((1 if ((1 if ((inlen >= 4) and (inb[0] == 80)) else 0) and (inb[1] == 56)) else 0) and (inb[2] == 57)) else 0) and (inb[3] == 0)) else 0):
        return decompress()
    _printf("palic89: input is neither PPM P6 nor P89\n")
    return 1

if __name__ == '__main__':
    _rc = main()
    sys.stdout.buffer.write(_OUT)
    _check_leaks()
    if isinstance(_rc, int) and _rc != 0:
        sys.exit(_rc)
