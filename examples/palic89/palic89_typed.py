#!/usr/bin/env python3
import bisect as _bisect, os as _os, sys as _sys
_len,_int,_str_t,_bytes,_bytearray,_mv = len,int,str,bytes,bytearray,memoryview
_isinstance,_hasattr,_getattr,_id,_list,_sum,_min = isinstance,hasattr,getattr,id,list,sum,min
_chr,_ord,_format,_open,_reversed,_frozenset,_enumerate = chr,ord,format,open,reversed,frozenset,enumerate
_BaseException,_SystemExit,_KeyboardInterrupt = BaseException,SystemExit,KeyboardInterrupt
_IndexError,_OverflowError,_RuntimeError,_OSError,_TypeError = IndexError,OverflowError,RuntimeError,OSError,TypeError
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
_FILES = [None]

_ASAN = 1
_BLK = [None]
_Vb = [None]; _Vh = [None]; _VH = [None]
_Vi = [None]; _VI = [None]; _Vq = [None]; _VQ = [None]
_Vf = [None]; _VF = [None]
_STRS = {}
_BKIND = [0]
_BINFO = [None]
_LIVE = {}

def _mem_err(p, bid, off, sz, is_wr):
    op = 'write' if is_wr else 'read'
    if p == 0:
        raise _RuntimeError(f'[ASan] null pointer dereference ({op})')
    if bid <= 0 or bid >= _len(_BLK):
        raise _RuntimeError(f'[ASan] wild pointer dereference ({op})')
    k = _BKIND[bid]
    if k == -1:
        raise _RuntimeError(f'[ASan] heap-use-after-free ({op}, released memoryview)')
    if k == -2:
        raise _RuntimeError(f'[ASan] stack-use-after-return ({op}, released memoryview)')
    if is_wr and k == 4:
        raise _RuntimeError('[ASan] write to read-only string literal')
    kn = ('', 'heap', 'stack', 'global', 'global')[k]
    if off < 0:
        raise _IndexError(f'[ASan] negative out-of-bounds ({kn}-buffer-overflow, {op}, offset {off})')
    if off + sz > _len(_BLK[bid]):
        raise _IndexError(f'[ASan] {kn}-buffer-overflow ({op} of size {sz} at offset {off}, block size {_len(_BLK[bid])})')
    if sz > 1 and (off & (sz - 1)):
        raise _RuntimeError(f'[ASan] misaligned {sz}-byte {op} at offset {off}')
    raise _RuntimeError(f'[ASan] invalid memory {op}')

def _r_slow(p, bid, off, vs, fmt, sz, sh):
    if bid >= _len(_BLK) or _BLK[bid] is None or off + sz > _len(_BLK[bid]):
        _mem_err(p, bid, off, sz, 0)
    v = vs[bid]
    if v is None:
        buf = _BLK[bid]
        v = _mv(buf)[:_len(buf) & ~(sz - 1)].cast(fmt)
        vs[bid] = v
    return v[off >> sh]

def _w_slow(p, bid, off, vs, fmt, sz, sh, val):
    if bid >= _len(_BLK) or _BLK[bid] is None or _BKIND[bid] == 4 or off + sz > _len(_BLK[bid]):
        _mem_err(p, bid, off, sz, 1)
    v = vs[bid]
    if v is None:
        buf = _BLK[bid]
        v = _mv(buf)[:_len(buf) & ~(sz - 1)].cast(fmt)
        vs[bid] = v
    v[off >> sh] = val
    return val

def _rb(p):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0: _mem_err(p, bid, off, 1, 0)
    try: return _Vb[bid][off]
    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _Vb, 'b', 1, 0)
def _wb(p, v):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0: _mem_err(p, bid, off, 1, 1)
    try: _Vb[bid][off] = v; return v
    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _Vb, 'b', 1, 0, v)
def _rB(p):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0: _mem_err(p, bid, off, 1, 0)
    try: return _BLK[bid][off]
    except (_IndexError, _TypeError): _mem_err(p, bid, off, 1, 0)
def _wB(p, v):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0: _mem_err(p, bid, off, 1, 1)
    try: _BLK[bid][off] = v; return v
    except (_IndexError, _TypeError): _mem_err(p, bid, off, 1, 1)
def _rh(p):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 1): _mem_err(p, bid, off, 2, 0)
    try: return _Vh[bid][off >> 1]
    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _Vh, 'h', 2, 1)
def _wh(p, v):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 1): _mem_err(p, bid, off, 2, 1)
    try: _Vh[bid][off >> 1] = v; return v
    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _Vh, 'h', 2, 1, v)
def _rH(p):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 1): _mem_err(p, bid, off, 2, 0)
    try: return _VH[bid][off >> 1]
    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _VH, 'H', 2, 1)
def _wH(p, v):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 1): _mem_err(p, bid, off, 2, 1)
    try: _VH[bid][off >> 1] = v; return v
    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _VH, 'H', 2, 1, v)
def _ri(p):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 0)
    try: return _Vi[bid][off >> 2]
    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _Vi, _I32, 4, 2)
def _wi(p, v):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 1)
    try: _Vi[bid][off >> 2] = v; return v
    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _Vi, _I32, 4, 2, v)
def _rI(p):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 0)
    try: return _VI[bid][off >> 2]
    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _VI, _U32, 4, 2)
def _wI(p, v):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 1)
    try: _VI[bid][off >> 2] = v; return v
    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _VI, _U32, 4, 2, v)
def _rq(p):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 0)
    try: return _Vq[bid][off >> 3]
    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _Vq, 'q', 8, 3)
def _wq(p, v):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 1)
    try: _Vq[bid][off >> 3] = v; return v
    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _Vq, 'q', 8, 3, v)
def _rQ(p):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 0)
    try: return _VQ[bid][off >> 3]
    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _VQ, 'Q', 8, 3)
def _wQ(p, v):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 1)
    try: _VQ[bid][off >> 3] = v; return v
    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _VQ, 'Q', 8, 3, v)

def _alloc(n, kind, ln=0):
    sz = n if n > 0 else 0
    buf = _bytearray(sz)
    bid = _len(_BLK)
    _BLK.append(buf)
    _Vb.append(None); _Vh.append(None); _VH.append(None)
    _Vi.append(None); _VI.append(None); _Vq.append(None); _VQ.append(None)
    _Vf.append(None); _VF.append(None)
    _BKIND.append(kind)
    _BINFO.append((sz, ln))
    if kind == 1:
        _LIVE[bid] = (sz, ln)
    return (bid << 32) | 2147483648

def _galloc(n):
    return _alloc(n, 3, 0)

def _salloc(n, stk=None):
    p = _alloc(n, 2, 0)
    if stk is not None: stk.append(p >> 32)
    return p

def _sfree(stk):
    for bid in stk:
        _BKIND[bid] = -2
        _BLK[bid] = _Vb[bid] = _Vh[bid] = _VH[bid] = _Vi[bid] = _VI[bid] = _Vq[bid] = _VQ[bid] = _Vf[bid] = _VF[bid] = None

def _malloc(n, _ln=0):
    return _alloc(n, 1, _ln)

def _calloc(n, sz, _ln=0):
    return _alloc(n * sz, 1, _ln)

def _free(p, _ln=0):
    if p == 0:
        return
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or bid >= _len(_BLK):
        raise _RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')
    k = _BKIND[bid]
    if k == -1:
        raise _RuntimeError(f'[ASan] double free detected at C line {_ln}')
    if k != 1:
        raise _RuntimeError(f'[ASan] invalid free of non-heap pointer at C line {_ln}')
    if off != 0:
        raise _RuntimeError(f'[ASan] invalid free of interior pointer (offset {off}) at C line {_ln}')
    _LIVE.pop(bid, None)
    _BKIND[bid] = -1
    _BLK[bid] = _Vb[bid] = _Vh[bid] = _VH[bid] = _Vi[bid] = _VI[bid] = _Vq[bid] = _VQ[bid] = _Vf[bid] = _VF[bid] = None

def _realloc(p, n, _ln=0):
    if p == 0:
        return _alloc(n, 1, _ln)
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or bid >= _len(_BLK) or _BKIND[bid] != 1 or off != 0:
        _free(p, _ln)
        return 0
    old_buf = _BLK[bid]
    if n <= 0:
        _free(p, _ln)
        return 0
    np = _alloc(n, 1, _ln)
    cp = _min(_len(old_buf), n)
    if cp > 0:
        _BLK[np >> 32][:cp] = old_buf[:cp]
    _free(p, _ln)
    return np

def _check_leaks(cfile='<unknown>'):
    if not _LIVE or _os.environ.get('OTCC_LSAN') == '0':
        return
    items = _list(_LIVE.values())
    tot = _sum(e[0] for e in items)
    parts = [f'line {e[1]} ({e[0]} B)' for e in items[:16]]
    if _len(items) > 16:
        parts.append(f'... +{_len(items) - 16} more')
    _sys.stderr.write(f'{cfile}:{items[0][1]}: [ASan/LSan] leaked {_len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\n')
    _sys.exit(1)

def _pchk2(a, b):
    if (a >> 32) != (b >> 32) or (a >> 32) <= 0:
        raise _RuntimeError('[ASan] pointer comparison/subtraction across different objects')
def _plt(a, b): _pchk2(a, b); return 1 if a < b else 0
def _ple(a, b): _pchk2(a, b); return 1 if a <= b else 0
def _pgt(a, b): _pchk2(a, b); return 1 if a > b else 0
def _pge(a, b): _pchk2(a, b); return 1 if a >= b else 0
def _pdiff_t(a, b, s): _pchk2(a, b); return _cdiv(a - b, s)

def _bview(p, n, is_wr):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or (is_wr and _BKIND[bid] == 4) or off < 0 or off + n > _len(_BLK[bid]):
        _mem_err(p, bid, off, n, is_wr)
    return _BLK[bid], off

def _str(b):
    p = _STRS.get(b)
    if p is not None:
        return p
    buf = b + b'\x00'
    bid = _len(_BLK)
    _BLK.append(buf)
    _Vb.append(None); _Vh.append(None); _VH.append(None)
    _Vi.append(None); _VI.append(None); _Vq.append(None); _VQ.append(None)
    _Vf.append(None); _VF.append(None)
    _BKIND.append(4)
    _BINFO.append((_len(buf), 0))
    p = (bid << 32) | 2147483648
    _STRS[b] = p
    return p

def _slot(fmt, v=0, _s=None):
    p = _salloc(_FMTSZ[fmt], _s) if _s is not None else _galloc(_FMTSZ[fmt])
    if v:
        if fmt == 'b': _wb(p, v)
        elif fmt == 'B': _wB(p, v)
        elif fmt == 'h': _wh(p, v)
        elif fmt == 'H': _wH(p, v)
        elif fmt == _I32: _wi(p, v)
        elif fmt == _U32: _wI(p, v)
        elif fmt == 'q': _wq(p, v)
        elif fmt == 'Q': _wQ(p, v)
        elif fmt == 'f': _wf(p, v)
        elif fmt == 'd': _wF(p, v)
    return p

def _init_argv():
    n = _len(_sys.argv)
    ap = _galloc((n + 1) * 8)
    for i, a in _enumerate(_sys.argv):
        bs = _os.fsencode(a) + b'\x00'
        sp = _galloc(_len(bs))
        _BLK[sp >> 32][:] = bs
        _wq(ap + i * 8, sp)
    return n, ap
_ARGC, _ARGV = _init_argv()

def _i8(v):
    return ((v & 255) ^ 128) - 128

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

def _wu(v, m):
    return v & m

def _ws(v, m, sb):
    return ((v & m) ^ sb) - sb

def _minc(r, w, a, d):
    o = r(a); w(a, o + d); return o
def _minc_u(r, w, a, d, m):
    o = r(a); w(a, (o + d) & m); return o
def _minc_s(r, w, a, d, m, s):
    o = r(a); w(a, ((o + d) & m ^ s) - s); return o
def _minc_t(r, w, a, d, n):
    o = r(a); w(a, _chks(o + d, n)); return o
def _mpre(r, w, a, d):
    v = r(a) + d; w(a, v); return v
def _mpre_u(r, w, a, d, m):
    v = (r(a) + d) & m; w(a, v); return v
def _mpre_s(r, w, a, d, m, s):
    v = ((r(a) + d) & m ^ s) - s; w(a, v); return v
def _mpre_t(r, w, a, d, n):
    v = _chks(r(a) + d, n); w(a, v); return v

def _memcpy(dst, src, n):
    if n > 0:
        db, do = _bview(dst, n, 1)
        sb, so = _bview(src, n, 0)
        db[do:do + n] = sb[so:so + n]
    return dst

def _memmove(dst, src, n):
    if n > 0:
        db, do = _bview(dst, n, 1)
        sb, so = _bview(src, n, 0)
        db[do:do + n] = _bytes(sb[so:so + n])
    return dst

def _memset(dst, c, n):
    if n > 0:
        db, do = _bview(dst, n, 1)
        db[do:do + n] = _bytes([c & 255]) * n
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

def _cstr(p):
    if _isinstance(p, _str_t):
        return p
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):
        _mem_err(p, bid, off, 1, 0)
    buf = _BLK[bid]
    z = buf.find(0, off)
    if z < 0:
        _mem_err(p, bid, _len(buf), 1, 0)
    return _bytes(buf[off:z]).decode('latin1')

def _atoi(p):
    s = _cstr(p)
    i = 0; n = _len(s)
    while i < n and s[i] in ' \t\n\r': i += 1
    sg = 1
    if i < n and s[i] == '-': sg = -1; i += 1
    elif i < n and s[i] == '+': i += 1
    v = 0
    while i < n and '0' <= s[i] <= '9':
        v = v * 10 + (_ord(s[i]) - 48)
        i += 1
    return sg * v

def ___fopen_r(p):
    bid = p >> 32; off = (p & 4294967295) - 2147483648
    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):
        _mem_err(p, bid, off, 1, 0)
    buf = _BLK[bid]
    z = buf.find(0, off)
    if z < 0: z = _len(buf)
    try:
        f = _open(_bytes(buf[off:z]), 'rb')
        fid = _len(_FILES)
        _FILES.append(f)
        return fid
    except _OSError:
        return 0

def ___fgetc(f):
    b = _FILES[f].read(1)
    return b[0] if b else -1

def ___fclose(f):
    _FILES[f].close()
    _FILES[f] = None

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
            while j < n and fmt[j] in 'hlLzjt': j += 1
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
                    elif lm == 'll' or lm == 'j' or lm == 'z' or lm == 't':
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
                if c == 'p':
                    val = _int(args[ai]); ai += 1
                    s = '(nil)' if val == 0 else ('0x' + _format(val & 18446744073709551615, 'x'))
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
        rc = fn(_ARGC, _ARGV) if nparams == 2 else fn()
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
    _check_leaks(fn.__globals__.get('_CFILE', '<unknown>'))

__all__ = ['_bisect','_os','_sys','_len','_int','_str_t','_bytes','_bytearray','_mv','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_Exception','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_BLK','_Vb','_Vh','_VH','_Vi','_VI','_Vq','_VQ','_Vf','_VF','_STRS','_BKIND','_BINFO','_LIVE','_mem_err','_r_slow','_w_slow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_sfree','_slot','_str','_malloc','_calloc','_realloc','_free','_check_leaks','_pchk2','_plt','_ple','_pgt','_pge','_pdiff_t','_bview','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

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
    BWT = _malloc(8192 * 1, 51)
    _wB(BWT + 0, 0)
    v = 1
    n = 1
    while v < 8192:
        if v == 1 << n:
            n = n + 1
        _wB(BWT + v, n & 255)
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
    _wB(obuf + opos, b & 255)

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
    enc_sym(_rH(freq + s * 2), _rH(start + s * 2))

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
    while 1 if m < NSYM - 1 and _rH(start + m * 2) < W else 0:
        m = m + 1
    i = m - 1
    while i >= 0:
        f = _rH(freq + i * 2)
        left = W - _rH(start + i * 2)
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
    val = _malloc(W * 2 & 0xffffffffffffffff, 180)
    sym = _malloc(W * 1 & 0xffffffffffffffff, 181)
    spl = _malloc(W * 2 & 0xffffffffffffffff, 182)
    freq = _malloc(16 * 2, 183)
    start = _malloc(16 * 2, 184)
    rs = RANS_L
    nwin = _cdiv(n + W - 1, W)
    win = nwin - 1
    while win >= 0:
        base = win * W
        count = min_int(W, n - base)
        i = 0
        while i < W:
            if i < count:
                _wH(val + i * 2, _rH(zz + (base + i) * 2))
                if split:
                    _wH(spl + i * 2, _rH(split + (base + i) * 2))
                else:
                    _wH(spl + i * 2, 0)
            else:
                _wH(val + i * 2, 0)
                _wH(spl + i * 2, 0)
            _wB(sym + i, bit_width(_rH(val + i * 2)))
            i = i + 1
        _memset(freq, 0, 16 * 2)
        _memset(start, 0, 16 * 2)
        i = 0
        while i < W:
            _wH(freq + _rB(sym + i) * 2, _rH(freq + _rB(sym + i) * 2) + 1 & 65535)
            i = i + 1
        c = 0
        s = 0
        while s < NSYM:
            _wH(start + s * 2, c & 65535)
            c = c + _rH(freq + s * 2)
            s = s + 1
        j = W - 1
        while j >= 0:
            if split:
                enc_split(_rH(spl + j * 2), _rH(val + j * 2) + 1)
            enc_value(_rB(sym + j), _rH(val + j * 2), freq, start)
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
    b = _rB(ibuf + ipos)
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
        _wH(start + i * 2, cum & 65535)
        f = 0
        if left:
            if dec_raw(1) == 0:
                f = dec_raw(bit_width(left))
        _wH(freq + i * 2, f & 65535)
        cum = cum + f
        left = left - f
        i = i + 1
    _wH(start + (NSYM - 1) * 2, cum & 65535)
    _wH(freq + (NSYM - 1) * 2, left & 65535)
    _wH(start + NSYM * 2, W & 65535)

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
    while 1 if s < NSYM - 1 and _rH(start + (s + 1) * 2) <= r else 0:
        s = s + 1
    x = _rH(freq + s * 2) * (x >> WLOG) + r - _rH(start + s * 2)
    while x < RANS_L:
        x = x << 8 | rd()
    rs = x
    z = s
    if s > 1:
        z = (1 << s - 1) + dec_raw(s - 1)
    _wH(dst + di * 2, z & 65535)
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
            _wH(sp + di * 2, t - u & 65535)
        else:
            _wH(sp + di * 2, prefix & 65535)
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
    freq = _malloc(16 * 2, 345)
    start = _malloc(16 * 2, 346)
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
    inb = _malloc(cap, 435)
    inlen = 0
    c = _getchar()
    while c != -1:
        if inlen == cap:
            nb = _malloc(cap * 2, 440)
            _memcpy(nb, inb, cap)
            _free(inb, 442)
            inb = nb
            cap = cap * 2
        _wB(inb + inlen, c & 255)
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
        c = _rB(inb + hpos)
        if c == 35:
            while 1 if hpos < inlen and _rB(inb + hpos) != 10 else 0:
                hpos = hpos + 1
        elif is_space(c):
            hpos = hpos + 1
        else:
            v = 0
            while 1 if (1 if hpos < inlen and _rB(inb + hpos) >= 48 else 0) and _rB(inb + hpos) <= 57 else 0:
                v = v * 10 + _rB(inb + hpos) - 48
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
        v = v << 8 | _rB(inb + (at + i))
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
    S = _malloc(npad * 2 & 0xffffffffffffffff, 564)
    ZU = _malloc(npad * 2 & 0xffffffffffffffff, 565)
    ZY = _malloc(npad * 2 & 0xffffffffffffffff, 566)
    zu = _malloc(width * 2 & 0xffffffffffffffff, 567)
    zv = _malloc(width * 2 & 0xffffffffffffffff, 568)
    zl = _malloc(width * 1 & 0xffffffffffffffff, 569)
    cu = _malloc(width * 2 & 0xffffffffffffffff, 570)
    cv = _malloc(width * 2 & 0xffffffffffffffff, 571)
    cy = _malloc(width * 1 & 0xffffffffffffffff, 572)
    pu = _malloc(width * 2 & 0xffffffffffffffff, 573)
    pv = _malloc(width * 2 & 0xffffffffffffffff, 574)
    py = _malloc(width * 1 & 0xffffffffffffffff, 575)
    y = 0
    while y < height:
        x = 0
        while x < width:
            i = hpos + (y * width + x) * 3
            R = _rB(inb + i)
            G = _rB(inb + (i + 1))
            B = _rB(inb + (i + 2))
            U = R - G
            V = B - G
            _wh(cu + x * 2, U)
            _wh(cv + x * 2, (V - asr2(U) & 65535 ^ 32768) - 32768)
            _wB(cy + x, G + asr2(U + V + 2) & 255)
            x = x + 1
        if y == 0:
            _wH(zu + 0 * 2, zz9(_rh(cu + 0 * 2)) & 65535)
            _wH(zv + 0 * 2, zz9(_rh(cv + 0 * 2)) & 65535)
            _wB(zl + 0, zz8(_rB(cy + 0)) & 255)
            x = 1
            while x < width:
                _wH(zu + x * 2, zz9(_rh(cu + x * 2) - _rh(cu + (x - 1) * 2)) & 65535)
                _wH(zv + x * 2, zz9(_rh(cv + x * 2) - _rh(cv + (x - 1) * 2)) & 65535)
                _wB(zl + x, zz8(_rB(cy + x) - _rB(cy + (x - 1))) & 255)
                x = x + 1
        else:
            _wH(zu + 0 * 2, zz9(_rh(cu + 0 * 2) - _rh(pu + 0 * 2)) & 65535)
            _wH(zv + 0 * 2, zz9(_rh(cv + 0 * 2) - _rh(pv + 0 * 2)) & 65535)
            _wB(zl + 0, zz8(_rB(cy + 0) - _rB(py + 0)) & 255)
            x = 1
            while x < width:
                _wH(zu + x * 2, zz9(_rh(cu + x * 2) - med(_rh(cu + (x - 1) * 2), _rh(pu + x * 2), _rh(pu + (x - 1) * 2))) & 65535)
                _wH(zv + x * 2, zz9(_rh(cv + x * 2) - med(_rh(cv + (x - 1) * 2), _rh(pv + x * 2), _rh(pv + (x - 1) * 2))) & 65535)
                _wB(zl + x, zz8(_rB(cy + x) - med(_rB(cy + (x - 1)), _rB(py + x), _rB(py + (x - 1)))) & 255)
                x = x + 1
        x0 = 0
        while x0 < width:
            len = min_int(TILE, width - x0)
            pos = seg_pos(y, x0, width, height)
            i = 0
            while i < len:
                _wH(S + (pos + i) * 2, _rH(zu + (x0 + i) * 2) + _rH(zv + (x0 + i) * 2) & 65535)
                _wH(ZU + (pos + i) * 2, _rH(zu + (x0 + i) * 2))
                _wH(ZY + (pos + i) * 2, _rB(zl + (x0 + i)))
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
    obuf = _malloc(cap, 640)
    opos = cap
    encode_plane(S, n, ZU)
    clen = cap - opos
    cstart = opos
    cbytes = obuf
    obuf = _malloc(cap, 646)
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
        _putchar(_rB(cbytes + i))
        i = i + 1
    i = opos
    while i < cap:
        _putchar(_rB(obuf + i))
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
    S = _malloc(npad * 2 & 0xffffffffffffffff, 709)
    ZU = _malloc(npad * 2 & 0xffffffffffffffff, 710)
    ZY = _malloc(npad * 2 & 0xffffffffffffffff, 711)
    ibuf = inb
    ipos = 12
    iend = 12 + clen
    decode_plane(n, S, ZU)
    ipos = 12 + clen
    iend = inlen
    decode_plane(n, ZY, 0)
    cu = _malloc(width * 2 & 0xffffffffffffffff, 721)
    cv = _malloc(width * 2 & 0xffffffffffffffff, 722)
    cy = _malloc(width * 1 & 0xffffffffffffffff, 723)
    pu = _malloc(width * 2 & 0xffffffffffffffff, 724)
    pv = _malloc(width * 2 & 0xffffffffffffffff, 725)
    py = _malloc(width * 1 & 0xffffffffffffffff, 726)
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
                eu = unzz(_rH(ZU + (pos + i) * 2))
                ev = unzz(_rH(S + (pos + i) * 2) - _rH(ZU + (pos + i) * 2))
                el = unzz(_rH(ZY + (pos + i) * 2))
                if y == 0:
                    if x == 0:
                        u = eu
                        v = ev
                        l = el
                    else:
                        u = _rh(cu + (x - 1) * 2) + eu
                        v = _rh(cv + (x - 1) * 2) + ev
                        l = _rB(cy + (x - 1)) + el
                elif x == 0:
                    u = _rh(pu + 0 * 2) + eu
                    v = _rh(pv + 0 * 2) + ev
                    l = _rB(py + 0) + el
                else:
                    u = med(_rh(cu + (x - 1) * 2), _rh(pu + x * 2), _rh(pu + (x - 1) * 2)) + eu
                    v = med(_rh(cv + (x - 1) * 2), _rh(pv + x * 2), _rh(pv + (x - 1) * 2)) + ev
                    l = med(_rB(cy + (x - 1)), _rB(py + x), _rB(py + (x - 1))) + el
                _wh(cu + x * 2, (u + 1280 & 511) - 256)
                _wh(cv + x * 2, (v + 1280 & 511) - 256)
                _wB(cy + x, l + 512 & 255)
                i = i + 1
            x0 = x0 + TILE
        x = 0
        while x < width:
            V = _rh(cv + x * 2) + asr2(_rh(cu + x * 2))
            g = _rB(cy + x) - asr2(_rh(cu + x * 2) + V + 2)
            _putchar(_rh(cu + x * 2) + g)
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
    if 1 if (1 if inlen >= 2 and _rB(inb + 0) == 80 else 0) and _rB(inb + 1) == 54 else 0:
        return compress()
    if 1 if (1 if (1 if (1 if inlen >= 4 and _rB(inb + 0) == 80 else 0) and _rB(inb + 1) == 56 else 0) and _rB(inb + 2) == 57 else 0) and _rB(inb + 3) == 0 else 0:
        return decompress()
    _printf("palic89: input is neither PPM P6 nor P89\n")
    return 1

_LMAP = [(13,48),(15,49),(16,50),(17,51),(18,52),(19,53),(20,54),(21,55),(22,56),(24,57),(25,58),(27,64),(28,66),(30,74),(31,75),(33,76),(35,80),(36,81),(38,82),(40,88),(42,89),(43,90),(45,95),(47,96),(48,97),(50,98),(51,99),(52,100),(53,101),(54,103),(56,108),(58,109),(59,110),(60,111),(61,112),(62,113),(63,115),(65,119),(66,120),(68,121),(70,126),(71,127),(72,128),(73,129),(74,130),(75,131),(76,132),(77,133),(78,134),(79,135),(81,136),(82,137),(83,138),(85,139),(87,143),(88,144),(89,145),(90,146),(91,147),(92,148),(93,149),(95,150),(96,151),(97,152),(98,153),(99,154),(101,155),(104,156),(105,157),(107,164),(109,165),(110,166),(111,167),(112,168),(113,169),(114,170),(115,171),(116,172),(117,173),(118,174),(119,175),(120,176),(121,177),(122,178),(123,180),(124,181),(125,182),(126,183),(127,184),(128,185),(129,187),(130,188),(131,189),(132,190),(133,191),(134,192),(135,193),(136,194),(137,195),(138,196),(141,197),(143,199),(144,200),(145,202),(146,203),(147,205),(148,206),(149,207),(150,208),(151,209),(152,210),(153,212),(154,213),(155,214),(156,215),(157,216),(158,217),(159,221),(160,222),(161,223),(163,224),(164,225),(165,227),(166,228),(167,232),(168,233),(169,234),(170,235),(171,236),(172,237),(173,238),(174,239),(175,240),(176,241),(178,247),(180,248),(181,249),(183,250),(184,251),(185,252),(187,256),(189,257),(190,258),(191,259),(193,260),(194,261),(195,262),(196,263),(198,264),(199,265),(201,269),(202,270),(203,271),(204,272),(205,273),(206,274),(207,275),(208,276),(209,277),(210,278),(211,279),(212,280),(213,281),(215,283),(216,284),(217,285),(218,286),(219,288),(220,289),(221,290),(223,295),(225,296),(226,297),(227,298),(228,299),(229,300),(230,301),(231,302),(232,303),(233,304),(234,305),(235,307),(236,308),(237,309),(238,310),(240,311),(241,312),(243,313),(244,315),(245,316),(247,317),(248,319),(249,320),(250,321),(251,322),(252,323),(253,324),(254,325),(255,326),(257,327),(258,328),(261,329),(262,330),(263,331),(265,332),(267,338),(269,339),(270,340),(271,341),(272,342),(273,343),(274,345),(275,346),(276,347),(277,348),(278,349),(279,350),(280,351),(281,352),(282,353),(283,354),(284,355),(285,356),(286,357),(287,358),(288,360),(289,362),(290,363),(292,370),(293,371),(294,372),(295,373),(296,374),(297,375),(298,376),(299,377),(300,378),(301,379),(303,383),(304,384),(305,385),(306,386),(307,387),(308,388),(309,389),(310,390),(311,391),(312,393),(313,394),(315,395),(317,396),(319,401),(320,402),(321,403),(322,404),(324,405),(326,410),(327,411),(328,412),(329,413),(331,414),(333,415),(335,419),(336,420),(338,421),(342,430),(344,431),(345,432),(346,433),(347,434),(348,435),(349,436),(350,437),(351,438),(352,439),(353,440),(354,441),(355,442),(356,443),(357,444),(358,446),(359,447),(360,448),(363,455),(364,456),(366,461),(368,462),(369,463),(370,464),(371,465),(372,466),(373,467),(375,468),(376,469),(378,471),(379,472),(380,473),(381,474),(382,476),(383,479),(385,483),(386,484),(387,485),(388,486),(389,487),(390,488),(391,489),(393,494),(394,495),(395,496),(396,497),(397,498),(398,499),(399,500),(400,501),(401,503),(403,509),(405,510),(406,511),(407,512),(408,513),(409,514),(410,515),(411,516),(412,517),(413,518),(414,519),(415,520),(416,521),(417,522),(418,523),(419,524),(420,525),(421,526),(422,527),(423,528),(424,529),(425,530),(426,531),(427,532),(428,533),(429,534),(430,535),(431,536),(432,537),(433,538),(434,539),(435,540),(436,541),(437,542),(438,543),(439,545),(440,546),(441,547),(442,548),(443,549),(444,550),(445,551),(446,552),(447,554),(448,555),(449,556),(450,558),(451,559),(452,560),(453,561),(454,563),(455,564),(456,565),(457,566),(458,567),(459,568),(460,569),(461,570),(462,571),(463,572),(464,573),(465,574),(466,575),(467,577),(468,578),(469,580),(470,581),(471,582),(472,583),(473,584),(474,585),(475,586),(476,587),(477,588),(478,589),(479,590),(480,591),(481,594),(482,595),(483,596),(484,597),(485,598),(486,599),(487,600),(488,601),(489,602),(490,603),(492,606),(493,607),(494,608),(495,609),(496,610),(497,611),(498,612),(499,613),(500,614),(501,618),(502,619),(503,620),(504,621),(505,622),(506,623),(507,624),(508,625),(509,626),(510,627),(511,629),(512,632),(515,633),(518,634),(521,635),(522,639),(523,640),(524,641),(525,642),(526,643),(527,644),(528,645),(529,646),(530,647),(531,648),(532,650),(536,651),(537,652),(538,653),(539,654),(540,655),(541,656),(542,657),(543,659),(544,660),(545,661),(546,662),(547,664),(549,668),(551,669),(552,670),(553,671),(554,672),(555,673),(556,674),(557,675),(558,676),(559,677),(560,678),(561,679),(562,680),(563,681),(564,682),(565,683),(566,684),(567,685),(568,686),(569,687),(570,688),(571,689),(572,690),(573,691),(574,692),(575,693),(576,694),(577,695),(578,696),(579,697),(580,698),(581,700),(582,701),(583,702),(584,704),(585,705),(586,706),(587,707),(588,708),(589,709),(590,710),(591,711),(592,713),(593,714),(594,715),(595,716),(596,717),(597,718),(598,719),(599,721),(600,722),(601,723),(602,724),(603,725),(604,726),(605,728),(606,729),(607,730),(608,731),(609,732),(610,733),(611,734),(612,735),(613,736),(614,737),(615,738),(616,739),(617,740),(618,741),(619,742),(620,743),(621,744),(622,745),(624,747),(625,748),(626,749),(627,751),(628,752),(629,753),(630,754),(632,756),(633,757),(634,758),(635,760),(636,761),(637,762),(638,763),(639,765),(640,768),(641,769),(642,770),(643,771),(644,772),(645,773),(646,774),(647,775),(648,777),(651,778),(654,779),(657,780),(658,782),(660,786),(661,787),(662,788),(663,789),(665,790),(667,791),(668,792)]
if __name__ == '__main__':
    _run_main(main, 0)
