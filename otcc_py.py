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
    nb = _malloc(new_cap * 4, 382)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old, 384)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _malloc(new_cap, 393)
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old, 395)
    return nb

def src_push(ch):
    global src, src_len, src_cap
    if src_len >= src_cap:
        src_cap = src_cap * 2
        src = grow_i32(src, src_len, src_cap)
    _wi(src + ((src_len := src_len + 1) - 1) * 4, ch)

def pool_push(ch):
    global pool, pool_len, pool_cap
    if pool_len >= pool_cap:
        pool_cap = pool_cap * 2
        pool = grow_i32(pool, pool_len, pool_cap)
    _wi(pool + ((pool_len := pool_len + 1) - 1) * 4, ch)

def str_push(ch):
    global str_buf, str_len, str_cap
    if str_len >= str_cap:
        str_cap = str_cap * 2
        str_buf = grow_i32(str_buf, str_len, str_cap)
    _wi(str_buf + ((str_len := str_len + 1) - 1) * 4, ch)

def pool_eq(a, b):
    if a == b:
        return 1
    i = 0
    while 1:
        if _ri(pool + (a + i) * 4) != _ri(pool + (b + i) * 4):
            return 0
        if _ri(pool + (a + i) * 4) == 0:
            return 1
        i += 1
    return 0

def id_bucket(off):
    return (off * 31 ^ off >> 4) & 4095

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    if _ri(pool + a * 4) != c0:
        return 0
    if c0 == 0:
        return 1
    if _ri(pool + (a + 1) * 4) != c1:
        return 0
    if c1 == 0:
        return 1
    if _ri(pool + (a + 2) * 4) != c2:
        return 0
    if c2 == 0:
        return 1
    if _ri(pool + (a + 3) * 4) != c3:
        return 0
    if c3 == 0:
        return 1
    if _ri(pool + (a + 4) * 4) != c4:
        return 0
    if c4 == 0:
        return 1
    if _ri(pool + (a + 5) * 4) != c5:
        return 0
    if c5 == 0:
        return 1
    if _ri(pool + (a + 6) * 4) != c6:
        return 0
    if c6 == 0:
        return 1
    if _ri(pool + (a + 7) * 4) != c7:
        return 0
    if c7 == 0:
        return 1
    if _ri(pool + (a + 8) * 4) != 0:
        return 0
    return 1

def c_kw_tok(start):
    c = _ri(pool + start * 4)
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
    c0 = _ri(pool + start * 4)
    i = _ri(id_hhead + h * 4)
    while i >= 0:
        if 1 if (1 if _ri(id_len + i * 4) == len and _ri(pool + _ri(id_off + i * 4) * 4) == c0 else 0) and pool_eq(_ri(id_off + i * 4), start) else 0:
            pool_len = start
            return i
        i = _ri(id_hnext + i * 4)
    if n_id >= id_cap:
        id_cap = id_cap * 2
        id_hnext = grow_i32(id_hnext, n_id, id_cap)
        id_off = grow_i32(id_off, n_id, id_cap)
        id_len = grow_i32(id_len, n_id, id_cap)
        id_tok = grow_i32(id_tok, n_id, id_cap)
        id_mac = grow_i32(id_mac, n_id, id_cap)
    idx = ((n_id := n_id + 1) - 1)
    _wi(id_off + idx * 4, start)
    _wi(id_len + idx * 4, len)
    _wi(id_tok + idx * 4, c_kw_tok(start))
    _wi(id_mac + idx * 4, -1)
    _wi(id_hnext + idx * 4, _ri(id_hhead + h * 4))
    _wi(id_hhead + h * 4, idx)
    return idx

def intern_existing(off):
    global id_hnext, id_off, id_len, id_tok, id_mac, n_id, id_cap
    h = 0
    k = 0
    while _ri(pool + (off + k) * 4) != 0:
        h = h * 31 + _ri(pool + (off + k) * 4) & 4095
        k += 1
    c0 = _ri(pool + off * 4)
    i = _ri(id_hhead + h * 4)
    while i >= 0:
        if 1 if (1 if _ri(id_len + i * 4) == k and _ri(pool + _ri(id_off + i * 4) * 4) == c0 else 0) and pool_eq(_ri(id_off + i * 4), off) else 0:
            return i
        i = _ri(id_hnext + i * 4)
    if n_id >= id_cap:
        id_cap = id_cap * 2
        id_hnext = grow_i32(id_hnext, n_id, id_cap)
        id_off = grow_i32(id_off, n_id, id_cap)
        id_len = grow_i32(id_len, n_id, id_cap)
        id_tok = grow_i32(id_tok, n_id, id_cap)
        id_mac = grow_i32(id_mac, n_id, id_cap)
    idx = ((n_id := n_id + 1) - 1)
    _wi(id_off + idx * 4, off)
    _wi(id_len + idx * 4, k)
    _wi(id_tok + idx * 4, c_kw_tok(off))
    _wi(id_mac + idx * 4, -1)
    _wi(id_hnext + idx * 4, _ri(id_hhead + h * 4))
    _wi(id_hhead + h * 4, idx)
    return idx

def ech(c):
    global ebuf, epos, ebuf_cap
    if epos >= ebuf_cap:
        ebuf_cap = ebuf_cap * 2
        ebuf = grow_i32(ebuf, epos, ebuf_cap)
    _wi(ebuf + epos * 4, c)
    epos += 1

def eend():
    ech(0)

def ecopy(off):
    global ebuf, epos, ebuf_cap
    i = 0
    while _ri(ebuf + (off + i) * 4) != 0:
        if epos >= ebuf_cap:
            ebuf_cap = ebuf_cap * 2
            ebuf = grow_i32(ebuf, epos, ebuf_cap)
        _wi(ebuf + ((epos := epos + 1) - 1) * 4, _ri(ebuf + (off + i) * 4))
        i += 1

def epool(off):
    global ebuf, epos, ebuf_cap
    i = 0
    while _ri(pool + (off + i) * 4) != 0:
        if epos >= ebuf_cap:
            ebuf_cap = ebuf_cap * 2
            ebuf = grow_i32(ebuf, epos, ebuf_cap)
        _wi(ebuf + ((epos := epos + 1) - 1) * 4, _ri(pool + (off + i) * 4))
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
        _wB(out_buf + out_len, c & 255)
        out_len += 1
    else:
        _putchar(c)

def o_str(s):
    i = 0
    while _rb(s + i) != 0:
        o_ch(_rb(s + i) & 255)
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
    while _ri(ebuf + (off + i) * 4) != 0:
        o_ch(_ri(ebuf + (off + i) * 4))
        i += 1

def print_pool(off):
    i = 0
    while _ri(pool + (off + i) * 4) != 0:
        o_ch(_ri(pool + (off + i) * 4))
        i += 1

def is_py_kw(off):
    c = _ri(pool + off * 4)
    if c == 95:
        return 1
    if c == 118:
        return _ri(pool + (off + 1) * 4) == 95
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
        if pool_eq(_ri(ext_name + i * 4), name_off):
            return i
        i += 1
    return -1

def nl():
    global out_line
    if opt_compact:
        if 1 if out_len > 0 and _rB(out_buf + (out_len - 1)) != 10 else 0:
            o_ch(10)
    else:
        _putchar(10)
        out_line += 1

def rec_line(c_ln):
    global lmap_py, lmap_c, n_lmap, lmap_cap
    if 1 if n_lmap == 0 or _ri(lmap_c + (n_lmap - 1) * 4) != c_ln else 0:
        if n_lmap >= lmap_cap:
            lmap_cap = lmap_cap * 2
            lmap_py = grow_i32(lmap_py, n_lmap, lmap_cap)
            lmap_c = grow_i32(lmap_c, n_lmap, lmap_cap)
        _wi(lmap_py + n_lmap * 4, out_line + 1)
        _wi(lmap_c + n_lmap * 4, c_ln)
        n_lmap += 1

def err_str(off):
    i = off
    while _ri(pool + i * 4) != 0:
        _fprintf(stderr, "%c", _ri(pool + i * 4))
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
        if pool_eq(_ri(arr + i * 4), name_off):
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
        _wi(eu_read + ((n_eu_read := n_eu_read + 1) - 1) * 4, name_off)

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
        _wi(eu_mod + ((n_eu_mod := n_eu_mod + 1) - 1) * 4, name_off)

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
    _wi(ext_name + n_ext * 4, name_off)
    _wi(ext_mod + n_ext * 4, mod_off)
    _wi(ext_ptr + n_ext * 4, is_ptr)
    _wi(ext_bt + n_ext * 4, bt)
    n_ext += 1

def ensure_mod_import(mod_off):
    global n_imp
    i = 0
    while i < n_imp:
        if pool_eq(_ri(imp_mod + i * 4), mod_off):
            return
        i += 1
    if n_imp >= 64:
        err_loc()
        _fprintf(stderr, "too many imported modules (limit 64)\n")
        _exit(1)
    _wi(imp_mod + n_imp * 4, mod_off)
    n_imp += 1
    o_str(_str(b"import "))
    print_pool(mod_off)
    nl()

def e_raw_py_ident(off):
    if is_py_kw(off):
        ech(118)
        ech(95)
    elif _ri(pool + off * 4) == 95:
        _fprintf(stderr, "internal compiler error: unescaped user identifier\n")
        _exit(1)
    epool(off)

def e_py_ident(off):
    li = find_loc(off)
    if inl_sp > 0:
        if 1 if li >= 0 and _ri(loc_py + li * 4) < 0 else 0:
            e_s6(103, 108, 111, 98, 97, 108)
            e_s6(115, 40, 41, 91, 39, 0)
            e_raw_py_ident(off)
            ech(39)
            ech(93)
            return
        if find_glb(off) < 0:
            ei = find_ext(off)
            if ei >= 0:
                epool(_ri(ext_mod + ei * 4))
                ech(46)
        e_raw_py_ident(off)
        return
    if li >= 0:
        if _ri(loc_py + li * 4) >= 0:
            epool(_ri(loc_py + li * 4))
            return
        e_raw_py_ident(off)
        return
    if find_glb(off) < 0:
        _L1_ei = find_ext(off)
        if _L1_ei >= 0:
            epool(_ri(ext_mod + _L1_ei * 4))
            ech(46)
    e_raw_py_ident(off)

def print_py_ident(off):
    li = find_loc(off)
    if li >= 0:
        if _ri(loc_py + li * 4) >= 0:
            print_pool(_ri(loc_py + li * 4))
            return
        if is_py_kw(off):
            o_str(_str(b"v_"))
        print_pool(off)
        return
    if find_glb(off) < 0:
        ei = find_ext(off)
        if ei >= 0:
            print_pool(_ri(ext_mod + ei * 4))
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
        c = _ri(str_buf + i * 4) & 255
        if 1 if c == 0 or c >= 128 else 0:
            return 0
        i += 1
    return 1

def e_py_str_body():
    ech(34)
    i = 0
    while i < str_len:
        c = _ri(str_buf + i * 4) & 255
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
    return _ri(pool + p * 4) if cur_in_pool else _ri(src + p * 4)

def parse_esc():
    global src_pos
    c = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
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
        while 1 if (1 if (1 if k < 2 and src_pos < src_len else 0) and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) >= 48 else 0) and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) <= 55 else 0:
            v = v * 8 + ((_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) - 48)
            src_pos += 1
            k += 1
        return v & 255
    if c == 120:
        _L1_v = 0
        while 1 if src_pos < src_len and is_hex(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) else 0:
            _L1_v = _L1_v * 16 + hex_val(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
            src_pos += 1
        return _L1_v & 255
    return c

def find_mac(name_off):
    i = 0
    while i < n_mac:
        if pool_eq(_ri(mac_name + i * 4), name_off):
            return i
        i += 1
    return -1

def is_mac_def(name_off):
    i = find_mac(name_off)
    if 1 if i >= 0 and _ri(mac_def + i * 4) else 0:
        return 1
    return 0

def def_mac_text(name_off, body_off, body_len):
    global mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap
    i = find_mac(name_off)
    if i >= 0:
        _wi(mac_body + i * 4, body_off)
        _wi(mac_blen + i * 4, body_len)
        _wi(mac_def + i * 4, 1)
        return
    if n_mac >= mac_cap:
        mac_cap = mac_cap * 2
        mac_name = grow_i32(mac_name, n_mac, mac_cap)
        mac_body = grow_i32(mac_body, n_mac, mac_cap)
        mac_blen = grow_i32(mac_blen, n_mac, mac_cap)
        mac_def = grow_i32(mac_def, n_mac, mac_cap)
        mac_busy = grow_i32(mac_busy, n_mac, mac_cap)
    mid = intern_existing(name_off)
    _wi(id_mac + mid * 4, n_mac)
    _wi(mac_name + n_mac * 4, _ri(id_off + mid * 4))
    _wi(mac_body + n_mac * 4, body_off)
    _wi(mac_blen + n_mac * 4, body_len)
    _wi(mac_def + n_mac * 4, 1)
    _wi(mac_busy + n_mac * 4, 0)
    n_mac += 1

def def_mac_cstr(name, body):
    ns = pool_len
    i = 0
    while _rb(name + i) != 0:
        pool_push(_rb(name + i) & 255)
        i += 1
    pool_push(0)
    bs = pool_len
    bl = 0
    while _rb(body + bl) != 0:
        pool_push(_rb(body + bl) & 255)
        bl += 1
    pool_push(0)
    def_mac_text(ns, bs, bl)

def undef_mac(name_off):
    i = find_mac(name_off)
    if i >= 0:
        _wi(mac_def + i * 4, 0)

def pp_skip_hspace():
    global src_pos
    while 1 if src_pos < src_len and (1 if _ri(src + src_pos * 4) == 32 or _ri(src + src_pos * 4) == 9 else 0) else 0:
        src_pos += 1

def pp_skip_line():
    global src_pos, src_line
    while 1 if src_pos < src_len and _ri(src + src_pos * 4) != 10 else 0:
        src_pos += 1
    if src_pos < src_len:
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src_pos
    start = pool_len
    while 1 if src_pos < src_len and (1 if is_alpha(_ri(src + src_pos * 4)) or is_digit(_ri(src + src_pos * 4)) else 0) else 0:
        pool_push(_ri(src + src_pos * 4))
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
        c = _ri(src + src_pos * 4)
        if 1 if c == 32 or c == 9 else 0:
            src_pos += 1
            continue
        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 10 else 0:
            src_pos += 2
            src_line += 1
            continue
        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 13 else 0) and _ri(src + (src_pos + 2) * 4) == 10 else 0:
            src_pos += 3
            src_line += 1
            continue
        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if _ri(src + src_pos * 4) == 42 and _ri(src + (src_pos + 1) * 4) == 47 else 0) else 1) else 0:
                if _ri(src + src_pos * 4) == 10:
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
    c = _ri(src + src_pos * 4)
    if 1 if c == 10 or c == 13 else 0:
        return 1
    if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 47 else 0:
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
    c = _ri(src + src_pos * 4)
    if c == 40:
        src_pos += 1
        v = pp_e_tern()
        if pp_err:
            return 0
        pp_skip_hws()
        if 1 if pp_at_eol() or _ri(src + src_pos * 4) != 41 else 0:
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
        if _ri(src + src_pos * 4) == 92:
            src_pos += 1
            if pp_at_eol():
                pp_fail(_str(b"unterminated escape in character literal"))
                return 0
            _L1_v = parse_esc()
        else:
            _L1_v = _ri(src + src_pos * 4)
            src_pos += 1
        if 1 if src_pos >= src_len or _ri(src + src_pos * 4) != 39 else 0:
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
        if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if _ri(src + (src_pos + 1) * 4) == 120 or _ri(src + (src_pos + 1) * 4) == 88 else 0) else 0:
            is_hex_lit = 1
            src_pos += 2
            if 1 if src_pos >= src_len or (0 if is_hex(_ri(src + src_pos * 4)) else 1) else 0:
                pp_fail(_str(b"invalid hex literal in preprocessor expression"))
                return 0
            while 1 if src_pos < src_len and is_hex(_ri(src + src_pos * 4)) else 0:
                d = hex_val(_ri(src + src_pos * 4))
                _L2_v = _i32(_u32(_L2_v) << 4 | _u32(d))
                src_pos += 1
            if _u32(_L2_v) >= 0x80000000:
                hi_bit = 1
        elif c == 48:
            is_hex_lit = 1
            while 1 if (1 if src_pos < src_len and _ri(src + src_pos * 4) >= 48 else 0) and _ri(src + src_pos * 4) <= 55 else 0:
                _L3_d = _ri(src + src_pos * 4) - 48
                _L2_v = _i32(_u32(_L2_v) << 3 | _u32(_L3_d))
                src_pos += 1
            if 1 if src_pos < src_len and (1 if _ri(src + src_pos * 4) == 56 or _ri(src + src_pos * 4) == 57 else 0) else 0:
                pp_fail(_str(b"invalid octal literal in preprocessor expression"))
                return 0
            if _u32(_L2_v) >= 0x80000000:
                hi_bit = 1
        else:
            while 1 if src_pos < src_len and is_digit(_ri(src + src_pos * 4)) else 0:
                _L4_d = _ri(src + src_pos * 4) - 48
                _L2_v = _i32(_u32(_L2_v) * 10 + _u32(_L4_d))
                src_pos += 1
        u_cnt = 0
        l_cnt = 0
        while 1 if src_pos < src_len and (1 if (1 if (1 if _ri(src + src_pos * 4) == 117 or _ri(src + src_pos * 4) == 85 else 0) or _ri(src + src_pos * 4) == 108 else 0) or _ri(src + src_pos * 4) == 76 else 0) else 0:
            if 1 if _ri(src + src_pos * 4) == 117 or _ri(src + src_pos * 4) == 85 else 0:
                u_cnt += 1
            else:
                l_cnt += 1
            src_pos += 1
        if 1 if u_cnt > 1 or l_cnt >= 2 else 0:
            pp_fail(_str(b"unsupported integer literal suffix in preprocessor expression"))
            return 0
        if 1 if src_pos < src_len and (1 if (1 if is_alpha(_ri(src + src_pos * 4)) or is_digit(_ri(src + src_pos * 4)) else 0) or _ri(src + src_pos * 4) == 46 else 0) else 0:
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
            if 1 if (0 if pp_at_eol() else 1) and _ri(src + src_pos * 4) == 40 else 0:
                has_p = 1
                src_pos += 1
                pp_skip_hws()
            if 1 if pp_at_eol() or (0 if is_alpha(_ri(src + src_pos * 4)) else 1) else 0:
                pp_fail(_str(b"expected macro name after 'defined'"))
                return 0
            mid = pp_read_ident()
            res = is_mac_def(mid)
            pool_len = spl
            if has_p:
                pp_skip_hws()
                if 1 if pp_at_eol() or _ri(src + src_pos * 4) != 41 else 0:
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
    c = _ri(src + src_pos * 4)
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
        c = _ri(src + src_pos * 4)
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
        c = _ri(src + src_pos * 4)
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
        c = _ri(src + src_pos * 4)
        c2 = _ri(src + (src_pos + 1) * 4) if src_pos + 1 < src_len else 0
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
        c = _ri(src + src_pos * 4)
        c2 = _ri(src + (src_pos + 1) * 4) if src_pos + 1 < src_len else 0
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
        c = _ri(src + src_pos * 4)
        c2 = _ri(src + (src_pos + 1) * 4) if src_pos + 1 < src_len else 0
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
        c = _ri(src + src_pos * 4)
        c2 = _ri(src + (src_pos + 1) * 4) if src_pos + 1 < src_len else 0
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
        if _ri(src + src_pos * 4) == 94:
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
        c = _ri(src + src_pos * 4)
        c2 = _ri(src + (src_pos + 1) * 4) if src_pos + 1 < src_len else 0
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
        c = _ri(src + src_pos * 4)
        c2 = _ri(src + (src_pos + 1) * 4) if src_pos + 1 < src_len else 0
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
        c = _ri(src + src_pos * 4)
        c2 = _ri(src + (src_pos + 1) * 4) if src_pos + 1 < src_len else 0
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
    if 1 if (0 if pp_at_eol() else 1) and _ri(src + src_pos * 4) == 63 else 0:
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
        if 1 if pp_at_eol() or _ri(src + src_pos * 4) != 58 else 0:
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
    _wi(if_exp_buf + ((if_exp_len := if_exp_len + 1) - 1) * 4, ch)

def pp_expand_buf(is_pool, buf, start, end):
    global pool_len
    i = start
    while i < end:
        c = _ri(pool + i * 4) if is_pool else _ri(buf + i * 4)
        if 1 if c == 39 or c == 34 else 0:
            q = c
            if_exp_push(c)
            i += 1
            while i < end:
                ch = _ri(pool + i * 4) if is_pool else _ri(buf + i * 4)
                i += 1
                if_exp_push(ch)
                if 1 if ch == 92 and i < end else 0:
                    ch2 = _ri(pool + i * 4) if is_pool else _ri(buf + i * 4)
                    i += 1
                    if_exp_push(ch2)
                elif ch == q:
                    break
            continue
        if is_alpha(c):
            spl = pool_len
            v_is = i
            while i < end:
                _L1_ch = _ri(pool + i * 4) if is_pool else _ri(buf + i * 4)
                if 1 if (0 if is_alpha(_L1_ch) else 1) and (0 if is_digit(_L1_ch) else 1) else 0:
                    break
                pool_push(_L1_ch)
                i += 1
            pool_push(0)
            if pool_eq_lit(spl, 100, 101, 102, 105, 110, 101, 100, 0):
                pool_len = spl
                k = v_is
                while k < i:
                    if_exp_push(_ri(pool + k * 4) if is_pool else _ri(buf + k * 4))
                    k += 1
                while i < end:
                    _L2_ch = _ri(pool + i * 4) if is_pool else _ri(buf + i * 4)
                    if 1 if _L2_ch != 32 and _L2_ch != 9 else 0:
                        break
                    if_exp_push(_L2_ch)
                    i += 1
                if 1 if i < end and (_ri(pool + i * 4) if is_pool else _ri(buf + i * 4)) == 40 else 0:
                    if_exp_push(40)
                    i += 1
                    while i < end:
                        _L3_ch = _ri(pool + i * 4) if is_pool else _ri(buf + i * 4)
                        if 1 if _L3_ch != 32 and _L3_ch != 9 else 0:
                            break
                        if_exp_push(_L3_ch)
                        i += 1
                while i < end:
                    _L4_ch = _ri(pool + i * 4) if is_pool else _ri(buf + i * 4)
                    if 1 if (0 if is_alpha(_L4_ch) else 1) and (0 if is_digit(_L4_ch) else 1) else 0:
                        break
                    if_exp_push(_L4_ch)
                    i += 1
                continue
            midx = find_mac(spl)
            pool_len = spl
            if 1 if (1 if midx >= 0 and _ri(mac_def + midx * 4) else 0) and (0 if _ri(mac_busy + midx * 4) else 1) else 0:
                _wi(mac_busy + midx * 4, 1)
                if if_exp_len > 0:
                    if_exp_push(32)
                pp_expand_buf(1, buf, _ri(mac_body + midx * 4), _ri(mac_body + midx * 4) + _ri(mac_blen + midx * 4))
                if_exp_push(32)
                _wi(mac_busy + midx * 4, 0)
            else:
                _L5_k = v_is
                while _L5_k < i:
                    if_exp_push(_ri(pool + _L5_k * 4) if is_pool else _ri(buf + _L5_k * 4))
                    _L5_k += 1
            continue
        if_exp_push(c)
        i += 1

def pp_eval_if():
    global src, src_pos, src_len, src_line, pp_allow_undef, pp_err, pp_report_err, pp_eval_live, pp_uns, cur_in_pool, if_exp_buf, if_exp_len, if_exp_cap
    rcap = 4096
    if_raw = _malloc(rcap * 4, 1745)
    rlen = 0
    pp_err = 0
    pp_report_err = 1
    pp_skip_hws()
    while 1 if (0 if pp_err else 1) and (0 if pp_at_eol() else 1) else 0:
        c = _ri(src + src_pos * 4)
        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 10 else 0:
            src_pos += 2
            src_line += 1
            continue
        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 13 else 0) and _ri(src + (src_pos + 2) * 4) == 10 else 0:
            src_pos += 3
            src_line += 1
            continue
        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if _ri(src + src_pos * 4) == 42 and _ri(src + (src_pos + 1) * 4) == 47 else 0) else 1) else 0:
                if _ri(src + src_pos * 4) == 10:
                    src_line += 1
                src_pos += 1
            if src_pos + 1 < src_len:
                src_pos += 2
                if rlen >= rcap:
                    rcap = rcap * 2
                    if_raw = grow_i32(if_raw, rlen, rcap)
                _wi(if_raw + ((rlen := rlen + 1) - 1) * 4, 32)
            else:
                src_pos = src_len
                pp_fail(_str(b"unterminated comment in #if"))
            continue
        if 1 if c == 39 or c == 34 else 0:
            q = c
            if rlen >= rcap:
                rcap = rcap * 2
                if_raw = grow_i32(if_raw, rlen, rcap)
            _wi(if_raw + ((rlen := rlen + 1) - 1) * 4, c)
            src_pos += 1
            while 1 if (1 if src_pos < src_len and _ri(src + src_pos * 4) != 10 else 0) and _ri(src + src_pos * 4) != 13 else 0:
                ch = _ri(src + ((src_pos := src_pos + 1) - 1) * 4)
                if rlen >= rcap:
                    rcap = rcap * 2
                    if_raw = grow_i32(if_raw, rlen, rcap)
                _wi(if_raw + ((rlen := rlen + 1) - 1) * 4, ch)
                if 1 if (1 if ch == 92 and src_pos < src_len else 0) and _ri(src + src_pos * 4) != 10 else 0:
                    if rlen >= rcap:
                        rcap = rcap * 2
                        if_raw = grow_i32(if_raw, rlen, rcap)
                    _wi(if_raw + ((rlen := rlen + 1) - 1) * 4, _ri(src + ((src_pos := src_pos + 1) - 1) * 4))
                elif ch == q:
                    break
            continue
        if rlen >= rcap:
            rcap = rcap * 2
            if_raw = grow_i32(if_raw, rlen, rcap)
        _wi(if_raw + ((rlen := rlen + 1) - 1) * 4, c)
        src_pos += 1
    if_exp_cap = 16384
    if_exp_buf = _malloc(if_exp_cap * 4, 1796)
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
    if_exp_buf = 0
    return v != 0

def pool_eq_cstr(a, b):
    i = 0
    while _rb(b + i) != 0:
        if _ri(pool + (a + i) * 4) != _rb(b + i) & 255:
            return 0
        i += 1
    return 1 if _ri(pool + (a + i) * 4) == 0 else 0

def add_td_cstr(nm, bt):
    noff = pool_len
    i = 0
    while _rb(nm + i) != 0:
        pool_push(_rb(nm + i) & 255)
        i += 1
    pool_push(0)
    add_td(_ri(id_off + intern_existing(noff) * 4), bt, 0)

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
    add_td_cstr(_str(b"intptr_t"), 1064)
    add_td_cstr(_str(b"uintptr_t"), 2064)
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
    def_mac_cstr(_str(b"INTPTR_MIN"), _str(b"(-9223372036854775807wb-1wb)"))
    def_mac_cstr(_str(b"INTPTR_MAX"), _str(b"9223372036854775807wb"))
    def_mac_cstr(_str(b"UINTPTR_MAX"), _str(b"18446744073709551615uwb"))
    def_mac_cstr(_str(b"SIZE_MAX"), _str(b"18446744073709551615uwb"))

def def_pri_one(conv, suf, lenmod):
    noff = pool_len
    pool_push(80)
    pool_push(82)
    pool_push(73)
    pool_push(conv)
    i = 0
    while _rb(suf + i) != 0:
        pool_push(_rb(suf + i) & 255)
        i += 1
    pool_push(0)
    boff = pool_len
    pool_push(34)
    i = 0
    while _rb(lenmod + i) != 0:
        pool_push(_rb(lenmod + i) & 255)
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
    while _rb(convs + ci) != 0:
        c = _rb(convs + ci) & 255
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
        def_pri_one(c, _str(b"PTR"), _str(b"ll"))
        ci += 1

def handle_pp():
    global src, src_pos, src_len, src_line, pool_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, pp_sp, pp_err, pp_report_err, in_hdr_mod, cur_file, err_count
    src_pos += 1
    pp_skip_hspace()
    dir = pp_read_ident()
    cur_act = 1 if pp_sp == 0 or _ri(pp_active + (pp_sp - 1) * 4) else 0
    if pool_eq_lit(dir, 105, 102, 100, 101, 102, 0, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        a = 1 if (1 if cur_act and is_mac_def(id) else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        _wi(pp_active + pp_sp * 4, a)
        _wi(pp_taken + pp_sp * 4, a)
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 110, 100, 101, 102, 0, 0):
        pp_skip_hspace()
        _L1_id = pp_read_ident()
        _L2_a = 1 if (1 if cur_act and (0 if is_mac_def(_L1_id) else 1) else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        _wi(pp_active + pp_sp * 4, _L2_a)
        _wi(pp_taken + pp_sp * 4, _L2_a)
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
        _wi(pp_active + pp_sp * 4, _L3_a)
        _wi(pp_taken + pp_sp * 4, _L3_a)
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 105, 102, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = _ri(pp_active + (pp_sp - 2) * 4) if pp_sp > 1 else 1
            if 1 if parent and (0 if _ri(pp_taken + (pp_sp - 1) * 4) else 1) else 0:
                _L4_cond = pp_eval_if()
                _wi(pp_active + (pp_sp - 1) * 4, 1 if _L4_cond else 0)
                if _L4_cond:
                    _wi(pp_taken + (pp_sp - 1) * 4, 1)
            else:
                _wi(pp_active + (pp_sp - 1) * 4, 0)
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if pp_sp > 0:
            _L5_parent = _ri(pp_active + (pp_sp - 2) * 4) if pp_sp > 1 else 1
            _wi(pp_active + (pp_sp - 1) * 4, 1 if (1 if _L5_parent and (0 if _ri(pp_taken + (pp_sp - 1) * 4) else 1) else 0) else 0)
            _wi(pp_taken + (pp_sp - 1) * 4, 1)
    elif pool_eq_lit(dir, 101, 110, 100, 105, 102, 0, 0, 0):
        if pp_sp > 0:
            pp_sp -= 1
    elif pool_eq_lit(dir, 100, 101, 102, 105, 110, 101, 0, 0):
        if cur_act:
            pp_skip_hspace()
            if 1 if pp_at_eol() or (0 if is_alpha(_ri(src + src_pos * 4)) else 1) else 0:
                err_loc()
                _fprintf(stderr, "expected macro name after '#define'\n")
                err_count += 1
            else:
                _L6_id = pp_read_ident()
                if 1 if src_pos < src_len and _ri(src + src_pos * 4) == 40 else 0:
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
                        c = _ri(src + src_pos * 4)
                        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 10 else 0:
                            src_pos += 2
                            src_line += 1
                            continue
                        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 13 else 0) and _ri(src + (src_pos + 2) * 4) == 10 else 0:
                            src_pos += 3
                            src_line += 1
                            continue
                        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _ri(src + (src_pos + 1) * 4) == 42 else 0:
                            src_pos += 2
                            while 1 if src_pos + 1 < src_len and (0 if (1 if _ri(src + src_pos * 4) == 42 and _ri(src + (src_pos + 1) * 4) == 47 else 0) else 1) else 0:
                                if _ri(src + src_pos * 4) == 10:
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
                            while 1 if (1 if src_pos < src_len and _ri(src + src_pos * 4) != 10 else 0) and _ri(src + src_pos * 4) != 13 else 0:
                                ch = _ri(src + ((src_pos := src_pos + 1) - 1) * 4)
                                pool_push(ch)
                                if 1 if (1 if ch == 92 and src_pos < src_len else 0) and _ri(src + src_pos * 4) != 10 else 0:
                                    pool_push(_ri(src + ((src_pos := src_pos + 1) - 1) * 4))
                                elif ch == q:
                                    break
                            continue
                        pool_push(c)
                        src_pos += 1
                    while 1 if pool_len > bs and (1 if _ri(pool + (pool_len - 1) * 4) == 32 or _ri(pool + (pool_len - 1) * 4) == 9 else 0) else 0:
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
            if 1 if src_pos < src_len and _ri(src + src_pos * 4) == 34 else 0:
                src_pos += 1
                fname = _malloc(256, 2086)
                fl = 0
                while 1 if (1 if src_pos < src_len and _ri(src + src_pos * 4) != 34 else 0) and fl < 250 else 0:
                    _wB(fname + fl, _ri(src + src_pos * 4) & 255)
                    fl += 1
                    src_pos += 1
                _wB(fname + fl, 0)
                inc_line = src_line
                if 1 if src_pos < src_len and _ri(src + src_pos * 4) == 34 else 0:
                    src_pos += 1
                pp_skip_line()
                base = 0
                k = 0
                while k < fl:
                    if 1 if _rB(fname + k) == 47 or _rB(fname + k) == 92 else 0:
                        base = k + 1
                    k += 1
                mod_off = pool_len
                k = base
                while 1 if k < fl and _rB(fname + k) != 46 else 0:
                    pool_push(_rB(fname + k))
                    k += 1
                pool_push(0)
                hfile_off = pool_len
                k = 0
                while k < fl:
                    pool_push(_rB(fname + k))
                    k += 1
                pool_push(0)
                fp = 0
                pbuf = _malloc(512, 2123)
                last_sl = -1
                k = 0
                while _ri(pool + (cur_file + k) * 4) != 0:
                    if 1 if _ri(pool + (cur_file + k) * 4) == 47 or _ri(pool + (cur_file + k) * 4) == 92 else 0:
                        last_sl = k
                    k += 1
                if 1 if last_sl >= 0 and _rB(fname + 0) != 47 else 0:
                    pl = 0
                    k = 0
                    while 1 if k <= last_sl and pl < 250 else 0:
                        _wB(pbuf + ((pl := pl + 1) - 1), _ri(pool + (cur_file + k) * 4) & 255)
                        k += 1
                    k = 0
                    while 1 if k < fl and pl < 500 else 0:
                        _wB(pbuf + ((pl := pl + 1) - 1), _rB(fname + ((k := k + 1) - 1)))
                    _wB(pbuf + pl, 0)
                    fp = ___fopen_r(pbuf)
                if fp == 0:
                    fp = ___fopen_r(fname)
                ii = 0
                while 1 if fp == 0 and ii < n_inc else 0:
                    _L8_pl = 0
                    d = _ri(inc_dirs + ii * 4)
                    while 1 if _ri(pool + d * 4) != 0 and _L8_pl < 250 else 0:
                        _wB(pbuf + ((_L8_pl := _L8_pl + 1) - 1), _ri(pool + ((d := d + 1) - 1) * 4) & 255)
                    if 1 if _L8_pl > 0 and _rB(pbuf + (_L8_pl - 1)) != 47 else 0:
                        _wB(pbuf + ((_L8_pl := _L8_pl + 1) - 1), 47)
                    k = 0
                    while 1 if k < fl and _L8_pl < 500 else 0:
                        _wB(pbuf + ((_L8_pl := _L8_pl + 1) - 1), _rB(fname + ((k := k + 1) - 1)))
                    _wB(pbuf + _L8_pl, 0)
                    fp = ___fopen_r(pbuf)
                    ii += 1
                _free(pbuf, 2154)
                _free(fname, 2155)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _malloc(hcap * 4, 2164)
                hlen = 0
                while 1:
                    _L9_ch = ___fgetc(fp)
                    if _L9_ch < 0:
                        break
                    if hlen >= hcap:
                        hcap = hcap * 2
                        hbuf = grow_i32(hbuf, hlen, hcap)
                    _wi(hbuf + hlen * 4, _L9_ch)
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
                _free(hbuf, 2190)
                return
            elif 1 if src_pos < src_len and _ri(src + src_pos * 4) == 60 else 0:
                src_pos += 1
                hstart = pool_len
                while 1 if (1 if src_pos < src_len and _ri(src + src_pos * 4) != 62 else 0) and _ri(src + src_pos * 4) != 10 else 0:
                    pool_push(_ri(src + src_pos * 4))
                    src_pos += 1
                pool_push(0)
                if 1 if src_pos < src_len and _ri(src + src_pos * 4) == 62 else 0:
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
    if pool_eq_lit(a, 114, 101, 97, 108, 108, 111, 99, 0):
        return 1
    if pool_eq_lit(a, 102, 114, 101, 101, 0, 0, 0, 0):
        return 1
    return 0

def is_bitwidth(a):
    if 1 if _ri(pool + a * 4) != 95 or _ri(pool + (a + 1) * 4) != 95 else 0:
        return 0
    if 1 if (1 if _ri(pool + (a + 2) * 4) != 98 or _ri(pool + (a + 3) * 4) != 105 else 0) or _ri(pool + (a + 4) * 4) != 116 else 0:
        return 0
    if 1 if (1 if _ri(pool + (a + 5) * 4) != 119 or _ri(pool + (a + 6) * 4) != 105 else 0) or _ri(pool + (a + 7) * 4) != 100 else 0:
        return 0
    if 1 if (1 if _ri(pool + (a + 8) * 4) != 116 or _ri(pool + (a + 9) * 4) != 104 else 0) or _ri(pool + (a + 10) * 4) != 0 else 0:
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
    tok = _ri(ft_tok + idx * 4)
    src_line = _ri(ft_line + idx * 4)
    if tok == 2:
        off = _ri(ft_id + idx * 4)
        str_len = _ri(ft_num + idx * 4)
        while str_cap < str_len:
            str_cap = str_cap * 2
            str_buf = grow_i32(str_buf, 0, str_cap)
        k = 0
        while k < str_len:
            _wi(str_buf + k * 4, _ri(ft_sbuf + (off + k) * 4))
            k += 1
        tok_num = 0
        tok_id = 0
        tok_is_uns = 0
        tok_num_str = -1
    else:
        tok_num = _ri(ft_num + idx * 4)
        tok_id = _ri(ft_id + idx * 4)
        tok_is_uns = _ri(ft_uns + idx * 4)
        tok_num_str = _ri(ft_nstr + idx * 4)

def inl_load(idx):
    global src_line, tok, tok_num, tok_id, tok_is_uns, tok_num_str
    tok = _ri(inl_tok + idx * 4)
    tok_num = _ri(inl_num + idx * 4)
    tok_id = _ri(inl_id + idx * 4)
    tok_is_uns = _ri(inl_uns + idx * 4)
    tok_num_str = _ri(inl_nstr + idx * 4)
    src_line = _ri(inl_line + idx * 4)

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
        return _ri(inl_pos_st + (inl_sp - 1) * 4)
    return ft_pos

def cur_tok_end():
    if inl_sp > 0:
        return _ri(inl_end_st + (inl_sp - 1) * 4)
    return n_ft

def tok_at(p):
    if inl_sp > 0:
        return _ri(inl_tok + p * 4)
    return _ri(ft_tok + p * 4)

def tok_restore(pos):
    if inl_sp > 0:
        _wi(inl_pos_st + (inl_sp - 1) * 4, pos)
        inl_load(pos - 1)
    else:
        ft_restore(pos)

def is_assign_op(t):
    return 1 if (1 if (1 if t == 61 or (1 if t >= 30 and t <= 36 else 0) else 0) or (1 if t >= 141 and t <= 143 else 0) else 0) else 0

def next_tok():
    global src_pos, src_len, src_line, pool, pool_len, pool_cap, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, cur_in_pool, cur_mac, in_sp, ft_pos, err_count
    if inl_sp > 0:
        ip = _ri(inl_pos_st + (inl_sp - 1) * 4)
        if ip < _ri(inl_end_st + (inl_sp - 1) * 4):
            inl_load(ip)
            _wi(inl_pos_st + (inl_sp - 1) * 4, ip + 1)
        else:
            tok = 59
        return
    if ft_mode:
        if ft_pos < n_ft:
            fi = ((ft_pos := ft_pos + 1) - 1)
            tok = _ri(ft_tok + fi * 4)
            src_line = _ri(ft_line + fi * 4)
            if tok != 2:
                tok_num = _ri(ft_num + fi * 4)
                tok_id = _ri(ft_id + fi * 4)
                tok_is_uns = _ri(ft_uns + fi * 4)
                tok_num_str = _ri(ft_nstr + fi * 4)
                return
            ft_load(fi)
        else:
            tok = 0
        return
    while 1:
        while 1:
            while src_pos < src_len:
                wc = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
                if _ri(ch_cls + (wc & 255) * 4) != 1:
                    break
                if 1 if wc == 10 and in_sp == 0 else 0:
                    src_line += 1
                src_pos += 1
            if src_pos >= src_len:
                if in_sp > 0:
                    _wi(mac_busy + cur_mac * 4, 0)
                    in_sp -= 1
                    cur_in_pool = _ri(in_is_pool + in_sp * 4)
                    src_pos = _ri(in_pos + in_sp * 4)
                    src_len = _ri(in_end + in_sp * 4)
                    cur_mac = _ri(in_mac + in_sp * 4)
                    continue
                tok = 0
                return
            if 1 if in_sp == 0 and _ri(src + src_pos * 4) == 35 else 0:
                handle_pp()
                continue
            if 1 if (1 if in_sp == 0 and pp_sp > 0 else 0) and (0 if _ri(pp_active + (pp_sp - 1) * 4) else 1) else 0:
                pp_skip_line()
                continue
            if 1 if (1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 47 and src_pos + 1 < src_len else 0) and ((_ia0 := src_pos + 1), _ri(pool + _ia0 * 4) if cur_in_pool else _ri(src + _ia0 * 4))[-1] == 47 else 0:
                while 1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) != 10 else 0:
                    src_pos += 1
                continue
            if 1 if (1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 47 and src_pos + 1 < src_len else 0) and ((_ia1 := src_pos + 1), _ri(pool + _ia1 * 4) if cur_in_pool else _ri(src + _ia1 * 4))[-1] == 42 else 0:
                src_pos += 2
                while 1 if src_pos + 1 < src_len and (0 if (1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 42 and ((_ia2 := src_pos + 1), _ri(pool + _ia2 * 4) if cur_in_pool else _ri(src + _ia2 * 4))[-1] == 47 else 0) else 1) else 0:
                    if 1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 10 and in_sp == 0 else 0:
                        src_line += 1
                    src_pos += 1
                if src_pos + 1 < src_len:
                    src_pos += 2
                continue
            break
        c = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
        if 1 if _ri(ch_cls + (c & 255) * 4) == 2 or (1 if (1 if c == 46 and src_pos + 1 < src_len else 0) and _ri(ch_cls + (((_ia3 := src_pos + 1), _ri(pool + _ia3 * 4) if cur_in_pool else _ri(src + _ia3 * 4))[-1] & 255) * 4) == 2 else 0) else 0:
            v = 0
            nstart = pool_len
            is_fp_lit = 0
            if c == 46:
                is_fp_lit = 1
            elif 0 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia4 := src_pos + 1), _ri(pool + _ia4 * 4) if cur_in_pool else _ri(src + _ia4 * 4))[-1] == 120 or ((_ia5 := src_pos + 1), _ri(pool + _ia5 * 4) if cur_in_pool else _ri(src + _ia5 * 4))[-1] == 88 else 0) else 0) else 1:
                sp = src_pos
                while 1 if sp < src_len and _ri(ch_cls + ((_ri(pool + sp * 4) if cur_in_pool else _ri(src + sp * 4)) & 255) * 4) == 2 else 0:
                    sp += 1
                if 1 if sp < src_len and (1 if (1 if (_ri(pool + sp * 4) if cur_in_pool else _ri(src + sp * 4)) == 46 or (_ri(pool + sp * 4) if cur_in_pool else _ri(src + sp * 4)) == 101 else 0) or (_ri(pool + sp * 4) if cur_in_pool else _ri(src + sp * 4)) == 69 else 0) else 0:
                    is_fp_lit = 1
            if is_fp_lit:
                while 1 if src_pos < src_len and _ri(ch_cls + ((_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) & 255) * 4) == 2 else 0:
                    pool_push(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                    src_pos += 1
                if 1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 46 else 0:
                    pool_push(46)
                    src_pos += 1
                    while 1 if src_pos < src_len and _ri(ch_cls + ((_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) & 255) * 4) == 2 else 0:
                        pool_push(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                        src_pos += 1
                if 1 if src_pos < src_len and (1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 101 or (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 69 else 0) else 0:
                    pool_push(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                    src_pos += 1
                    if 1 if src_pos < src_len and (1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 43 or (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 45 else 0) else 0:
                        pool_push(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                        src_pos += 1
                    while 1 if src_pos < src_len and _ri(ch_cls + ((_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) & 255) * 4) == 2 else 0:
                        pool_push(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                        src_pos += 1
                pool_push(0)
                is_f_suf = 0
                if src_pos < src_len:
                    fc = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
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
            if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia6 := src_pos + 1), _ri(pool + _ia6 * 4) if cur_in_pool else _ri(src + _ia6 * 4))[-1] == 120 or ((_ia7 := src_pos + 1), _ri(pool + _ia7 * 4) if cur_in_pool else _ri(src + _ia7 * 4))[-1] == 88 else 0) else 0:
                pool_push(48)
                pool_push(120)
                src_pos += 2
                while 1 if src_pos < src_len and is_hex(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) else 0:
                    pool_push(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                    if v < 134217728:
                        v = v * 16 + hex_val(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                    else:
                        v_v_ovf = 1
                    src_pos += 1
            elif 1 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and ((_ia8 := src_pos + 1), _ri(pool + _ia8 * 4) if cur_in_pool else _ri(src + _ia8 * 4))[-1] >= 48 else 0) and ((_ia9 := src_pos + 1), _ri(pool + _ia9 * 4) if cur_in_pool else _ri(src + _ia9 * 4))[-1] <= 55 else 0:
                pool_push(48)
                pool_push(111)
                src_pos += 1
                while 1 if (1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) >= 48 else 0) and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) <= 55 else 0:
                    pool_push(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                    if v < 268435456:
                        v = v * 8 + ((_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) - 48)
                    else:
                        v_v_ovf = 1
                    src_pos += 1
            else:
                while src_pos < src_len:
                    dc = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
                    if _ri(ch_cls + (dc & 255) * 4) != 2:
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
                sc = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
                if 1 if sc == 117 or sc == 85 else 0:
                    is_u = 1
                    src_pos += 1
                elif 1 if sc == 108 or sc == 76 else 0:
                    l_cnt += 1
                    src_pos += 1
                elif 1 if (1 if (1 if sc == 119 or sc == 87 else 0) and src_pos + 1 < src_len else 0) and (1 if ((_ia10 := src_pos + 1), _ri(pool + _ia10 * 4) if cur_in_pool else _ri(src + _ia10 * 4))[-1] == 98 or ((_ia11 := src_pos + 1), _ri(pool + _ia11 * 4) if cur_in_pool else _ri(src + _ia11 * 4))[-1] == 66 else 0) else 0:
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
            if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 92:
                src_pos += 1
                _L1_v = parse_esc()
            else:
                _L1_v = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
                src_pos += 1
            if 1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 39 else 0:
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
                while 1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) != 34 else 0:
                    ch = 0
                    if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 92:
                        if 1 if src_pos + 1 < src_len and ((_ia12 := src_pos + 1), _ri(pool + _ia12 * 4) if cur_in_pool else _ri(src + _ia12 * 4))[-1] == 10 else 0:
                            src_pos += 2
                            if in_sp == 0:
                                src_line += 1
                            continue
                        if 1 if (1 if src_pos + 2 < src_len and ((_ia13 := src_pos + 1), _ri(pool + _ia13 * 4) if cur_in_pool else _ri(src + _ia13 * 4))[-1] == 13 else 0) and ((_ia14 := src_pos + 2), _ri(pool + _ia14 * 4) if cur_in_pool else _ri(src + _ia14 * 4))[-1] == 10 else 0:
                            src_pos += 3
                            if in_sp == 0:
                                src_line += 1
                            continue
                        src_pos += 1
                        ch = parse_esc()
                    else:
                        ch = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
                        if 1 if ch == 10 and in_sp == 0 else 0:
                            src_line += 1
                        src_pos += 1
                    str_push(ch)
                if 1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 34 else 0:
                    src_pos += 1
                while 1:
                    while src_pos < src_len:
                        _L2_wc = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
                        if _ri(ch_cls + (_L2_wc & 255) * 4) != 1:
                            break
                        if 1 if _L2_wc == 10 and in_sp == 0 else 0:
                            src_line += 1
                        src_pos += 1
                    if 1 if src_pos >= src_len and in_sp > 0 else 0:
                        _wi(mac_busy + cur_mac * 4, 0)
                        in_sp -= 1
                        cur_in_pool = _ri(in_is_pool + in_sp * 4)
                        src_pos = _ri(in_pos + in_sp * 4)
                        src_len = _ri(in_end + in_sp * 4)
                        cur_mac = _ri(in_mac + in_sp * 4)
                        continue
                    if 1 if (1 if src_pos + 1 < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 47 else 0) and ((_ia15 := src_pos + 1), _ri(pool + _ia15 * 4) if cur_in_pool else _ri(src + _ia15 * 4))[-1] == 47 else 0:
                        while 1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) != 10 else 0:
                            src_pos += 1
                        continue
                    if 1 if (1 if src_pos + 1 < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 47 else 0) and ((_ia16 := src_pos + 1), _ri(pool + _ia16 * 4) if cur_in_pool else _ri(src + _ia16 * 4))[-1] == 42 else 0:
                        src_pos += 2
                        while 1 if src_pos + 1 < src_len and (0 if (1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 42 and ((_ia17 := src_pos + 1), _ri(pool + _ia17 * 4) if cur_in_pool else _ri(src + _ia17 * 4))[-1] == 47 else 0) else 1) else 0:
                            if 1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 10 and in_sp == 0 else 0:
                                src_line += 1
                            src_pos += 1
                        if src_pos + 1 < src_len:
                            src_pos += 2
                        continue
                    break
                if 1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 34 else 0:
                    src_pos += 1
                    continue
                if 1 if (1 if src_pos < src_len and _ri(ch_cls + ((_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) & 255) * 4) == 3 else 0) and in_sp < 32 else 0:
                    sp0 = src_pos
                    st0 = pool_len
                    h0 = 0
                    while src_pos < src_len:
                        mch = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
                        if _ri(ch_cls + (mch & 255) * 4) < 2:
                            break
                        pool_push(mch)
                        h0 = h0 * 31 + mch & 4095
                        src_pos += 1
                    ml0 = pool_len - st0
                    pool_push(0)
                    ii = _ri(id_hhead + h0 * 4)
                    mfound = -1
                    while ii >= 0:
                        if 1 if (1 if _ri(id_len + ii * 4) == ml0 and _ri(pool + _ri(id_off + ii * 4) * 4) == _ri(pool + st0 * 4) else 0) and pool_eq(_ri(id_off + ii * 4), st0) else 0:
                            midx = _ri(id_mac + ii * 4)
                            if 1 if (1 if midx >= 0 and _ri(mac_def + midx * 4) else 0) and (0 if _ri(mac_busy + midx * 4) else 1) else 0:
                                bp = _ri(mac_body + midx * 4)
                                be = bp + _ri(mac_blen + midx * 4)
                                while 1 if bp < be and (1 if _ri(pool + bp * 4) == 32 or _ri(pool + bp * 4) == 9 else 0) else 0:
                                    bp += 1
                                if 1 if bp < be and _ri(pool + bp * 4) == 34 else 0:
                                    mfound = midx
                                    break
                            break
                        ii = _ri(id_hnext + ii * 4)
                    pool_len = st0
                    if mfound >= 0:
                        _wi(in_is_pool + in_sp * 4, cur_in_pool)
                        _wi(in_pos + in_sp * 4, src_pos)
                        _wi(in_end + in_sp * 4, src_len)
                        _wi(in_mac + in_sp * 4, cur_mac)
                        in_sp += 1
                        _wi(mac_busy + mfound * 4, 1)
                        cur_in_pool = 1
                        src_pos = _ri(mac_body + mfound * 4)
                        src_len = src_pos + _ri(mac_blen + mfound * 4)
                        cur_mac = mfound
                        while 1 if src_pos < src_len and (1 if _ri(pool + src_pos * 4) == 32 or _ri(pool + src_pos * 4) == 9 else 0) else 0:
                            src_pos += 1
                        src_pos += 1
                        continue
                    src_pos = sp0
                break
            tok = 2
            return
        if _ri(ch_cls + (c & 255) * 4) == 3:
            start = pool_len
            h = 0
            while src_pos < src_len:
                _L3_ch = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
                if _ri(ch_cls + (_L3_ch & 255) * 4) < 2:
                    break
                if pool_len >= pool_cap:
                    pool_cap = pool_cap * 2
                    pool = grow_i32(pool, pool_len, pool_cap)
                _wi(pool + ((pool_len := pool_len + 1) - 1) * 4, _L3_ch)
                h = h * 31 + _L3_ch & 4095
                src_pos += 1
            ilen = pool_len - start
            if 1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 34 else 0:
                if 1 if (1 if ilen == 1 and (1 if (1 if c == 85 or c == 117 else 0) or c == 76 else 0) else 0) or (1 if (1 if ilen == 2 and c == 117 else 0) and _ri(pool + (start + 1) * 4) == 56 else 0) else 0:
                    pool_len = start
                    err_loc()
                    _fprintf(stderr, "wide/UTF string literal prefix is not supported\n")
                    err_count += 1
                    src_pos += 1
                    while 1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) != 34 else 0:
                        if 1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 92 and src_pos + 1 < src_len else 0:
                            src_pos += 2
                        else:
                            if 1 if (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) == 10 and in_sp == 0 else 0:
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
            _wi(pool + ((pool_len := pool_len + 1) - 1) * 4, 0)
            id = intern_id(start, h, ilen)
            ioff = _ri(id_off + id * 4)
            _L4_midx = _ri(id_mac + id * 4)
            if 1 if (1 if _L4_midx >= 0 and _ri(mac_def + _L4_midx * 4) else 0) and (0 if _ri(mac_busy + _L4_midx * 4) else 1) else 0:
                if in_sp >= 32:
                    err_loc()
                    _fprintf(stderr, "macro expansion nesting too deep\n")
                    err_count += 1
                    tok = 0
                    return
                _wi(in_is_pool + in_sp * 4, cur_in_pool)
                _wi(in_pos + in_sp * 4, src_pos)
                _wi(in_end + in_sp * 4, src_len)
                _wi(in_mac + in_sp * 4, cur_mac)
                in_sp += 1
                _wi(mac_busy + _L4_midx * 4, 1)
                cur_in_pool = 1
                src_pos = _ri(mac_body + _L4_midx * 4)
                src_len = _ri(mac_body + _L4_midx * 4) + _ri(mac_blen + _L4_midx * 4)
                cur_mac = _L4_midx
                continue
            tok_id = ioff
            tok = _ri(id_tok + id * 4)
            return
        c2 = 0
        if src_pos + 1 < src_len:
            c2 = ((_ia18 := src_pos + 1), _ri(pool + _ia18 * 4) if cur_in_pool else _ri(src + _ia18 * 4))[-1]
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
            c3 = ((_ia19 := src_pos + 2), _ri(pool + _ia19 * 4) if cur_in_pool else _ri(src + _ia19 * 4))[-1]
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
        if _ri(td_name + i * 4) == name_off:
            return -1 if _ri(td_bt + i * 4) < 0 else i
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
    _wi(td_name + n_td * 4, name_off)
    _wi(td_bt + n_td * 4, bt)
    _wi(td_ptr + n_td * 4, ptr)
    _wi(td_dim + n_td * 4, 0)
    _wi(td_pta + n_td * 4, 0)
    n_td += 1

def dim_new(len, next_id):
    global dim_len, dim_stride, dim_next, n_dim, dim_cap
    if n_dim >= dim_cap:
        dim_cap = dim_cap * 2
        dim_len = grow_i32(dim_len, n_dim, dim_cap)
        dim_stride = grow_i32(dim_stride, n_dim, dim_cap)
        dim_next = grow_i32(dim_next, n_dim, dim_cap)
    id = ((n_dim := n_dim + 1) - 1)
    _wi(dim_len + id * 4, len)
    _wi(dim_stride + id * 4, _ri(dim_len + next_id * 4) * _ri(dim_stride + next_id * 4) if next_id > 0 else 1)
    _wi(dim_next + id * 4, next_id)
    return id

def dim_total(d):
    if d <= 0:
        return 1
    return _ri(dim_len + d * 4) * _ri(dim_stride + d * 4)

def dim_build(dims, start_i, nd):
    d = 0
    i = nd - 1
    while i >= start_i:
        d = dim_new(_ri(dims + i * 4), d)
        i -= 1
    return d

def ptr_elem_stride(d, pta):
    if d <= 0:
        return 1
    if pta != 0:
        return dim_total(d)
    return _ri(dim_stride + d * 4)

def e_mul_stride(idx_e, idx_prec, stride):
    if stride <= 1:
        ecopy_p(idx_e, idx_prec, 11)
    else:
        ecopy_p(idx_e, idx_prec, 12)
        e_s4(32, 42, 32, 0)
        e_int(stride)

def o_mul_stride(idx_e, idx_prec, stride):
    if stride <= 1:
        if idx_prec < 11:
            o_ch(40)
            print_ebuf(idx_e)
            o_ch(41)
        else:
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
    _wi(iv_buf + ((iv_len := iv_len + 1) - 1) * 4, v)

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

def ptr_bt(p):
    return 0 if p == 0 else p & 4095

def ptr_depth(p):
    return 0 if p == 0 else (p >> 12) + 1

def ptr_add_star(p, bt):
    return bt if p == 0 else p + 4096

def ptr_deref(p):
    return p - 4096 if p >= 4096 else 0

def ptr_elem_bytes(p, dim, pta):
    esz = 8 if ptr_depth(p) > 1 else 1 if ptr_bt(p) == 7 else bt_size(ptr_bt(p))
    if dim > 0:
        st = ptr_elem_stride(dim, pta)
        return st * esz
    return esz

def bt_rw_ch(pk, bt):
    if pk >= 4096:
        return 113
    eb = pk & 4095 if pk != 0 else bt
    if eb == 2:
        return 98
    if eb == 3:
        return 66
    if eb == 4:
        return 104
    if eb == 5:
        return 72
    if eb == 6:
        return 73
    if eb == 8:
        return 102
    if eb == 9:
        return 70
    if eb >= 1000:
        n = bt_bits(eb)
        u = bt_is_uns(eb)
        if n <= 8:
            return 66 if u else 98
        if n <= 16:
            return 72 if u else 104
        if n <= 32:
            return 73 if u else 105
        return 81 if u else 113
    return 105

def e_addr_add(base_e, base_prec, idx_e, idx_prec, step):
    if idx_e < 0:
        ecopy(base_e)
        return
    ecopy_p(base_e, base_prec, 10)
    e_s4(32, 43, 32, 0)
    e_mul_stride(idx_e, idx_prec, step)

def o_addr_add(base_e, base_prec, idx_e, idx_prec, step):
    if idx_e < 0:
        print_ebuf(base_e)
        return
    if base_prec < 10:
        o_ch(40)
        print_ebuf(base_e)
        o_ch(41)
    else:
        print_ebuf(base_e)
    o_str(_str(b" + "))
    o_mul_stride(idx_e, idx_prec, step)

def e_rd_addr(addr_e, pk, bt):
    ch = bt_rw_ch(pk, bt)
    ech(95)
    ech(114)
    ech(ch)
    ech(40)
    ecopy(addr_e)
    ech(41)

def e_wr_addr(addr_e, val_e, pk, bt):
    ch = bt_rw_ch(pk, bt)
    ech(95)
    ech(119)
    ech(ch)
    ech(40)
    ecopy(addr_e)
    ech(44)
    ech(32)
    ecopy(val_e)
    ech(41)

def f32_intern(lit_off):
    global f32_lit_off, n_f32_lit, f32_lit_cap
    i = 0
    while i < n_f32_lit:
        if pool_eq(_ri(f32_lit_off + i * 4), lit_off):
            return i
        i += 1
    if n_f32_lit >= f32_lit_cap:
        f32_lit_cap = f32_lit_cap * 2
        f32_lit_off = grow_i32(f32_lit_off, n_f32_lit, f32_lit_cap)
    idx = ((n_f32_lit := n_f32_lit + 1) - 1)
    _wi(f32_lit_off + idx * 4, lit_off)
    return idx

def f32_intern_cstr(s):
    global pool_len
    start = pool_len
    i = 0
    while _rb(s + i) != 0:
        pool_push(_rb(s + i) & 255)
        i += 1
    pool_push(0)
    idx = f32_intern(start)
    if _ri(f32_lit_off + idx * 4) != start:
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

def e_mem_inc(arr_off, idx_off, idx_prec, pk, is_inc, is_pre):
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    dpk = ptr_deref(pk)
    ch = bt_rw_ch(pk, 1)
    step_e = ptr_elem_bytes(pk, 0, 0)
    addr_e = arr_off
    if idx_off >= 0:
        addr_e = epos
        e_addr_add(arr_off, 100, idx_off, idx_prec, step_e)
        eend()
    if dpk != 0:
        pstep = ptr_elem_bytes(dpk, 0, 0)
        s = epos
        if is_pre:
            e_s6(95, 109, 112, 114, 101, 40)
        else:
            e_s6(95, 109, 105, 110, 99, 40)
        ech(95)
        ech(114)
        ech(ch)
        ech(44)
        ech(32)
        ech(95)
        ech(119)
        ech(ch)
        ech(44)
        ech(32)
        ecopy(addr_e)
        ech(44)
        ech(32)
        if 0 if is_inc else 1:
            ech(45)
        e_int(pstep)
        ech(41)
        eend()
        expr_is_ptr = dpk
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
        return s
    ebt = ptr_bt(pk)
    if 1 if ebt == 0 or ebt == 7 else 0:
        ebt = 1
    if bt_is_fp(ebt):
        _L1_s = epos
        if is_pre:
            e_s6(95, 109, 112, 114, 101, 40)
        else:
            e_s6(95, 109, 105, 110, 99, 40)
        ech(95)
        ech(114)
        ech(ch)
        ech(44)
        ech(32)
        ech(95)
        ech(119)
        ech(ch)
        ech(44)
        ech(32)
        ecopy(addr_e)
        ech(44)
        ech(32)
        if 0 if is_inc else 1:
            ech(45)
        e_s4(49, 46, 48, 0)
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
        return _L1_s
    eu = bt_is_uns(ebt)
    en = bt_bits(ebt)
    s = epos
    if 1 if opt_trap and (0 if eu else 1) else 0:
        if is_pre:
            e_s6(95, 109, 112, 114, 101, 95)
        else:
            e_s6(95, 109, 105, 110, 99, 95)
        ech(116)
        ech(40)
        ech(95)
        ech(114)
        ech(ch)
        ech(44)
        ech(32)
        ech(95)
        ech(119)
        ech(ch)
        ech(44)
        ech(32)
        ecopy(addr_e)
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
            e_s6(95, 109, 112, 114, 101, 95)
        else:
            e_s6(95, 109, 105, 110, 99, 95)
        ech(117)
        ech(40)
        ech(95)
        ech(114)
        ech(ch)
        ech(44)
        ech(32)
        ech(95)
        ech(119)
        ech(ch)
        ech(44)
        ech(32)
        ecopy(addr_e)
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
            e_s6(95, 109, 112, 114, 101, 95)
        else:
            e_s6(95, 109, 105, 110, 99, 95)
        ech(115)
        ech(40)
        ech(95)
        ech(114)
        ech(ch)
        ech(44)
        ech(32)
        ech(95)
        ech(119)
        ech(ch)
        ech(44)
        ech(32)
        ecopy(addr_e)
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
            e_s6(95, 109, 112, 114, 101, 40)
        else:
            e_s6(95, 109, 105, 110, 99, 40)
        ech(95)
        ech(114)
        ech(ch)
        ech(44)
        ech(32)
        ech(95)
        ech(119)
        ech(ch)
        ech(44)
        ech(32)
        ecopy(addr_e)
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

def e_mem_aug(arr_off, arr_var, idx_off, idx_prec, pk, op, rhs, rbt, rprec):
    global inl_uid, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
    dpk = ptr_deref(pk)
    ch = bt_rw_ch(pk, 1)
    step_e = ptr_elem_bytes(pk, 0, 0)
    addr_e = arr_off
    bind_a = 0
    if idx_off >= 0:
        addr_e = epos
        e_addr_add(arr_off, 100, idx_off, idx_prec, step_e)
        eend()
        bind_a = 1
    elif 0 if arr_var else 1:
        bind_a = 1
    uid = ((inl_uid := inl_uid + 1) - 1)
    a_ref = addr_e
    if bind_a:
        a_ref = epos
        ech(95)
        ech(97)
        e_int(uid)
        eend()
    old_e = epos
    ech(95)
    ech(114)
    ech(ch)
    ech(40)
    ecopy(a_ref)
    ech(41)
    eend()
    if dpk != 0:
        pstep = ptr_elem_bytes(dpk, 0, 0)
        val_e = epos
        ecopy(old_e)
        if op == 30:
            e_s4(32, 43, 32, 0)
        else:
            e_s4(32, 45, 32, 0)
        e_mul_stride(rhs, rprec, pstep)
        eend()
        s = epos
        if bind_a:
            ech(40)
            ech(40)
            ecopy(a_ref)
            e_s4(32, 58, 61, 32)
            ecopy(addr_e)
            e_s4(41, 44, 32, 0)
        ech(95)
        ech(119)
        ech(ch)
        ech(40)
        ecopy(a_ref)
        ech(44)
        ech(32)
        ecopy(val_e)
        ech(41)
        if bind_a:
            e_s6(41, 91, 45, 49, 93, 0)
        eend()
        expr_is_ptr = dpk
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
        return s
    ebt = ptr_bt(pk)
    if 1 if ebt == 0 or ebt == 7 else 0:
        ebt = 1
    eu = bt_is_uns(ebt)
    en = bt_bits(ebt)
    ubt = bt_uac(ebt, rbt)
    do_t = 1 if (1 if opt_trap and (0 if eu else 1) else 0) else 0
    if bt_is_fp(ubt):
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
        _L1_val_e = e_conv_to(raw_e, raw_prec, ubt, 0, 0, 0, 0, ebt)
        _L2_s = epos
        if bind_a:
            ech(40)
            ech(40)
            ecopy(a_ref)
            e_s4(32, 58, 61, 32)
            ecopy(addr_e)
            e_s4(41, 44, 32, 0)
        ech(95)
        ech(119)
        ech(ch)
        ech(40)
        ecopy(a_ref)
        ech(44)
        ech(32)
        ecopy(_L1_val_e)
        ech(41)
        if bind_a:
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
        return _L2_s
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
    if bind_a:
        ech(40)
        ech(40)
        ecopy(a_ref)
        e_s4(32, 58, 61, 32)
        ecopy(addr_e)
        e_s4(41, 44, 32, 0)
    ech(95)
    ech(119)
    ech(ch)
    ech(40)
    ecopy(a_ref)
    ech(44)
    ech(32)
    ecopy(val_e)
    ech(41)
    if bind_a:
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
            td_res_bt = _ri(td_bt + tdi * 4)
            last_td_ptr = _ri(td_ptr + tdi * 4)
            last_td_dim = _ri(td_dim + tdi * 4)
            last_td_pta = _ri(td_pta + tdi * 4)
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
        if _ri(loc_name + i * 4) == name_off:
            return i
        i -= 1
    return -1

def find_glb(name_off):
    i = _ri(glb_hhead + id_bucket(name_off) * 4)
    while i >= 0:
        if _ri(glb_name + i * 4) == name_off:
            return i
        i = _ri(glb_hnext + i * 4)
    return -1

def is_seen_loc(name_off):
    i = 0
    while i < n_seen_loc:
        if _ri(seen_loc + i * 4) == name_off:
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
    _wi(seen_loc + ((n_seen_loc := n_seen_loc + 1) - 1) * 4, name_off)

def make_renamed_ident(name_off):
    global loc_uid
    _stk = []
    try:
        loc_uid += 1
        start = pool_len
        pool_push(95)
        pool_push(76)
        u = loc_uid
        digs = _salloc(48, _stk)
        nd = 0
        while u > 0:
            _wi(digs + ((nd := nd + 1) - 1) * 4, 48 + _cmod(u, 10))
            u = _cdiv(u, 10)
        while nd > 0:
            nd -= 1
            pool_push(_ri(digs + nd * 4))
        pool_push(95)
        k = 0
        while _ri(pool + (name_off + k) * 4) != 0:
            ch = _ri(pool + (name_off + k) * 4)
            pool_push(ch)
            k += 1
        pool_push(0)
        return start
    finally:
        _sfree(_stk)

def make_static_ident(name_off):
    global stat_loc_uid
    _stk = []
    try:
        stat_loc_uid += 1
        start = pool_len
        pool_push(95)
        pool_push(83)
        u = stat_loc_uid
        digs = _salloc(48, _stk)
        nd = 0
        while u > 0:
            _wi(digs + ((nd := nd + 1) - 1) * 4, 48 + _cmod(u, 10))
            u = _cdiv(u, 10)
        while nd > 0:
            nd -= 1
            pool_push(_ri(digs + nd * 4))
        pool_push(95)
        k = 0
        while _ri(pool + (name_off + k) * 4) != 0:
            ch = _ri(pool + (name_off + k) * 4)
            pool_push(ch)
            k += 1
        pool_push(0)
        return start
    finally:
        _sfree(_stk)

def sl_ch(c):
    global sl_buf, sl_len, sl_cap
    if sl_len >= sl_cap:
        sl_cap = sl_cap * 2
        sl_buf = grow_u8(sl_buf, sl_len, sl_cap)
    _wB(sl_buf + ((sl_len := sl_len + 1) - 1), c & 255)

def sl_str(st):
    i = 0
    while _rb(st + i) != 0:
        sl_ch(_rb(st + i) & 255)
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
        d = _salloc(48, _stk)
        nd = 0
        while v > 0:
            _wi(d + ((nd := nd + 1) - 1) * 4, 48 + _cmod(v, 10))
            v = _cdiv(v, 10)
        while nd > 0:
            nd -= 1
            sl_ch(_ri(d + nd * 4))
    finally:
        _sfree(_stk)

def sl_pool(off):
    i = 0
    while _ri(pool + (off + i) * 4) != 0:
        sl_ch(_ri(pool + (off + i) * 4))
        i += 1

def sl_ebuf(off):
    i = 0
    while _ri(ebuf + (off + i) * 4) != 0:
        sl_ch(_ri(ebuf + (off + i) * 4))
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
    _wi(loc_name + n_loc * 4, name_off)
    _wi(loc_ptr + n_loc * 4, is_ptr)
    _wi(loc_bt + n_loc * 4, bt)
    _wi(loc_arr + n_loc * 4, arr_n)
    _wi(loc_parr + n_loc * 4, 0)
    _wi(loc_dim + n_loc * 4, 0)
    _wi(loc_pta + n_loc * 4, 0)
    _wi(loc_esc + n_loc * 4, is_esc)
    _wi(loc_py + n_loc * 4, py_off)
    if 1 if is_ptr == 0 and bt_has_safe_rng(bt) else 0:
        _wi(loc_has_rng + n_loc * 4, 1)
        _wi(loc_rlo + n_loc * 4, bt_rng_lo(bt))
        _wi(loc_rhi + n_loc * 4, bt_rng_hi(bt))
    else:
        _wi(loc_has_rng + n_loc * 4, 0)
        _wi(loc_rlo + n_loc * 4, 0)
        _wi(loc_rhi + n_loc * 4, 0)
    n_loc += 1
    if find_td(name_off) >= 0:
        add_td(name_off, -1, 0)

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    add_loc_ex(name_off, is_ptr, bt, arr_n, is_esc, 0)

def is_esc_name(name_off):
    i = 0
    while i < n_esc:
        if _ri(esc_name + i * 4) == name_off:
            return 1
        i += 1
    return 0

def is_gesc_name(name_off):
    i = 0
    while i < n_gesc:
        if _ri(gesc_name + i * 4) == name_off:
            return 1
        i += 1
    return 0

def prescan_addr_of():
    global pool_len, gesc_name, n_gesc, gesc_cap
    p = 0
    prev_c = 0
    while p < src_len:
        c = _ri(src + p * 4) & 255
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _ri(src + (p + 1) * 4) & 255 == 47 else 0:
            p = p + 2
            while 1 if p < src_len and _ri(src + p * 4) & 255 != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _ri(src + (p + 1) * 4) & 255 == 42 else 0:
            p = p + 2
            while 1 if p + 1 < src_len and (0 if (1 if _ri(src + p * 4) & 255 == 42 and _ri(src + (p + 1) * 4) & 255 == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p = p + 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and _ri(src + p * 4) & 255 != q else 0:
                if 1 if _ri(src + p * 4) & 255 == 92 and p + 1 < src_len else 0:
                    p = p + 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            prev_c = q
            continue
        if c == 38:
            nc = _ri(src + (p + 1) * 4) & 255 if p + 1 < src_len else 0
            is_un = 1 if (1 if (1 if (1 if (1 if nc != 38 and nc != 61 else 0) and (0 if is_alpha(prev_c) else 1) else 0) and (0 if is_digit(prev_c) else 1) else 0) and prev_c != 41 else 0) and prev_c != 93 else 0
            if is_un:
                _L1_q = p + 1
                while 1 if _L1_q < src_len and (1 if (1 if (1 if _ri(src + _L1_q * 4) & 255 == 32 or _ri(src + _L1_q * 4) & 255 == 9 else 0) or _ri(src + _L1_q * 4) & 255 == 10 else 0) or _ri(src + _L1_q * 4) & 255 == 13 else 0) else 0:
                    _L1_q += 1
                if 1 if _L1_q < src_len and is_alpha(_ri(src + _L1_q * 4) & 255) else 0:
                    start = pool_len
                    h = 0
                    ilen = 0
                    while 1 if _L1_q < src_len and (1 if is_alpha(_ri(src + _L1_q * 4) & 255) or is_digit(_ri(src + _L1_q * 4) & 255) else 0) else 0:
                        ch = _ri(src + _L1_q * 4) & 255
                        pool_push(ch)
                        h = h * 31 + ch & 4095
                        ilen += 1
                        _L1_q += 1
                    pool_push(0)
                    r = _L1_q
                    while 1 if r < src_len and (1 if _ri(src + r * 4) & 255 == 32 or _ri(src + r * 4) & 255 == 9 else 0) else 0:
                        r += 1
                    if 1 if r >= src_len or _ri(src + r * 4) & 255 != 91 else 0:
                        idx_v = intern_id(start, h, ilen)
                        id_off_v = _ri(id_off + idx_v * 4)
                        if 0 if is_gesc_name(id_off_v) else 1:
                            if n_gesc >= gesc_cap:
                                gesc_cap = gesc_cap * 2
                                gesc_name = grow_i32(gesc_name, n_gesc, gesc_cap)
                            _wi(gesc_name + ((n_gesc := n_gesc + 1) - 1) * 4, id_off_v)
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
            return _ri(loc_esc + idx * 4)
    g = find_glb(name_off)
    if g >= 0:
        return _ri(glb_esc + g * 4)
    return 0

def get_sym_bt(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ri(loc_bt + idx * 4)
    idx = find_glb(name_off)
    if idx >= 0:
        return _ri(glb_bt + idx * 4)
    idx = find_ext(name_off)
    if idx >= 0:
        return _ri(ext_bt + idx * 4)
    return 1

def get_sym_arr(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return _ri(loc_arr + idx * 4)
    idx = find_glb(name_off)
    if idx >= 0:
        return _ri(glb_arr + idx * 4)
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
        _wi(ft_tok + n_ft * 4, tok)
        _wi(ft_line + n_ft * 4, src_line)
        if tok == 2:
            while ft_slen + str_len > ft_scap:
                ft_scap = ft_scap * 2
                ft_sbuf = grow_i32(ft_sbuf, ft_slen, ft_scap)
            _wi(ft_id + n_ft * 4, ft_slen)
            _wi(ft_num + n_ft * 4, str_len)
            _wi(ft_uns + n_ft * 4, 0)
            _wi(ft_nstr + n_ft * 4, -1)
            k = 0
            while k < str_len:
                _wi(ft_sbuf + ((ft_slen := ft_slen + 1) - 1) * 4, _ri(str_buf + ((k := k + 1) - 1) * 4))
        else:
            _wi(ft_num + n_ft * 4, tok_num)
            _wi(ft_id + n_ft * 4, tok_id)
            _wi(ft_uns + n_ft * 4, tok_is_uns)
            _wi(ft_nstr + n_ft * 4, tok_num_str)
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
        _wi(glb_written + gi * 4, 0)
        gi += 1
    floc_cap = 256
    floc = _malloc(floc_cap * 4, 4193)
    n_floc = 0
    k = 1
    k_end = fn_end_pos
    prev_t = 123
    in_decl_stmt = 0
    in_decl_init = 0
    paren_d = 0
    saw_static = 0
    while k < k_end:
        t = _ri(ft_tok + k * 4)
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
        if t == 42:
            prev_t = t
            k += 1
            continue
        if t == 91:
            if 1 if (1 if (1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and (0 if saw_static else 1) else 0) and paren_d == 0 else 0) and prev_t != 41 else 0:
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
            if 1 if (1 if t == 139 and k < k_end else 0) and _ri(ft_tok + k * 4) == 40 else 0:
                pd = 1
                k += 1
                while 1 if k < k_end and pd > 0 else 0:
                    if _ri(ft_tok + k * 4) == 40:
                        pd += 1
                    elif _ri(ft_tok + k * 4) == 41:
                        pd -= 1
                    k += 1
            continue
        if t == 38:
            is_u = 0 if (1 if (1 if (1 if prev_t == 3 or prev_t == 1 else 0) or prev_t == 41 else 0) or prev_t == 93 else 0) else 1
            if 1 if (1 if is_u and k + 1 < k_end else 0) and _ri(ft_tok + (k + 1) * 4) == 3 else 0:
                id_s = _ri(ft_id + (k + 1) * 4)
                if 1 if k + 2 >= k_end or _ri(ft_tok + (k + 2) * 4) != 91 else 0:
                    if 0 if is_esc_name(id_s) else 1:
                        if n_esc >= esc_cap:
                            esc_cap = esc_cap * 2
                            esc_name = grow_i32(esc_name, n_esc, esc_cap)
                        _wi(esc_name + ((n_esc := n_esc + 1) - 1) * 4, id_s)
                        fn_has_stack = 1
                prev_t = 3
                k += 2
                continue
            prev_t = 38
            k += 1
            continue
        if t == 3:
            _L1_id_s = _ri(ft_id + k * 4)
            if 1 if (1 if (1 if (0 if in_decl_stmt else 1) and paren_d == 0 else 0) and (1 if (1 if prev_t == 123 or prev_t == 59 else 0) or prev_t == 125 else 0) else 0) and find_td(_L1_id_s) >= 0 else 0:
                in_decl_stmt = 1
                in_decl_init = 0
                prev_t = 3
                k += 1
                continue
            if 1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and (1 if paren_d == 0 or (1 if paren_d == 1 and prev_t == 42 else 0) else 0) else 0:
                if 1 if (1 if paren_d == 1 or k + 1 >= k_end else 0) or (1 if _ri(ft_tok + (k + 1) * 4) != 41 and _ri(ft_tok + (k + 1) * 4) != 40 else 0) else 0:
                    if n_floc >= floc_cap:
                        floc_cap = floc_cap * 2
                        floc = grow_i32(floc, n_floc, floc_cap)
                    _wi(floc + ((n_floc := n_floc + 1) - 1) * 4, _L1_id_s)
            else:
                gidx = find_glb(_L1_id_s)
                if 1 if gidx >= 0 and _ri(glb_arr + gidx * 4) == 0 else 0:
                    is_fl = 0
                    fi = 0
                    while fi < n_floc:
                        if _ri(floc + fi * 4) == _L1_id_s:
                            is_fl = 1
                            break
                        fi += 1
                    if 0 if is_fl else 1:
                        wr = 1 if (1 if prev_t == 28 or prev_t == 29 else 0) else 0
                        if 1 if (0 if wr else 1) and k + 1 < k_end else 0:
                            nt = _ri(ft_tok + (k + 1) * 4)
                            if 1 if (1 if nt == 61 or (1 if nt >= 28 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                                wr = 1
                        if wr:
                            _wi(glb_written + gidx * 4, 1)
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    _free(floc, 4329)

def is_nn_loc(name_off):
    i = 0
    while i < n_nn_loc:
        if _ri(nn_loc_name + i * 4) == name_off:
            return 1
        i += 1
    return 0

def is_nonneg_atom_tok(q, p_end):
    np = 0
    while 1 if q < p_end and _ri(ft_tok + q * 4) == 40 else 0:
        np += 1
        q += 1
    if 1 if (1 if q >= p_end or _ri(ft_tok + q * 4) != 1 else 0) or _ri(ft_num + q * 4) < 0 else 0:
        return 0
    q += 1
    while np > 0:
        if 1 if q >= p_end or _ri(ft_tok + q * 4) != 41 else 0:
            return 0
        q += 1
        np -= 1
    if 1 if q < p_end and (1 if (1 if _ri(ft_tok + q * 4) == 59 or _ri(ft_tok + q * 4) == 44 else 0) or _ri(ft_tok + q * 4) == 41 else 0) else 0:
        return 1
    return 0

def is_nonneg_rhs_tok(q, p_end, vname):
    if is_nonneg_atom_tok(q, p_end):
        return 1
    if 1 if (1 if q < p_end and _ri(ft_tok + q * 4) == 3 else 0) and _ri(ft_id + q * 4) == vname else 0:
        if 1 if q + 1 < p_end and _ri(ft_tok + (q + 1) * 4) == 43 else 0:
            return is_nonneg_atom_tok(q + 2, p_end)
    return 0

def is_ssa_loc(name_off):
    i = 0
    while i < n_ssa_loc:
        if _ri(ssa_loc_name + i * 4) == name_off:
            return 1
        i += 1
    return 0

def scan_fn_nonneg_ssa(pnames, nparams):
    global ssa_loc_name, n_ssa_loc, ssa_loc_cap, nn_loc_name, n_nn_loc, nn_loc_cap
    n_nn_loc = 0
    n_ssa_loc = 0
    cap = 128
    nm = _malloc(cap * 4, 4382)
    hnext = _malloc(cap * 4, 4383)
    nn_seen = _malloc(cap * 4, 4384)
    cok = _malloc(cap * 4, 4385)
    ssa_seen = _malloc(cap * 4, 4386)
    wcnt = _malloc(cap * 4, 4387)
    wpos = _malloc(cap * 4, 4388)
    wstmt = _malloc(cap * 4, 4389)
    fpos = _malloc(cap * 4, 4390)
    bad = _malloc(cap * 4, 4391)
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
        t = _ri(ft_tok + k * 4)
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
                if 1 if (1 if k + 1 < k_end and _ri(ft_tok + (k + 1) * 4) != 41 else 0) and _ri(ft_tok + (k + 1) * 4) != 42 else 0:
                    in_int_decl = 1
                in_ssa_decl = 1
            else:
                in_int_decl = 0
                if t != 11:
                    in_ssa_decl = 1
            prev_t = t
            k += 1
            if 1 if (1 if t == 139 and k < k_end else 0) and _ri(ft_tok + k * 4) == 40 else 0:
                pd = 1
                k += 1
                while 1 if k < k_end and pd > 0 else 0:
                    if _ri(ft_tok + k * 4) == 40:
                        pd += 1
                    elif _ri(ft_tok + k * 4) == 41:
                        pd -= 1
                    k += 1
            continue
        if t == 3:
            id = _ri(ft_id + k * 4)
            hb = id_bucket(id) & 255
            ci = _ri(hhead + hb * 4)
            while ci >= 0:
                if _ri(nm + ci * 4) == id:
                    break
                ci = _ri(hnext + ci * 4)
            is_p = 0
            if 1 if in_int_decl or in_ssa_decl else 0:
                pi = 0
                while pi < nparams:
                    if _ri(pnames + pi * 4) == id:
                        is_p = 1
                        break
                    pi += 1
            nt = _ri(ft_tok + (k + 1) * 4) if k + 1 < k_end else 0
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
                        _wi(nm + ci * 4, id)
                        _wi(hnext + ci * 4, _ri(hhead + hb * 4))
                        _wi(hhead + hb * 4, ci)
                        _wi(nn_seen + ci * 4, 1)
                        _wi(cok + ci * 4, ok_init)
                        _wi(ssa_seen + ci * 4, 0)
                        _wi(wcnt + ci * 4, 0)
                        _wi(wpos + ci * 4, -1)
                        _wi(wstmt + ci * 4, -1)
                        _wi(fpos + ci * 4, -1)
                        _wi(bad + ci * 4, 0)
                    elif 0 if _ri(nn_seen + ci * 4) else 1:
                        _wi(nn_seen + ci * 4, 1)
                        _wi(cok + ci * 4, ok_init)
                    else:
                        if 0 if ok_init else 1:
                            _wi(cok + ci * 4, 0)
                else:
                    if 1 if ci >= 0 and _ri(nn_seen + ci * 4) else 0:
                        _wi(cok + ci * 4, 0)
                if nt == 61:
                    in_int_decl = 0
            elif 1 if (1 if ci >= 0 and _ri(nn_seen + ci * 4) else 0) and _ri(cok + ci * 4) else 0:
                if prev_t == 29:
                    _wi(cok + ci * 4, 0)
                elif nt == 29:
                    _wi(cok + ci * 4, 0)
                elif nt == 28:
                    pass
                elif nt == 30:
                    if 0 if is_nonneg_atom_tok(k + 2, k_end) else 1:
                        _wi(cok + ci * 4, 0)
                elif nt == 61:
                    if 0 if is_nonneg_rhs_tok(k + 2, k_end, id) else 1:
                        _wi(cok + ci * 4, 0)
                elif 1 if (1 if nt >= 31 and nt <= 36 else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                    _wi(cok + ci * 4, 0)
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
                    _wi(nm + ci * 4, id)
                    _wi(hnext + ci * 4, _ri(hhead + hb * 4))
                    _wi(hhead + hb * 4, ci)
                    _wi(nn_seen + ci * 4, 0)
                    _wi(cok + ci * 4, 0)
                    _wi(ssa_seen + ci * 4, 1)
                    _wi(wcnt + ci * 4, 0)
                    _wi(wpos + ci * 4, -1)
                    _wi(wstmt + ci * 4, -1)
                    _wi(fpos + ci * 4, -1)
                    _wi(bad + ci * 4, 0)
                elif 0 if _ri(ssa_seen + ci * 4) else 1:
                    _wi(ssa_seen + ci * 4, 1)
                else:
                    _wi(bad + ci * 4, 1)
                if nt == 61:
                    _minc(_ri, _wi, wcnt + ci * 4, 1)
                    _wi(wpos + ci * 4, k)
                    _wi(wstmt + ci * 4, stmt_id)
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
            elif 1 if ci >= 0 and _ri(ssa_seen + ci * 4) else 0:
                if 1 if prev_t == 28 or prev_t == 29 else 0:
                    _wi(bad + ci * 4, 1)
                elif nt == 61:
                    _minc(_ri, _wi, wcnt + ci * 4, 1)
                    if _ri(wcnt + ci * 4) == 1:
                        _wi(wpos + ci * 4, k)
                        _wi(wstmt + ci * 4, stmt_id)
                    else:
                        _wi(bad + ci * 4, 1)
                elif 1 if (1 if (1 if nt == 28 or nt == 29 else 0) or (1 if nt >= 30 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                    _wi(bad + ci * 4, 1)
                else:
                    if _ri(fpos + ci * 4) < 0:
                        _wi(fpos + ci * 4, k)
                    if 1 if (1 if _ri(wpos + ci * 4) >= 0 and k > _ri(wpos + ci * 4) else 0) and _ri(wstmt + ci * 4) == stmt_id else 0:
                        _wi(bad + ci * 4, 1)
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    i = 0
    while i < nc:
        if 1 if (1 if _ri(nn_seen + i * 4) and _ri(cok + i * 4) else 0) and (0 if is_esc_name(_ri(nm + i * 4)) else 1) else 0:
            if n_nn_loc >= nn_loc_cap:
                nn_loc_cap = nn_loc_cap * 2
                nn_loc_name = grow_i32(nn_loc_name, n_nn_loc, nn_loc_cap)
            _wi(nn_loc_name + ((n_nn_loc := n_nn_loc + 1) - 1) * 4, _ri(nm + i * 4))
        if 1 if (1 if (1 if _ri(ssa_seen + i * 4) and (0 if _ri(bad + i * 4) else 1) else 0) and _ri(wcnt + i * 4) == 1 else 0) and (1 if _ri(fpos + i * 4) < 0 or _ri(fpos + i * 4) > _ri(wpos + i * 4) else 0) else 0:
            if n_ssa_loc >= ssa_loc_cap:
                ssa_loc_cap = ssa_loc_cap * 2
                ssa_loc_name = grow_i32(ssa_loc_name, n_ssa_loc, ssa_loc_cap)
            _wi(ssa_loc_name + ((n_ssa_loc := n_ssa_loc + 1) - 1) * 4, _ri(nm + i * 4))
        i += 1
    i = 0
    while i < nc:
        _wi(hhead + (id_bucket(_ri(nm + i * 4)) & 255) * 4, -1)
        i += 1
    _free(nm, 4594)
    _free(hnext, 4594)
    _free(nn_seen, 4594)
    _free(cok, 4594)
    _free(ssa_seen, 4595)
    _free(wcnt, 4595)
    _free(wpos, 4595)
    _free(wstmt, 4595)
    _free(fpos, 4595)
    _free(bad, 4595)

def find_fn(name_off):
    i = _ri(fn_hhead + id_bucket(name_off) * 4)
    r = -1
    while i >= 0:
        if _ri(fn_name + i * 4) == name_off:
            r = i
        i = _ri(fn_hnext + i * 4)
    return r

def reg_fn(name_off, ret_kind, ret_bt, def_kind, is_stat, dline):
    global fn_hnext, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, n_fn, fn_cap, err_count, fn_out_s, fn_out_e, fn_live
    i = find_fn(name_off)
    if i >= 0:
        _wi(fn_ret + i * 4, ret_kind)
        _wi(fn_ret_bt + i * 4, ret_bt)
        if def_kind == 1:
            if _ri(fn_def + i * 4) == 1:
                err_str(cur_file)
                _fprintf(stderr, ":%d: error: redefinition of '", dline)
                err_str(name_off)
                _fprintf(stderr, "'\n")
                err_str(_ri(fn_file + i * 4))
                _fprintf(stderr, ":%d: note: previous definition is here\n", _ri(fn_line + i * 4))
                err_count += 1
            else:
                _wi(fn_def + i * 4, 1)
                _wi(fn_file + i * 4, cur_file)
                _wi(fn_line + i * 4, dline)
                _wi(fn_stat + i * 4, is_stat)
        elif 1 if def_kind == 2 and _ri(fn_def + i * 4) == 0 else 0:
            _wi(fn_def + i * 4, 2)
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
                _wi(fn_out_s + ci * 4, -1)
                _wi(fn_out_e + ci * 4, -1)
                _wi(fn_live + ci * 4, 0)
                ci += 1
    _wi(fn_name + n_fn * 4, name_off)
    fh = id_bucket(name_off)
    _wi(fn_hnext + n_fn * 4, _ri(fn_hhead + fh * 4))
    _wi(fn_hhead + fh * 4, n_fn)
    _wi(fn_ret + n_fn * 4, ret_kind)
    _wi(fn_ret_bt + n_fn * 4, ret_bt)
    _wi(fn_def + n_fn * 4, def_kind)
    _wi(fn_file + n_fn * 4, cur_file)
    _wi(fn_line + n_fn * 4, dline)
    _wi(fn_stat + n_fn * 4, is_stat)
    _wi(fn_called + n_fn * 4, 0)
    _wi(fn_cfile + n_fn * 4, cur_file)
    _wi(fn_cline + n_fn * 4, dline)
    _wi(fn_is_inl + n_fn * 4, 0)
    _wi(fn_inl_pos + n_fn * 4, 0)
    _wi(fn_inl_end + n_fn * 4, 0)
    _wi(fn_inl_np + n_fn * 4, 0)
    _wi(fn_inl_pbase + n_fn * 4, 0)
    _wi(fn_inl_busy + n_fn * 4, 0)
    _wi(fn_has_rng + n_fn * 4, 0)
    _wi(fn_rlo + n_fn * 4, 0)
    _wi(fn_rhi + n_fn * 4, 0)
    _wi(fn_is_empty + n_fn * 4, 0)
    n_fn += 1
    return n_fn - 1

def get_fn_ret(name_off):
    if pool_eq_lit(name_off, 109, 97, 108, 108, 111, 99, 0, 0):
        return 7
    if pool_eq_lit(name_off, 99, 97, 108, 108, 111, 99, 0, 0):
        return 7
    if pool_eq_lit(name_off, 114, 101, 97, 108, 108, 111, 99, 0):
        return 7
    if pool_eq_lit(name_off, 109, 101, 109, 99, 112, 121, 0, 0):
        return 7
    if pool_eq_lit(name_off, 109, 101, 109, 109, 111, 118, 101, 0):
        return 7
    if pool_eq_lit(name_off, 109, 101, 109, 115, 101, 116, 0, 0):
        return 7
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _ri(pool + name_off * 4) == 95 and _ri(pool + (name_off + 1) * 4) == 95 else 0) and _ri(pool + (name_off + 2) * 4) == 102 else 0) and _ri(pool + (name_off + 3) * 4) == 111 else 0) and _ri(pool + (name_off + 4) * 4) == 112 else 0) and _ri(pool + (name_off + 5) * 4) == 101 else 0) and _ri(pool + (name_off + 6) * 4) == 110 else 0) and _ri(pool + (name_off + 7) * 4) == 95 else 0) and _ri(pool + (name_off + 8) * 4) == 114 else 0) and _ri(pool + (name_off + 9) * 4) == 0 else 0:
        return 7
    i = find_fn(name_off)
    if i >= 0:
        return _ri(fn_ret + i * 4)
    return 0

def get_fn_ret_bt(name_off):
    i = find_fn(name_off)
    if i >= 0:
        return _ri(fn_ret_bt + i * 4)
    return 1

def is_sym_ptr(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ri(loc_ptr + idx * 4)
    idx = find_glb(name_off)
    if idx >= 0:
        return _ri(glb_ptr + idx * 4)
    idx = find_ext(name_off)
    if idx >= 0:
        return _ri(ext_ptr + idx * 4)
    return 0

def is_sym_parr(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ri(loc_parr + idx * 4)
    idx = find_glb(name_off)
    if idx >= 0:
        return _ri(glb_parr + idx * 4)
    return 0

def get_sym_dim(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ri(loc_dim + idx * 4)
    idx = find_glb(name_off)
    if idx >= 0:
        return _ri(glb_dim + idx * 4)
    return 0

def get_sym_pta(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ri(loc_pta + idx * 4)
    idx = find_glb(name_off)
    if idx >= 0:
        return _ri(glb_pta + idx * 4)
    return 0

def math_fn_ret(name_off):
    c = _ri(pool + name_off * 4)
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
    if pool_eq_lit(name_off, 114, 101, 97, 108, 108, 111, 99, 0):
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _ri(pool + name_off * 4) == 95 and _ri(pool + (name_off + 1) * 4) == 95 else 0) and _ri(pool + (name_off + 2) * 4) == 102 else 0) and _ri(pool + (name_off + 3) * 4) == 111 else 0) and _ri(pool + (name_off + 4) * 4) == 112 else 0) and _ri(pool + (name_off + 5) * 4) == 101 else 0) and _ri(pool + (name_off + 6) * 4) == 110 else 0) and _ri(pool + (name_off + 7) * 4) == 95 else 0) and _ri(pool + (name_off + 8) * 4) == 114 else 0) and _ri(pool + (name_off + 9) * 4) == 0 else 0:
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
            idx_prec = expr_prec
            expect(93)
            base = _L1_cur
            base_p = ip
            base_prec = iprec
            bdim = idim
            bpta = ipta
            sub = idx
            ix_prec = idx_prec
            if 1 if ip == 0 and idx_p != 0 else 0:
                base = idx
                base_p = idx_p
                base_prec = idx_prec
                bdim = idx_dim
                bpta = idx_pta
                sub = _L1_cur
                ix_prec = iprec
            if 1 if bdim > 0 and (1 if bpta != 0 or _ri(dim_next + bdim * 4) > 0 else 0) else 0:
                step = ptr_elem_bytes(base_p, bdim, bpta)
                nxt = epos
                e_addr_add(base, base_prec, sub, ix_prec, step)
                eend()
                _L1_cur = nxt
                ip = base_p
                idim = bdim if bpta else _ri(dim_next + bdim * 4)
                ipta = 0
                ibt = 1
                isz = dim_total(idim) * (8 if ptr_depth(base_p) >= 2 else bt_size(ptr_bt(base_p)))
                iprec = 10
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
                return e_mem_inc(base, sub, ix_prec, base_p, is_inc, 0)
            _L2_step = ptr_elem_bytes(base_p, 0, 0)
            addr = epos
            e_addr_add(base, base_prec, sub, ix_prec, _L2_step)
            eend()
            _L3_nxt = epos
            e_rd_addr(addr, base_p, 1)
            eend()
            _L1_cur = _L3_nxt
            iprec = 100
            ic = 0
            icv = 0
            dpk = ptr_deref(base_p)
            if dpk != 0:
                ip = dpk
                idim = 0
                ipta = 0
                ibt = 1
                isz = 8
                ihr = 0
                ilo = 0
                ihi = 0
                inn = 0
            else:
                rbt_ = base_p if (1 if base_p > 0 and base_p != 7 else 0) else 1
                ip = 0
                idim = 0
                ipta = 0
                ibt = bt_promote(rbt_)
                isz = bt_size(rbt_)
                if bt_has_safe_rng(rbt_):
                    ihr = 1
                    ilo = bt_rng_lo(rbt_)
                    ihi = bt_rng_hi(rbt_)
                else:
                    ihr = 0
                    ilo = 0
                    ihi = 0
                inn = 1 if bt_is_uns(rbt_) else 0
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
        _L4_cur = epos
        e_py_string()
        eend()
        _L5_ip = 2
        _L6_ibt = 2
        _L7_isz = str_len + 1
        _L8_iprec = 100
        _L9_inn = 0
        _L10_ihr = 0
        _L11_ilo = 0
        _L12_ihi = 0
        next_tok()
        while tok == 91:
            next_tok()
            _L13_idx = parse_expr()
            _L13_idx = e_mat_cur(_L13_idx)
            _L14_idx_prec = expr_prec
            expect(93)
            _L15_addr = epos
            e_addr_add(_L4_cur, _L8_iprec, _L13_idx, _L14_idx_prec, 1)
            eend()
            _L16_nxt = epos
            e_rd_addr(_L15_addr, _L5_ip, 2)
            eend()
            _L4_cur = _L16_nxt
            _L8_iprec = 100
            _L6_ibt = bt_promote(_L5_ip) if _L5_ip > 0 else 1
            _L7_isz = bt_size(_L5_ip) if _L5_ip > 0 else 4
            if 1 if _L5_ip > 0 and bt_has_safe_rng(_L5_ip) else 0:
                _L10_ihr = 1
                _L11_ilo = bt_rng_lo(_L5_ip)
                _L12_ihi = bt_rng_hi(_L5_ip)
            else:
                _L10_ihr = 0
                _L11_ilo = 0
                _L12_ihi = 0
            _L9_inn = 1 if (1 if _L5_ip > 0 and bt_is_uns(_L5_ip) else 0) else 0
            _L5_ip = 0
        expr_is_ptr = _L5_ip
        expr_dim = 0
        expr_pta = 0
        expr_bt = _L6_ibt
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        expr_has_rng = _L10_ihr
        expr_lo = _L11_ilo
        expr_hi = _L12_ihi
        expr_sz = _L7_isz
        expr_prec = _L8_iprec
        expr_nonneg = _L9_inn
        expr_is_var = 0
        return _L4_cur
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
                    _L17_is_inc = tok == 28
                    next_tok()
                    return e_mem_inc(p_e, -1, 100, p_bt, _L17_is_inc, 0)
            tok_restore(sp_t)
            epos = sp_e
        _L18_cur = parse_expr()
        _L19_ip = expr_is_ptr
        _L20_idim = expr_dim
        _L21_ipta = expr_pta
        _L22_ibt = expr_bt
        _L23_ic = expr_is_const
        _L24_icv = expr_cval
        _L25_ihr = expr_has_rng
        _L26_ilo = expr_lo
        _L27_ihi = expr_hi
        idir = expr_dirty
        idm = expr_dmul
        _L28_isz = expr_sz
        _L29_iprec = expr_prec
        _L30_inn = expr_nonneg
        ivar = expr_is_var
        expect(41)
        while tok == 91:
            next_tok()
            _L31_idx = parse_expr()
            _L31_idx = e_mat_cur(_L31_idx)
            _L32_idx_p = expr_is_ptr
            _L33_idx_dim = expr_dim
            _L34_idx_pta = expr_pta
            _L35_idx_prec = expr_prec
            expect(93)
            _L36_base = _L18_cur
            _L37_base_p = _L19_ip
            _L38_base_prec = _L29_iprec
            _L39_bdim = _L20_idim
            _L40_bpta = _L21_ipta
            _L41_sub = _L31_idx
            _L42_ix_prec = _L35_idx_prec
            if 1 if _L19_ip == 0 and _L32_idx_p != 0 else 0:
                _L36_base = _L31_idx
                _L37_base_p = _L32_idx_p
                _L38_base_prec = _L35_idx_prec
                _L39_bdim = _L33_idx_dim
                _L40_bpta = _L34_idx_pta
                _L41_sub = _L18_cur
                _L42_ix_prec = _L29_iprec
            if 1 if _L39_bdim > 0 and (1 if _L40_bpta != 0 or _ri(dim_next + _L39_bdim * 4) > 0 else 0) else 0:
                _L43_step = ptr_elem_bytes(_L37_base_p, _L39_bdim, _L40_bpta)
                _L44_nxt = epos
                e_addr_add(_L36_base, _L38_base_prec, _L41_sub, _L42_ix_prec, _L43_step)
                eend()
                _L18_cur = _L44_nxt
                _L19_ip = _L37_base_p
                _L20_idim = _L39_bdim if _L40_bpta else _ri(dim_next + _L39_bdim * 4)
                _L21_ipta = 0
                _L22_ibt = 1
                _L28_isz = dim_total(_L20_idim) * (8 if ptr_depth(_L37_base_p) >= 2 else bt_size(ptr_bt(_L37_base_p)))
                _L29_iprec = 10
                _L23_ic = 0
                idir = 0
                idm = 0
                _L25_ihr = 0
                _L26_ilo = 0
                _L27_ihi = 0
                _L30_inn = 0
                ivar = 0
                continue
            if 1 if tok == 28 or tok == 29 else 0:
                _L45_is_inc = tok == 28
                next_tok()
                return e_mem_inc(_L36_base, _L41_sub, _L42_ix_prec, _L37_base_p, _L45_is_inc, 0)
            _L46_step = ptr_elem_bytes(_L37_base_p, 0, 0)
            _L47_addr = epos
            e_addr_add(_L36_base, _L38_base_prec, _L41_sub, _L42_ix_prec, _L46_step)
            eend()
            _L48_nxt = epos
            e_rd_addr(_L47_addr, _L37_base_p, 1)
            eend()
            _L18_cur = _L48_nxt
            _L29_iprec = 100
            _L23_ic = 0
            idir = 0
            idm = 0
            ivar = 0
            _L49_dpk = ptr_deref(_L37_base_p)
            if _L49_dpk != 0:
                _L19_ip = _L49_dpk
                _L20_idim = 0
                _L21_ipta = 0
                _L22_ibt = 1
                _L28_isz = 8
                _L25_ihr = 0
                _L26_ilo = 0
                _L27_ihi = 0
                _L30_inn = 0
            else:
                _L50_rbt_ = _L37_base_p if (1 if _L37_base_p > 0 and _L37_base_p != 7 else 0) else 1
                _L19_ip = 0
                _L20_idim = 0
                _L21_ipta = 0
                _L22_ibt = bt_promote(_L50_rbt_)
                _L28_isz = bt_size(_L50_rbt_)
                if bt_has_safe_rng(_L50_rbt_):
                    _L25_ihr = 1
                    _L26_ilo = bt_rng_lo(_L50_rbt_)
                    _L27_ihi = bt_rng_hi(_L50_rbt_)
                else:
                    _L25_ihr = 0
                    _L26_ilo = 0
                    _L27_ihi = 0
                _L30_inn = 1 if bt_is_uns(_L50_rbt_) else 0
        expr_is_ptr = _L19_ip
        expr_dim = _L20_idim
        expr_pta = _L21_ipta
        expr_bt = _L22_ibt
        expr_is_const = _L23_ic
        expr_cval = _L24_icv
        expr_has_rng = _L25_ihr
        expr_lo = _L26_ilo
        expr_hi = _L27_ihi
        expr_dirty = idir
        expr_dmul = idm
        expr_sz = _L28_isz
        expr_prec = _L29_iprec
        expr_nonneg = _L30_inn
        expr_is_var = ivar
        return _L18_cur
    if tok == 3:
        name = tok_id
        next_tok()
        if 1 if (1 if tok == 40 and inc_stdint else 0) and (1 if _ri(pool + name * 4) == 73 or _ri(pool + name * 4) == 85 else 0) else 0:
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
                        if 1 if (1 if inl_sp == 0 and ft_pos < n_ft else 0) and (1 if _ri(ft_tok + ft_pos * 4) == 44 or _ri(ft_tok + ft_pos * 4) == 41 else 0) else 0:
                            ps = epos
                            e_py_str_body()
                            eend()
                            _wi(ca_e + (abase + nargs) * 4, ps)
                            _wi(ca_prec + (abase + nargs) * 4, 100)
                            _wi(ca_bt + (abase + nargs) * 4, 2)
                            _wi(ca_ptr + (abase + nargs) * 4, 2)
                            _wi(ca_c + (abase + nargs) * 4, 0)
                            _wi(ca_cv + (abase + nargs) * 4, 0)
                            _wi(ca_hr + (abase + nargs) * 4, 0)
                            _wi(ca_rlo + (abase + nargs) * 4, 0)
                            _wi(ca_rhi + (abase + nargs) * 4, 0)
                            _wi(ca_nn + (abase + nargs) * 4, 0)
                            _wi(ca_var + (abase + nargs) * 4, 0)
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
                    _wi(ca_e + (abase + nargs) * 4, ae_arg)
                    _wi(ca_prec + (abase + nargs) * 4, expr_prec)
                    _wi(ca_bt + (abase + nargs) * 4, expr_bt)
                    _wi(ca_ptr + (abase + nargs) * 4, expr_is_ptr)
                    _wi(ca_c + (abase + nargs) * 4, expr_is_const)
                    _wi(ca_cv + (abase + nargs) * 4, expr_cval)
                    _wi(ca_hr + (abase + nargs) * 4, expr_has_rng)
                    _wi(ca_rlo + (abase + nargs) * 4, expr_lo)
                    _wi(ca_rhi + (abase + nargs) * 4, expr_hi)
                    _wi(ca_nn + (abase + nargs) * 4, expr_nonneg)
                    _wi(ca_var + (abase + nargs) * 4, expr_is_var)
                    nargs += 1
                    if tok == 44:
                        next_tok()
                        continue
                    break
            expect(41)
            if 1 if (0 if in_sizeof else 1) and (0 if is_bitwidth(name) else 1) else 0:
                fidx = find_fn(name)
                if 1 if fidx >= 0 and (0 if _ri(fn_called + fidx * 4) else 1) else 0:
                    _wi(fn_called + fidx * 4, 1)
                    _wi(fn_cfile + fidx * 4, cur_file)
                    _wi(fn_cline + fidx * 4, call_line)
                if 1 if (1 if opt_compact and fidx >= 0 else 0) and cur_fn_idx >= 0 else 0:
                    if n_cg >= cg_cap:
                        cg_cap = cg_cap * 2
                        cg_from = grow_i32(cg_from, n_cg, cg_cap)
                        cg_to = grow_i32(cg_to, n_cg, cg_cap)
                    _wi(cg_from + n_cg * 4, cur_fn_idx)
                    _wi(cg_to + n_cg * 4, fidx)
                    n_cg += 1
                if 1 if opt_pedantic and eu_has(eu_calls, prev_calls, name) else 0:
                    warn_loc()
                    _fprintf(stderr, "unsequenced side effects: '")
                    err_str(name)
                    _fprintf(stderr, "' called twice; evaluation order is unspecified in C\n")
                if n_eu_calls < 120:
                    _wi(eu_calls + ((n_eu_calls := n_eu_calls + 1) - 1) * 4, name)
            if 1 if is_bitwidth(name) and nargs == 1 else 0:
                _L51_s = epos
                ech(40)
                ecopy_p(_ri(ca_e + (abase + 0) * 4), _ri(ca_prec + (abase + 0) * 4), 8)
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
                return _L51_s
            inl_fi = find_fn(name)
            if 1 if (1 if (1 if (1 if (1 if (1 if (0 if opt_no_inline else 1) and (0 if in_sizeof else 1) else 0) and inl_fi >= 0 else 0) and _ri(fn_is_inl + inl_fi * 4) else 0) and (0 if _ri(fn_inl_busy + inl_fi * 4) else 1) else 0) and nargs == _ri(fn_inl_np + inl_fi * 4) else 0) and inl_sp < 16 else 0:
                pbase = _ri(fn_inl_pbase + inl_fi * 4)
                ipos = _ri(fn_inl_pos + inl_fi * 4)
                iend = _ri(fn_inl_end + inl_fi * 4)
                sbase = sub_len
                bind_names = _malloc(32 * 4, 5262)
                bind_exprs = _malloc(32 * 4, 5263)
                nbind = 0
                k = 0
                while k < nargs:
                    pn = _ri(inl_pname + (pbase + k) * 4)
                    pp = _ri(inl_pptr + (pbase + k) * 4)
                    pb = _ri(inl_pbt + (pbase + k) * 4)
                    pdim_k = _ri(inl_pdim + (pbase + k) * 4)
                    ppta_k = _ri(inl_ppta + (pbase + k) * 4)
                    uses = 0
                    ti = ipos
                    while ti < iend:
                        if 1 if _ri(inl_tok + ti * 4) == 3 and pool_eq(_ri(inl_id + ti * 4), pn) else 0:
                            uses += 1
                        ti += 1
                    need_pconv = 1 if (1 if (1 if (1 if (1 if pp == 0 and pb != 1 else 0) and pb != 7 else 0) and needs_conv(_ri(ca_bt + (abase + k) * 4), pb) else 0) and (0 if (1 if _ri(ca_hr + (abase + k) * 4) and rng_fits_bt(_ri(ca_rlo + (abase + k) * 4), _ri(ca_rhi + (abase + k) * 4), pb) else 0) else 1) else 0) else 0
                    ae = _ri(ca_e + (abase + k) * 4)
                    _L52_aprec = _ri(ca_prec + (abase + k) * 4)
                    if need_pconv:
                        we = epos
                        e_wrap_bt(ae, _L52_aprec, pb)
                        eend()
                        ae = we
                        _L52_aprec = expr_prec
                    body_br = 0
                    body_impure = 0
                    ti = ipos
                    while ti < iend:
                        bt_t = _ri(inl_tok + ti * 4)
                        if 1 if (1 if bt_t == 63 or bt_t == 24 else 0) or bt_t == 25 else 0:
                            body_br = 1
                        if 1 if (1 if (1 if (1 if (1 if bt_t == 61 or bt_t == 40 else 0) or bt_t == 28 else 0) or bt_t == 29 else 0) or (1 if bt_t >= 30 and bt_t <= 35 else 0) else 0) or (1 if bt_t >= 141 and bt_t <= 143 else 0) else 0:
                            body_impure = 1
                        ti += 1
                    can_direct = 0
                    if 1 if (1 if _ri(ca_c + (abase + k) * 4) and (0 if need_pconv else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if _ri(ca_var + (abase + k) * 4) and (0 if need_pconv else 1) else 0) and (0 if body_impure else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if (0 if need_pconv else 1) and uses == 1 else 0) and nargs == 1 else 0) and (1 if _ri(ca_var + (abase + k) * 4) or (0 if body_br else 1) else 0) else 0:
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
                    _wi(sub_name + sub_len * 4, pn)
                    _wi(sub_first + sub_len * 4, -1)
                    if can_direct:
                        _wi(sub_ebuf + sub_len * 4, ae)
                        _wi(sub_prec + sub_len * 4, _L52_aprec)
                        _wi(sub_c + sub_len * 4, _ri(ca_c + (abase + k) * 4))
                        _wi(sub_cv + sub_len * 4, _ri(ca_cv + (abase + k) * 4))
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
                        _wi(sub_first + sub_len * 4, fe)
                        _wi(sub_ebuf + sub_len * 4, tname)
                        _wi(sub_prec + sub_len * 4, 100)
                        _wi(sub_c + sub_len * 4, 0)
                        _wi(sub_cv + sub_len * 4, 0)
                    else:
                        _L53_tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        _wi(bind_names + nbind * 4, _L53_tname)
                        _wi(bind_exprs + nbind * 4, ae)
                        nbind += 1
                        _wi(sub_ebuf + sub_len * 4, _L53_tname)
                        _wi(sub_prec + sub_len * 4, 100)
                        _wi(sub_c + sub_len * 4, 0)
                        _wi(sub_cv + sub_len * 4, 0)
                    _wi(sub_bt + sub_len * 4, 1 if pp else pb)
                    _wi(sub_ptr + sub_len * 4, pp)
                    _wi(sub_dim + sub_len * 4, pdim_k)
                    _wi(sub_pta + sub_len * 4, ppta_k)
                    _wi(sub_nn + sub_len * 4, 1 if (1 if pp == 0 and (1 if bt_is_uns(pb) or (1 if (0 if need_pconv else 1) and _ri(ca_nn + (abase + k) * 4) else 0) else 0) else 0) else 0)
                    if 1 if (1 if pp == 0 and (0 if need_pconv else 1) else 0) and _ri(ca_hr + (abase + k) * 4) else 0:
                        _wi(sub_hr + sub_len * 4, 1)
                        _wi(sub_rlo + sub_len * 4, _ri(ca_rlo + (abase + k) * 4))
                        _wi(sub_rhi + sub_len * 4, _ri(ca_rhi + (abase + k) * 4))
                    elif 1 if pp == 0 and bt_has_safe_rng(pb) else 0:
                        _wi(sub_hr + sub_len * 4, 1)
                        _wi(sub_rlo + sub_len * 4, bt_rng_lo(pb))
                        _wi(sub_rhi + sub_len * 4, bt_rng_hi(pb))
                    else:
                        _wi(sub_hr + sub_len * 4, 0)
                        _wi(sub_rlo + sub_len * 4, 0)
                        _wi(sub_rhi + sub_len * 4, 0)
                    sub_len += 1
                    k += 1
                sv_tok = tok
                sv_num = tok_num
                sv_id = tok_id
                sv_uns = tok_is_uns
                sv_nstr = tok_num_str
                _L54_sv_line = src_line
                _wi(fn_inl_busy + inl_fi * 4, 1)
                _wi(inl_pos_st + inl_sp * 4, ipos)
                _wi(inl_end_st + inl_sp * 4, iend)
                _wi(inl_sbase_st + inl_sp * 4, sbase)
                _wi(inl_np_st + inl_sp * 4, nargs)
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
                _wi(fn_inl_busy + inl_fi * 4, 0)
                sub_len = sbase
                tok = sv_tok
                tok_num = sv_num
                tok_id = sv_id
                tok_is_uns = sv_uns
                tok_num_str = sv_nstr
                src_line = _L54_sv_line
                rptr = _ri(fn_ret + inl_fi * 4)
                rbt = 1 if rptr else _ri(fn_ret_bt + inl_fi * 4)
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
                        ecopy(_ri(bind_names + bi * 4))
                        e_s4(32, 58, 61, 32)
                        ecopy(_ri(bind_exprs + bi * 4))
                        e_s4(41, 44, 32, 0)
                        bi += 1
                    ecopy(body_e)
                    e_s6(41, 91, 45, 49, 93, 0)
                    eend()
                    res_prec = 100
                _free(bind_names, 5419)
                _free(bind_exprs, 5419)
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
            _L55_s = epos
            if is_puts:
                e_s6(95, 112, 114, 105, 110, 116)
                e_s6(102, 40, 39, 37, 115, 92)
                e_s4(110, 39, 44, 32)
                if nargs > 0:
                    ecopy(_ri(ca_e + abase * 4))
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
                elif 1 if (1 if inl_sp > 0 and find_loc(name) >= 0 else 0) and _ri(loc_py + find_loc(name) * 4) < 0 else 0:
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
                    if 1 if mret != 0 and _ri(ca_bt + (abase + i) * 4) != 9 else 0:
                        e_s6(95, 102, 108, 111, 97, 116)
                        e_s4(95, 116, 40, 0)
                        ecopy(_ri(ca_e + (abase + i) * 4))
                        ech(41)
                    else:
                        ecopy(_ri(ca_e + (abase + i) * 4))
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
            if 1 if (1 if (0 if expr_is_ptr else 1) and rfi >= 0 else 0) and _ri(fn_has_rng + rfi * 4) else 0:
                expr_has_rng = 1
                expr_lo = _ri(fn_rlo + rfi * 4)
                expr_hi = _ri(fn_rhi + rfi * 4)
            elif 0 if expr_is_ptr else 1:
                set_expr_bt_rng(expr_bt)
            else:
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
            expr_nonneg = 1 if (1 if (0 if expr_is_ptr else 1) and (1 if bt_is_uns(expr_bt) or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) else 0) else 0
            expr_is_const = 0
            expr_is_var = 0
            return _L55_s
        if 1 if tok == 28 or tok == 29 else 0:
            _L56_is_inc = tok == 28
            eu_note_mod(name)
            next_tok()
            vpk = is_sym_ptr(name)
            vdim = get_sym_dim(name)
            vpta = get_sym_pta(name)
            vbt = get_sym_bt(name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            do_t = 1 if (1 if (1 if (1 if opt_trap and vpk == 0 else 0) and (0 if vu else 1) else 0) and (0 if bt_is_fp(vbt) else 1) else 0) else 0
            _L57_cur = -1
            _L58_ip = vpk
            _L59_idim = vdim
            _L60_ipta = vpta
            _L61_ibt = 1 if vpk else vbt
            _L62_isz = 8 if vpk else bt_size(vbt)
            _L63_iprec = 8 if vu else 100
            _L64_inn = vu
            _L65_ihr = 0
            _L66_ilo = 0
            _L67_ihi = 0
            if is_loc_esc(name):
                na = epos
                e_py_ident(name)
                eend()
                _L57_cur = e_mem_inc(na, -1, 100, ptr_add_star(vpk, vbt), _L56_is_inc, 0)
                _L58_ip = expr_is_ptr
                _L59_idim = expr_dim
                _L60_ipta = expr_pta
                _L61_ibt = expr_bt
                _L62_isz = expr_sz
                _L63_iprec = expr_prec
                _L64_inn = expr_nonneg
                _L65_ihr = expr_has_rng
                _L66_ilo = expr_lo
                _L67_ihi = expr_hi
            else:
                _L68_s = epos
                if vpk != 0:
                    vst = ptr_elem_bytes(vpk, vdim, vpta)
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
                    e_py_ident(name)
                    if _L56_is_inc:
                        e_s4(32, 43, 32, 0)
                    else:
                        e_s4(32, 45, 32, 0)
                    e_int(vst)
                    e_s6(41, 41, 91, 48, 93, 0)
                elif bt_is_fp(vbt):
                    _L69_pid_n = ((inl_uid := inl_uid + 1) - 1)
                    ech(40)
                    ech(40)
                    ech(95)
                    ech(105)
                    e_int(_L69_pid_n)
                    e_s4(32, 58, 61, 32)
                    e_py_ident(name)
                    e_s4(41, 44, 32, 40)
                    e_py_ident(name)
                    e_s4(32, 58, 61, 32)
                    e_py_ident(name)
                    if _L56_is_inc:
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
                    if _L56_is_inc:
                        e_s4(32, 43, 32, 49)
                    else:
                        e_s4(32, 45, 32, 49)
                    e_s4(41, 32, 38, 32)
                    e_mask(vn)
                    ech(41)
                    if _L56_is_inc:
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
                    if _L56_is_inc:
                        e_s4(32, 43, 32, 49)
                    else:
                        e_s4(32, 45, 32, 49)
                    if vn != 32:
                        ech(44)
                        ech(32)
                        e_int(vn)
                    ech(41)
                    ech(41)
                    if _L56_is_inc:
                        e_s6(32, 45, 32, 49, 41, 0)
                    else:
                        e_s6(32, 43, 32, 49, 41, 0)
                else:
                    ech(40)
                    ech(40)
                    e_py_ident(name)
                    e_s4(32, 58, 61, 32)
                    e_py_ident(name)
                    if _L56_is_inc:
                        e_s6(32, 43, 32, 49, 41, 32)
                    else:
                        e_s6(32, 45, 32, 49, 41, 32)
                    if _L56_is_inc:
                        e_s4(45, 32, 49, 41)
                    else:
                        e_s4(43, 32, 49, 41)
                eend()
                _L57_cur = _L68_s
                if 1 if vpk == 0 and bt_has_safe_rng(vbt) else 0:
                    _L65_ihr = 1
                    _L66_ilo = bt_rng_lo(vbt)
                    _L67_ihi = bt_rng_hi(vbt)
            while tok == 91:
                next_tok()
                _L70_idx = parse_expr()
                _L70_idx = e_mat_cur(_L70_idx)
                _L71_idx_p = expr_is_ptr
                _L72_idx_dim = expr_dim
                _L73_idx_pta = expr_pta
                _L74_idx_prec = expr_prec
                expect(93)
                _L75_base = _L57_cur
                _L76_base_p = _L58_ip
                _L77_base_prec = _L63_iprec
                _L78_bdim = _L59_idim
                _L79_bpta = _L60_ipta
                _L80_sub = _L70_idx
                _L81_ix_prec = _L74_idx_prec
                if 1 if _L58_ip == 0 and _L71_idx_p != 0 else 0:
                    _L75_base = _L70_idx
                    _L76_base_p = _L71_idx_p
                    _L77_base_prec = _L74_idx_prec
                    _L78_bdim = _L72_idx_dim
                    _L79_bpta = _L73_idx_pta
                    _L80_sub = _L57_cur
                    _L81_ix_prec = _L63_iprec
                if 1 if _L78_bdim > 0 and (1 if _L79_bpta != 0 or _ri(dim_next + _L78_bdim * 4) > 0 else 0) else 0:
                    _L82_step = ptr_elem_bytes(_L76_base_p, _L78_bdim, _L79_bpta)
                    _L83_nxt = epos
                    e_addr_add(_L75_base, _L77_base_prec, _L80_sub, _L81_ix_prec, _L82_step)
                    eend()
                    _L57_cur = _L83_nxt
                    _L58_ip = _L76_base_p
                    _L59_idim = _L78_bdim if _L79_bpta else _ri(dim_next + _L78_bdim * 4)
                    _L60_ipta = 0
                    _L61_ibt = 1
                    _L62_isz = dim_total(_L59_idim) * (8 if ptr_depth(_L76_base_p) >= 2 else bt_size(ptr_bt(_L76_base_p)))
                    _L63_iprec = 10
                    _L65_ihr = 0
                    _L66_ilo = 0
                    _L67_ihi = 0
                    _L64_inn = 0
                    continue
                if 1 if tok == 28 or tok == 29 else 0:
                    is_inc2 = tok == 28
                    next_tok()
                    return e_mem_inc(_L75_base, _L80_sub, _L81_ix_prec, _L76_base_p, is_inc2, 0)
                _L84_step = ptr_elem_bytes(_L76_base_p, 0, 0)
                _L85_addr = epos
                e_addr_add(_L75_base, _L77_base_prec, _L80_sub, _L81_ix_prec, _L84_step)
                eend()
                _L86_nxt = epos
                e_rd_addr(_L85_addr, _L76_base_p, 1)
                eend()
                _L57_cur = _L86_nxt
                _L63_iprec = 100
                _L87_dpk = ptr_deref(_L76_base_p)
                if _L87_dpk != 0:
                    _L58_ip = _L87_dpk
                    _L59_idim = 0
                    _L60_ipta = 0
                    _L61_ibt = 1
                    _L62_isz = 8
                    _L65_ihr = 0
                    _L66_ilo = 0
                    _L67_ihi = 0
                    _L64_inn = 0
                else:
                    _L88_rbt_ = _L76_base_p if (1 if _L76_base_p > 0 and _L76_base_p != 7 else 0) else 1
                    _L58_ip = 0
                    _L59_idim = 0
                    _L60_ipta = 0
                    _L61_ibt = bt_promote(_L88_rbt_)
                    _L62_isz = bt_size(_L88_rbt_)
                    if bt_has_safe_rng(_L88_rbt_):
                        _L65_ihr = 1
                        _L66_ilo = bt_rng_lo(_L88_rbt_)
                        _L67_ihi = bt_rng_hi(_L88_rbt_)
                    else:
                        _L65_ihr = 0
                        _L66_ilo = 0
                        _L67_ihi = 0
                    _L64_inn = 1 if bt_is_uns(_L88_rbt_) else 0
            expr_is_ptr = _L58_ip
            expr_dim = _L59_idim
            expr_pta = _L60_ipta
            expr_bt = _L61_ibt
            expr_sz = _L62_isz
            expr_prec = _L63_iprec
            expr_nonneg = _L64_inn
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            expr_has_rng = _L65_ihr
            expr_lo = _L66_ilo
            expr_hi = _L67_ihi
            expr_is_var = 0
            return _L57_cur
        if tok == 91:
            apk = is_sym_ptr(name)
            adim = get_sym_dim(name)
            apta = get_sym_pta(name)
            _L89_cur = -1
            cur_prec = 100
            if inl_sp > 0:
                sb = _ri(inl_sbase_st + (inl_sp - 1) * 4)
                snp = _ri(inl_np_st + (inl_sp - 1) * 4)
                si = 0
                while si < snp:
                    if _ri(sub_name + (sb + si) * 4) == name:
                        sk = sb + si
                        apk = _ri(sub_ptr + sk * 4)
                        adim = _ri(sub_dim + sk * 4)
                        apta = _ri(sub_pta + sk * 4)
                        cur_prec = _ri(sub_prec + sk * 4)
                        if _ri(sub_first + sk * 4) >= 0:
                            _L89_cur = _ri(sub_first + sk * 4)
                            _wi(sub_first + sk * 4, -1)
                        else:
                            _L89_cur = _ri(sub_ebuf + sk * 4)
                        break
                    si += 1
            if _L89_cur < 0:
                _L89_cur = epos
                if is_loc_esc(name):
                    ch_ = 113 if apk != 0 else bt_rw_ch(0, get_sym_bt(name))
                    ech(95)
                    ech(114)
                    ech(ch_)
                    ech(40)
                    e_py_ident(name)
                    ech(41)
                else:
                    e_py_ident(name)
                eend()
                cur_prec = 100
            depth = 0
            res_bt = 1
            while tok == 91:
                next_tok()
                _L90_idx = parse_expr()
                _L90_idx = e_mat_cur(_L90_idx)
                _L91_idx_p = expr_is_ptr
                _L92_idx_dim = expr_dim
                _L93_idx_pta = expr_pta
                _L94_idx_prec = expr_prec
                expect(93)
                depth += 1
                _L95_base = _L89_cur
                _L96_base_prec = cur_prec
                _L97_sub = _L90_idx
                _L98_ix_prec = _L94_idx_prec
                if 1 if (1 if depth == 1 and apk == 0 else 0) and _L91_idx_p != 0 else 0:
                    _L95_base = _L90_idx
                    _L96_base_prec = _L94_idx_prec
                    _L97_sub = _L89_cur
                    _L98_ix_prec = cur_prec
                    apk = _L91_idx_p
                    adim = _L92_idx_dim
                    apta = _L93_idx_pta
                if 1 if adim > 0 and (1 if apta != 0 or _ri(dim_next + adim * 4) > 0 else 0) else 0:
                    _L99_step = ptr_elem_bytes(apk, adim, apta)
                    _L100_nxt = epos
                    e_addr_add(_L95_base, _L96_base_prec, _L97_sub, _L98_ix_prec, _L99_step)
                    eend()
                    _L89_cur = _L100_nxt
                    cur_prec = 10
                    adim = adim if apta else _ri(dim_next + adim * 4)
                    apta = 0
                    continue
                if 1 if tok == 28 or tok == 29 else 0:
                    _L101_is_inc = tok == 28
                    next_tok()
                    return e_mem_inc(_L95_base, _L97_sub, _L98_ix_prec, apk, _L101_is_inc, 0)
                _L102_step = ptr_elem_bytes(apk, 0, 0)
                _L103_addr = epos
                e_addr_add(_L95_base, _L96_base_prec, _L97_sub, _L98_ix_prec, _L102_step)
                eend()
                _L104_nxt = epos
                e_rd_addr(_L103_addr, apk, 1)
                eend()
                _L89_cur = _L104_nxt
                cur_prec = 100
                _L105_dpk = ptr_deref(apk)
                if _L105_dpk != 0:
                    apk = _L105_dpk
                    adim = 0
                    apta = 0
                    res_bt = 1
                else:
                    res_bt = apk if (1 if apk != 0 and apk != 7 else 0) else 1
                    apk = 0
                    adim = 0
                    apta = 0
            if adim > 0:
                expr_is_ptr = apk
                expr_dim = adim
                expr_pta = apta
                expr_bt = 1
                expr_sz = 8 if apta else dim_total(adim) * (8 if ptr_depth(apk) >= 2 else bt_size(ptr_bt(apk)))
                expr_prec = cur_prec
                expr_nonneg = 0
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_is_var = 0
                return _L89_cur
            if apk != 0:
                expr_is_ptr = apk
                expr_dim = 0
                expr_pta = 0
                expr_bt = 1
                expr_sz = 8
                expr_prec = cur_prec
                expr_nonneg = 0
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_is_var = 0
                return _L89_cur
            expr_is_ptr = 0
            expr_dim = 0
            expr_pta = 0
            expr_bt = res_bt
            expr_sz = bt_size(expr_bt)
            expr_prec = cur_prec
            expr_nonneg = bt_is_uns(expr_bt)
            expr_is_const = 0
            expr_dirty = 0
            expr_dmul = 0
            set_expr_bt_rng(expr_bt)
            expr_is_var = 0
            return _L89_cur
        if inl_sp > 0:
            _L106_sb = _ri(inl_sbase_st + (inl_sp - 1) * 4)
            _L107_snp = _ri(inl_np_st + (inl_sp - 1) * 4)
            _L108_si = 0
            while _L108_si < _L107_snp:
                if _ri(sub_name + (_L106_sb + _L108_si) * 4) == name:
                    _L109_k = _L106_sb + _L108_si
                    expr_is_ptr = _ri(sub_ptr + _L109_k * 4)
                    expr_dim = _ri(sub_dim + _L109_k * 4)
                    expr_pta = _ri(sub_pta + _L109_k * 4)
                    expr_bt = _ri(sub_bt + _L109_k * 4)
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = _ri(sub_prec + _L109_k * 4)
                    expr_nonneg = _ri(sub_nn + _L109_k * 4)
                    expr_is_const = _ri(sub_c + _L109_k * 4)
                    expr_cval = _ri(sub_cv + _L109_k * 4)
                    expr_has_rng = _ri(sub_hr + _L109_k * 4)
                    expr_lo = _ri(sub_rlo + _L109_k * 4)
                    expr_hi = _ri(sub_rhi + _L109_k * 4)
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_is_var = 0
                    if _ri(sub_first + _L109_k * 4) >= 0:
                        _L110_fe = _ri(sub_first + _L109_k * 4)
                        _wi(sub_first + _L109_k * 4, -1)
                        return _L110_fe
                    return _ri(sub_ebuf + _L109_k * 4)
                _L108_si += 1
        eu_note_read(name)
        _L111_s = epos
        lesc = is_loc_esc(name)
        spk = is_sym_ptr(name)
        sbt = get_sym_bt(name)
        if lesc:
            _L112_ch_ = 113 if spk != 0 else bt_rw_ch(0, sbt)
            ech(95)
            ech(114)
            ech(_L112_ch_)
            ech(40)
            e_py_ident(name)
            ech(41)
        else:
            e_py_ident(name)
        eend()
        sarr = get_sym_arr(name)
        sdim = get_sym_dim(name)
        spta = get_sym_pta(name)
        expr_is_ptr = spk
        expr_dim = sdim
        expr_pta = spta
        expr_bt = sbt if spk == 0 else 1
        if sarr > 0:
            expr_sz = sarr * (8 if ptr_depth(spk) >= 2 else bt_size(sbt))
        elif spk > 0:
            expr_sz = 8
        else:
            expr_sz = bt_size(sbt)
        expr_prec = 100
        expr_is_const = 0
        expr_dirty = 0
        expr_dmul = 0
        v_v_li = find_loc(name) if inl_sp == 0 else -1
        if 1 if (1 if spk == 0 and v_v_li >= 0 else 0) and _ri(loc_has_rng + v_v_li * 4) else 0:
            expr_has_rng = 1
            expr_lo = _ri(loc_rlo + v_v_li * 4)
            expr_hi = _ri(loc_rhi + v_v_li * 4)
        elif spk == 0:
            set_expr_bt_rng(sbt)
        else:
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
        expr_is_var = 1 if (1 if (0 if lesc else 1) and spk == 0 else 0) else 0
        expr_nonneg = 1 if (1 if spk == 0 and (1 if (1 if bt_is_uns(sbt) or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) or (1 if (1 if (0 if lesc else 1) and v_v_li >= 0 else 0) and is_nn_loc(name) else 0) else 0) else 0) else 0
        return _L111_s
    err_loc()
    _fprintf(stderr, "unexpected ")
    err_tok_name(tok)
    _fprintf(stderr, " in expression\n")
    _exit(1)
    return 0

def parse_unary():
    global src_pos, src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, err_count, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, in_sizeof
    _stk = []
    try:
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
                    if tpta:
                        sz = 8
                    elif is_p:
                        sz = 8 * mult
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
            expr_bt = 2064
            expr_is_const = 1
            expr_cval = sz
            expr_has_rng = 1
            expr_lo = sz
            expr_hi = sz
            expr_dirty = 0
            expr_dmul = 0
            expr_sz = 8
            expr_prec = 100
            expr_nonneg = 1
            expr_is_var = 0
            return s
        if tok == 40:
            _L2_saved_ft = cur_tok_pos()
            next_tok()
            if is_type_start():
                _L3_bt = parse_base_type()
                c_pk = last_td_ptr
                c_dim = last_td_dim
                c_pta = last_td_pta
                while tok == 42:
                    c_pk = ptr_add_star(c_pk, _L3_bt)
                    next_tok()
                    if tok == 137:
                        next_tok()
                if tok == 40:
                    next_tok()
                    while tok == 42:
                        c_pk = ptr_add_star(c_pk, _L3_bt)
                        c_pta = 1
                        next_tok()
                        if tok == 137:
                            next_tok()
                    expect(41)
                    cdims = _salloc(64, _stk)
                    cnd = 0
                    while tok == 91:
                        next_tok()
                        dv = 0
                        if tok != 93:
                            dv = pc_bor()
                        expect(93)
                        if cnd < 16:
                            _wi(cdims + ((cnd := cnd + 1) - 1) * 4, dv)
                    if cnd > 0:
                        c_dim = dim_build(cdims, 0, cnd)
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
                if c_pk != 0:
                    a = e_mat(a, aprec, abt, adir)
                    aprec = expr_prec
                    expr_is_ptr = c_pk
                    expr_dim = c_dim
                    expr_pta = c_pta
                    expr_bt = 1
                    expr_is_const = 0
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_has_rng = 0
                    expr_lo = 0
                    expr_hi = 0
                    expr_sz = 8
                    expr_prec = aprec
                    expr_nonneg = 0
                    expr_is_var = 0
                    return a
                if a_is_ptr != 0:
                    abt = 2064
                    ahr = 0
                    alo = 0
                    ahi = 0
                    ac = 0
                    acv = 0
                if 1 if _L3_bt != 7 and (1 if bt_is_fp(_L3_bt) or bt_is_fp(abt) else 0) else 0:
                    _L4_s = e_conv_to(a, aprec, abt, adir, ahr, alo, ahi, _L3_bt)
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
                    return _L4_s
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
                    _L5_s = epos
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
                    return _L5_s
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
                    _L6_cur = epos
                    cur_prec = 100
                    if is_loc_esc(name):
                        ch_ = 113 if is_sym_ptr(name) != 0 else bt_rw_ch(0, get_sym_bt(name))
                        ech(95)
                        ech(114)
                        ech(ch_)
                        ech(40)
                        e_py_ident(name)
                        ech(41)
                    else:
                        e_py_ident(name)
                    eend()
                    while tok == 91:
                        next_tok()
                        idx = parse_expr()
                        idx = e_mat_cur(idx)
                        idx_prec = expr_prec
                        expect(93)
                        if tok == 91:
                            if 1 if adim > 0 and (1 if apta != 0 or _ri(dim_next + adim * 4) > 0 else 0) else 0:
                                step = ptr_elem_bytes(apk, adim, apta)
                                nxt = epos
                                e_addr_add(_L6_cur, cur_prec, idx, idx_prec, step)
                                eend()
                                _L6_cur = nxt
                                cur_prec = 10
                                adim = adim if apta else _ri(dim_next + adim * 4)
                                apta = 0
                            else:
                                _L7_step = ptr_elem_bytes(apk, 0, 0)
                                addr = epos
                                e_addr_add(_L6_cur, cur_prec, idx, idx_prec, _L7_step)
                                eend()
                                _L8_nxt = epos
                                e_rd_addr(addr, apk, 1)
                                eend()
                                _L6_cur = _L8_nxt
                                cur_prec = 100
                                apk = ptr_deref(apk)
                                adim = 0
                                apta = 0
                        else:
                            _L9_step = ptr_elem_bytes(apk, adim, apta)
                            _L10_nxt = epos
                            e_addr_add(_L6_cur, cur_prec, idx, idx_prec, _L9_step)
                            eend()
                            _L6_cur = _L10_nxt
                            cur_prec = 10
                            if adim > 0:
                                if apta != 0:
                                    apta = 0
                                else:
                                    adim = _ri(dim_next + adim * 4)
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
                    expr_prec = cur_prec
                    expr_nonneg = 0
                    expr_is_var = 0
                    return _L6_cur
                if find_loc(name) < 0:
                    g_i = find_glb(name)
                    if 1 if (1 if g_i >= 0 and _ri(glb_arr + g_i * 4) == 0 else 0) and (0 if _ri(glb_esc + g_i * 4) else 1) else 0:
                        err_loc()
                        _fprintf(stderr, "address of global scalar '")
                        err_str(name)
                        _fprintf(stderr, "' is not supported\n")
                        err_count += 1
                    elif 1 if g_i < 0 and find_ext(name) >= 0 else 0:
                        e_i = find_ext(name)
                        if _ri(ext_ptr + e_i * 4) == 0:
                            err_loc()
                            _fprintf(stderr, "address of global scalar '")
                            err_str(name)
                            _fprintf(stderr, "' is not supported\n")
                            err_count += 1
                _L11_s = epos
                e_py_ident(name)
                eend()
                spk = is_sym_ptr(name)
                sbt = get_sym_bt(name)
                sarr = get_sym_arr(name)
                if sarr > 0:
                    expr_is_ptr = spk
                    _L12_adim = get_sym_dim(name)
                    _L13_apta = get_sym_pta(name)
                    if 1 if _L12_adim > 0 and _L13_apta == 0 else 0:
                        expr_dim = _L12_adim
                        expr_pta = 1
                    else:
                        expr_dim = 0
                        expr_pta = 0
                else:
                    expr_is_ptr = ptr_add_star(spk, sbt)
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
                expr_nonneg = 0
                expr_is_var = 0
                return _L11_s
            if tok == 42:
                next_tok()
                _L14_a = parse_unary()
                expr_sz = 8
                expr_bt = 1
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                return _L14_a
            err_loc()
            _fprintf(stderr, "unsupported operand to unary '&'\n")
            _exit(1)
        if tok == 45:
            next_tok()
            _L15_a = parse_unary()
            _L16_abt = bt_promote(expr_bt)
            au = bt_is_uns(_L16_abt)
            an = bt_bits(_L16_abt)
            _L17_aprec = expr_prec
            _L18_ac = expr_is_const
            _L19_acv = expr_cval
            _L20_ahr = expr_has_rng
            _L21_alo = expr_lo
            _L22_ahi = expr_hi
            adm = expr_dmul
            _L23_s = epos
            if au:
                ech(45)
                ecopy_p(_L15_a, _L17_aprec, 13)
                expr_prec = 13
                expr_dirty = 1
                expr_dmul = adm
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
            elif 1 if opt_trap and (0 if bt_is_fp(_L16_abt) else 1) else 0:
                if an == 32:
                    e_s6(95, 99, 104, 107, 51, 50)
                    ech(40)
                    ech(45)
                    ecopy_p(_L15_a, _L17_aprec, 13)
                    ech(41)
                else:
                    e_s6(95, 99, 104, 107, 115, 40)
                    ech(45)
                    ecopy_p(_L15_a, _L17_aprec, 13)
                    ech(44)
                    ech(32)
                    e_int(an)
                    ech(41)
                expr_prec = 100
                expr_dirty = 0
                expr_dmul = 0
                if 1 if _L20_ahr and _L21_alo > -1073741824 else 0:
                    expr_has_rng = 1
                    expr_lo = -_L22_ahi
                    expr_hi = -_L21_alo
                else:
                    expr_has_rng = 0
                    expr_lo = 0
                    expr_hi = 0
            else:
                ech(45)
                ecopy_p(_L15_a, _L17_aprec, 13)
                expr_prec = 13
                expr_dirty = 0
                expr_dmul = 0
                if 1 if _L20_ahr and _L21_alo > -1073741824 else 0:
                    expr_has_rng = 1
                    expr_lo = -_L22_ahi
                    expr_hi = -_L21_alo
                else:
                    expr_has_rng = 0
                    expr_lo = 0
                    expr_hi = 0
            eend()
            expr_is_ptr = 0
            expr_dim = 0
            expr_pta = 0
            expr_bt = _L16_abt
            expr_sz = bt_size(_L16_abt)
            expr_nonneg = 1 if (1 if au or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) else 0
            expr_is_const = 1 if (1 if (0 if au else 1) and _L18_ac else 0) else 0
            expr_cval = -_L19_acv
            expr_is_var = 0
            return _L23_s
        if tok == 43:
            next_tok()
            _L24_a = parse_unary()
            expr_bt = bt_promote(expr_bt)
            expr_sz = bt_size(expr_bt)
            return _L24_a
        if tok == 33:
            next_tok()
            _L25_a = parse_unary()
            _L25_a = e_mat_cur(_L25_a)
            _L26_aprec = expr_prec
            _L27_s = epos
            e_s6(48, 32, 105, 102, 32, 0)
            ecopy_p(_L25_a, _L26_aprec, 2)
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
            return _L27_s
        if tok == 126:
            next_tok()
            _L28_a = parse_unary()
            _L29_abt = bt_promote(expr_bt)
            _L30_au = bt_is_uns(_L29_abt)
            _L31_aprec = expr_prec
            _L32_adm = expr_dmul
            _L33_s = epos
            ech(126)
            ecopy_p(_L28_a, _L31_aprec, 13)
            expr_prec = 13
            eend()
            expr_is_ptr = 0
            expr_dim = 0
            expr_pta = 0
            expr_bt = _L29_abt
            expr_sz = bt_size(_L29_abt)
            expr_nonneg = _L30_au
            expr_is_const = 0
            expr_dirty = 1 if _L30_au else 0
            expr_dmul = _L32_adm if _L30_au else 0
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
            expr_is_var = 0
            return _L33_s
        if tok == 42:
            next_tok()
            _L34_a = parse_unary()
            _L34_a = e_mat_cur(_L34_a)
            ap = expr_is_ptr
            _L35_adim = expr_dim
            _L36_apta = expr_pta
            _L37_aprec = expr_prec
            if 1 if _L35_adim > 0 and (1 if _L36_apta != 0 or _ri(dim_next + _L35_adim * 4) > 0 else 0) else 0:
                ndim = _L35_adim if _L36_apta else _ri(dim_next + _L35_adim * 4)
                expr_is_ptr = ap
                expr_dim = ndim
                expr_pta = 0
                expr_bt = 1
                expr_sz = dim_total(ndim) * (8 if ptr_depth(ap) >= 2 else bt_size(ptr_bt(ap)))
                expr_prec = _L37_aprec
                expr_nonneg = 0
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                expr_has_rng = 0
                expr_lo = 0
                expr_hi = 0
                expr_is_var = 0
                return _L34_a
            _L38_s = epos
            e_rd_addr(_L34_a, ap, 1)
            eend()
            dpk = ptr_deref(ap)
            if dpk != 0:
                expr_is_ptr = dpk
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
                return _L38_s
            deref_bt = ap if (1 if ap != 0 and ap != 7 else 0) else 1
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
            return _L38_s
        if 1 if tok == 28 or tok == 29 else 0:
            is_inc = tok == 28
            next_tok()
            if tok == 42:
                next_tok()
                p_e = parse_unary()
                p_bt = expr_is_ptr
                return e_mem_inc(p_e, -1, 100, p_bt, is_inc, 1)
            if tok == 40:
                next_tok()
                if tok == 42:
                    next_tok()
                    _L39_p_e = parse_unary()
                    _L40_p_bt = expr_is_ptr
                    expect(41)
                    return e_mem_inc(_L39_p_e, -1, 100, _L40_p_bt, is_inc, 1)
                if tok == 3:
                    aname = tok_id
                    next_tok()
                    if tok == 91:
                        next_tok()
                        _L41_idx = parse_expr()
                        _L42_idx_prec = expr_prec
                        expect(93)
                        expect(41)
                        _L43_cur = epos
                        e_py_ident(aname)
                        eend()
                        return e_mem_inc(_L43_cur, _L41_idx, _L42_idx_prec, is_sym_ptr(aname), is_inc, 1)
                err_loc()
                _fprintf(stderr, "invalid lvalue for prefix ++/--\n")
                _exit(1)
            _L44_name = tok_id
            eu_note_mod(_L44_name)
            next_tok()
            if tok == 91:
                _L45_apk = is_sym_ptr(_L44_name)
                _L46_adim = get_sym_dim(_L44_name)
                _L47_apta = get_sym_pta(_L44_name)
                _L48_cur = epos
                _L49_cur_prec = 100
                if is_loc_esc(_L44_name):
                    _L50_ch_ = 113 if _L45_apk != 0 else bt_rw_ch(0, get_sym_bt(_L44_name))
                    ech(95)
                    ech(114)
                    ech(_L50_ch_)
                    ech(40)
                    e_py_ident(_L44_name)
                    ech(41)
                else:
                    e_py_ident(_L44_name)
                eend()
                while 1:
                    next_tok()
                    _L51_idx = parse_expr()
                    _L51_idx = e_mat_cur(_L51_idx)
                    _L52_idx_prec = expr_prec
                    expect(93)
                    if tok == 91:
                        if 1 if _L46_adim > 0 and (1 if _L47_apta != 0 or _ri(dim_next + _L46_adim * 4) > 0 else 0) else 0:
                            _L53_step = ptr_elem_bytes(_L45_apk, _L46_adim, _L47_apta)
                            _L54_nxt = epos
                            e_addr_add(_L48_cur, _L49_cur_prec, _L51_idx, _L52_idx_prec, _L53_step)
                            eend()
                            _L48_cur = _L54_nxt
                            _L49_cur_prec = 10
                            _L46_adim = _L46_adim if _L47_apta else _ri(dim_next + _L46_adim * 4)
                            _L47_apta = 0
                            continue
                        _L55_step = ptr_elem_bytes(_L45_apk, 0, 0)
                        _L56_addr = epos
                        e_addr_add(_L48_cur, _L49_cur_prec, _L51_idx, _L52_idx_prec, _L55_step)
                        eend()
                        _L57_nxt = epos
                        e_rd_addr(_L56_addr, _L45_apk, 1)
                        eend()
                        _L48_cur = _L57_nxt
                        _L49_cur_prec = 100
                        _L45_apk = ptr_deref(_L45_apk)
                        _L46_adim = 0
                        _L47_apta = 0
                        continue
                    return e_mem_inc(_L48_cur, _L51_idx, _L52_idx_prec, _L45_apk, is_inc, 1)
            vpk = is_sym_ptr(_L44_name)
            vdim = get_sym_dim(_L44_name)
            vpta = get_sym_pta(_L44_name)
            vbt = get_sym_bt(_L44_name)
            vu = 1 if (1 if vpk == 0 and bt_is_uns(vbt) else 0) else 0
            vn = bt_bits(vbt)
            _L58_s = epos
            if is_loc_esc(_L44_name):
                na = epos
                e_py_ident(_L44_name)
                eend()
                return e_mem_inc(na, -1, 100, ptr_add_star(vpk, vbt), is_inc, 1)
            elif vpk != 0:
                vst = ptr_elem_bytes(vpk, vdim, vpta)
                ech(40)
                e_py_ident(_L44_name)
                e_s4(32, 58, 61, 32)
                e_py_ident(_L44_name)
                if is_inc:
                    e_s4(32, 43, 32, 0)
                else:
                    e_s4(32, 45, 32, 0)
                e_int(vst)
                ech(41)
            elif vu:
                ech(40)
                e_py_ident(_L44_name)
                e_s4(32, 58, 61, 32)
                ech(40)
                e_py_ident(_L44_name)
                if is_inc:
                    e_s4(32, 43, 32, 49)
                else:
                    e_s4(32, 45, 32, 49)
                e_s4(41, 32, 38, 32)
                e_mask(vn)
                ech(41)
            elif 1 if vpk == 0 and bt_is_fp(vbt) else 0:
                ech(40)
                e_py_ident(_L44_name)
                e_s4(32, 58, 61, 32)
                e_py_ident(_L44_name)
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
                e_py_ident(_L44_name)
                e_s4(32, 58, 61, 32)
                if vn == 32:
                    e_s6(95, 99, 104, 107, 51, 50)
                    ech(40)
                else:
                    e_s6(95, 99, 104, 107, 115, 40)
                e_py_ident(_L44_name)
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
                e_py_ident(_L44_name)
                e_s4(32, 58, 61, 32)
                e_py_ident(_L44_name)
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
            return _L58_s
        return parse_primary()
    finally:
        _sfree(_stk)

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
    global expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var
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
            step = ptr_elem_bytes(lp, ldim, lpta)
            s = epos
            ecopy_p(a, lprec, 10)
            if op == 45:
                e_s4(32, 45, 32, 0)
                if step > 1:
                    e_mul_stride(b, rprec, step)
                else:
                    ecopy_p(b, rprec, 11)
            else:
                e_s4(32, 43, 32, 0)
                e_mul_stride(b, rprec, step)
            eend()
            a = s
            if 1 if ldim > 0 and lpta == 0 else 0:
                ldim = _ri(dim_next + ldim * 4)
                lpta = 1 if ldim > 0 else 0
            lbt = 1
            lsz = 8
            lprec = 10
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
            _L1_step = ptr_elem_bytes(rp, rdim, rpta)
            _L2_s = epos
            ecopy_p(b, rprec, 10)
            e_s4(32, 43, 32, 0)
            e_mul_stride(a, lprec, _L1_step)
            eend()
            a = _L2_s
            lp = rp
            if 1 if rdim > 0 and rpta == 0 else 0:
                ldim = _ri(dim_next + rdim * 4)
                lpta = 1 if ldim > 0 else 0
            else:
                ldim = rdim
                lpta = rpta
            lbt = 1
            lsz = 8
            lprec = 10
            lnn = 0
            lc = 0
            lcv = 0
            lhr = 0
            llo = 0
            lhi = 0
            ldir = 0
            ldm = 0
        elif 1 if (1 if lp and rp else 0) and op == 45 else 0:
            _L3_step = ptr_elem_bytes(lp, ldim, lpta)
            _L4_s = epos
            if 1 if opt_trap and (0 if opt_no_asan else 1) else 0:
                e_s6(95, 112, 100, 105, 102, 102)
                e_s4(95, 116, 40, 0)
                ecopy(a)
                ech(44)
                ech(32)
                ecopy(b)
                ech(44)
                ech(32)
                e_int(_L3_step)
                ech(41)
                lprec = 100
            elif _L3_step == 1:
                ecopy_p(a, lprec, 10)
                e_s4(32, 45, 32, 0)
                ecopy_p(b, rprec, 11)
                lprec = 10
            else:
                e_s6(95, 99, 100, 105, 118, 40)
                ecopy_p(a, lprec, 10)
                e_s4(32, 45, 32, 0)
                ecopy_p(b, rprec, 11)
                ech(44)
                ech(32)
                e_int(_L3_step)
                ech(41)
                lprec = 100
            eend()
            a = _L4_s
            lp = 0
            ldim = 0
            lpta = 0
            lbt = 1064
            lsz = 8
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
        rp = expr_is_ptr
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
        if 1 if (1 if (1 if lp and rp else 0) and opt_trap else 0) and (0 if opt_no_asan else 1) else 0:
            s = epos
            if op == 60:
                e_s6(95, 112, 108, 116, 40, 0)
            elif op == 62:
                e_s6(95, 112, 103, 116, 40, 0)
            elif op == 22:
                e_s6(95, 112, 108, 101, 40, 0)
            else:
                e_s6(95, 112, 103, 101, 40, 0)
            ecopy(a)
            ech(44)
            ech(32)
            ecopy(b)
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
        res_bt = bt_uac(lbt, rbt)
        if bt_is_fp(res_bt):
            a = e_conv_to(a, lprec, lbt, 0, 0, 0, 0, res_bt)
            lprec = expr_prec
            b = e_conv_to(b, rprec, rbt, 0, 0, 0, 0, res_bt)
            rprec = expr_prec
            _L1_s = epos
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
            a = _L1_s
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
        _L2_s = epos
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
            _L3_saved_p = expr_prec
            e_wrap_bt(b, rprec, res_bt)
            expr_prec = _L3_saved_p
        else:
            ecopy_p(b, rprec, 6)
        eend()
        a = _L2_s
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
        fp = expr_is_ptr
        fdim = expr_dim
        fpta = expr_pta
        fbt = expr_bt
        fprec = expr_prec
        fnn = expr_nonneg
        fhr = expr_has_rng
        flo = expr_lo
        fhi = expr_hi
        if 1 if (1 if tp == 0 and fp != 0 else 0) or (1 if (1 if tp == 7 and fp != 0 else 0) and fp != 7 else 0) else 0:
            tp = fp
            tdim = fdim
            tpta = fpta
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
        lhs_var = expr_is_var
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
                return e_mem_aug(lhs, lhs_var, -1, 100, lptr_bt, op, rhs, rbt, rprec)
            dpk = ptr_deref(lptr_bt)
            cv_rhs = e_mat(rhs, rprec, rbt, rdir) if dpk else e_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(lptr_bt))
            s = epos
            e_wr_addr(lhs, cv_rhs, lptr_bt, 1)
            eend()
            if dpk != 0:
                expr_is_ptr = dpk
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
                return s
            expr_is_ptr = 0
            expr_dim = 0
            expr_pta = 0
            eb = ptr_bt(lptr_bt)
            expr_bt = eb if (1 if eb != 0 and eb != 7 else 0) else 1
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
                bprec = expr_prec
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
                    if bprec < 10:
                        w = epos
                        ech(40)
                        ecopy(base)
                        ech(41)
                        eend()
                        base = w
                    return e_mem_aug(base, 0, n_e, 100, bpk, _L3_op, _L4_rhs, _L5_rbt, _L6_rprec)
                _L11_dpk = ptr_deref(bpk)
                step = ptr_elem_bytes(bpk, 0, 0)
                addr_e = epos
                e_addr_add(base, bprec, n_e, 100, step)
                eend()
                _L12_cv_rhs = e_mat(_L4_rhs, _L6_rprec, _L5_rbt, _L10_rdir) if _L11_dpk else e_conv_to(_L4_rhs, _L6_rprec, _L5_rbt, _L10_rdir, _L7_rhr, _L8_rlo, _L9_rhi, ptr_bt(bpk))
                _L13_s = epos
                e_wr_addr(addr_e, _L12_cv_rhs, bpk, 1)
                eend()
                if _L11_dpk != 0:
                    expr_is_ptr = _L11_dpk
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
                    return _L13_s
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                _L14_eb = ptr_bt(bpk)
                expr_bt = _L14_eb if (1 if _L14_eb != 0 and _L14_eb != 7 else 0) else 1
                expr_sz = bt_size(expr_bt)
                expr_prec = 100
                expr_nonneg = bt_is_uns(expr_bt)
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                set_expr_bt_rng(expr_bt)
                expr_is_var = 0
                return _L13_s
        tok_restore(_L1_saved_ft)
        epos = _L2_saved_epos
    if 1 if tok == 40 and (1 if ft_mode or inl_sp > 0 else 0) else 0:
        _L15_saved_ft = cur_tok_pos()
        _L16_saved_epos = epos
        pd = 1
        _L17_p = cur_tok_pos()
        _L18_pend = cur_tok_end()
        while 1 if _L17_p < _L18_pend and pd > 0 else 0:
            if tok_at(_L17_p) == 40:
                pd += 1
            elif tok_at(_L17_p) == 41:
                pd -= 1
            _L17_p += 1
        if 1 if _L17_p < _L18_pend and tok_at(_L17_p) == 91 else 0:
            n_br = 0
            while 1 if _L17_p < _L18_pend and tok_at(_L17_p) == 91 else 0:
                bd = 1
                _L17_p += 1
                while 1 if _L17_p < _L18_pend and bd > 0 else 0:
                    if tok_at(_L17_p) == 91:
                        bd += 1
                    elif tok_at(_L17_p) == 93:
                        bd -= 1
                    _L17_p += 1
                n_br += 1
            if 1 if _L17_p < _L18_pend and is_assign_op(tok_at(_L17_p)) else 0:
                next_tok()
                _L19_lhs = parse_expr()
                _L19_lhs = e_mat_cur(_L19_lhs)
                lp = expr_is_ptr
                ldim = expr_dim
                lpta = expr_pta
                lprec = expr_prec
                expect(41)
                cur = _L19_lhs
                cur_prec = lprec
                _L20_bpk = lp
                bdim = ldim
                bpta = lpta
                sub_e = 0
                _L21_sub_prec = 100
                bi = 0
                while bi < n_br:
                    expect(91)
                    idx = parse_expr()
                    idx = e_mat_cur(idx)
                    idx_p = expr_is_ptr
                    idx_dim = expr_dim
                    idx_pta = expr_pta
                    idx_prec = expr_prec
                    expect(93)
                    if 1 if (1 if bi == 0 and _L20_bpk == 0 else 0) and idx_p != 0 else 0:
                        tmp_c = cur
                        tmp_p = cur_prec
                        cur = idx
                        cur_prec = idx_prec
                        _L20_bpk = idx_p
                        bdim = idx_dim
                        bpta = idx_pta
                        idx = tmp_c
                        idx_prec = tmp_p
                    if bi < n_br - 1:
                        if 1 if bdim > 0 and (1 if bpta != 0 or _ri(dim_next + bdim * 4) > 0 else 0) else 0:
                            _L22_step = ptr_elem_bytes(_L20_bpk, bdim, bpta)
                            nxt = epos
                            e_addr_add(cur, cur_prec, idx, idx_prec, _L22_step)
                            eend()
                            cur = nxt
                            cur_prec = 10
                            bdim = bdim if bpta else _ri(dim_next + bdim * 4)
                            bpta = 0
                        else:
                            _L23_step = ptr_elem_bytes(_L20_bpk, 0, 0)
                            _L24_addr_e = epos
                            e_addr_add(cur, cur_prec, idx, idx_prec, _L23_step)
                            eend()
                            _L25_nxt = epos
                            e_rd_addr(_L24_addr_e, _L20_bpk, 1)
                            eend()
                            cur = _L25_nxt
                            cur_prec = 100
                            _L20_bpk = ptr_deref(_L20_bpk)
                    else:
                        sub_e = idx
                        _L21_sub_prec = idx_prec
                    bi += 1
                _L26_op = tok
                next_tok()
                _L27_rhs = parse_assign()
                _L28_rbt = expr_bt
                _L29_rprec = expr_prec
                _L30_rhr = expr_has_rng
                _L31_rlo = expr_lo
                _L32_rhi = expr_hi
                _L33_rdir = expr_dirty
                if _L26_op != 61:
                    _L27_rhs = e_mat(_L27_rhs, _L29_rprec, _L28_rbt, _L33_rdir)
                    _L29_rprec = expr_prec
                    if cur_prec < 10:
                        _L34_w = epos
                        ech(40)
                        ecopy(cur)
                        ech(41)
                        eend()
                        cur = _L34_w
                    return e_mem_aug(cur, 0, sub_e, _L21_sub_prec, _L20_bpk, _L26_op, _L27_rhs, _L28_rbt, _L29_rprec)
                _L35_dpk = ptr_deref(_L20_bpk)
                _L36_step = ptr_elem_bytes(_L20_bpk, bdim, bpta)
                _L37_addr_e = epos
                e_addr_add(cur, cur_prec, sub_e, _L21_sub_prec, _L36_step)
                eend()
                _L38_cv_rhs = e_mat(_L27_rhs, _L29_rprec, _L28_rbt, _L33_rdir) if _L35_dpk else e_conv_to(_L27_rhs, _L29_rprec, _L28_rbt, _L33_rdir, _L30_rhr, _L31_rlo, _L32_rhi, ptr_bt(_L20_bpk))
                _L39_s = epos
                e_wr_addr(_L37_addr_e, _L38_cv_rhs, _L20_bpk, 1)
                eend()
                if _L35_dpk != 0:
                    expr_is_ptr = _L35_dpk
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
                    return _L39_s
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                _L40_eb = ptr_bt(_L20_bpk)
                expr_bt = _L40_eb if (1 if _L40_eb != 0 and _L40_eb != 7 else 0) else 1
                expr_sz = bt_size(expr_bt)
                expr_prec = 100
                expr_nonneg = bt_is_uns(expr_bt)
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                set_expr_bt_rng(expr_bt)
                expr_is_var = 0
                return _L39_s
        tok_restore(_L15_saved_ft)
        epos = _L16_saved_epos
    if 1 if tok == 3 and (1 if ft_mode or inl_sp > 0 else 0) else 0:
        _L41_saved_ft = cur_tok_pos()
        name = tok_id
        next_tok()
        if is_assign_op(tok):
            _L42_op = tok
            next_tok()
            _L43_rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            if 1 if n_eu_mod < 120 and (0 if eu_has(eu_mod, n_eu_mod, name) else 1) else 0:
                _wi(eu_mod + ((n_eu_mod := n_eu_mod + 1) - 1) * 4, name)
            _L44_rbt = expr_bt
            _L45_rprec = expr_prec
            _L46_rhr = expr_has_rng
            _L47_rlo = expr_lo
            _L48_rhi = expr_hi
            _L49_rdir = expr_dirty
            if _L42_op != 61:
                _L43_rhs = e_mat(_L43_rhs, _L45_rprec, _L44_rbt, _L49_rdir)
                _L45_rprec = expr_prec
                _L49_rdir = 0
            lpk = is_sym_ptr(name)
            _L50_ldim = get_sym_dim(name)
            _L51_lpta = get_sym_pta(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            lesc = is_loc_esc(name)
            esc_ch = 113 if lpk else bt_rw_ch(0, lbt)
            do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            snr = 1 if (1 if (1 if (0 if lu else 1) and lpk == 0 else 0) and needs_conv(bt_uac(lbt, _L44_rbt), lbt) else 0) else 0
            val_e = 0
            if _L42_op == 61:
                if lpk == 0:
                    val_e = e_conv_to(_L43_rhs, _L45_rprec, _L44_rbt, _L49_rdir, _L46_rhr, _L47_rlo, _L48_rhi, lbt)
                else:
                    val_e = e_mat(_L43_rhs, _L45_rprec, _L44_rbt, _L49_rdir)
            else:
                lhs_e = epos
                if lesc:
                    ech(95)
                    ech(114)
                    ech(esc_ch)
                    ech(40)
                    e_py_ident(name)
                    ech(41)
                else:
                    e_py_ident(name)
                eend()
                if 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L44_rbt) else 0) else 0) and (1 if _L42_op >= 30 and _L42_op <= 33 else 0) else 0:
                    ubt = bt_uac(lbt, _L44_rbt)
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
                    re = e_conv_to(_L43_rhs, _L45_rprec, _L44_rbt, 0, 0, 0, 0, ubt)
                    rp2 = expr_prec
                    raw = epos
                    rawp = 10
                    if _L42_op == 30:
                        ecopy_p(le, lp2, 10)
                        e_s4(32, 43, 32, 0)
                        ecopy_p(re, rp2, 11)
                        rawp = 10
                    elif _L42_op == 31:
                        ecopy_p(le, lp2, 10)
                        e_s4(32, 45, 32, 0)
                        ecopy_p(re, rp2, 11)
                        rawp = 10
                    elif _L42_op == 32:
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
                elif 1 if _L42_op == 30 and lpk != 0 else 0:
                    _L52_step = ptr_elem_bytes(lpk, _L50_ldim, _L51_lpta)
                    val_e = epos
                    ecopy(lhs_e)
                    e_s4(32, 43, 32, 0)
                    e_mul_stride(_L43_rhs, _L45_rprec, _L52_step)
                    eend()
                elif 1 if _L42_op == 31 and lpk != 0 else 0:
                    _L53_step = ptr_elem_bytes(lpk, _L50_ldim, _L51_lpta)
                    val_e = epos
                    ecopy(lhs_e)
                    e_s4(32, 45, 32, 0)
                    if _L53_step > 1:
                        e_mul_stride(_L43_rhs, _L45_rprec, _L53_step)
                    else:
                        ecopy_p(_L43_rhs, _L45_rprec, 11)
                    eend()
                elif 1 if do_t and (1 if (1 if (1 if (1 if (1 if _L42_op == 30 or _L42_op == 31 else 0) or _L42_op == 32 else 0) or _L42_op == 33 else 0) or _L42_op == 35 else 0) or _L42_op == 36 else 0) else 0:
                    is_bi_t = 1 if lbt >= 1000 else 0
                    raw_t = epos
                    if _L42_op == 35:
                        if 0 if is_bi_t else 1:
                            e_s6(95, 115, 104, 108, 51, 50)
                            ech(40)
                        else:
                            e_s6(95, 115, 104, 108, 115, 40)
                        ecopy(lhs_e)
                        ech(44)
                        ech(32)
                        ecopy(_L43_rhs)
                        if is_bi_t:
                            ech(44)
                            ech(32)
                            e_int(ln)
                        ech(41)
                    elif _L42_op == 36:
                        if 0 if is_bi_t else 1:
                            e_s6(95, 115, 104, 114, 51, 50)
                            ech(40)
                        else:
                            e_s6(95, 115, 104, 114, 115, 40)
                        ecopy(lhs_e)
                        ech(44)
                        ech(32)
                        ecopy(_L43_rhs)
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
                        if _L42_op == 33:
                            e_s6(95, 99, 100, 105, 118, 40)
                            ecopy(lhs_e)
                            ech(44)
                            ech(32)
                            ecopy(_L43_rhs)
                            ech(41)
                        else:
                            ecopy(lhs_e)
                            if _L42_op == 30:
                                e_s4(32, 43, 32, 0)
                            elif _L42_op == 31:
                                e_s4(32, 45, 32, 0)
                            else:
                                e_s4(32, 42, 32, 0)
                            ecopy_p(_L43_rhs, _L45_rprec, 12 if _L42_op == 32 else 11)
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
                elif 1 if (1 if lu and opt_trap else 0) and (1 if _L42_op == 35 or _L42_op == 36 else 0) else 0:
                    is_bi_u = 1 if lbt >= 1000 else 0
                    raw_u = epos
                    if _L42_op == 35:
                        e_s6(95, 115, 104, 108, 117, 40)
                    else:
                        e_s6(95, 115, 104, 114, 117, 40)
                    ecopy(lhs_e)
                    ech(44)
                    ech(32)
                    ecopy(_L43_rhs)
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
                    _L54_raw = epos
                    _L55_rawp = 10
                    if _L42_op == 30:
                        ecopy(lhs_e)
                        e_s4(32, 43, 32, 0)
                        ecopy_p(_L43_rhs, _L45_rprec, 11)
                        _L55_rawp = 10
                    elif _L42_op == 31:
                        ecopy(lhs_e)
                        e_s4(32, 45, 32, 0)
                        ecopy_p(_L43_rhs, _L45_rprec, 11)
                        _L55_rawp = 10
                    elif _L42_op == 32:
                        ecopy(lhs_e)
                        e_s4(32, 42, 32, 0)
                        ecopy_p(_L43_rhs, _L45_rprec, 12)
                        _L55_rawp = 11
                    elif _L42_op == 33:
                        e_s6(95, 99, 100, 105, 118, 40)
                        ecopy(lhs_e)
                        ech(44)
                        ech(32)
                        ecopy(_L43_rhs)
                        ech(41)
                        _L55_rawp = 100
                    elif _L42_op == 34:
                        e_s6(95, 99, 109, 111, 100, 40)
                        ecopy(lhs_e)
                        ech(44)
                        ech(32)
                        ecopy(_L43_rhs)
                        ech(41)
                        _L55_rawp = 100
                    elif _L42_op == 35:
                        ecopy(lhs_e)
                        e_s4(32, 60, 60, 32)
                        ecopy_p(_L43_rhs, _L45_rprec, 10)
                        _L55_rawp = 9
                    elif _L42_op == 36:
                        ecopy(lhs_e)
                        e_s4(32, 62, 62, 32)
                        ecopy_p(_L43_rhs, _L45_rprec, 10)
                        _L55_rawp = 9
                    elif _L42_op == 141:
                        ecopy(lhs_e)
                        e_s4(32, 38, 32, 0)
                        ecopy_p(_L43_rhs, _L45_rprec, 8)
                        _L55_rawp = 8
                    elif _L42_op == 142:
                        ecopy(lhs_e)
                        e_s4(32, 124, 32, 0)
                        ecopy_p(_L43_rhs, _L45_rprec, 6)
                        _L55_rawp = 6
                    else:
                        ecopy(lhs_e)
                        e_s4(32, 94, 32, 0)
                        ecopy_p(_L43_rhs, _L45_rprec, 7)
                        _L55_rawp = 7
                    eend()
                    if 1 if (1 if lu and _L42_op != 141 else 0) or snr else 0:
                        val_e = epos
                        e_wrap_bt(_L54_raw, _L55_rawp, lbt)
                        eend()
                    else:
                        val_e = _L54_raw
            _L56_s = epos
            if lesc:
                ech(95)
                ech(119)
                ech(esc_ch)
                ech(40)
                e_py_ident(name)
                ech(44)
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
            expr_dim = _L50_ldim
            expr_pta = _L51_lpta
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
            return _L56_s
        if tok == 91:
            _L57_p = cur_tok_pos()
            _L58_pend = cur_tok_end()
            _L59_n_br = 0
            while 1:
                _L60_depth = 1
                while 1 if _L57_p < _L58_pend and _L60_depth > 0 else 0:
                    if tok_at(_L57_p) == 91:
                        _L60_depth += 1
                    elif tok_at(_L57_p) == 93:
                        _L60_depth -= 1
                    _L57_p += 1
                _L59_n_br += 1
                if 1 if _L57_p < _L58_pend and tok_at(_L57_p) == 91 else 0:
                    _L57_p += 1
                    continue
                break
            if 1 if _L57_p < _L58_pend and is_assign_op(tok_at(_L57_p)) else 0:
                apk = is_sym_ptr(name)
                adim = get_sym_dim(name)
                apta = get_sym_pta(name)
                ach = 113 if apk else bt_rw_ch(0, get_sym_bt(name))
                arr_e = epos
                if is_loc_esc(name):
                    ech(95)
                    ech(114)
                    ech(ach)
                    ech(40)
                    e_py_ident(name)
                    ech(41)
                else:
                    e_py_ident(name)
                eend()
                base_e = arr_e
                base_prec = 100
                base_var = 0 if is_loc_esc(name) else 1
                _L61_sub_e = 0
                _L62_sub_prec = 100
                _L63_bi = 0
                while _L63_bi < _L59_n_br:
                    expect(91)
                    _L64_idx = parse_expr()
                    _L64_idx = e_mat_cur(_L64_idx)
                    _L65_idx_p = expr_is_ptr
                    _L66_idx_dim = expr_dim
                    _L67_idx_pta = expr_pta
                    _L68_idx_prec = expr_prec
                    expect(93)
                    if 1 if (1 if _L63_bi == 0 and apk == 0 else 0) and _L65_idx_p != 0 else 0:
                        tmp_e = base_e
                        _L69_tmp_p = base_prec
                        base_e = _L64_idx
                        base_prec = _L68_idx_prec
                        base_var = 0
                        _L64_idx = tmp_e
                        _L68_idx_prec = _L69_tmp_p
                        apk = _L65_idx_p
                        adim = _L66_idx_dim
                        apta = _L67_idx_pta
                    if _L63_bi < _L59_n_br - 1:
                        if 1 if adim > 0 and (1 if apta != 0 or _ri(dim_next + adim * 4) > 0 else 0) else 0:
                            _L70_step = ptr_elem_bytes(apk, adim, apta)
                            _L71_nxt = epos
                            e_addr_add(base_e, base_prec, _L64_idx, _L68_idx_prec, _L70_step)
                            eend()
                            base_e = _L71_nxt
                            base_prec = 10
                            base_var = 0
                            adim = adim if apta else _ri(dim_next + adim * 4)
                            apta = 0
                        else:
                            _L72_step = ptr_elem_bytes(apk, 0, 0)
                            _L73_addr_e = epos
                            e_addr_add(base_e, base_prec, _L64_idx, _L68_idx_prec, _L72_step)
                            eend()
                            _L74_nxt = epos
                            e_rd_addr(_L73_addr_e, apk, 1)
                            eend()
                            base_e = _L74_nxt
                            base_prec = 100
                            base_var = 0
                            apk = ptr_deref(apk)
                    else:
                        _L61_sub_e = _L64_idx
                        _L62_sub_prec = _L68_idx_prec
                    _L63_bi += 1
                _L75_op = tok
                next_tok()
                _L76_rhs = parse_assign()
                _L77_rbt = expr_bt
                _L78_rprec = expr_prec
                _L79_rhr = expr_has_rng
                _L80_rlo = expr_lo
                _L81_rhi = expr_hi
                _L82_rdir = expr_dirty
                if _L75_op != 61:
                    _L76_rhs = e_mat(_L76_rhs, _L78_rprec, _L77_rbt, _L82_rdir)
                    _L78_rprec = expr_prec
                    if base_prec < 10:
                        _L83_w = epos
                        ech(40)
                        ecopy(base_e)
                        ech(41)
                        eend()
                        base_e = _L83_w
                    return e_mem_aug(base_e, base_var, _L61_sub_e, _L62_sub_prec, apk, _L75_op, _L76_rhs, _L77_rbt, _L78_rprec)
                _L84_dpk = ptr_deref(apk)
                _L85_step = ptr_elem_bytes(apk, adim, apta)
                _L86_addr_e = epos
                e_addr_add(base_e, base_prec, _L61_sub_e, _L62_sub_prec, _L85_step)
                eend()
                _L87_cv_rhs = e_mat(_L76_rhs, _L78_rprec, _L77_rbt, _L82_rdir) if _L84_dpk else e_conv_to(_L76_rhs, _L78_rprec, _L77_rbt, _L82_rdir, _L79_rhr, _L80_rlo, _L81_rhi, ptr_bt(apk))
                _L88_s = epos
                e_wr_addr(_L86_addr_e, _L87_cv_rhs, apk, 1)
                eend()
                if _L84_dpk != 0:
                    expr_is_ptr = _L84_dpk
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
                    return _L88_s
                expr_is_ptr = 0
                expr_dim = 0
                expr_pta = 0
                _L89_eb = ptr_bt(apk)
                expr_bt = _L89_eb if (1 if _L89_eb != 0 and _L89_eb != 7 else 0) else 1
                expr_sz = bt_size(expr_bt)
                expr_prec = 100
                expr_nonneg = bt_is_uns(expr_bt)
                expr_is_const = 0
                expr_dirty = 0
                expr_dmul = 0
                set_expr_bt_rng(expr_bt)
                expr_is_var = 0
                return _L88_s
        tok_restore(_L41_saved_ft)
    return parse_ternary()

def parse_expr():
    global expr_is_const, expr_dirty, expr_dmul, expr_prec, expr_is_var
    a = parse_assign()
    if tok != 44:
        return a
    a = e_mat_cur(a)
    cap = 16
    ce = _malloc(cap * 4, 8059)
    n = 0
    _wi(ce + ((n := n + 1) - 1) * 4, a)
    while tok == 44:
        next_tok()
        eu_reset()
        b = parse_assign()
        b = e_mat_cur(b)
        if n >= cap:
            cap = cap * 2
            ce = grow_i32(ce, n, cap)
        _wi(ce + ((n := n + 1) - 1) * 4, b)
    s = epos
    ech(40)
    i = 0
    while i < n:
        if i > 0:
            ech(44)
            ech(32)
        ecopy(_ri(ce + i * 4))
        i += 1
    e_s6(41, 91, 45, 49, 93, 0)
    eend()
    _free(ce, 8080)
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
        if tok == 61:
            next_tok()
            rhs = parse_assign()
            rbt = expr_bt
            rprec = expr_prec
            rhr = expr_has_rng
            rlo = expr_lo
            rhi = expr_hi
            rdir = expr_dirty
            dpk = ptr_deref(lptr_bt)
            ch = bt_rw_ch(lptr_bt, 1)
            o_ch(95)
            o_ch(119)
            o_ch(ch)
            o_ch(40)
            print_ebuf(lhs)
            o_str(_str(b", "))
            if dpk != 0:
                rhs = e_mat(rhs, rprec, rbt, rdir)
                print_ebuf(rhs)
            else:
                o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(lptr_bt))
            o_ch(41)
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
        next_tok()
        if tok == 91:
            depth = 1
            p = ft_pos
            while 1 if p < n_ft and depth > 0 else 0:
                if _ri(ft_tok + p * 4) == 91:
                    depth += 1
                elif _ri(ft_tok + p * 4) == 93:
                    depth -= 1
                p += 1
            if 1 if p < n_ft and _ri(ft_tok + p * 4) == 61 else 0:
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
                _L10_dpk = ptr_deref(bpk)
                _L11_ch = bt_rw_ch(bpk, 1)
                step = ptr_elem_bytes(bpk, 0, 0)
                o_ch(95)
                o_ch(119)
                o_ch(_L11_ch)
                o_ch(40)
                o_addr_add(base, bprec, n_e, 100, step)
                o_str(_str(b", "))
                if _L10_dpk != 0:
                    _L3_rhs = e_mat(_L3_rhs, _L5_rprec, _L4_rbt, _L9_rdir)
                    print_ebuf(_L3_rhs)
                else:
                    o_conv_to(_L3_rhs, _L5_rprec, _L4_rbt, _L9_rdir, _L6_rhr, _L7_rlo, _L8_rhi, ptr_bt(bpk))
                o_ch(41)
                return
        ft_restore(_L1_saved_ft)
        epos = _L2_saved_epos
    if tok == 3:
        _L12_saved_ft = ft_pos
        name = tok_id
        next_tok()
        if 1 if opt_compact and tok == 40 else 0:
            is_emp_call = 0
            if pool_eq_lit(name, 102, 114, 101, 101, 0, 0, 0, 0):
                is_emp_call = 1
            else:
                efi = find_fn(name)
                if 1 if (1 if efi >= 0 and _ri(fn_def + efi * 4) == 1 else 0) and _ri(fn_is_empty + efi * 4) else 0:
                    is_emp_call = 1
            if is_emp_call:
                p_scan = ft_pos
                pd = 1
                while 1 if p_scan < n_ft and pd > 0 else 0:
                    if _ri(ft_tok + p_scan * 4) == 40:
                        pd += 1
                    elif _ri(ft_tok + p_scan * 4) == 41:
                        pd -= 1
                    p_scan += 1
                if 1 if p_scan < n_ft and (1 if (1 if _ri(ft_tok + p_scan * 4) == 59 or _ri(ft_tok + p_scan * 4) == 41 else 0) or _ri(ft_tok + p_scan * 4) == 44 else 0) else 0:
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
                                qt = _ri(ft_tok + qi * 4)
                                if 1 if (1 if (1 if (1 if qt == 61 or qt == 28 else 0) or qt == 29 else 0) or (1 if qt >= 30 and qt <= 36 else 0) else 0) or (1 if qt >= 141 and qt <= 143 else 0) else 0:
                                    has_se = 1
                                    break
                                if 1 if (1 if qt == 3 and qi + 1 < a_end else 0) and _ri(ft_tok + (qi + 1) * 4) == 40 else 0:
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
                if lesc:
                    ech_c = 113 if vpk else bt_rw_ch(0, vbt)
                    o_ch(95)
                    o_ch(119)
                    o_ch(ech_c)
                    o_ch(40)
                    print_py_ident(name)
                    o_str(_str(b", "))
                    if vpk != 0:
                        _L13_step = ptr_elem_bytes(vpk, vdim, vpta)
                        o_str(_str(b"_rq("))
                        print_py_ident(name)
                        o_ch(41)
                        if is_inc:
                            o_str(_str(b" + "))
                        else:
                            o_str(_str(b" - "))
                        o_int(_L13_step)
                    elif vu:
                        o_str(_str(b"(_r"))
                        o_ch(ech_c)
                        o_ch(40)
                        print_py_ident(name)
                        o_ch(41)
                        if is_inc:
                            o_str(_str(b" + 1) & "))
                        else:
                            o_str(_str(b" - 1) & "))
                        o_mask(vn)
                    elif bt_is_fp(vbt):
                        if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                            o_str(_str(b"_f32("))
                        o_str(_str(b"_r"))
                        o_ch(ech_c)
                        o_ch(40)
                        print_py_ident(name)
                        o_ch(41)
                        if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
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
                            o_str(_str(b"_chk32("))
                        else:
                            o_str(_str(b"_chks("))
                        o_str(_str(b"_r"))
                        o_ch(ech_c)
                        o_ch(40)
                        print_py_ident(name)
                        o_ch(41)
                        if is_inc:
                            o_str(_str(b" + 1"))
                        else:
                            o_str(_str(b" - 1"))
                        if vn != 32:
                            o_str(_str(b", "))
                            o_int(vn)
                        o_ch(41)
                    else:
                        o_str(_str(b"_r"))
                        o_ch(ech_c)
                        o_ch(40)
                        print_py_ident(name)
                        o_ch(41)
                        if is_inc:
                            o_str(_str(b" + 1"))
                        else:
                            o_str(_str(b" - 1"))
                    o_ch(41)
                    return
                print_py_ident(name)
                if vpk != 0:
                    _L14_step = ptr_elem_bytes(vpk, vdim, vpta)
                    if is_inc:
                        o_str(_str(b" += "))
                    else:
                        o_str(_str(b" -= "))
                    o_int(_L14_step)
                elif vu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    if is_inc:
                        o_str(_str(b" + 1) & "))
                    else:
                        o_str(_str(b" - 1) & "))
                    o_mask(vn)
                elif bt_is_fp(vbt):
                    o_str(_str(b" = "))
                    print_py_ident(name)
                    if is_inc:
                        o_str(_str(b" + "))
                    else:
                        o_str(_str(b" - "))
                    if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                        _L15_id = f32_intern_cstr(_str(b"1.0"))
                        o_str(_str(b"_F"))
                        o_int(_L15_id)
                    else:
                        o_str(_str(b"1.0"))
                elif do_t:
                    if vn == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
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
            _L16_rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            _L17_rbt = expr_bt
            _L18_rprec = expr_prec
            _L19_rhr = expr_has_rng
            _L20_rlo = expr_lo
            _L21_rhi = expr_hi
            _L22_rdir = expr_dirty
            if op != 61:
                _L16_rhs = e_mat(_L16_rhs, _L18_rprec, _L17_rbt, _L22_rdir)
                _L18_rprec = expr_prec
                _L22_rdir = 0
            _L23_lesc = is_loc_esc(name)
            lpk = is_sym_ptr(name)
            ldim = get_sym_dim(name)
            lpta = get_sym_pta(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            _L24_do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            snr = 1 if (1 if (1 if (0 if lu else 1) and lpk == 0 else 0) and needs_conv(bt_uac(lbt, _L17_rbt), lbt) else 0) else 0
            if _L23_lesc:
                _L25_ech_c = 113 if lpk else bt_rw_ch(0, lbt)
                o_ch(95)
                o_ch(119)
                o_ch(_L25_ech_c)
                o_ch(40)
                print_py_ident(name)
                o_str(_str(b", "))
                if op == 61:
                    if lpk == 0:
                        o_conv_to(_L16_rhs, _L18_rprec, _L17_rbt, _L22_rdir, _L19_rhr, _L20_rlo, _L21_rhi, lbt)
                    else:
                        _L16_rhs = e_mat(_L16_rhs, _L18_rprec, _L17_rbt, _L22_rdir)
                        print_ebuf(_L16_rhs)
                else:
                    lhs_e = epos
                    ech(95)
                    ech(114)
                    ech(_L25_ech_c)
                    ech(40)
                    e_py_ident(name)
                    ech(41)
                    eend()
                    if 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L17_rbt) else 0) else 0) and (1 if op >= 30 and op <= 33 else 0) else 0:
                        ubt = bt_uac(lbt, _L17_rbt)
                        le = lhs_e
                        if 1 if lbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                            le = epos
                            e_s4(95, 102, 51, 50)
                            ech(40)
                            ecopy(lhs_e)
                            ech(41)
                            eend()
                        le = e_conv_to(le, 100, lbt, 0, 0, 0, 0, ubt)
                        lp2 = expr_prec
                        re = e_conv_to(_L16_rhs, _L18_rprec, _L17_rbt, 0, 0, 0, 0, ubt)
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
                        o_conv_to(raw, rawp, ubt, 0, 0, 0, 0, lbt)
                    elif 1 if op == 30 and lpk != 0 else 0:
                        _L26_step = ptr_elem_bytes(lpk, ldim, lpta)
                        print_ebuf(lhs_e)
                        o_str(_str(b" + "))
                        o_mul_stride(_L16_rhs, _L18_rprec, _L26_step)
                    elif 1 if op == 31 and lpk != 0 else 0:
                        _L27_step = ptr_elem_bytes(lpk, ldim, lpta)
                        print_ebuf(lhs_e)
                        o_str(_str(b" - "))
                        if _L27_step > 1:
                            o_mul_stride(_L16_rhs, _L18_rprec, _L27_step)
                        elif _L18_rprec < 11:
                            o_ch(40)
                            print_ebuf(_L16_rhs)
                            o_ch(41)
                        else:
                            print_ebuf(_L16_rhs)
                    else:
                        _L28_raw = epos
                        _L29_rawp = 10
                        if op == 30:
                            ecopy(lhs_e)
                            e_s4(32, 43, 32, 0)
                            ecopy_p(_L16_rhs, _L18_rprec, 11)
                            _L29_rawp = 10
                        elif op == 31:
                            ecopy(lhs_e)
                            e_s4(32, 45, 32, 0)
                            ecopy_p(_L16_rhs, _L18_rprec, 11)
                            _L29_rawp = 10
                        elif op == 32:
                            ecopy(lhs_e)
                            e_s4(32, 42, 32, 0)
                            ecopy_p(_L16_rhs, _L18_rprec, 12)
                            _L29_rawp = 11
                        elif op == 33:
                            e_s6(95, 99, 100, 105, 118, 40)
                            ecopy(lhs_e)
                            ech(44)
                            ech(32)
                            ecopy(_L16_rhs)
                            ech(41)
                            _L29_rawp = 100
                        elif op == 34:
                            e_s6(95, 99, 109, 111, 100, 40)
                            ecopy(lhs_e)
                            ech(44)
                            ech(32)
                            ecopy(_L16_rhs)
                            ech(41)
                            _L29_rawp = 100
                        elif op == 35:
                            ecopy(lhs_e)
                            e_s4(32, 60, 60, 32)
                            ecopy_p(_L16_rhs, _L18_rprec, 10)
                            _L29_rawp = 9
                        elif op == 36:
                            ecopy(lhs_e)
                            e_s4(32, 62, 62, 32)
                            ecopy_p(_L16_rhs, _L18_rprec, 10)
                            _L29_rawp = 9
                        elif op == 141:
                            ecopy(lhs_e)
                            e_s4(32, 38, 32, 0)
                            ecopy_p(_L16_rhs, _L18_rprec, 8)
                            _L29_rawp = 8
                        elif op == 142:
                            ecopy(lhs_e)
                            e_s4(32, 124, 32, 0)
                            ecopy_p(_L16_rhs, _L18_rprec, 6)
                            _L29_rawp = 6
                        else:
                            ecopy(lhs_e)
                            e_s4(32, 94, 32, 0)
                            ecopy_p(_L16_rhs, _L18_rprec, 7)
                            _L29_rawp = 7
                        eend()
                        if 1 if _L24_do_t and (1 if (1 if (1 if op == 30 or op == 31 else 0) or op == 32 else 0) or op == 33 else 0) else 0:
                            if ln == 32:
                                o_str(_str(b"_chk32("))
                            else:
                                o_str(_str(b"_chks("))
                            print_ebuf(_L28_raw)
                            if ln != 32:
                                o_str(_str(b", "))
                                o_int(ln)
                            o_ch(41)
                        elif 1 if _L24_do_t and (1 if op == 35 or op == 36 else 0) else 0:
                            if op == 35:
                                if ln == 32:
                                    o_str(_str(b"_shl32("))
                                else:
                                    o_str(_str(b"_shls("))
                            else:
                                if ln == 32:
                                    o_str(_str(b"_shr32("))
                                else:
                                    o_str(_str(b"_shrs("))
                            print_ebuf(lhs_e)
                            o_str(_str(b", "))
                            print_ebuf(_L16_rhs)
                            if ln != 32:
                                o_str(_str(b", "))
                                o_int(ln)
                            o_ch(41)
                        elif 1 if (1 if lu and opt_trap else 0) and (1 if op == 35 or op == 36 else 0) else 0:
                            if op == 35:
                                o_str(_str(b"_shlu("))
                            else:
                                o_str(_str(b"_shru("))
                            print_ebuf(lhs_e)
                            o_str(_str(b", "))
                            print_ebuf(_L16_rhs)
                            o_str(_str(b", "))
                            o_int(ln)
                            o_ch(41)
                        elif 1 if (1 if lu and op != 141 else 0) or snr else 0:
                            o_wrap_bt(_L28_raw, _L29_rawp, lbt)
                        else:
                            print_ebuf(_L28_raw)
                o_ch(41)
                return
            print_py_ident(name)
            if op == 61:
                if lpk == 0:
                    o_str(_str(b" = "))
                    o_conv_to(_L16_rhs, _L18_rprec, _L17_rbt, _L22_rdir, _L19_rhr, _L20_rlo, _L21_rhi, lbt)
                    s_li = find_loc(name)
                    if 1 if s_li >= 0 and is_ssa_loc(name) else 0:
                        if 1 if (1 if _L19_rhr and (0 if _L22_rdir else 1) else 0) and (1 if (0 if needs_conv(_L17_rbt, lbt) else 1) or rng_fits_bt(_L20_rlo, _L21_rhi, lbt) else 0) else 0:
                            _wi(loc_has_rng + s_li * 4, 1)
                            _wi(loc_rlo + s_li * 4, _L20_rlo if _L20_rlo < 0 else 0)
                            _wi(loc_rhi + s_li * 4, _L21_rhi if _L21_rhi > 0 else 0)
                        elif bt_has_safe_rng(lbt):
                            _wi(loc_has_rng + s_li * 4, 1)
                            _wi(loc_rlo + s_li * 4, bt_rng_lo(lbt))
                            _wi(loc_rhi + s_li * 4, bt_rng_hi(lbt))
                        else:
                            _wi(loc_has_rng + s_li * 4, 0)
                else:
                    _L16_rhs = e_mat(_L16_rhs, _L18_rprec, _L17_rbt, _L22_rdir)
                    o_str(_str(b" = "))
                    print_ebuf(_L16_rhs)
            elif 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L17_rbt) else 0) else 0) and (1 if op >= 30 and op <= 33 else 0) else 0:
                _L30_ubt = bt_uac(lbt, _L17_rbt)
                _L31_le = epos
                e_py_ident(name)
                eend()
                _L31_le = e_conv_to(_L31_le, 100, lbt, 0, 0, 0, 0, _L30_ubt)
                _L32_lp2 = expr_prec
                _L33_re = e_conv_to(_L16_rhs, _L18_rprec, _L17_rbt, 0, 0, 0, 0, _L30_ubt)
                _L34_rp2 = expr_prec
                _L35_raw = epos
                _L36_rawp = 10
                if op == 30:
                    ecopy_p(_L31_le, _L32_lp2, 10)
                    e_s4(32, 43, 32, 0)
                    ecopy_p(_L33_re, _L34_rp2, 11)
                    _L36_rawp = 10
                elif op == 31:
                    ecopy_p(_L31_le, _L32_lp2, 10)
                    e_s4(32, 45, 32, 0)
                    ecopy_p(_L33_re, _L34_rp2, 11)
                    _L36_rawp = 10
                elif op == 32:
                    ecopy_p(_L31_le, _L32_lp2, 11)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(_L33_re, _L34_rp2, 12)
                    _L36_rawp = 11
                else:
                    if 1 if _L30_ubt == 9 or opt_float_eval_double else 0:
                        e_s6(95, 102, 100, 105, 118, 40)
                        ecopy(_L31_le)
                        ech(44)
                        ech(32)
                        ecopy(_L33_re)
                        ech(41)
                        _L36_rawp = 100
                    else:
                        ecopy_p(_L31_le, _L32_lp2, 11)
                        e_s4(32, 47, 32, 0)
                        ecopy_p(_L33_re, _L34_rp2, 12)
                        _L36_rawp = 11
                eend()
                o_str(_str(b" = "))
                o_conv_to(_L35_raw, _L36_rawp, _L30_ubt, 0, 0, 0, 0, lbt)
            elif op == 30:
                if lpk != 0:
                    _L37_step = ptr_elem_bytes(lpk, ldim, lpta)
                    o_str(_str(b" += "))
                    o_mul_stride(_L16_rhs, _L18_rprec, _L37_step)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" + "))
                    if _L18_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" + "))
                    if _L18_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L24_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    o_str(_str(b" + "))
                    print_ebuf(_L16_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" += "))
                    print_ebuf(_L16_rhs)
            elif op == 31:
                if lpk != 0:
                    _L38_step = ptr_elem_bytes(lpk, ldim, lpta)
                    o_str(_str(b" -= "))
                    o_mul_stride(_L16_rhs, _L18_rprec, _L38_step)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" - "))
                    if _L18_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" - "))
                    if _L18_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L24_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    o_str(_str(b" - "))
                    print_ebuf(_L16_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" -= "))
                    print_ebuf(_L16_rhs)
            elif op == 32:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" * "))
                    if _L18_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" * "))
                    if _L18_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L24_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    o_str(_str(b" * "))
                    print_ebuf(_L16_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" *= "))
                    print_ebuf(_L16_rhs)
            elif op == 33:
                _L39_raw = epos
                e_s6(95, 99, 100, 105, 118, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(_L16_rhs)
                ech(41)
                eend()
                if _L24_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_ebuf(_L39_raw)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                elif 1 if lu or snr else 0:
                    o_str(_str(b" = "))
                    o_wrap_bt(_L39_raw, 100, lbt)
                else:
                    o_str(_str(b" = "))
                    print_ebuf(_L39_raw)
            elif op == 34:
                _L40_raw = epos
                e_s6(95, 99, 109, 111, 100, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(_L16_rhs)
                ech(41)
                eend()
                if 1 if lu or snr else 0:
                    o_str(_str(b" = "))
                    o_wrap_bt(_L40_raw, 100, lbt)
                else:
                    o_str(_str(b" = "))
                    print_ebuf(_L40_raw)
            elif op == 35:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shlu("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L16_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" << "))
                    if _L18_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif _L24_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shl32("))
                    else:
                        o_str(_str(b" = _shls("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L16_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" << "))
                    if _L18_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" <<= "))
                    print_ebuf(_L16_rhs)
            elif op == 36:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shru("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L16_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif _L24_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shr32("))
                    else:
                        o_str(_str(b" = _shrs("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L16_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" >> "))
                    if _L18_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" >>= "))
                    print_ebuf(_L16_rhs)
            elif op == 141:
                if snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" & "))
                    if _L18_rprec < 8:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" &= "))
                    print_ebuf(_L16_rhs)
            elif op == 142:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" | "))
                    if _L18_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" | "))
                    if _L18_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" |= "))
                    print_ebuf(_L16_rhs)
            else:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" ^ "))
                    if _L18_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" ^ "))
                    if _L18_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L16_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L16_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" ^= "))
                    print_ebuf(_L16_rhs)
            return
        if tok == 91:
            _L41_p = ft_pos
            n_br = 0
            while 1:
                _L42_depth = 1
                while 1 if _L41_p < n_ft and _L42_depth > 0 else 0:
                    if _ri(ft_tok + _L41_p * 4) == 91:
                        _L42_depth += 1
                    elif _ri(ft_tok + _L41_p * 4) == 93:
                        _L42_depth -= 1
                    _L41_p += 1
                n_br += 1
                if 1 if _L41_p < n_ft and _ri(ft_tok + _L41_p * 4) == 91 else 0:
                    _L41_p += 1
                    continue
                break
            if 1 if _L41_p < n_ft and _ri(ft_tok + _L41_p * 4) == 61 else 0:
                apk = is_sym_ptr(name)
                adim = get_sym_dim(name)
                apta = get_sym_pta(name)
                ach = 113 if apk else bt_rw_ch(0, get_sym_bt(name))
                cur = epos
                if is_loc_esc(name):
                    ech(95)
                    ech(114)
                    ech(ach)
                    ech(40)
                    e_py_ident(name)
                    ech(41)
                else:
                    e_py_ident(name)
                eend()
                cur_prec = 100
                sub = 0
                _L43_sub_prec = 100
                bi = 0
                while bi < n_br:
                    expect(91)
                    idx = parse_expr()
                    idx = e_mat_cur(idx)
                    idx_p = expr_is_ptr
                    idx_dim = expr_dim
                    idx_pta = expr_pta
                    idx_prec = expr_prec
                    expect(93)
                    if 1 if (1 if bi == 0 and apk == 0 else 0) and idx_p != 0 else 0:
                        tmp_c = cur
                        tmp_p = cur_prec
                        cur = idx
                        cur_prec = idx_prec
                        idx = tmp_c
                        idx_prec = tmp_p
                        apk = idx_p
                        adim = idx_dim
                        apta = idx_pta
                    if bi < n_br - 1:
                        if 1 if adim > 0 and (1 if apta != 0 or _ri(dim_next + adim * 4) > 0 else 0) else 0:
                            _L44_step = ptr_elem_bytes(apk, adim, apta)
                            nxt = epos
                            e_addr_add(cur, cur_prec, idx, idx_prec, _L44_step)
                            eend()
                            cur = nxt
                            cur_prec = 10
                            adim = adim if apta else _ri(dim_next + adim * 4)
                            apta = 0
                        else:
                            _L45_step = ptr_elem_bytes(apk, 0, 0)
                            addr_e = epos
                            e_addr_add(cur, cur_prec, idx, idx_prec, _L45_step)
                            eend()
                            _L46_nxt = epos
                            e_rd_addr(addr_e, apk, 1)
                            eend()
                            cur = _L46_nxt
                            cur_prec = 100
                            apk = ptr_deref(apk)
                    else:
                        sub = idx
                        _L43_sub_prec = idx_prec
                    bi += 1
                expect(61)
                _L47_rhs = parse_assign()
                _L48_rbt = expr_bt
                _L49_rprec = expr_prec
                _L50_rhr = expr_has_rng
                _L51_rlo = expr_lo
                _L52_rhi = expr_hi
                _L53_rdir = expr_dirty
                _L54_dpk = ptr_deref(apk)
                _L55_ch = bt_rw_ch(apk, 1)
                _L56_step = ptr_elem_bytes(apk, adim, apta)
                o_ch(95)
                o_ch(119)
                o_ch(_L55_ch)
                o_ch(40)
                o_addr_add(cur, cur_prec, sub, _L43_sub_prec, _L56_step)
                o_str(_str(b", "))
                if _L54_dpk != 0:
                    _L47_rhs = e_mat(_L47_rhs, _L49_rprec, _L48_rbt, _L53_rdir)
                    print_ebuf(_L47_rhs)
                else:
                    o_conv_to(_L47_rhs, _L49_rprec, _L48_rbt, _L53_rdir, _L50_rhr, _L51_rlo, _L52_rhi, ptr_bt(apk))
                o_ch(41)
                return
        ft_restore(_L12_saved_ft)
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
        stride = stride * _ri(dims + di * 4)
        di += 1
    cur_len = _ri(dims + lvl * 4)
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
        elif 1 if (1 if (1 if (1 if tok == 2 and parr_pk == 0 else 0) and lvl + 1 < ndims else 0) and _ri(dims + (ndims - 1) * 4) > 0 else 0) and bt_bits(bt) == 8 else 0:
            row_n = _ri(dims + (ndims - 1) * 4)
            si = 0
            while 1 if si < str_len and si < row_n else 0:
                cv = _ri(str_buf + si * 4) & 255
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
                pk = ptr_add_star(pk, bt)
                next_tok()
                if tok == 137:
                    next_tok()
            name = 0
            if tok == 40:
                next_tok()
                while tok == 42:
                    pk = ptr_add_star(pk, bt)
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
            dims = _salloc(64, _stk)
            ndims = 0
            while tok == 91:
                next_tok()
                dv = 0
                if tok != 93:
                    dv = pc_bor()
                expect(93)
                if ndims < 16:
                    _wi(dims + ((ndims := ndims + 1) - 1) * 4, dv)
            if 1 if ndims > 0 and (0 if is_pta else 1) else 0:
                pk = ptr_add_star(pk, bt)
            add_td(name, bt, pk)
            if ndims > 0:
                _wi(td_dim + (n_td - 1) * 4, dim_build(dims, 0, ndims))
                _wi(td_pta + (n_td - 1) * 4, is_pta)
            if tok == 44:
                next_tok()
                continue
            break
        expect(59)
    finally:
        _sfree(_stk)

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
                pk = ptr_add_star(pk, bt)
                next_tok()
                if tok == 137:
                    next_tok()
            name = 0
            if tok == 40:
                next_tok()
                while tok == 42:
                    pk = ptr_add_star(pk, bt)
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
            dims = _salloc(64, _stk)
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
                    _wi(dims + ((ndims := ndims + 1) - 1) * 4, dv)
            arr_n = 0
            elem_is_ptr = 0
            sym_dim = base_dim
            sym_pta = is_pta
            if 1 if is_pta and ndims > 0 else 0:
                sym_dim = dim_build(dims, 0, ndims)
                sym_pta = 1
                arr_n = 0
                unsized_arr = 0
            elif ndims == 1:
                arr_n = _ri(dims + 0 * 4)
                if pk != 0:
                    elem_is_ptr = 1
                pk = ptr_add_star(pk, bt)
            elif ndims >= 2:
                if pk != 0:
                    elem_is_ptr = 1
                pk = ptr_add_star(pk, bt)
                if 0 if unsized_arr else 1:
                    sym_dim = dim_build(dims, 0, ndims)
                    arr_n = dim_total(sym_dim)
            elif 1 if base_dim > 0 and (0 if base_pta else 1) else 0:
                arr_n = dim_total(base_dim)
                if ptr_depth(pk) >= 2:
                    elem_is_ptr = 1
            check_unsigned_scalar(name, bt, pk, 1 if arr_n or unsized_arr else 0)
            is_esc = 1 if (1 if (1 if (1 if arr_n == 0 and (0 if unsized_arr else 1) else 0) and bt != 7 else 0) and is_esc_name(name) else 0) else 0
            add_loc(name, pk, bt, arr_n, is_esc)
            _wi(loc_parr + (n_loc - 1) * 4, 0)
            _wi(loc_dim + (n_loc - 1) * 4, sym_dim)
            _wi(loc_pta + (n_loc - 1) * 4, sym_pta)
            emitted_any = 1
            elem_sz = 8 if elem_is_ptr else bt_size(bt)
            wr_ch = 113 if elem_is_ptr else bt_rw_ch(0, bt)
            if is_stat:
                py_off = make_static_ident(name)
                _wi(loc_py + (n_loc - 1) * 4, py_off)
                rec_line(decl_line)
                emit_indent()
                o_str(_str(b"global "))
                print_pool(py_off)
                nl()
                sl_pool(py_off)
                if 1 if arr_n > 0 or unsized_arr else 0:
                    if tok == 61:
                        next_tok()
                        if 1 if tok == 2 and (0 if elem_is_ptr else 1) else 0:
                            nlen = str_len + 1
                            if 1 if unsized_arr or arr_n < nlen else 0:
                                arr_n = nlen
                            if unsized_arr:
                                _wi(loc_arr + (n_loc - 1) * 4, arr_n)
                            sl_str(_str(b" = _galloc("))
                            sl_int(arr_n * elem_sz)
                            sl_str(_str(b")\n"))
                            si = 0
                            while si < str_len:
                                sl_str(_str(b"_w"))
                                sl_ch(wr_ch)
                                sl_ch(40)
                                sl_pool(py_off)
                                if si > 0:
                                    sl_str(_str(b" + "))
                                    sl_int(si * elem_sz)
                                sl_str(_str(b", "))
                                cv = _ri(str_buf + si * 4) & 255
                                if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and cv >= 128 else 0:
                                    cv = cv - 256
                                sl_int(cv)
                                sl_str(_str(b")\n"))
                                si += 1
                            next_tok()
                        elif tok == 123:
                            iv_len = 0
                            parse_init_flat(bt, elem_is_ptr, dims, ndims if ndims > 0 else 1, 0)
                            if unsized_arr:
                                if ndims >= 2:
                                    ist = 1
                                    di = 1
                                    while di < ndims:
                                        ist = ist * _ri(dims + di * 4)
                                        di += 1
                                    _wi(dims + 0 * 4, _cdiv(iv_len + ist - 1, ist))
                                    if _ri(dims + 0 * 4) <= 0:
                                        _wi(dims + 0 * 4, 1)
                                    sym_dim = dim_build(dims, 0, ndims)
                                    arr_n = dim_total(sym_dim)
                                    _wi(loc_dim + (n_loc - 1) * 4, sym_dim)
                                else:
                                    arr_n = iv_len if iv_len > 0 else 1
                                _wi(loc_arr + (n_loc - 1) * 4, arr_n)
                            sl_str(_str(b" = _galloc("))
                            sl_int(arr_n * elem_sz)
                            sl_str(_str(b")\n"))
                            _L1_si = 0
                            while 1 if _L1_si < iv_len and _L1_si < arr_n else 0:
                                if _ri(iv_buf + _L1_si * 4) >= 0:
                                    sl_str(_str(b"_w"))
                                    sl_ch(wr_ch)
                                    sl_ch(40)
                                    sl_pool(py_off)
                                    if _L1_si > 0:
                                        sl_str(_str(b" + "))
                                        sl_int(_L1_si * elem_sz)
                                    sl_str(_str(b", "))
                                    sl_ebuf(_ri(iv_buf + _L1_si * 4))
                                    sl_str(_str(b")\n"))
                                _L1_si += 1
                    else:
                        if arr_n <= 0:
                            arr_n = 1
                        sl_str(_str(b" = _galloc("))
                        sl_int(arr_n * elem_sz)
                        sl_str(_str(b")\n"))
                else:
                    init_e = -1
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
                                if _ri(ft_tok + qi * 4) == 3:
                                    has_ident = 1
                                    break
                                qi += 1
                        if has_ident:
                            err_str(cur_file)
                            _fprintf(stderr, ":%d: error: initializer element for static local '", decl_line)
                            err_str(name)
                            _fprintf(stderr, "' is not constant\n")
                            err_count += 1
                        if pk == 0:
                            init_e = e_conv_to(init, iprec, ibt, idir, ihr, ilo, ihi, bt)
                        else:
                            init_e = e_mat(init, iprec, ibt, idir)
                    if is_esc:
                        sl_str(_str(b" = _slot("))
                        if pk != 0:
                            sl_str(_str(b"'q'"))
                        else:
                            sl_fmt_tok(bt)
                        sl_str(_str(b", "))
                        if init_e >= 0:
                            sl_ebuf(init_e)
                        else:
                            sl_ch(48)
                        sl_str(_str(b")\n"))
                    elif init_e >= 0:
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
                    if 1 if tok == 2 and (0 if elem_is_ptr else 1) else 0:
                        _L2_nlen = str_len + 1
                        if 1 if unsized_arr or arr_n < _L2_nlen else 0:
                            arr_n = _L2_nlen
                        if unsized_arr:
                            _wi(loc_arr + (n_loc - 1) * 4, arr_n)
                        o_str(_str(b" = _salloc("))
                        o_int(arr_n * elem_sz)
                        if 0 if opt_no_asan else 1:
                            o_str(_str(b", _stk)"))
                        else:
                            o_ch(41)
                        nl()
                        _L3_si = 0
                        while _L3_si < str_len:
                            emit_indent()
                            o_str(_str(b"_w"))
                            o_ch(wr_ch)
                            o_ch(40)
                            print_py_ident(name)
                            if _L3_si > 0:
                                o_str(_str(b" + "))
                                o_int(_L3_si * elem_sz)
                            o_str(_str(b", "))
                            _L4_cv = _ri(str_buf + _L3_si * 4) & 255
                            if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and _L4_cv >= 128 else 0:
                                _L4_cv = _L4_cv - 256
                            o_int(_L4_cv)
                            o_ch(41)
                            nl()
                            _L3_si += 1
                        next_tok()
                    elif tok == 123:
                        iv_len = 0
                        parse_init_flat(bt, elem_is_ptr, dims, ndims if ndims > 0 else 1, 0)
                        if unsized_arr:
                            if ndims >= 2:
                                _L5_ist = 1
                                _L6_di = 1
                                while _L6_di < ndims:
                                    _L5_ist = _L5_ist * _ri(dims + _L6_di * 4)
                                    _L6_di += 1
                                _wi(dims + 0 * 4, _cdiv(iv_len + _L5_ist - 1, _L5_ist))
                                if _ri(dims + 0 * 4) <= 0:
                                    _wi(dims + 0 * 4, 1)
                                sym_dim = dim_build(dims, 0, ndims)
                                arr_n = dim_total(sym_dim)
                                _wi(loc_dim + (n_loc - 1) * 4, sym_dim)
                            else:
                                arr_n = iv_len if iv_len > 0 else 1
                            _wi(loc_arr + (n_loc - 1) * 4, arr_n)
                        o_str(_str(b" = _salloc("))
                        o_int(arr_n * elem_sz)
                        if 0 if opt_no_asan else 1:
                            o_str(_str(b", _stk)"))
                        else:
                            o_ch(41)
                        nl()
                        _L7_si = 0
                        while 1 if _L7_si < iv_len and _L7_si < arr_n else 0:
                            if _ri(iv_buf + _L7_si * 4) >= 0:
                                emit_indent()
                                o_str(_str(b"_w"))
                                o_ch(wr_ch)
                                o_ch(40)
                                print_py_ident(name)
                                if _L7_si > 0:
                                    o_str(_str(b" + "))
                                    o_int(_L7_si * elem_sz)
                                o_str(_str(b", "))
                                print_ebuf(_ri(iv_buf + _L7_si * 4))
                                o_ch(41)
                                nl()
                            _L7_si += 1
                else:
                    if arr_n <= 0:
                        arr_n = 1
                    o_str(_str(b" = _salloc("))
                    o_int(arr_n * elem_sz)
                    if 0 if opt_no_asan else 1:
                        o_str(_str(b", _stk)"))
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
                    if pk != 0:
                        o_str(_str(b"'q'"))
                    else:
                        print_fmt_tok(bt)
                    o_str(_str(b", "))
                    if pk == 0:
                        o_conv_to(_L8_init, _L10_iprec, _L9_ibt, _L14_idir, _L11_ihr, _L12_ilo, _L13_ihi, bt)
                    else:
                        _L8_init = e_mat(_L8_init, _L10_iprec, _L9_ibt, _L14_idir)
                        print_ebuf(_L8_init)
                    if 0 if opt_no_asan else 1:
                        o_str(_str(b", _stk)"))
                    else:
                        o_ch(41)
                    nl()
                else:
                    o_str(_str(b" = _slot("))
                    if pk != 0:
                        o_str(_str(b"'q'"))
                    else:
                        print_fmt_tok(bt)
                    if 0 if opt_no_asan else 1:
                        o_str(_str(b", 0, _stk)"))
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
                if pk == 0:
                    o_str(_str(b" = "))
                    o_conv_to(_L15_init, _L17_iprec, _L16_ibt, _L21_idir, _L18_ihr, _L19_ilo, _L20_ihi, bt)
                    nl()
                    s_li = n_loc - 1
                    if is_ssa_loc(name):
                        if 1 if (1 if _L18_ihr and (0 if _L21_idir else 1) else 0) and (1 if (0 if needs_conv(_L16_ibt, bt) else 1) or rng_fits_bt(_L19_ilo, _L20_ihi, bt) else 0) else 0:
                            _wi(loc_has_rng + s_li * 4, 1)
                            _wi(loc_rlo + s_li * 4, _L19_ilo)
                            _wi(loc_rhi + s_li * 4, _L20_ihi)
                        elif bt_has_safe_rng(bt):
                            _wi(loc_has_rng + s_li * 4, 1)
                            _wi(loc_rlo + s_li * 4, bt_rng_lo(bt))
                            _wi(loc_rhi + s_li * 4, bt_rng_hi(bt))
                        else:
                            _wi(loc_has_rng + s_li * 4, 0)
                else:
                    o_str(_str(b" = "))
                    _L15_init = e_mat(_L15_init, _L17_iprec, _L16_ibt, _L21_idir)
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
        _sfree(_stk)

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
        t = _ri(ft_tok + p * 4)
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
            if _ri(ft_tok + p * 4) == 123:
                depth += 1
            elif _ri(ft_tok + p * 4) == 125:
                depth -= 1
            p += 1
        return p if depth == 0 else -1
    if 1 if (1 if (1 if (1 if first_tok == 12 or first_tok == 14 else 0) or first_tok == 15 else 0) or first_tok == 19 else 0) or first_tok == 144 else 0:
        return -1
    p = start_p
    pdepth = 0
    while p < n_ft:
        t = _ri(ft_tok + p * 4)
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
        t = _ri(ft_tok + p * 4)
        if t == 38:
            is_u = 0 if (1 if (1 if (1 if prev_t == 3 or prev_t == 1 else 0) or prev_t == 41 else 0) or prev_t == 93 else 0) else 1
            if 1 if (1 if is_u and p + 1 < p_end else 0) and _ri(ft_tok + (p + 1) * 4) == 3 else 0:
                id_s = _ri(ft_id + (p + 1) * 4)
                if 1 if pool_eq(id_s, v1) or (1 if v2 >= 0 and pool_eq(id_s, v2) else 0) else 0:
                    return 1
                prev_t = 3
                p += 2
                continue
            prev_t = 38
            p += 1
            continue
        if t == 3:
            _L1_id_s = _ri(ft_id + p * 4)
            if 1 if pool_eq(_L1_id_s, v1) or (1 if v2 >= 0 and pool_eq(_L1_id_s, v2) else 0) else 0:
                if 1 if prev_t == 28 or prev_t == 29 else 0:
                    return 1
                if p + 1 < p_end:
                    nt = _ri(ft_tok + (p + 1) * 4)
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
        t = _ri(ft_tok + p * 4)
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
            if 1 if p + 1 < p_end and _ri(ft_tok + (p + 1) * 4) == 40 else 0:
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
            if pool_eq(_ri(ft_id + p * 4), vname):
                if 1 if (1 if (1 if depth == 0 and uncond else 0) and p + 1 < p_end else 0) and _ri(ft_tok + (p + 1) * 4) == 61 else 0:
                    r = p + 2
                    rhs_ok = 1
                    while 1 if r < p_end and _ri(ft_tok + r * 4) != 59 else 0:
                        if 1 if _ri(ft_tok + r * 4) == 3 and pool_eq(_ri(ft_id + r * 4), vname) else 0:
                            rhs_ok = 0
                            break
                        if 1 if _ri(ft_tok + r * 4) == 123 or _ri(ft_tok + r * 4) == 125 else 0:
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
            while _ri(ebuf + (cond_off + clen) * 4) != 0:
                clen += 1
        cond_save = _malloc((clen + 1) * 4, 9534)
        if has_cond:
            ci = 0
            while ci < clen:
                _wi(cond_save + ci * 4, _ri(ebuf + (cond_off + ci) * 4))
                ci += 1
            _wi(cond_save + clen * 4, 0)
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
                    o_ch(_ri(cond_save + k * 4))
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
                    o_ch(_ri(cond_save + _L3_k * 4))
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
                    o_ch(_ri(cond_save + _L5_k * 4))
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
        _free(cond_save, 9647)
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
        cvals = _malloc(cval_cap * 4, 9759)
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
                _wi(cvals + ((ncvals := ncvals + 1) - 1) * 4, cv)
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
        _wi(sw_st + sw_sp * 4, sid)
        _wi(sw_has_c + sw_sp * 4, has_sw_cont)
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
                g_vals = _malloc(g_cap * 4, 9854)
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
                        _wi(g_vals + ((g_n := g_n + 1) - 1) * 4, _L12_cv)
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
                            if _ri(g_vals + gi * 4) == _ri(cvals + oi * 4):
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
                                    if _ri(g_vals + _L14_gi * 4) == _ri(cvals + oi * 4):
                                        _L13_in_grp = 1
                                        break
                                    _L14_gi += 1
                                if 0 if _L13_in_grp else 1:
                                    o_int(_ri(cvals + oi * 4))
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
                                    if _ri(g_vals + _L16_gi * 4) == _ri(cvals + oi * 4):
                                        _L15_in_grp = 1
                                        break
                                    _L16_gi += 1
                                if 0 if _L15_in_grp else 1:
                                    if 0 if first_o else 1:
                                        o_str(_str(b", "))
                                    o_int(_ri(cvals + oi * 4))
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
                        o_int(_ri(g_vals + 0 * 4))
                        o_ch(58)
                    else:
                        o_str(_str(b" in ("))
                        _L17_gi = 0
                        while _L17_gi < g_n:
                            if _L17_gi > 0:
                                o_str(_str(b", "))
                            o_int(_ri(g_vals + _L17_gi * 4))
                            _L17_gi += 1
                        o_str(_str(b"):"))
                nl()
                _free(g_vals, 9937)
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
                    o_int(_ri(sw_st + (sw_sp - 2) * 4))
                    o_str(_str(b" = True; break"))
                else:
                    o_str(_str(b"continue"))
                nl()
        expect(125)
        _free(cvals, 9966)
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
            o_int(_ri(sw_st + (sw_sp - 1) * 4))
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
            if pool_eq(_ri(glb_name + i * 4), _ri(pnames + j * 4)):
                shadowed = 1
            j += 1
        if 1 if (1 if (0 if shadowed else 1) and _ri(glb_written + i * 4) else 0) and (0 if _ri(glb_esc + i * 4) else 1) else 0:
            if 0 if any else 1:
                emit_indent()
                o_str(_str(b"global "))
                any = 1
            else:
                o_str(_str(b", "))
            print_py_ident(_ri(glb_name + i * 4))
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
                is_ptr = ptr_add_star(is_ptr, bt)
                next_tok()
                if tok == 137:
                    next_tok()
            name = 0
            if tok == 40:
                next_tok()
                while tok == 42:
                    is_ptr = ptr_add_star(is_ptr, bt)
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
                pnames = _malloc(32 * 4, 10080)
                pptr = _malloc(32 * 4, 10081)
                pbt_arr = _malloc(32 * 4, 10082)
                pdim = _malloc(32 * 4, 10083)
                ppta = _malloc(32 * 4, 10084)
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
                            pp = ptr_add_star(pp, pbt)
                            next_tok()
                            if tok == 137:
                                next_tok()
                        pid = -1
                        if tok == 40:
                            next_tok()
                            while tok == 42:
                                pp = ptr_add_star(pp, pbt)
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
                        d_arr = _salloc(64, _stk)
                        nd = 0
                        while tok == 91:
                            next_tok()
                            dv = 0
                            if tok != 93:
                                dv = pc_bor()
                            expect(93)
                            if nd < 16:
                                _wi(d_arr + ((nd := nd + 1) - 1) * 4, dv)
                        if 1 if nd > 0 and (0 if p_is_pta else 1) else 0:
                            pp = ptr_add_star(pp, pbt)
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
                            _wi(pnames + nparams * 4, pid)
                            _wi(pptr + nparams * 4, pp)
                            _wi(pbt_arr + nparams * 4, pbt)
                            _wi(pdim + nparams * 4, d_id)
                            _wi(ppta + nparams * 4, d_pta)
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
                            kpp = ptr_add_star(kpp, kbt)
                            next_tok()
                            if tok == 137:
                                next_tok()
                        knm = 0
                        if tok == 40:
                            next_tok()
                            while tok == 42:
                                kpp = ptr_add_star(kpp, kbt)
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
                        kd_arr = _salloc(64, _stk)
                        knd = 0
                        while tok == 91:
                            next_tok()
                            _L1_dv = 0
                            if tok != 93:
                                _L1_dv = pc_bor()
                            expect(93)
                            if knd < 16:
                                _wi(kd_arr + ((knd := knd + 1) - 1) * 4, _L1_dv)
                        if 1 if knd > 0 and (0 if k_is_pta else 1) else 0:
                            kpp = ptr_add_star(kpp, kbt)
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
                            if _ri(pnames + pi * 4) == knm:
                                _wi(pptr + pi * 4, kpp)
                                _wi(pbt_arr + pi * 4, kbt)
                                _wi(pdim + pi * 4, kd_id)
                                _wi(ppta + pi * 4, kd_pta)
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
                    _free(pnames, 10227)
                    _free(pptr, 10228)
                    _free(pbt_arr, 10229)
                    _free(pdim, 10230)
                    _free(ppta, 10231)
                    if 0 if more_decls else 1:
                        continue
                    while 1:
                        m_ptr = base_ptr
                        while tok == 42:
                            m_ptr = ptr_add_star(m_ptr, bt)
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
                            m_ep = 0
                            if tok == 91:
                                next_tok()
                                if tok == 93:
                                    m_uns = 1
                                else:
                                    m_arr = pc_bor()
                                expect(93)
                                if m_ptr != 0:
                                    m_ep = 1
                                m_ptr = ptr_add_star(m_ptr, bt)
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
                                _wi(glb_name + n_glb * 4, m_name)
                                gh = id_bucket(m_name)
                                _wi(glb_hnext + n_glb * 4, _ri(glb_hhead + gh * 4))
                                _wi(glb_hhead + gh * 4, n_glb)
                                _wi(glb_ptr + n_glb * 4, m_ptr)
                                _wi(glb_bt + n_glb * 4, bt)
                                _wi(glb_arr + n_glb * 4, m_arr)
                                _wi(glb_parr + n_glb * 4, 0)
                                _wi(glb_dim + n_glb * 4, 0)
                                _wi(glb_pta + n_glb * 4, 0)
                                _wi(glb_file + n_glb * 4, cur_file)
                                _wi(glb_line + n_glb * 4, decl_line)
                                _wi(glb_stat + n_glb * 4, is_stat)
                                m_gesc = 1 if (1 if (1 if m_arr == 0 and bt != 7 else 0) and is_gesc_name(m_name) else 0) else 0
                                _wi(glb_esc + n_glb * 4, m_gesc)
                                n_glb += 1
                                print_py_ident(m_name)
                                if m_arr > 0:
                                    m_esz = 8 if m_ep else bt_size(bt)
                                    o_str(_str(b" = _galloc("))
                                    o_int(m_arr * m_esz)
                                    o_ch(41)
                                    nl()
                                elif m_gesc:
                                    o_str(_str(b" = _slot("))
                                    if m_ptr != 0:
                                        o_str(_str(b"'q'"))
                                    else:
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
                    _wi(fn_out_s + this_fi * 4, out_len)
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
                        if _ri(ft_tok + ei * 4) != 59:
                            is_emp = 0
                            break
                        ei += 1
                    _wi(fn_is_empty + this_fi * 4, is_emp)
                    pti = 0
                    while pti < nparams:
                        if find_td(_ri(pnames + pti * 4)) >= 0:
                            add_td(_ri(pnames + pti * 4), -1, 0)
                        pti += 1
                    scan_fn_body()
                    n_td = saved_fn_td
                    scan_fn_nonneg_ssa(pnames, nparams)
                    if 1 if (1 if (1 if (1 if (1 if (1 if is_inl and (0 if fn_has_stack else 1) else 0) and n_ft >= 4 else 0) and _ri(ft_tok + 0 * 4) == 123 else 0) and _ri(ft_tok + 1 * 4) == 16 else 0) and _ri(ft_tok + (n_ft - 2) * 4) == 59 else 0) and _ri(ft_tok + (n_ft - 1) * 4) == 125 else 0:
                        ok_inl = 1
                        gi = 0
                        while gi < n_glb:
                            if _ri(glb_written + gi * 4):
                                ok_inl = 0
                                break
                            gi += 1
                        ti = 2
                        while 1 if ok_inl and ti < n_ft - 2 else 0:
                            if 1 if (1 if _ri(ft_tok + ti * 4) == 59 or _ri(ft_tok + ti * 4) == 2 else 0) or _ri(ft_tok + ti * 4) == 136 else 0:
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
                                _wi(inl_tok + inl_len * 4, _ri(ft_tok + ti * 4))
                                _wi(inl_num + inl_len * 4, _ri(ft_num + ti * 4))
                                _wi(inl_id + inl_len * 4, _ri(ft_id + ti * 4))
                                _wi(inl_uns + inl_len * 4, _ri(ft_uns + ti * 4))
                                _wi(inl_nstr + inl_len * 4, _ri(ft_nstr + ti * 4))
                                _wi(inl_line + inl_len * 4, _ri(ft_line + ti * 4))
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
                                _wi(inl_pname + inl_plen * 4, _ri(pnames + _L2_pi * 4))
                                _wi(inl_pptr + inl_plen * 4, _ri(pptr + _L2_pi * 4))
                                _wi(inl_pbt + inl_plen * 4, _ri(pbt_arr + _L2_pi * 4))
                                _wi(inl_pdim + inl_plen * 4, _ri(pdim + _L2_pi * 4))
                                _wi(inl_ppta + inl_plen * 4, _ri(ppta + _L2_pi * 4))
                                inl_plen += 1
                                _L2_pi += 1
                            _wi(fn_is_inl + this_fi * 4, 1)
                            _wi(fn_inl_pos + this_fi * 4, ip_start)
                            _wi(fn_inl_end + this_fi * 4, inl_len - 1)
                            _wi(fn_inl_np + this_fi * 4, nparams)
                            _wi(fn_inl_pbase + this_fi * 4, pb_start)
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
                rec_line(src_line)
                o_str(_str(b"def "))
                print_py_ident(name)
                o_ch(40)
                i = 0
                while i < nparams:
                    if i > 0:
                        o_str(_str(b", "))
                    print_py_ident(_ri(pnames + i * 4))
                    pesc = 1 if is_esc_name(_ri(pnames + i * 4)) else 0
                    add_loc_ex(_ri(pnames + i * 4), _ri(pptr + i * 4), _ri(pbt_arr + i * 4), 0, pesc, 1)
                    _wi(loc_dim + (n_loc - 1) * 4, _ri(pdim + i * 4))
                    _wi(loc_pta + (n_loc - 1) * 4, _ri(ppta + i * 4))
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
                    if 1 if (1 if _ri(pptr + i * 4) == 0 and _ri(pbt_arr + i * 4) != 1 else 0) and _ri(pbt_arr + i * 4) != 7 else 0:
                        pb = _ri(pbt_arr + i * 4)
                        pn = bt_bits(pb)
                        emit_indent()
                        print_py_ident(_ri(pnames + i * 4))
                        o_str(_str(b" = "))
                        if pb == 8:
                            o_str(_str(b"_float_t(") if opt_float_eval_double else _str(b"_f32("))
                            print_py_ident(_ri(pnames + i * 4))
                            o_ch(41)
                        elif pb == 9:
                            o_str(_str(b"_float_t("))
                            print_py_ident(_ri(pnames + i * 4))
                            o_ch(41)
                        elif bt_is_uns(pb):
                            print_py_ident(_ri(pnames + i * 4))
                            o_str(_str(b" & "))
                            o_mask(pn)
                        elif pn == 8:
                            o_str(_str(b"_i8("))
                            print_py_ident(_ri(pnames + i * 4))
                            o_ch(41)
                        else:
                            o_ch(40)
                            print_py_ident(_ri(pnames + i * 4))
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
                        if is_esc_name(_ri(pnames + i * 4)):
                            emit_indent()
                            print_py_ident(_ri(pnames + i * 4))
                            o_str(_str(b" = _slot("))
                            if _ri(pptr + i * 4) != 0:
                                o_str(_str(b"'q'"))
                            else:
                                print_fmt_tok(_ri(pbt_arr + i * 4))
                            o_str(_str(b", "))
                            print_py_ident(_ri(pnames + i * 4))
                            if use_stk:
                                o_str(_str(b", _stk)"))
                                nl()
                            else:
                                o_ch(41)
                                nl()
                        i += 1
                _free(pnames, 10484)
                _free(pptr, 10485)
                _free(pbt_arr, 10486)
                _free(pdim, 10487)
                _free(ppta, 10488)
                cur_fn_ret_seen = 0
                cur_fn_ret_ok = 1
                cur_fn_rlo = 0
                cur_fn_rhi = 0
                parse_block()
                n_td = saved_fn_td
                if 1 if (1 if is_ptr == 0 and cur_fn_ret_seen else 0) and cur_fn_ret_ok else 0:
                    _wi(fn_has_rng + this_fi * 4, 1)
                    _wi(fn_rlo + this_fi * 4, cur_fn_rlo)
                    _wi(fn_rhi + this_fi * 4, cur_fn_rhi)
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
                    o_str(_str(b"_sfree(_stk)"))
                    nl()
                    indent -= 1
                indent = 0
                nl()
                if sl_len > 0:
                    si = 0
                    while si < sl_len:
                        o_ch(_rB(sl_buf + si))
                        si += 1
                    nl()
                    sl_len = 0
                if opt_compact:
                    _wi(fn_out_e + this_fi * 4, out_len)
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
                                is_ptr = ptr_add_star(is_ptr, bt)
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
                    gdims = _salloc(64, _stk)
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
                            _wi(gdims + ((gndims := gndims + 1) - 1) * 4, _L3_dv)
                    arr_n = 0
                    parr_pk = 0
                    sym_dim = g_td_dim
                    sym_pta = g_is_pta
                    if 1 if g_is_pta and gndims > 0 else 0:
                        sym_dim = dim_build(gdims, 0, gndims)
                        sym_pta = 1
                        arr_n = 0
                        unsized_arr = 0
                    elif gndims == 1:
                        arr_n = _ri(gdims + 0 * 4)
                        if is_ptr != 0:
                            parr_pk = 1
                        is_ptr = ptr_add_star(is_ptr, bt)
                    elif gndims >= 2:
                        if is_ptr != 0:
                            parr_pk = 1
                        is_ptr = ptr_add_star(is_ptr, bt)
                        if 0 if unsized_arr else 1:
                            sym_dim = dim_build(gdims, 0, gndims)
                            arr_n = dim_total(sym_dim)
                    elif 1 if g_td_dim > 0 and (0 if g_is_pta else 1) else 0:
                        arr_n = dim_total(g_td_dim)
                        if ptr_depth(is_ptr) >= 2:
                            parr_pk = 1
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
                                        ist = ist * _ri(gdims + di * 4)
                                        di += 1
                                    _wi(gdims + 0 * 4, _cdiv(iv_len + ist - 1, ist))
                                    if _ri(gdims + 0 * 4) <= 0:
                                        _wi(gdims + 0 * 4, 1)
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
                            err_str(_ri(glb_file + gidx * 4))
                            _fprintf(stderr, ":%d: note: previous definition is here\n", _ri(glb_line + gidx * 4))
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
                            _wi(glb_name + n_glb * 4, name)
                            _L4_gh = id_bucket(name)
                            _wi(glb_hnext + n_glb * 4, _ri(glb_hhead + _L4_gh * 4))
                            _wi(glb_hhead + _L4_gh * 4, n_glb)
                            _wi(glb_ptr + n_glb * 4, is_ptr)
                            _wi(glb_bt + n_glb * 4, bt)
                            _wi(glb_arr + n_glb * 4, arr_n)
                            _wi(glb_parr + n_glb * 4, 0)
                            _wi(glb_dim + n_glb * 4, sym_dim)
                            _wi(glb_pta + n_glb * 4, sym_pta)
                            _wi(glb_file + n_glb * 4, cur_file)
                            _wi(glb_line + n_glb * 4, decl_line)
                            _wi(glb_stat + n_glb * 4, is_stat)
                            is_gesc = 1 if (1 if (1 if arr_n == 0 and bt != 7 else 0) and is_gesc_name(name) else 0) else 0
                            _wi(glb_esc + n_glb * 4, is_gesc)
                            n_glb += 1
                            g_esz = 8 if parr_pk != 0 else bt_size(bt)
                            g_wch = 113 if parr_pk != 0 else bt_rw_ch(0, bt)
                            print_py_ident(name)
                            if arr_n > 0:
                                o_str(_str(b" = _galloc("))
                                o_int(arr_n * g_esz)
                                o_ch(41)
                                nl()
                                if g_str_init:
                                    _L5_si = 0
                                    while _L5_si < str_len:
                                        o_str(_str(b"_w"))
                                        o_ch(g_wch)
                                        o_ch(40)
                                        print_py_ident(name)
                                        if _L5_si > 0:
                                            o_str(_str(b" + "))
                                            o_int(_L5_si * g_esz)
                                        o_str(_str(b", "))
                                        cv = _ri(str_buf + _L5_si * 4) & 255
                                        if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and cv >= 128 else 0:
                                            cv = cv - 256
                                        o_int(cv)
                                        o_ch(41)
                                        nl()
                                        _L5_si += 1
                                elif g_has_iv:
                                    _L6_si = 0
                                    while 1 if _L6_si < iv_len and _L6_si < arr_n else 0:
                                        if _ri(iv_buf + _L6_si * 4) >= 0:
                                            o_str(_str(b"_w"))
                                            o_ch(g_wch)
                                            o_ch(40)
                                            print_py_ident(name)
                                            if _L6_si > 0:
                                                o_str(_str(b" + "))
                                                o_int(_L6_si * g_esz)
                                            o_str(_str(b", "))
                                            print_ebuf(_ri(iv_buf + _L6_si * 4))
                                            o_ch(41)
                                            nl()
                                        _L6_si += 1
                            elif is_gesc:
                                o_str(_str(b" = _slot("))
                                if is_ptr != 0:
                                    o_str(_str(b"'q'"))
                                else:
                                    print_fmt_tok(bt)
                                o_str(_str(b", "))
                                if 0 if has_init else 1:
                                    o_ch(48)
                                elif is_ptr == 0:
                                    o_conv_to(init_e, init_prec, init_bt, init_dir, init_hr, init_lo, init_hi, bt)
                                else:
                                    init_e = e_mat(init_e, init_prec, init_bt, init_dir)
                                    print_ebuf(init_e)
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
                print_pool(_ri(f32_lit_off + fi_lit * 4))
                o_ch(41)
                nl()
                fi_lit += 1
    finally:
        _sfree(_stk)

def prescan_is_fp_id(s_off, len):
    if 1 if (1 if (1 if (1 if (1 if len == 5 and _ri(src + s_off * 4) == 102 else 0) and _ri(src + (s_off + 1) * 4) == 108 else 0) and _ri(src + (s_off + 2) * 4) == 111 else 0) and _ri(src + (s_off + 3) * 4) == 97 else 0) and _ri(src + (s_off + 4) * 4) == 116 else 0:
        return 2
    if 1 if (1 if (1 if (1 if (1 if (1 if len == 6 and _ri(src + s_off * 4) == 100 else 0) and _ri(src + (s_off + 1) * 4) == 111 else 0) and _ri(src + (s_off + 2) * 4) == 117 else 0) and _ri(src + (s_off + 3) * 4) == 98 else 0) and _ri(src + (s_off + 4) * 4) == 108 else 0) and _ri(src + (s_off + 5) * 4) == 101 else 0:
        return 1
    if len == 3:
        c0 = _ri(src + s_off * 4)
        c1 = _ri(src + (s_off + 1) * 4)
        c2 = _ri(src + (s_off + 2) * 4)
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if c0 == 115 and c1 == 105 else 0) and c2 == 110 else 0) or (1 if (1 if c0 == 99 and c1 == 111 else 0) and c2 == 115 else 0) else 0) or (1 if (1 if c0 == 116 and c1 == 97 else 0) and c2 == 110 else 0) else 0) or (1 if (1 if c0 == 101 and c1 == 120 else 0) and c2 == 112 else 0) else 0) or (1 if (1 if c0 == 108 and c1 == 111 else 0) and c2 == 103 else 0) else 0) or (1 if (1 if c0 == 112 and c1 == 111 else 0) and c2 == 119 else 0) else 0:
            return 1
    elif len == 4:
        _L1_c0 = _ri(src + s_off * 4)
        _L2_c1 = _ri(src + (s_off + 1) * 4)
        _L3_c2 = _ri(src + (s_off + 2) * 4)
        c3 = _ri(src + (s_off + 3) * 4)
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _L1_c0 == 115 and _L2_c1 == 113 else 0) and _L3_c2 == 114 else 0) and c3 == 116 else 0) or (1 if (1 if (1 if _L1_c0 == 115 and _L2_c1 == 105 else 0) and _L3_c2 == 110 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 99 and _L2_c1 == 111 else 0) and _L3_c2 == 115 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 116 and _L2_c1 == 97 else 0) and _L3_c2 == 110 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 115 else 0) and _L3_c2 == 105 else 0) and c3 == 110 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 99 else 0) and _L3_c2 == 111 else 0) and c3 == 115 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 116 else 0) and _L3_c2 == 97 else 0) and c3 == 110 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 99 and _L2_c1 == 101 else 0) and _L3_c2 == 105 else 0) and c3 == 108 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 102 and _L2_c1 == 97 else 0) and _L3_c2 == 98 else 0) and c3 == 115 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 102 and _L2_c1 == 109 else 0) and _L3_c2 == 111 else 0) and c3 == 100 else 0) else 0:
            return 1
    elif len == 5:
        _L4_c0 = _ri(src + s_off * 4)
        _L5_c1 = _ri(src + (s_off + 1) * 4)
        _L6_c2 = _ri(src + (s_off + 2) * 4)
        _L7_c3 = _ri(src + (s_off + 3) * 4)
        c4 = _ri(src + (s_off + 4) * 4)
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _L4_c0 == 97 and _L5_c1 == 116 else 0) and _L6_c2 == 97 else 0) and _L7_c3 == 110 else 0) and c4 == 50 else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 108 and _L5_c1 == 111 else 0) and _L6_c2 == 103 else 0) and _L7_c3 == 49 else 0) and c4 == 48 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 102 and _L5_c1 == 108 else 0) and _L6_c2 == 111 else 0) and _L7_c3 == 111 else 0) and c4 == 114 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 105 and _L5_c1 == 115 else 0) and _L6_c2 == 110 else 0) and _L7_c3 == 97 else 0) and c4 == 110 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 105 and _L5_c1 == 115 else 0) and _L6_c2 == 105 else 0) and _L7_c3 == 110 else 0) and c4 == 102 else 0) else 0:
            return 1
    return 0

def prescan_float_usage():
    global has_float, has_fp
    p = src_pos
    while p < src_len:
        c = _ri(src + p * 4)
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _ri(src + (p + 1) * 4) == 47 else 0:
            while 1 if p < src_len and _ri(src + p * 4) != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _ri(src + (p + 1) * 4) == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if _ri(src + p * 4) == 42 and _ri(src + (p + 1) * 4) == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and _ri(src + p * 4) != q else 0:
                if 1 if _ri(src + p * 4) == 92 and p + 1 < src_len else 0:
                    p += 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            continue
        if _ri(ch_cls + (c & 255) * 4) == 3:
            st = p
            while 1 if p < src_len and _ri(ch_cls + (_ri(src + p * 4) & 255) * 4) >= 2 else 0:
                p += 1
            r = prescan_is_fp_id(st, p - st)
            if r == 2:
                has_float = 1
                has_fp = 1
            elif r == 1:
                has_fp = 1
            continue
        if 1 if _ri(ch_cls + (c & 255) * 4) == 2 or (1 if (1 if c == 46 and p + 1 < src_len else 0) and _ri(ch_cls + (_ri(src + (p + 1) * 4) & 255) * 4) == 2 else 0) else 0:
            if 1 if (1 if c == 48 and p + 1 < src_len else 0) and (1 if _ri(src + (p + 1) * 4) == 120 or _ri(src + (p + 1) * 4) == 88 else 0) else 0:
                p += 2
                while 1 if p < src_len and is_hex(_ri(src + p * 4)) else 0:
                    p += 1
                continue
            while 1 if p < src_len and _ri(ch_cls + (_ri(src + p * 4) & 255) * 4) == 2 else 0:
                p += 1
            fp = 0
            if 1 if p < src_len and _ri(src + p * 4) == 46 else 0:
                fp = 1
                p += 1
                while 1 if p < src_len and _ri(ch_cls + (_ri(src + p * 4) & 255) * 4) == 2 else 0:
                    p += 1
            if 1 if p < src_len and (1 if _ri(src + p * 4) == 101 or _ri(src + p * 4) == 69 else 0) else 0:
                fp = 1
                p += 1
                if 1 if p < src_len and (1 if _ri(src + p * 4) == 43 or _ri(src + p * 4) == 45 else 0) else 0:
                    p += 1
                while 1 if p < src_len and _ri(ch_cls + (_ri(src + p * 4) & 255) * 4) == 2 else 0:
                    p += 1
            if fp:
                has_fp = 1
                if 1 if p < src_len and (1 if _ri(src + p * 4) == 102 or _ri(src + p * 4) == 70 else 0) else 0:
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
    else:
        _printf("_f32 = _float_t\n")
    if 0 if opt_no_asan else 1:
        _printf("def _rf(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 0)\n")
        _printf("    try: return _f32(_Vf[bid][off >> 2])\n")
        _printf("    except (_IndexError, _TypeError): return _f32(_r_slow(p, bid, off, _Vf, 'f', 4, 2))\n")
        _printf("def _wf(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 1)\n")
        _printf("    try: _Vf[bid][off >> 2] = v; return _f32(v)\n")
        _printf("    except (_IndexError, _TypeError): return _f32(_w_slow(p, bid, off, _Vf, 'f', 4, 2, v))\n")
        _printf("def _rF(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 0)\n")
        _printf("    try: return _VF[bid][off >> 3]\n")
        _printf("    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _VF, 'd', 8, 3)\n")
        _printf("def _wF(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 1)\n")
        _printf("    try: _VF[bid][off >> 3] = v; return _float_t(v)\n")
        _printf("    except (_IndexError, _TypeError): return _float_t(_w_slow(p, bid, off, _VF, 'd', 8, 3, v))\n")
    else:
        _printf("def _rf(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: return _f32(_Vf[bid][off >> 2])\n")
        _printf("    except _TypeError: return _f32(_r_slow(bid, off, _Vf, 'f', 4, 2))\n")
        _printf("def _wf(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: _Vf[bid][off >> 2] = v; return _f32(v)\n")
        _printf("    except _TypeError: return _f32(_w_slow(bid, off, _Vf, 'f', 4, 2, v))\n")
        _printf("def _rF(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: return _VF[bid][off >> 3]\n")
        _printf("    except _TypeError: return _r_slow(bid, off, _VF, 'd', 8, 3)\n")
        _printf("def _wF(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: _VF[bid][off >> 3] = v; return _float_t(v)\n")
        _printf("    except _TypeError: return _float_t(_w_slow(bid, off, _VF, 'd', 8, 3, v))\n")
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
    _printf("            while j < n and fmt[j] in 'hlLzjt': j += 1\n")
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
    _printf("                    elif lm == 'll' or lm == 'j' or lm == 'z' or lm == 't':\n")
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
    _printf("                if c == 'p':\n")
    _printf("                    val = _int(args[ai]); ai += 1\n")
    _printf("                    s = '(nil)' if val == 0 else ('0x' + _format(val & 18446744073709551615, 'x'))\n")
    _printf("                    if w is not None and _len(s) < w: s = (s + ' ' * (w - _len(s))) if '-' in flags else (' ' * (w - _len(s)) + s)\n")
    _printf("                    out.append(s); i = j + 1; continue\n")
    _printf("        out.append(fmt[i]); i += 1\n")
    _printf("    return ''.join(out).encode('latin1')\n\n")

def emit_runtime():
    _printf("#!/usr/bin/env python3\n")
    _printf("import bisect as _bisect, os as _os, sys as _sys\n")
    _printf("_len,_int,_str_t,_bytes,_bytearray,_mv = len,int,str,bytes,bytearray,memoryview\n")
    _printf("_isinstance,_hasattr,_getattr,_id,_list,_sum,_min = isinstance,hasattr,getattr,id,list,sum,min\n")
    _printf("_chr,_ord,_format,_open,_reversed,_frozenset,_enumerate = chr,ord,format,open,reversed,frozenset,enumerate\n")
    _printf("_BaseException,_SystemExit,_KeyboardInterrupt = BaseException,SystemExit,KeyboardInterrupt\n")
    _printf("_IndexError,_OverflowError,_RuntimeError,_OSError,_TypeError = IndexError,OverflowError,RuntimeError,OSError,TypeError\n")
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
    _printf("_FILES = [None]\n\n")
    _printf("_ASAN = %d\n", 0 if opt_no_asan else 1)
    _printf("_BLK = [None]\n")
    _printf("_Vb = [None]; _Vh = [None]; _VH = [None]\n")
    _printf("_Vi = [None]; _VI = [None]; _Vq = [None]; _VQ = [None]\n")
    _printf("_Vf = [None]; _VF = [None]\n")
    _printf("_STRS = {}\n")
    if 0 if opt_no_asan else 1:
        _printf("_BKIND = [0]\n")
        _printf("_BINFO = [None]\n")
        _printf("_LIVE = {}\n\n")
        _printf("def _mem_err(p, bid, off, sz, is_wr):\n")
        _printf("    op = 'write' if is_wr else 'read'\n")
        _printf("    if p == 0:\n")
        _printf("        raise _RuntimeError(f'[ASan] null pointer dereference ({op})')\n")
        _printf("    if bid <= 0 or bid >= _len(_BLK):\n")
        _printf("        raise _RuntimeError(f'[ASan] wild pointer dereference ({op})')\n")
        _printf("    k = _BKIND[bid]\n")
        _printf("    if k == -1:\n")
        _printf("        raise _RuntimeError(f'[ASan] heap-use-after-free ({op}, released memoryview)')\n")
        _printf("    if k == -2:\n")
        _printf("        raise _RuntimeError(f'[ASan] stack-use-after-return ({op}, released memoryview)')\n")
        _printf("    if is_wr and k == 4:\n")
        _printf("        raise _RuntimeError('[ASan] write to read-only string literal')\n")
        _printf("    kn = ('', 'heap', 'stack', 'global', 'global')[k]\n")
        _printf("    if off < 0:\n")
        _printf("        raise _IndexError(f'[ASan] negative out-of-bounds ({kn}-buffer-overflow, {op}, offset {off})')\n")
        _printf("    if off + sz > _len(_BLK[bid]):\n")
        _printf("        raise _IndexError(f'[ASan] {kn}-buffer-overflow ({op} of size {sz} at offset {off}, block size {_len(_BLK[bid])})')\n")
        _printf("    if sz > 1 and (off & (sz - 1)):\n")
        _printf("        raise _RuntimeError(f'[ASan] misaligned {sz}-byte {op} at offset {off}')\n")
        _printf("    raise _RuntimeError(f'[ASan] invalid memory {op}')\n\n")
        _printf("def _r_slow(p, bid, off, vs, fmt, sz, sh):\n")
        _printf("    if bid >= _len(_BLK) or _BLK[bid] is None or off + sz > _len(_BLK[bid]):\n")
        _printf("        _mem_err(p, bid, off, sz, 0)\n")
        _printf("    v = vs[bid]\n")
        _printf("    if v is None:\n")
        _printf("        buf = _BLK[bid]\n")
        _printf("        v = _mv(buf)[:_len(buf) & ~(sz - 1)].cast(fmt)\n")
        _printf("        vs[bid] = v\n")
        _printf("    return v[off >> sh]\n\n")
        _printf("def _w_slow(p, bid, off, vs, fmt, sz, sh, val):\n")
        _printf("    if bid >= _len(_BLK) or _BLK[bid] is None or _BKIND[bid] == 4 or off + sz > _len(_BLK[bid]):\n")
        _printf("        _mem_err(p, bid, off, sz, 1)\n")
        _printf("    v = vs[bid]\n")
        _printf("    if v is None:\n")
        _printf("        buf = _BLK[bid]\n")
        _printf("        v = _mv(buf)[:_len(buf) & ~(sz - 1)].cast(fmt)\n")
        _printf("        vs[bid] = v\n")
        _printf("    v[off >> sh] = val\n")
        _printf("    return val\n\n")
        _printf("def _rb(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0: _mem_err(p, bid, off, 1, 0)\n")
        _printf("    try: return _Vb[bid][off]\n")
        _printf("    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _Vb, 'b', 1, 0)\n")
        _printf("def _wb(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0: _mem_err(p, bid, off, 1, 1)\n")
        _printf("    try: _Vb[bid][off] = v; return v\n")
        _printf("    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _Vb, 'b', 1, 0, v)\n")
        _printf("def _rB(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0: _mem_err(p, bid, off, 1, 0)\n")
        _printf("    try: return _BLK[bid][off]\n")
        _printf("    except (_IndexError, _TypeError): _mem_err(p, bid, off, 1, 0)\n")
        _printf("def _wB(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0: _mem_err(p, bid, off, 1, 1)\n")
        _printf("    try: _BLK[bid][off] = v; return v\n")
        _printf("    except (_IndexError, _TypeError): _mem_err(p, bid, off, 1, 1)\n")
        _printf("def _rh(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 1): _mem_err(p, bid, off, 2, 0)\n")
        _printf("    try: return _Vh[bid][off >> 1]\n")
        _printf("    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _Vh, 'h', 2, 1)\n")
        _printf("def _wh(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 1): _mem_err(p, bid, off, 2, 1)\n")
        _printf("    try: _Vh[bid][off >> 1] = v; return v\n")
        _printf("    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _Vh, 'h', 2, 1, v)\n")
        _printf("def _rH(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 1): _mem_err(p, bid, off, 2, 0)\n")
        _printf("    try: return _VH[bid][off >> 1]\n")
        _printf("    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _VH, 'H', 2, 1)\n")
        _printf("def _wH(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 1): _mem_err(p, bid, off, 2, 1)\n")
        _printf("    try: _VH[bid][off >> 1] = v; return v\n")
        _printf("    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _VH, 'H', 2, 1, v)\n")
        _printf("def _ri(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 0)\n")
        _printf("    try: return _Vi[bid][off >> 2]\n")
        _printf("    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _Vi, _I32, 4, 2)\n")
        _printf("def _wi(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 1)\n")
        _printf("    try: _Vi[bid][off >> 2] = v; return v\n")
        _printf("    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _Vi, _I32, 4, 2, v)\n")
        _printf("def _rI(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 0)\n")
        _printf("    try: return _VI[bid][off >> 2]\n")
        _printf("    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _VI, _U32, 4, 2)\n")
        _printf("def _wI(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 3): _mem_err(p, bid, off, 4, 1)\n")
        _printf("    try: _VI[bid][off >> 2] = v; return v\n")
        _printf("    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _VI, _U32, 4, 2, v)\n")
        _printf("def _rq(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 0)\n")
        _printf("    try: return _Vq[bid][off >> 3]\n")
        _printf("    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _Vq, 'q', 8, 3)\n")
        _printf("def _wq(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 1)\n")
        _printf("    try: _Vq[bid][off >> 3] = v; return v\n")
        _printf("    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _Vq, 'q', 8, 3, v)\n")
        _printf("def _rQ(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 0)\n")
        _printf("    try: return _VQ[bid][off >> 3]\n")
        _printf("    except (_IndexError, _TypeError): return _r_slow(p, bid, off, _VQ, 'Q', 8, 3)\n")
        _printf("def _wQ(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or off < 0 or (off & 7): _mem_err(p, bid, off, 8, 1)\n")
        _printf("    try: _VQ[bid][off >> 3] = v; return v\n")
        _printf("    except (_IndexError, _TypeError): return _w_slow(p, bid, off, _VQ, 'Q', 8, 3, v)\n\n")
        _printf("def _alloc(n, kind, ln=0):\n")
        _printf("    sz = n if n > 0 else 0\n")
        _printf("    buf = _bytearray(sz)\n")
        _printf("    bid = _len(_BLK)\n")
        _printf("    _BLK.append(buf)\n")
        _printf("    _Vb.append(None); _Vh.append(None); _VH.append(None)\n")
        _printf("    _Vi.append(None); _VI.append(None); _Vq.append(None); _VQ.append(None)\n")
        _printf("    _Vf.append(None); _VF.append(None)\n")
        _printf("    _BKIND.append(kind)\n")
        _printf("    _BINFO.append((sz, ln))\n")
        _printf("    if kind == 1:\n")
        _printf("        _LIVE[bid] = (sz, ln)\n")
        _printf("    return (bid << 32) | 2147483648\n\n")
        _printf("def _galloc(n):\n")
        _printf("    return _alloc(n, 3, 0)\n\n")
        _printf("def _salloc(n, stk=None):\n")
        _printf("    p = _alloc(n, 2, 0)\n")
        _printf("    if stk is not None: stk.append(p >> 32)\n")
        _printf("    return p\n\n")
        _printf("def _sfree(stk):\n")
        _printf("    for bid in stk:\n")
        _printf("        _BKIND[bid] = -2\n")
        _printf("        _BLK[bid] = _Vb[bid] = _Vh[bid] = _VH[bid] = _Vi[bid] = _VI[bid] = _Vq[bid] = _VQ[bid] = _Vf[bid] = _VF[bid] = None\n\n")
        _printf("def _malloc(n, _ln=0):\n")
        _printf("    return _alloc(n, 1, _ln)\n\n")
        _printf("def _calloc(n, sz, _ln=0):\n")
        _printf("    return _alloc(n * sz, 1, _ln)\n\n")
        _printf("def _free(p, _ln=0):\n")
        _printf("    if p == 0:\n")
        _printf("        return\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or bid >= _len(_BLK):\n")
        _printf("        raise _RuntimeError(f'[ASan] invalid free of non-pointer at C line {_ln}')\n")
        _printf("    k = _BKIND[bid]\n")
        _printf("    if k == -1:\n")
        _printf("        raise _RuntimeError(f'[ASan] double free detected at C line {_ln}')\n")
        _printf("    if k != 1:\n")
        _printf("        raise _RuntimeError(f'[ASan] invalid free of non-heap pointer at C line {_ln}')\n")
        _printf("    if off != 0:\n")
        _printf("        raise _RuntimeError(f'[ASan] invalid free of interior pointer (offset {off}) at C line {_ln}')\n")
        _printf("    _LIVE.pop(bid, None)\n")
        _printf("    _BKIND[bid] = -1\n")
        _printf("    _BLK[bid] = _Vb[bid] = _Vh[bid] = _VH[bid] = _Vi[bid] = _VI[bid] = _Vq[bid] = _VQ[bid] = _Vf[bid] = _VF[bid] = None\n\n")
        _printf("def _realloc(p, n, _ln=0):\n")
        _printf("    if p == 0:\n")
        _printf("        return _alloc(n, 1, _ln)\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or bid >= _len(_BLK) or _BKIND[bid] != 1 or off != 0:\n")
        _printf("        _free(p, _ln)\n")
        _printf("        return 0\n")
        _printf("    old_buf = _BLK[bid]\n")
        _printf("    if n <= 0:\n")
        _printf("        _free(p, _ln)\n")
        _printf("        return 0\n")
        _printf("    np = _alloc(n, 1, _ln)\n")
        _printf("    cp = _min(_len(old_buf), n)\n")
        _printf("    if cp > 0:\n")
        _printf("        _BLK[np >> 32][:cp] = old_buf[:cp]\n")
        _printf("    _free(p, _ln)\n")
        _printf("    return np\n\n")
        _printf("def _check_leaks(cfile='<unknown>'):\n")
        _printf("    if not _LIVE or _os.environ.get('OTCC_LSAN') == '0':\n")
        _printf("        return\n")
        _printf("    items = _list(_LIVE.values())\n")
        _printf("    tot = _sum(e[0] for e in items)\n")
        _printf("    parts = [f'line {e[1]} ({e[0]} B)' for e in items[:16]]\n")
        _printf("    if _len(items) > 16:\n")
        _printf("        parts.append(f'... +{_len(items) - 16} more')\n")
        _printf("    _sys.stderr.write(f'{cfile}:{items[0][1]}: [ASan/LSan] leaked {_len(items)} block(s), {tot} byte(s): ' + ', '.join(parts) + '\\n')\n")
        _printf("    _sys.exit(1)\n\n")
        _printf("def _pchk2(a, b):\n")
        _printf("    if (a >> 32) != (b >> 32) or (a >> 32) <= 0:\n")
        _printf("        raise _RuntimeError('[ASan] pointer comparison/subtraction across different objects')\n")
        _printf("def _plt(a, b): _pchk2(a, b); return 1 if a < b else 0\n")
        _printf("def _ple(a, b): _pchk2(a, b); return 1 if a <= b else 0\n")
        _printf("def _pgt(a, b): _pchk2(a, b); return 1 if a > b else 0\n")
        _printf("def _pge(a, b): _pchk2(a, b); return 1 if a >= b else 0\n")
        _printf("def _pdiff_t(a, b, s): _pchk2(a, b); return _cdiv(a - b, s)\n\n")
        _printf("def _bview(p, n, is_wr):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or (is_wr and _BKIND[bid] == 4) or off < 0 or off + n > _len(_BLK[bid]):\n")
        _printf("        _mem_err(p, bid, off, n, is_wr)\n")
        _printf("    return _BLK[bid], off\n\n")
    else:
        _printf("\ndef _r_slow(bid, off, vs, fmt, sz, sh):\n")
        _printf("    buf = _BLK[bid]\n")
        _printf("    v = _mv(buf)[:_len(buf) & ~(sz - 1)].cast(fmt)\n")
        _printf("    vs[bid] = v\n")
        _printf("    return v[off >> sh]\n\n")
        _printf("def _w_slow(bid, off, vs, fmt, sz, sh, val):\n")
        _printf("    buf = _BLK[bid]\n")
        _printf("    v = _mv(buf)[:_len(buf) & ~(sz - 1)].cast(fmt)\n")
        _printf("    vs[bid] = v\n")
        _printf("    v[off >> sh] = val\n")
        _printf("    return val\n\n")
        _printf("def _rb(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: return _Vb[bid][off]\n")
        _printf("    except _TypeError: return _r_slow(bid, off, _Vb, 'b', 1, 0)\n")
        _printf("def _wb(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: _Vb[bid][off] = v; return v\n")
        _printf("    except _TypeError: return _w_slow(bid, off, _Vb, 'b', 1, 0, v)\n")
        _printf("def _rB(p): return _BLK[p >> 32][(p & 4294967295) - 2147483648]\n")
        _printf("def _wB(p, v): _BLK[p >> 32][(p & 4294967295) - 2147483648] = v; return v\n")
        _printf("def _rh(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: return _Vh[bid][off >> 1]\n")
        _printf("    except _TypeError: return _r_slow(bid, off, _Vh, 'h', 2, 1)\n")
        _printf("def _wh(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: _Vh[bid][off >> 1] = v; return v\n")
        _printf("    except _TypeError: return _w_slow(bid, off, _Vh, 'h', 2, 1, v)\n")
        _printf("def _rH(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: return _VH[bid][off >> 1]\n")
        _printf("    except _TypeError: return _r_slow(bid, off, _VH, 'H', 2, 1)\n")
        _printf("def _wH(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: _VH[bid][off >> 1] = v; return v\n")
        _printf("    except _TypeError: return _w_slow(bid, off, _VH, 'H', 2, 1, v)\n")
        _printf("def _ri(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: return _Vi[bid][off >> 2]\n")
        _printf("    except _TypeError: return _r_slow(bid, off, _Vi, _I32, 4, 2)\n")
        _printf("def _wi(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: _Vi[bid][off >> 2] = v; return v\n")
        _printf("    except _TypeError: return _w_slow(bid, off, _Vi, _I32, 4, 2, v)\n")
        _printf("def _rI(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: return _VI[bid][off >> 2]\n")
        _printf("    except _TypeError: return _r_slow(bid, off, _VI, _U32, 4, 2)\n")
        _printf("def _wI(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: _VI[bid][off >> 2] = v; return v\n")
        _printf("    except _TypeError: return _w_slow(bid, off, _VI, _U32, 4, 2, v)\n")
        _printf("def _rq(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: return _Vq[bid][off >> 3]\n")
        _printf("    except _TypeError: return _r_slow(bid, off, _Vq, 'q', 8, 3)\n")
        _printf("def _wq(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: _Vq[bid][off >> 3] = v; return v\n")
        _printf("    except _TypeError: return _w_slow(bid, off, _Vq, 'q', 8, 3, v)\n")
        _printf("def _rQ(p):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: return _VQ[bid][off >> 3]\n")
        _printf("    except _TypeError: return _r_slow(bid, off, _VQ, 'Q', 8, 3)\n")
        _printf("def _wQ(p, v):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    try: _VQ[bid][off >> 3] = v; return v\n")
        _printf("    except _TypeError: return _w_slow(bid, off, _VQ, 'Q', 8, 3, v)\n\n")
        _printf("def _alloc(n):\n")
        _printf("    buf = _bytearray(n if n > 0 else 0)\n")
        _printf("    bid = _len(_BLK)\n")
        _printf("    _BLK.append(buf)\n")
        _printf("    _Vb.append(None); _Vh.append(None); _VH.append(None)\n")
        _printf("    _Vi.append(None); _VI.append(None); _Vq.append(None); _VQ.append(None)\n")
        _printf("    _Vf.append(None); _VF.append(None)\n")
        _printf("    return (bid << 32) | 2147483648\n\n")
        _printf("def _galloc(n): return _alloc(n)\n")
        _printf("def _salloc(n, _x=None): return _alloc(n)\n")
        _printf("def _malloc(n, _ln=0): return _alloc(n)\n")
        _printf("def _calloc(n, sz, _ln=0): return _alloc(n * sz)\n")
        _printf("def _free(p, _ln=0): pass\n")
        _printf("def _realloc(p, n, _ln=0):\n")
        _printf("    if p == 0: return _alloc(n)\n")
        _printf("    if n <= 0: return 0\n")
        _printf("    old_buf = _BLK[p >> 32]\n")
        _printf("    np = _alloc(n)\n")
        _printf("    cp = _min(_len(old_buf), n)\n")
        _printf("    if cp > 0: _BLK[np >> 32][:cp] = old_buf[:cp]\n")
        _printf("    return np\n\n")
        _printf("def _bview(p, n, is_wr):\n")
        _printf("    return _BLK[p >> 32], (p & 4294967295) - 2147483648\n\n")
    _printf("def _str(b):\n")
    _printf("    p = _STRS.get(b)\n")
    _printf("    if p is not None:\n")
    _printf("        return p\n")
    _printf("    buf = b + b'\\x00'\n")
    _printf("    bid = _len(_BLK)\n")
    _printf("    _BLK.append(buf)\n")
    _printf("    _Vb.append(None); _Vh.append(None); _VH.append(None)\n")
    _printf("    _Vi.append(None); _VI.append(None); _Vq.append(None); _VQ.append(None)\n")
    _printf("    _Vf.append(None); _VF.append(None)\n")
    if 0 if opt_no_asan else 1:
        _printf("    _BKIND.append(4)\n")
        _printf("    _BINFO.append((_len(buf), 0))\n")
    _printf("    p = (bid << 32) | 2147483648\n")
    _printf("    _STRS[b] = p\n")
    _printf("    return p\n\n")
    _printf("def _slot(fmt, v=0, _s=None):\n")
    if 0 if opt_no_asan else 1:
        _printf("    p = _salloc(_FMTSZ[fmt], _s) if _s is not None else _galloc(_FMTSZ[fmt])\n")
    else:
        _printf("    p = _alloc(_FMTSZ[fmt])\n")
    _printf("    if v:\n")
    _printf("        if fmt == 'b': _wb(p, v)\n")
    _printf("        elif fmt == 'B': _wB(p, v)\n")
    _printf("        elif fmt == 'h': _wh(p, v)\n")
    _printf("        elif fmt == 'H': _wH(p, v)\n")
    _printf("        elif fmt == _I32: _wi(p, v)\n")
    _printf("        elif fmt == _U32: _wI(p, v)\n")
    _printf("        elif fmt == 'q': _wq(p, v)\n")
    _printf("        elif fmt == 'Q': _wQ(p, v)\n")
    _printf("        elif fmt == 'f': _wf(p, v)\n")
    _printf("        elif fmt == 'd': _wF(p, v)\n")
    _printf("    return p\n\n")
    _printf("def _init_argv():\n")
    _printf("    n = _len(_sys.argv)\n")
    _printf("    ap = _galloc((n + 1) * 8)\n")
    _printf("    for i, a in _enumerate(_sys.argv):\n")
    _printf("        bs = _os.fsencode(a) + b'\\x00'\n")
    _printf("        sp = _galloc(_len(bs))\n")
    _printf("        _BLK[sp >> 32][:] = bs\n")
    _printf("        _wq(ap + i * 8, sp)\n")
    _printf("    return n, ap\n")
    _printf("_ARGC, _ARGV = _init_argv()\n\n")
    _printf("def _i8(v):\n")
    _printf("    return ((v & 255) ^ 128) - 128\n\n")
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
    _printf("def _wu(v, m):\n")
    _printf("    return v & m\n\n")
    _printf("def _ws(v, m, sb):\n")
    _printf("    return ((v & m) ^ sb) - sb\n\n")
    _printf("def _minc(r, w, a, d):\n")
    _printf("    o = r(a); w(a, o + d); return o\n")
    _printf("def _minc_u(r, w, a, d, m):\n")
    _printf("    o = r(a); w(a, (o + d) & m); return o\n")
    _printf("def _minc_s(r, w, a, d, m, s):\n")
    _printf("    o = r(a); w(a, ((o + d) & m ^ s) - s); return o\n")
    _printf("def _minc_t(r, w, a, d, n):\n")
    _printf("    o = r(a); w(a, _chks(o + d, n)); return o\n")
    _printf("def _mpre(r, w, a, d):\n")
    _printf("    v = r(a) + d; w(a, v); return v\n")
    _printf("def _mpre_u(r, w, a, d, m):\n")
    _printf("    v = (r(a) + d) & m; w(a, v); return v\n")
    _printf("def _mpre_s(r, w, a, d, m, s):\n")
    _printf("    v = ((r(a) + d) & m ^ s) - s; w(a, v); return v\n")
    _printf("def _mpre_t(r, w, a, d, n):\n")
    _printf("    v = _chks(r(a) + d, n); w(a, v); return v\n\n")
    _printf("def _memcpy(dst, src, n):\n")
    _printf("    if n > 0:\n")
    _printf("        db, do = _bview(dst, n, 1)\n")
    _printf("        sb, so = _bview(src, n, 0)\n")
    _printf("        db[do:do + n] = sb[so:so + n]\n")
    _printf("    return dst\n\n")
    _printf("def _memmove(dst, src, n):\n")
    _printf("    if n > 0:\n")
    _printf("        db, do = _bview(dst, n, 1)\n")
    _printf("        sb, so = _bview(src, n, 0)\n")
    _printf("        db[do:do + n] = _bytes(sb[so:so + n])\n")
    _printf("    return dst\n\n")
    _printf("def _memset(dst, c, n):\n")
    _printf("    if n > 0:\n")
    _printf("        db, do = _bview(dst, n, 1)\n")
    _printf("        db[do:do + n] = _bytes([c & 255]) * n\n")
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
    _printf("def _cstr(p):\n")
    _printf("    if _isinstance(p, _str_t):\n")
    _printf("        return p\n")
    _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
    if 0 if opt_no_asan else 1:
        _printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):\n")
        _printf("        _mem_err(p, bid, off, 1, 0)\n")
    _printf("    buf = _BLK[bid]\n")
    _printf("    z = buf.find(0, off)\n")
    _printf("    if z < 0:\n")
    if 0 if opt_no_asan else 1:
        _printf("        _mem_err(p, bid, _len(buf), 1, 0)\n")
    else:
        _printf("        z = _len(buf)\n")
    _printf("    return _bytes(buf[off:z]).decode('latin1')\n\n")
    _printf("def _atoi(p):\n")
    _printf("    s = _cstr(p)\n")
    _printf("    i = 0; n = _len(s)\n")
    _printf("    while i < n and s[i] in ' \\t\\n\\r': i += 1\n")
    _printf("    sg = 1\n")
    _printf("    if i < n and s[i] == '-': sg = -1; i += 1\n")
    _printf("    elif i < n and s[i] == '+': i += 1\n")
    _printf("    v = 0\n")
    _printf("    while i < n and '0' <= s[i] <= '9':\n")
    _printf("        v = v * 10 + (_ord(s[i]) - 48)\n")
    _printf("        i += 1\n")
    _printf("    return sg * v\n\n")
    _printf("def ___fopen_r(p):\n")
    _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
    if 0 if opt_no_asan else 1:
        _printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):\n")
        _printf("        _mem_err(p, bid, off, 1, 0)\n")
    _printf("    buf = _BLK[bid]\n")
    _printf("    z = buf.find(0, off)\n")
    _printf("    if z < 0: z = _len(buf)\n")
    _printf("    try:\n")
    _printf("        f = _open(_bytes(buf[off:z]), 'rb')\n")
    _printf("        fid = _len(_FILES)\n")
    _printf("        _FILES.append(f)\n")
    _printf("        return fid\n")
    _printf("    except _OSError:\n")
    _printf("        return 0\n\n")
    _printf("def ___fgetc(f):\n")
    _printf("    b = _FILES[f].read(1)\n")
    _printf("    return b[0] if b else -1\n\n")
    _printf("def ___fclose(f):\n")
    _printf("    _FILES[f].close()\n")
    _printf("    _FILES[f] = None\n\n")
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
    _printf("            while j < n and fmt[j] in 'hlLzjt': j += 1\n")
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
    _printf("                    elif lm == 'll' or lm == 'j' or lm == 'z' or lm == 't':\n")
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
    _printf("                if c == 'p':\n")
    _printf("                    val = _int(args[ai]); ai += 1\n")
    _printf("                    s = '(nil)' if val == 0 else ('0x' + _format(val & 18446744073709551615, 'x'))\n")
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
    _printf("        rc = fn(_ARGC, _ARGV) if nparams == 2 else fn()\n")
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
        _printf("    _check_leaks(fn.__globals__.get('_CFILE', '<unknown>'))\n\n")
        if 0 if opt_no_asan else 1:
            _printf("__all__ = ['_bisect','_os','_sys','_len','_int','_str_t','_bytes','_bytearray','_mv','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_Exception','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_BLK','_Vb','_Vh','_VH','_Vi','_VI','_Vq','_VQ','_Vf','_VF','_STRS','_BKIND','_BINFO','_LIVE','_mem_err','_r_slow','_w_slow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_sfree','_slot','_str','_malloc','_calloc','_realloc','_free','_check_leaks','_pchk2','_plt','_ple','_pgt','_pge','_pdiff_t','_bview','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
        else:
            _printf("__all__ = ['_bisect','_os','_sys','_len','_int','_str_t','_bytes','_bytearray','_mv','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_Exception','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_BLK','_Vb','_Vh','_VH','_Vi','_VI','_Vq','_VQ','_Vf','_VF','_STRS','_mem_err','_r_slow','_w_slow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_sfree','_slot','_str','_malloc','_calloc','_realloc','_free','_bview','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_sys','_len','_int','_str_t','_bytes','_bytearray','_mv','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_Exception','_I32','_U32','_FMTSZ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_BLK','_Vb','_Vh','_VH','_Vi','_VI','_Vq','_VQ','_Vf','_VF','_STRS','_r_slow','_w_slow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_bview','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

def build_dead_to():
    global dead_to, dead_ready
    if dead_ready:
        _free(dead_to, 11832)
    dead_to = _malloc((out_len + 1) * 4 & 0xffffffffffffffff, 11833)
    p = 0
    while p <= out_len:
        _wi(dead_to + p * 4, -1)
        p += 1
    i = n_fn - 1
    while i >= 0:
        if 1 if _ri(fn_out_s + i * 4) >= 0 and (0 if _ri(fn_live + i * 4) else 1) else 0:
            p = _ri(fn_out_s + i * 4)
            while 1 if p < _ri(fn_out_e + i * 4) and p < out_len else 0:
                _wi(dead_to + p * 4, _ri(fn_out_e + i * 4))
                p += 1
        i -= 1
    dead_ready = 1

def is_pos_dead(pos):
    if 0 if dead_ready else 1:
        build_dead_to()
    if 1 if pos < 0 or pos > out_len else 0:
        return -1
    return _ri(dead_to + pos * 4)

def obuf_has_live(sym):
    slen = 0
    while _rb(sym + slen) != 0:
        slen += 1
    p = 0
    while p < out_len:
        skip = is_pos_dead(p)
        if skip >= 0:
            p = skip
            continue
        if p + slen <= out_len:
            ok = 1
            if 1 if p > 0 and (1 if is_alpha(_rB(out_buf + (p - 1))) or is_digit(_rB(out_buf + (p - 1))) else 0) else 0:
                ok = 0
            if 1 if (1 if ok and p + slen < out_len else 0) and (1 if is_alpha(_rB(out_buf + (p + slen))) or is_digit(_rB(out_buf + (p + slen))) else 0) else 0:
                ok = 0
            if ok:
                k = 0
                while k < slen:
                    if _rB(out_buf + (p + k)) & 255 != _rb(sym + k) & 255:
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
        _putchar(_rB(out_buf + p) & 255)
        p += 1

def compute_fn_live():
    global dead_ready
    i = 0
    while i < n_fn:
        _wi(fn_live + i * 4, 0)
        i += 1
    i = 0
    while i < n_fn:
        if out_mode == 1:
            if 1 if _ri(fn_def + i * 4) == 1 and (0 if _ri(fn_stat + i * 4) else 1) else 0:
                _wi(fn_live + i * 4, 1)
        else:
            if 1 if _ri(fn_def + i * 4) == 1 and pool_eq_lit(_ri(fn_name + i * 4), 109, 97, 105, 110, 0, 0, 0, 0) else 0:
                _wi(fn_live + i * 4, 1)
        i += 1
    changed = 1
    while changed:
        changed = 0
        e = 0
        while e < n_cg:
            a = _ri(cg_from + e * 4)
            b = _ri(cg_to + e * 4)
            if 1 if _ri(fn_live + a * 4) and (0 if _ri(fn_live + b * 4) else 1) else 0:
                _wi(fn_live + b * 4, 1)
                changed = 1
            e += 1
    if dead_ready:
        _free(dead_to, 11914)
        dead_ready = 0

def emit_compact_runtime():
    u_str = obuf_has_live(_str(b"_str"))
    u_i8 = obuf_has_live(_str(b"_i8"))
    u_u32 = obuf_has_live(_str(b"_u32"))
    u_i32 = obuf_has_live(_str(b"_i32"))
    u_cdiv = obuf_has_live(_str(b"_cdiv"))
    u_cmod = obuf_has_live(_str(b"_cmod"))
    u_wu = obuf_has_live(_str(b"_wu"))
    u_ws = obuf_has_live(_str(b"_ws"))
    u_minc = obuf_has_live(_str(b"_minc"))
    u_minc_u = obuf_has_live(_str(b"_minc_u"))
    u_minc_s = obuf_has_live(_str(b"_minc_s"))
    u_mpre = obuf_has_live(_str(b"_mpre"))
    u_mpre_u = obuf_has_live(_str(b"_mpre_u"))
    u_mpre_s = obuf_has_live(_str(b"_mpre_s"))
    u_rb = obuf_has_live(_str(b"_rb"))
    u_wb = obuf_has_live(_str(b"_wb"))
    u_rB = obuf_has_live(_str(b"_rB"))
    u_wB = obuf_has_live(_str(b"_wB"))
    u_rh = obuf_has_live(_str(b"_rh"))
    u_wh = obuf_has_live(_str(b"_wh"))
    u_rH = obuf_has_live(_str(b"_rH"))
    u_wH = obuf_has_live(_str(b"_wH"))
    u_ri = obuf_has_live(_str(b"_ri"))
    u_wi = obuf_has_live(_str(b"_wi"))
    u_rI = obuf_has_live(_str(b"_rI"))
    u_wI = obuf_has_live(_str(b"_wI"))
    u_rq = obuf_has_live(_str(b"_rq"))
    u_wq = obuf_has_live(_str(b"_wq"))
    u_rQ = obuf_has_live(_str(b"_rQ"))
    u_wQ = obuf_has_live(_str(b"_wQ"))
    u_galloc = obuf_has_live(_str(b"_galloc"))
    u_salloc = obuf_has_live(_str(b"_salloc"))
    u_slot = obuf_has_live(_str(b"_slot"))
    u_malloc = obuf_has_live(_str(b"_malloc"))
    u_calloc = obuf_has_live(_str(b"_calloc"))
    u_realloc = obuf_has_live(_str(b"_realloc"))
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
    u_cstr = 0
    u_fmt_c = 0
    u_out = 0
    u_mem = 0
    if 1 if u_printf or u_fprintf else 0:
        u_fmt_c = 1
        u_cstr = 1
        u_out = 1
    if u_atoi:
        u_cstr = 1
    if 1 if (1 if u_putchar or u_exit else 0) or opt_linebuf else 0:
        u_out = 1
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if u_str or u_rb else 0) or u_wb else 0) or u_rB else 0) or u_wB else 0) or u_rh else 0) or u_wh else 0) or u_rH else 0) or u_wH else 0) or u_ri else 0) or u_wi else 0) or u_rI else 0) or u_wI else 0) or u_rq else 0) or u_wq else 0) or u_rQ else 0) or u_wQ else 0) or u_galloc else 0) or u_salloc else 0) or u_slot else 0) or u_malloc else 0) or u_calloc else 0) or u_realloc else 0) or u_memcpy else 0) or u_memmove else 0) or u_memset else 0) or u_cstr else 0) or u_fopen else 0) or u_argv else 0) or has_fp else 0:
        u_mem = 1
    _printf("#!/usr/bin/env python3\n")
    if 1 if u_out or u_argv else 0:
        _printf("import os as _os,sys as _sys\n")
    else:
        _printf("import sys as _sys\n")
    _printf("_len,_int,_str_t,_bytes,_bytearray,_mv,_isinstance,_hasattr,_chr,_ord,_format,_open,_frozenset,_min,_enumerate,_OSError,_BrokenPipeError,_KeyboardInterrupt,_TypeError,_Exception=len,int,str,bytes,bytearray,memoryview,isinstance,hasattr,chr,ord,format,open,frozenset,min,enumerate,OSError,BrokenPipeError,KeyboardInterrupt,TypeError,Exception\n")
    _printf("_sys.setrecursionlimit(20000)\n")
    if u_mem:
        _printf("_I32='i' if _mv(_bytearray(4)).cast('i').itemsize==4 else 'l'\n")
        _printf("_U32='I' if _mv(_bytearray(4)).cast('I').itemsize==4 else 'L'\n")
        _printf("_FMTSZ={'b':1,'B':1,'h':2,'H':2,_I32:4,_U32:4,'q':8,'Q':8}\n")
        _printf("_BLK=[None];_Vb=[None];_Vh=[None];_VH=[None];_Vi=[None];_VI=[None];_Vq=[None];_VQ=[None];_Vf=[None];_VF=[None];_STRS={}\n")
        _printf("def _r_slow(b,o,vs,f,sz,sh):buf=_BLK[b];v=_mv(buf)[:_len(buf)&~(sz-1)].cast(f);vs[b]=v;return v[o>>sh]\n")
        _printf("def _w_slow(b,o,vs,f,sz,sh,x):buf=_BLK[b];v=_mv(buf)[:_len(buf)&~(sz-1)].cast(f);vs[b]=v;v[o>>sh]=x;return x\n")
        _printf("def _alloc(n):\n b=_bytearray(n if n>0 else 0);i=_len(_BLK);_BLK.append(b);_Vb.append(None);_Vh.append(None);_VH.append(None);_Vi.append(None);_VI.append(None);_Vq.append(None);_VQ.append(None);_Vf.append(None);_VF.append(None);return(i<<32)|2147483648\n")
        _printf("def _rb(p):\n b=p>>32;o=(p&4294967295)-2147483648\n try:return _Vb[b][o]\n except _TypeError:return _r_slow(b,o,_Vb,'b',1,0)\n")
        _printf("def _wb(p,v):\n b=p>>32;o=(p&4294967295)-2147483648\n try:_Vb[b][o]=v;return v\n except _TypeError:return _w_slow(b,o,_Vb,'b',1,0,v)\n")
        _printf("def _rB(p):return _BLK[p>>32][(p&4294967295)-2147483648]\n")
        _printf("def _wB(p,v):_BLK[p>>32][(p&4294967295)-2147483648]=v;return v\n")
        _printf("def _rh(p):\n b=p>>32;o=(p&4294967295)-2147483648\n try:return _Vh[b][o>>1]\n except _TypeError:return _r_slow(b,o,_Vh,'h',2,1)\n")
        _printf("def _wh(p,v):\n b=p>>32;o=(p&4294967295)-2147483648\n try:_Vh[b][o>>1]=v;return v\n except _TypeError:return _w_slow(b,o,_Vh,'h',2,1,v)\n")
        _printf("def _rH(p):\n b=p>>32;o=(p&4294967295)-2147483648\n try:return _VH[b][o>>1]\n except _TypeError:return _r_slow(b,o,_VH,'H',2,1)\n")
        _printf("def _wH(p,v):\n b=p>>32;o=(p&4294967295)-2147483648\n try:_VH[b][o>>1]=v;return v\n except _TypeError:return _w_slow(b,o,_VH,'H',2,1,v)\n")
        _printf("def _ri(p):\n b=p>>32;o=(p&4294967295)-2147483648\n try:return _Vi[b][o>>2]\n except _TypeError:return _r_slow(b,o,_Vi,_I32,4,2)\n")
        _printf("def _wi(p,v):\n b=p>>32;o=(p&4294967295)-2147483648\n try:_Vi[b][o>>2]=v;return v\n except _TypeError:return _w_slow(b,o,_Vi,_I32,4,2,v)\n")
        _printf("def _rI(p):\n b=p>>32;o=(p&4294967295)-2147483648\n try:return _VI[b][o>>2]\n except _TypeError:return _r_slow(b,o,_VI,_U32,4,2)\n")
        _printf("def _wI(p,v):\n b=p>>32;o=(p&4294967295)-2147483648\n try:_VI[b][o>>2]=v;return v\n except _TypeError:return _w_slow(b,o,_VI,_U32,4,2,v)\n")
        _printf("def _rq(p):\n b=p>>32;o=(p&4294967295)-2147483648\n try:return _Vq[b][o>>3]\n except _TypeError:return _r_slow(b,o,_Vq,'q',8,3)\n")
        _printf("def _wq(p,v):\n b=p>>32;o=(p&4294967295)-2147483648\n try:_Vq[b][o>>3]=v;return v\n except _TypeError:return _w_slow(b,o,_Vq,'q',8,3,v)\n")
        _printf("def _rQ(p):\n b=p>>32;o=(p&4294967295)-2147483648\n try:return _VQ[b][o>>3]\n except _TypeError:return _r_slow(b,o,_VQ,'Q',8,3)\n")
        _printf("def _wQ(p,v):\n b=p>>32;o=(p&4294967295)-2147483648\n try:_VQ[b][o>>3]=v;return v\n except _TypeError:return _w_slow(b,o,_VQ,'Q',8,3,v)\n")
        _printf("def _galloc(n):return _alloc(n)\n")
        _printf("def _salloc(n,_x=None):return _alloc(n)\n")
    if u_stdout:
        _printf("stdout=1\n")
    if u_stderr:
        _printf("stderr=2\n")
    if u_getchar:
        _printf("_IN=b''\n_INLEN=0\n_IPOS=0\n")
    if u_out:
        _printf("_OUT=_bytearray()\n_LINEBUF=-1\n")
    if 1 if (1 if u_fopen or u_fgetc else 0) or u_fclose else 0:
        _printf("_FILES=[None]\n")
    if u_argv:
        _printf("def _init_argv():\n n=_len(_sys.argv);ap=_alloc((n+1)*8)\n for i,a in _enumerate(_sys.argv):bs=_os.fsencode(a)+b'\\x00';sp=_alloc(_len(bs));_BLK[sp>>32][:]=bs;_wq(ap+i*8,sp)\n return n,ap\n_ARGC,_ARGV=_init_argv()\n")
    if u_str:
        _printf("def _str(b):\n p=_STRS.get(b)\n if p is not None:return p\n buf=b+b'\\x00';i=_len(_BLK);_BLK.append(buf);_Vb.append(None);_Vh.append(None);_VH.append(None);_Vi.append(None);_VI.append(None);_Vq.append(None);_VQ.append(None);_Vf.append(None);_VF.append(None);p=(i<<32)|2147483648;_STRS[b]=p;return p\n")
    if u_slot:
        _printf("def _slot(f,v=0,_s=None):\n p=_alloc(_FMTSZ[f])\n if v:\n  if f=='b':_wb(p,v)\n  elif f=='B':_wB(p,v)\n  elif f=='h':_wh(p,v)\n  elif f=='H':_wH(p,v)\n  elif f==_I32:_wi(p,v)\n  elif f==_U32:_wI(p,v)\n  elif f=='q':_wq(p,v)\n  elif f=='Q':_wQ(p,v)\n  elif f=='f':_wf(p,v)\n  elif f=='d':_wF(p,v)\n return p\n")
    if u_i8:
        _printf("def _i8(v):return((v&255)^128)-128\n")
    if u_u32:
        _printf("def _u32(v):return v&4294967295\n")
    if u_i32:
        _printf("def _i32(v):return((v&4294967295)^2147483648)-2147483648\n")
    if u_cdiv:
        _printf("def _cdiv(a,b):\n if a>=0 and b>0:return a//b\n q=a//b;return q+1 if q<0 and a%%b else q\n")
    if u_cmod:
        _printf("def _cmod(a,b):\n if a>=0 and b>0:return a%%b\n r=a%%b;return r-b if r and((a<0)!=(b<0)) else r\n")
    if u_wu:
        _printf("def _wu(v,m):return v&m\n")
    if u_ws:
        _printf("def _ws(v,m,s):return((v&m)^s)-s\n")
    if u_minc:
        _printf("def _minc(r,w,a,d):o=r(a);w(a,o+d);return o\n")
    if u_minc_u:
        _printf("def _minc_u(r,w,a,d,m):o=r(a);w(a,(o+d)&m);return o\n")
    if u_minc_s:
        _printf("def _minc_s(r,w,a,d,m,s):o=r(a);w(a,((o+d)&m^s)-s);return o\n")
    if u_mpre:
        _printf("def _mpre(r,w,a,d):v=r(a)+d;w(a,v);return v\n")
    if u_mpre_u:
        _printf("def _mpre_u(r,w,a,d,m):v=(r(a)+d)&m;w(a,v);return v\n")
    if u_mpre_s:
        _printf("def _mpre_s(r,w,a,d,m,s):v=((r(a)+d)&m^s)-s;w(a,v);return v\n")
    if 1 if u_malloc or u_calloc else 0:
        _printf("def _malloc(n,_ln=0):return _alloc(n)\n")
    if u_calloc:
        _printf("def _calloc(n,s,_ln=0):return _alloc(n*s)\n")
    if u_realloc:
        _printf("def _realloc(p,n,_ln=0):\n if p==0:return _alloc(n)\n if n<=0:return 0\n o=_BLK[p>>32];np=_alloc(n);c=_min(_len(o),n)\n if c>0:_BLK[np>>32][:c]=o[:c]\n return np\n")
    if u_free:
        _printf("def _free(p,_ln=0):pass\n")
    if u_memcpy:
        _printf("def _memcpy(d,s,n):\n if n>0:_BLK[d>>32][(d&4294967295)-2147483648:(d&4294967295)-2147483648+n]=_BLK[s>>32][(s&4294967295)-2147483648:(s&4294967295)-2147483648+n]\n return d\n")
    if u_memmove:
        _printf("def _memmove(d,s,n):\n if n>0:_BLK[d>>32][(d&4294967295)-2147483648:(d&4294967295)-2147483648+n]=_bytes(_BLK[s>>32][(s&4294967295)-2147483648:(s&4294967295)-2147483648+n])\n return d\n")
    if u_memset:
        _printf("def _memset(d,c,n):\n if n>0:_BLK[d>>32][(d&4294967295)-2147483648:(d&4294967295)-2147483648+n]=_bytes([c&255])*n\n return d\n")
    if u_out:
        _printf("def _flush_out():\n if _OUT:\n  try:_sys.stdout.buffer.write(_OUT);_sys.stdout.buffer.flush()\n  except _BrokenPipeError:\n   del _OUT[:]\n   try:fd=_sys.stdout.fileno();dn=_os.open(_os.devnull,_os.O_WRONLY);_os.dup2(dn,fd);_os.close(dn)\n   except _Exception:pass\n   _sys.exit(141)\n  del _OUT[:]\n")
    if u_getchar:
        _printf("def _getchar():\n global _IN,_INLEN,_IPOS\n if _IPOS>=_INLEN:\n")
        if u_out:
            _printf("  if _LINEBUF==1 and _OUT:_flush_out()\n")
        _printf("  b=_sys.stdin.buffer;_IN=b.read1(65536) if _hasattr(b,'read1') else b.read(65536);_INLEN=_len(_IN);_IPOS=0\n  if _INLEN==0:return -1\n c=_IN[_IPOS];_IPOS+=1;return c\n")
    if u_cstr:
        _printf("def _cstr(p):\n if _isinstance(p,_str_t):return p\n b=_BLK[p>>32];o=(p&4294967295)-2147483648;z=b.find(0,o)\n return _bytes(b[o:z if z>=0 else _len(b)]).decode('latin1')\n")
    if u_atoi:
        _printf("def _atoi(p):\n s=_cstr(p);i=0;n=_len(s)\n while i<n and s[i] in ' \\t\\n\\r':i+=1\n sg=1\n if i<n and s[i]=='-':sg=-1;i+=1\n elif i<n and s[i]=='+':i+=1\n v=0\n while i<n and '0'<=s[i]<='9':v=v*10+_ord(s[i])-48;i+=1\n return sg*v\n")
    if u_fopen:
        _printf("def ___fopen_r(p):\n b=_BLK[p>>32];o=(p&4294967295)-2147483648;z=b.find(0,o)\n try:f=_open(_bytes(b[o:z if z>=0 else _len(b)]),'rb');i=_len(_FILES);_FILES.append(f);return i\n except _OSError:return 0\n")
    if u_fgetc:
        _printf("def ___fgetc(f):b=_FILES[f].read(1);return b[0] if b else -1\n")
    if u_fclose:
        _printf("def ___fclose(f):_FILES[f].close();_FILES[f]=None\n")
    if u_putchar:
        _printf("def _putchar(c):\n b=c&255;_OUT.append(b)\n if(_LINEBUF==1 and b==10)or _len(_OUT)>=65536:_flush_out()\n return b\n")
    if u_fmt_c:
        _printf("def _fmt_c(f,a):\n if not _isinstance(f,_str_t):f=_cstr(f)\n ai=0;i=0;n=_len(f);o=[]\n while i<n:\n  if f[i]=='%%' and i+1<n:\n   if f[i+1]=='%%':o.append('%%');i+=2;continue\n   j=i+1;fl=''\n   while j<n and f[j] in '-+ #0':fl+=f[j];j+=1\n   w=None\n   if j<n and f[j]=='*':\n    w=_int(a[ai]);ai+=1;j+=1\n    if w<0:fl+='-';w=-w\n   else:\n    ws=j\n    while j<n and '0'<=f[j]<='9':j+=1\n    if j>ws:w=_int(f[ws:j])\n   pr=None\n   if j<n and f[j]=='.':\n    j+=1\n    if j<n and f[j]=='*':\n     pr=_int(a[ai]);ai+=1;j+=1\n     if pr<0:pr=None\n    else:\n     ps=j\n     while j<n and '0'<=f[j]<='9':j+=1\n     pr=_int(f[ps:j]) if j>ps else 0\n   ls=j\n   while j<n and f[j] in 'hlLzjt':j+=1\n   lm=f[ls:j]\n   if j<n:\n    c=f[j]\n    if c in 'diuxXo':\n     v=_int(a[ai]);ai+=1\n     if lm=='hh':\n      v&=255\n      if c in 'di' and v>=128:v-=256\n     elif lm=='h':\n      v&=65535\n      if c in 'di' and v>=32768:v-=65536\n     elif lm=='ll' or lm=='j' or lm=='z' or lm=='t':\n      v&=18446744073709551615\n      if c in 'di' and v>=9223372036854775808:v-=18446744073709551616\n     else:\n      v&=4294967295\n      if c in 'di' and v>=2147483648:v-=4294967296\n     sp='%%'+fl+(_str_t(w) if w is not None else '')+('.'+_str_t(pr) if pr is not None else '')+('d' if c=='i' else c)\n     o.append(sp%%v);i=j+1;continue\n    if c=='s':\n     s=_cstr(a[ai]);ai+=1\n     if pr is not None:s=s[:pr]\n     if w is not None and _len(s)<w:s=(s+' '*(w-_len(s))) if '-' in fl else (' '*(w-_len(s))+s)\n     o.append(s);i=j+1;continue\n    if c=='c':\n     s=_chr(_int(a[ai])&255);ai+=1\n     if w is not None and _len(s)<w:s=(s+' '*(w-_len(s))) if '-' in fl else (' '*(w-_len(s))+s)\n     o.append(s);i=j+1;continue\n    if c=='p':\n     v=_int(a[ai]);ai+=1\n     s='(nil)' if v==0 else('0x'+_format(v&18446744073709551615,'x'))\n     if w is not None and _len(s)<w:s=(s+' '*(w-_len(s))) if '-' in fl else (' '*(w-_len(s))+s)\n     o.append(s);i=j+1;continue\n  o.append(f[i]);i+=1\n return''.join(o).encode('latin1')\n")
    if u_printf:
        _printf("def _printf(f,*a):\n d=_fmt_c(f,a);_OUT.extend(d)\n if(_LINEBUF==1 and 10 in d)or _len(_OUT)>=65536:_flush_out()\n return _len(d)\n")
    if u_fprintf:
        _printf("def _fprintf(s,f,*a):\n d=_fmt_c(f,a)\n if s==2:_sys.stderr.buffer.write(d);_sys.stderr.buffer.flush()\n else:\n  _OUT.extend(d)\n  if(_LINEBUF==1 and 10 in d)or _len(_OUT)>=65536:_flush_out()\n return _len(d)\n")
    if u_exit:
        _printf("def _exit(c):_flush_out();_sys.exit(_int(c))\n")
    if has_fp:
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
    if 1 if (1 if (1 if argc >= 2 and _rb(_rq(argv + 1 * 8) + 0) == 45 else 0) and _rb(_rq(argv + 1 * 8) + 1) == 45 else 0) and _rb(_rq(argv + 1 * 8) + 2) == 101 else 0:
        ei = 2
        while ei < argc:
            if 1 if (1 if _rb(_rq(argv + ei * 8) + 0) == 45 and _rb(_rq(argv + ei * 8) + 1) == 45 else 0) and _rb(_rq(argv + ei * 8) + 2) == 110 else 0:
                opt_no_asan = 1
            ei += 1
        emit_runtime()
        return 0
    src_cap = 262144
    src = _malloc(src_cap * 4, 12102)
    pool_cap = 262144
    pool = _malloc(pool_cap * 4, 12104)
    ebuf_cap = 262144
    ebuf = _malloc(ebuf_cap * 4, 12106)
    str_cap = 16384
    str_buf = _malloc(str_cap * 4, 12108)
    loc_cap = 512
    loc_name = _malloc(loc_cap * 4, 12110)
    loc_ptr = _malloc(loc_cap * 4, 12111)
    loc_bt = _malloc(loc_cap * 4, 12112)
    loc_arr = _malloc(loc_cap * 4, 12113)
    loc_parr = _malloc(loc_cap * 4, 12114)
    loc_dim = _malloc(loc_cap * 4, 12115)
    loc_pta = _malloc(loc_cap * 4, 12116)
    loc_esc = _malloc(loc_cap * 4, 12117)
    loc_py = _malloc(loc_cap * 4, 12118)
    loc_has_rng = _malloc(loc_cap * 4, 12119)
    loc_rlo = _malloc(loc_cap * 4, 12120)
    loc_rhi = _malloc(loc_cap * 4, 12121)
    ssa_loc_cap = 128
    ssa_loc_name = _malloc(ssa_loc_cap * 4, 12123)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _malloc(seen_loc_cap * 4, 12126)
    n_seen_loc = 0
    loc_uid = 0
    stat_loc_uid = 0
    last_decl_stat = 0
    block_depth = 0
    sl_cap = 1024
    sl_len = 0
    sl_buf = _malloc(sl_cap, 12133)
    glb_cap = 512
    glb_name = _malloc(glb_cap * 4, 12135)
    glb_hnext = _malloc(glb_cap * 4, 12136)
    glb_hhead = _malloc(4096 * 4, 12137)
    fn_hhead = _malloc(4096 * 4, 12138)
    id_hhead = _malloc(4096 * 4, 12139)
    hi = 0
    while hi < 4096:
        _wi(glb_hhead + hi * 4, -1)
        _wi(fn_hhead + hi * 4, -1)
        _wi(id_hhead + hi * 4, -1)
        hi += 1
    id_cap = 1024
    n_id = 0
    id_hnext = _malloc(id_cap * 4, 12142)
    id_off = _malloc(id_cap * 4, 12143)
    id_len = _malloc(id_cap * 4, 12144)
    id_tok = _malloc(id_cap * 4, 12145)
    id_mac = _malloc(id_cap * 4, 12146)
    ca_cap = 512
    ca_sp = 0
    ca_e = _malloc(ca_cap * 4, 12148)
    ca_prec = _malloc(ca_cap * 4, 12148)
    ca_bt = _malloc(ca_cap * 4, 12148)
    ca_ptr = _malloc(ca_cap * 4, 12148)
    ca_c = _malloc(ca_cap * 4, 12149)
    ca_cv = _malloc(ca_cap * 4, 12149)
    ca_hr = _malloc(ca_cap * 4, 12149)
    ca_rlo = _malloc(ca_cap * 4, 12150)
    ca_rhi = _malloc(ca_cap * 4, 12150)
    ca_nn = _malloc(ca_cap * 4, 12150)
    ca_var = _malloc(ca_cap * 4, 12150)
    scan_hhead = _malloc(256 * 4, 12151)
    _L1_hi = 0
    while _L1_hi < 256:
        _wi(scan_hhead + _L1_hi * 4, -1)
        _L1_hi += 1
    ch_cls = _malloc(256 * 4, 12153)
    ci = 0
    while ci < 256:
        if 1 if (1 if (1 if ci == 32 or ci == 9 else 0) or ci == 10 else 0) or ci == 13 else 0:
            _wi(ch_cls + ci * 4, 1)
        elif 1 if ci >= 48 and ci <= 57 else 0:
            _wi(ch_cls + ci * 4, 2)
        elif 1 if (1 if (1 if ci >= 97 and ci <= 122 else 0) or (1 if ci >= 65 and ci <= 90 else 0) else 0) or ci == 95 else 0:
            _wi(ch_cls + ci * 4, 3)
        else:
            _wi(ch_cls + ci * 4, 0)
        ci += 1
    glb_ptr = _malloc(glb_cap * 4, 12164)
    glb_bt = _malloc(glb_cap * 4, 12165)
    glb_arr = _malloc(glb_cap * 4, 12166)
    glb_parr = _malloc(glb_cap * 4, 12167)
    glb_dim = _malloc(glb_cap * 4, 12168)
    glb_pta = _malloc(glb_cap * 4, 12169)
    glb_file = _malloc(glb_cap * 4, 12170)
    glb_line = _malloc(glb_cap * 4, 12171)
    glb_stat = _malloc(glb_cap * 4, 12172)
    glb_written = _malloc(glb_cap * 4, 12173)
    glb_esc = _malloc(glb_cap * 4, 12174)
    gesc_cap = 64
    n_gesc = 0
    gesc_name = _malloc(gesc_cap * 4, 12176)
    fn_cap = 512
    fn_name = _malloc(fn_cap * 4, 12178)
    fn_hnext = _malloc(fn_cap * 4, 12179)
    fn_ret = _malloc(fn_cap * 4, 12180)
    fn_ret_bt = _malloc(fn_cap * 4, 12181)
    fn_def = _malloc(fn_cap * 4, 12182)
    fn_file = _malloc(fn_cap * 4, 12183)
    fn_line = _malloc(fn_cap * 4, 12184)
    fn_stat = _malloc(fn_cap * 4, 12185)
    fn_called = _malloc(fn_cap * 4, 12186)
    fn_cfile = _malloc(fn_cap * 4, 12187)
    fn_cline = _malloc(fn_cap * 4, 12188)
    fn_is_inl = _malloc(fn_cap * 4, 12189)
    fn_inl_pos = _malloc(fn_cap * 4, 12190)
    fn_inl_end = _malloc(fn_cap * 4, 12191)
    fn_inl_np = _malloc(fn_cap * 4, 12192)
    fn_inl_pbase = _malloc(fn_cap * 4, 12193)
    fn_inl_busy = _malloc(fn_cap * 4, 12194)
    fn_has_rng = _malloc(fn_cap * 4, 12195)
    fn_rlo = _malloc(fn_cap * 4, 12196)
    fn_rhi = _malloc(fn_cap * 4, 12197)
    fn_is_empty = _malloc(fn_cap * 4, 12198)
    f32_lit_cap = 64
    n_f32_lit = 0
    f32_lit_off = _malloc(f32_lit_cap * 4, 12200)
    td_cap = 128
    n_td = 0
    td_name = _malloc(td_cap * 4, 12202)
    td_bt = _malloc(td_cap * 4, 12203)
    td_ptr = _malloc(td_cap * 4, 12204)
    td_dim = _malloc(td_cap * 4, 12205)
    td_pta = _malloc(td_cap * 4, 12206)
    last_td_ptr = 0
    last_td_dim = 0
    last_td_pta = 0
    dim_cap = 256
    dim_len = _malloc(dim_cap * 4, 12211)
    dim_stride = _malloc(dim_cap * 4, 12212)
    dim_next = _malloc(dim_cap * 4, 12213)
    _wi(dim_len + 0 * 4, 0)
    _wi(dim_stride + 0 * 4, 1)
    _wi(dim_next + 0 * 4, 0)
    n_dim = 1
    iv_cap = 256
    iv_len = 0
    iv_buf = _malloc(iv_cap * 4, 12217)
    stmt_elided = 0
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _malloc(inl_cap * 4, 12222)
    inl_num = _malloc(inl_cap * 4, 12223)
    inl_id = _malloc(inl_cap * 4, 12224)
    inl_uns = _malloc(inl_cap * 4, 12225)
    inl_nstr = _malloc(inl_cap * 4, 12226)
    inl_line = _malloc(inl_cap * 4, 12227)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _malloc(inl_pcap * 4, 12230)
    inl_pptr = _malloc(inl_pcap * 4, 12231)
    inl_pbt = _malloc(inl_pcap * 4, 12232)
    inl_pdim = _malloc(inl_pcap * 4, 12233)
    inl_ppta = _malloc(inl_pcap * 4, 12234)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _malloc(16 * 4, 12237)
    inl_end_st = _malloc(16 * 4, 12238)
    inl_sbase_st = _malloc(16 * 4, 12239)
    inl_np_st = _malloc(16 * 4, 12240)
    inl_uid = 0
    sub_cap = 128
    sub_name = _malloc(sub_cap * 4, 12243)
    sub_ebuf = _malloc(sub_cap * 4, 12244)
    sub_first = _malloc(sub_cap * 4, 12245)
    sub_prec = _malloc(sub_cap * 4, 12246)
    sub_bt = _malloc(sub_cap * 4, 12247)
    sub_ptr = _malloc(sub_cap * 4, 12248)
    sub_dim = _malloc(sub_cap * 4, 12249)
    sub_pta = _malloc(sub_cap * 4, 12250)
    sub_nn = _malloc(sub_cap * 4, 12251)
    sub_c = _malloc(sub_cap * 4, 12252)
    sub_cv = _malloc(sub_cap * 4, 12253)
    sub_hr = _malloc(sub_cap * 4, 12254)
    sub_rlo = _malloc(sub_cap * 4, 12255)
    sub_rhi = _malloc(sub_cap * 4, 12256)
    sub_len = 0
    esc_name = _malloc(esc_cap * 4, 12258)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _malloc(nn_loc_cap * 4, 12261)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _malloc(mac_cap * 4, 12264)
    mac_body = _malloc(mac_cap * 4, 12265)
    mac_blen = _malloc(mac_cap * 4, 12266)
    mac_def = _malloc(mac_cap * 4, 12267)
    mac_busy = _malloc(mac_cap * 4, 12268)
    n_mac = 0
    pp_active = _malloc(64 * 4, 12270)
    pp_taken = _malloc(64 * 4, 12271)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _malloc(32 * 4, 12275)
    in_pos = _malloc(32 * 4, 12276)
    in_end = _malloc(32 * 4, 12277)
    in_mac = _malloc(32 * 4, 12278)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _malloc(ft_cap * 4, 12282)
    ft_num = _malloc(ft_cap * 4, 12283)
    ft_id = _malloc(ft_cap * 4, 12284)
    ft_uns = _malloc(ft_cap * 4, 12285)
    ft_nstr = _malloc(ft_cap * 4, 12286)
    ft_line = _malloc(ft_cap * 4, 12287)
    ft_scap = 131072
    ft_sbuf = _malloc(ft_scap * 4, 12289)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = 0
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _malloc(ext_cap * 4, 12297)
    ext_mod = _malloc(ext_cap * 4, 12298)
    ext_ptr = _malloc(ext_cap * 4, 12299)
    ext_bt = _malloc(ext_cap * 4, 12300)
    n_ext = 0
    imp_mod = _malloc(64 * 4, 12302)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _malloc(lmap_cap * 4, 12305)
    lmap_c = _malloc(lmap_cap * 4, 12306)
    n_lmap = 0
    inc_dirs = _malloc(64 * 4, 12308)
    n_inc = 0
    eu_calls = _malloc(128 * 4, 12310)
    eu_mod = _malloc(128 * 4, 12311)
    eu_read = _malloc(128 * 4, 12312)
    sw_st = _malloc(64 * 4, 12313)
    sw_has_c = _malloc(64 * 4, 12314)
    sw_sp = 0
    sw_inner_loop = 0
    sw_uid = 0
    eu_reset()
    def_mac_cstr(_str(b"__OTCC_PY__"), _str(b"9"))
    def_mac_cstr(_str(b"__OTCC_PY_VERSION__"), _str(b"910"))
    def_mac_cstr(_str(b"EOF"), _str(b"-1"))
    def_mac_cstr(_str(b"BITINT_MAXWIDTH"), _str(b"64"))
    def_mac_cstr(_str(b"NULL"), _str(b"((void *)0)"))
    add_td_cstr(_str(b"size_t"), 2064)
    add_td_cstr(_str(b"ptrdiff_t"), 1064)
    arg_src_idx = -1
    arg_file_idx = -1
    arg_mod_idx = -1
    ai = 1
    while ai < argc:
        if 1 if _rb(_rq(argv + ai * 8) + 0) == 45 and _rb(_rq(argv + ai * 8) + 1) == 45 else 0:
            if _rb(_rq(argv + ai * 8) + 2) == 109:
                out_mode = 1
                if ai + 1 < argc:
                    ai += 1
                    arg_mod_idx = ai
            elif _rb(_rq(argv + ai * 8) + 2) == 117:
                out_mode = 2
            elif 1 if _rb(_rq(argv + ai * 8) + 2) == 115 and _rb(_rq(argv + ai * 8) + 3) == 114 else 0:
                if ai + 1 < argc:
                    ai += 1
                    arg_src_idx = ai
            elif 1 if _rb(_rq(argv + ai * 8) + 2) == 115 and _rb(_rq(argv + ai * 8) + 3) == 116 else 0:
                opt_strip = 1
            elif _rb(_rq(argv + ai * 8) + 2) == 116:
                opt_trap = 1
            elif _rb(_rq(argv + ai * 8) + 2) == 87:
                opt_werror = 1
            elif _rb(_rq(argv + ai * 8) + 2) == 112:
                opt_pedantic = 1
            elif _rb(_rq(argv + ai * 8) + 2) == 108:
                opt_linebuf = 1
            elif 1 if _rb(_rq(argv + ai * 8) + 2) == 99 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0:
                opt_compact = 1
            elif 1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 110 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0) and _rb(_rq(argv + ai * 8) + 4) == 45 else 0) and _rb(_rq(argv + ai * 8) + 5) == 97 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 110 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0) and _rb(_rq(argv + ai * 8) + 4) == 45 else 0) and _rb(_rq(argv + ai * 8) + 5) == 105 else 0:
                opt_no_inline = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 102 and _rb(_rq(argv + ai * 8) + 3) == 108 else 0) and _rb(_rq(argv + ai * 8) + 4) == 111 else 0) and _rb(_rq(argv + ai * 8) + 5) == 97 else 0) and _rb(_rq(argv + ai * 8) + 6) == 116 else 0) and _rb(_rq(argv + ai * 8) + 7) == 45 else 0) and _rb(_rq(argv + ai * 8) + 8) == 101 else 0) and _rb(_rq(argv + ai * 8) + 9) == 118 else 0) and _rb(_rq(argv + ai * 8) + 10) == 97 else 0) and _rb(_rq(argv + ai * 8) + 11) == 108 else 0) and _rb(_rq(argv + ai * 8) + 12) == 61 else 0) and _rb(_rq(argv + ai * 8) + 13) == 100 else 0:
                opt_float_eval_double = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 105 and _rb(_rq(argv + ai * 8) + 3) == 110 else 0) and _rb(_rq(argv + ai * 8) + 4) == 100 else 0) and _rb(_rq(argv + ai * 8) + 5) == 101 else 0) and _rb(_rq(argv + ai * 8) + 6) == 110 else 0) and _rb(_rq(argv + ai * 8) + 7) == 116 else 0) and _rb(_rq(argv + ai * 8) + 8) == 61 else 0:
                iv = 0
                k = 9
                if 1 if _rb(_rq(argv + ai * 8) + k) < 48 or _rb(_rq(argv + ai * 8) + k) > 57 else 0:
                    _fprintf(stderr, "error: invalid --indent value '%s'\n", _rq(argv + ai * 8))
                    return 1
                while 1 if _rb(_rq(argv + ai * 8) + k) >= 48 and _rb(_rq(argv + ai * 8) + k) <= 57 else 0:
                    iv = iv * 10 + (_rb(_rq(argv + ai * 8) + k) - 48)
                    k += 1
                if 1 if _rb(_rq(argv + ai * 8) + k) != 0 or iv < 1 else 0:
                    _fprintf(stderr, "error: --indent must be >= 1\n")
                    return 1
                opt_indent = iv
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", _rq(argv + ai * 8))
                return 1
        elif 1 if _rb(_rq(argv + ai * 8) + 0) == 45 and _rb(_rq(argv + ai * 8) + 1) != 0 else 0:
            opt = _rb(_rq(argv + ai * 8) + 1)
            if 1 if (1 if opt == 68 or opt == 85 else 0) or opt == 73 else 0:
                arg_i = ai
                off = 2
                if _rb(_rq(argv + ai * 8) + 2) == 0:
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
                    while _rb(_rq(argv + arg_i * 8) + off) != 0:
                        pool_push(_rb(_rq(argv + arg_i * 8) + ((off := off + 1) - 1)) & 255)
                    pool_push(0)
                    _wi(inc_dirs + ((n_inc := n_inc + 1) - 1) * 4, ds)
                elif opt == 85:
                    ns = pool_len
                    while _rb(_rq(argv + arg_i * 8) + off) != 0:
                        pool_push(_rb(_rq(argv + arg_i * 8) + ((off := off + 1) - 1)))
                    pool_push(0)
                    undef_mac(ns)
                else:
                    _L2_ns = pool_len
                    nlen = 0
                    bad_name = 0
                    while 1 if _rb(_rq(argv + arg_i * 8) + off) != 0 and _rb(_rq(argv + arg_i * 8) + off) != 61 else 0:
                        ch = _rb(_rq(argv + arg_i * 8) + off) & 255
                        if 1 if nlen == 0 and (0 if is_alpha(ch) else 1) else 0:
                            bad_name = 1
                        if 1 if (1 if nlen > 0 and (0 if is_alpha(ch) else 1) else 0) and (0 if is_digit(ch) else 1) else 0:
                            bad_name = 1
                        pool_push(ch)
                        nlen += 1
                        off += 1
                    pool_push(0)
                    if 1 if nlen == 0 or bad_name else 0:
                        _fprintf(stderr, "error: invalid -D macro name '%s'\n", _rq(argv + arg_i * 8))
                        return 1
                    bs = pool_len
                    bl = 0
                    if _rb(_rq(argv + arg_i * 8) + off) == 61:
                        off += 1
                        while _rb(_rq(argv + arg_i * 8) + off) != 0:
                            pool_push(_rb(_rq(argv + arg_i * 8) + off) & 255)
                            bl += 1
                            off += 1
                    else:
                        pool_push(49)
                        bl = 1
                    pool_push(0)
                    def_mac_text(_L2_ns, bs, bl)
            else:
                _fprintf(stderr, "error: unknown option '%s'\n", _rq(argv + ai * 8))
                return 1
        else:
            arg_file_idx = ai
        ai += 1
    if arg_mod_idx >= 0:
        self_mod = pool_len
        _L3_k = 0
        while _rb(_rq(argv + arg_mod_idx * 8) + _L3_k) != 0:
            pool_push(_rb(_rq(argv + arg_mod_idx * 8) + ((_L3_k := _L3_k + 1) - 1)))
        pool_push(0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        _L4_k = 0
        while _rb(_rq(argv + arg_src_idx * 8) + _L4_k) != 0:
            pool_push(_rb(_rq(argv + arg_src_idx * 8) + ((_L4_k := _L4_k + 1) - 1)))
        pool_push(0)
    elif arg_file_idx >= 0:
        _L5_k = 0
        while _rb(_rq(argv + arg_file_idx * 8) + _L5_k) != 0:
            pool_push(_rb(_rq(argv + arg_file_idx * 8) + ((_L5_k := _L5_k + 1) - 1)))
        pool_push(0)
    elif self_mod >= 0:
        _L6_k = self_mod
        while _ri(pool + _L6_k * 4) != 0:
            pool_push(_ri(pool + ((_L6_k := _L6_k + 1) - 1) * 4))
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
        fp = ___fopen_r(_rq(argv + arg_file_idx * 8))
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
            _wi(src + ((src_len := src_len + 1) - 1) * 4, _L7_ch)
        ___fclose(fp)
    else:
        while 1:
            _L8_ch = _getchar()
            if _L8_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            _wi(src + ((src_len := src_len + 1) - 1) * 4, _L8_ch)
    src_pos = 0
    src_line = 1
    if 1 if (1 if (1 if src_len >= 3 and _ri(src + 0 * 4) == 239 else 0) and _ri(src + 1 * 4) == 187 else 0) and _ri(src + 2 * 4) == 191 else 0:
        src_pos = 3
    if opt_compact:
        opt_strip = 1
        opt_no_asan = 1
        opt_trap = 0
        opt_indent = 1
        out_cap = 1048576
        out_buf = _malloc(out_cap, 12516)
        fn_out_s = _malloc(fn_cap * 4, 12517)
        fn_out_e = _malloc(fn_cap * 4, 12518)
        fn_live = _malloc(fn_cap * 4, 12519)
        cg_cap = 8192
        cg_from = _malloc(cg_cap * 4, 12521)
        cg_to = _malloc(cg_cap * 4, 12522)
        _L9_ci = 0
        while _L9_ci < fn_cap:
            _wi(fn_out_s + _L9_ci * 4, -1)
            _wi(fn_out_e + _L9_ci * 4, -1)
            _wi(fn_live + _L9_ci * 4, 0)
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
        if 1 if _ri(fn_def + fi * 4) == 0 and _ri(fn_called + fi * 4) else 0:
            err_str(_ri(fn_cfile + fi * 4))
            _fprintf(stderr, ":%d: error: undefined reference to '", _ri(fn_cline + fi * 4))
            err_str(_ri(fn_name + fi * 4))
            _fprintf(stderr, "'\n")
            err_count += 1
        fi += 1
    if 1 if (1 if out_mode == 0 or out_mode == 2 else 0) and err_count == 0 else 0:
        has_main = 0
        fi = 0
        while fi < n_fn:
            if 1 if _ri(fn_def + fi * 4) == 1 and pool_eq_lit(_ri(fn_name + fi * 4), 109, 97, 105, 110, 0, 0, 0, 0) else 0:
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
                    if 1 if _ri(fn_def + fi * 4) == 1 and (0 if _ri(fn_stat + fi * 4) else 1) else 0:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ri(fn_name + fi * 4))
                        _putchar(39)
                        first_ex = 0
                    fi += 1
                gi = 0
                while gi < n_glb:
                    if 0 if _ri(glb_stat + gi * 4) else 1:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ri(glb_name + gi * 4))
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
                        _printf("  _r=main(_ARGC,_ARGV)\n")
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
                    _printf("(%d,%d)", _ri(lmap_py + li * 4), _ri(lmap_c + li * 4))
                    li += 1
                _printf("]\n")
            if out_mode == 1:
                _printf("_EXPORTS = _frozenset([")
                _L10_first_ex = 1
                fi = 0
                while fi < n_fn:
                    if 1 if _ri(fn_def + fi * 4) == 1 and (0 if _ri(fn_stat + fi * 4) else 1) else 0:
                        if 0 if _L10_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ri(fn_name + fi * 4))
                        _putchar(39)
                        _L10_first_ex = 0
                    fi += 1
                _L11_gi = 0
                while _L11_gi < n_glb:
                    if 0 if _ri(glb_stat + _L11_gi * 4) else 1:
                        if 0 if _L10_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ri(glb_name + _L11_gi * 4))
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
        _free(dead_to, 12673)
        dead_ready = 0
    if opt_compact:
        _free(out_buf, 12674)
        _free(fn_out_s, 12674)
        _free(fn_out_e, 12674)
        _free(fn_live, 12674)
        _free(cg_from, 12674)
        _free(cg_to, 12674)
    _free(src, 12675)
    _free(pool, 12675)
    _free(ebuf, 12675)
    _free(str_buf, 12675)
    _free(loc_name, 12676)
    _free(loc_ptr, 12676)
    _free(loc_bt, 12676)
    _free(loc_arr, 12676)
    _free(loc_parr, 12676)
    _free(loc_dim, 12676)
    _free(loc_pta, 12676)
    _free(loc_esc, 12676)
    _free(loc_py, 12676)
    _free(loc_has_rng, 12677)
    _free(loc_rlo, 12677)
    _free(loc_rhi, 12677)
    _free(ssa_loc_name, 12677)
    _free(seen_loc, 12677)
    _free(glb_name, 12678)
    _free(glb_hnext, 12678)
    _free(glb_hhead, 12678)
    _free(fn_hhead, 12678)
    _free(id_hhead, 12679)
    _free(id_hnext, 12679)
    _free(id_off, 12679)
    _free(id_len, 12679)
    _free(id_tok, 12679)
    _free(id_mac, 12679)
    _free(ch_cls, 12679)
    _free(scan_hhead, 12679)
    _free(ca_e, 12680)
    _free(ca_prec, 12680)
    _free(ca_bt, 12680)
    _free(ca_ptr, 12680)
    _free(ca_c, 12680)
    _free(ca_cv, 12680)
    _free(ca_hr, 12680)
    _free(ca_rlo, 12680)
    _free(ca_rhi, 12680)
    _free(ca_nn, 12680)
    _free(ca_var, 12680)
    _free(sl_buf, 12681)
    _free(glb_ptr, 12681)
    _free(glb_bt, 12681)
    _free(glb_arr, 12681)
    _free(glb_parr, 12681)
    _free(glb_dim, 12681)
    _free(glb_pta, 12681)
    _free(glb_file, 12681)
    _free(glb_line, 12681)
    _free(glb_stat, 12681)
    _free(glb_written, 12681)
    _free(glb_esc, 12681)
    _free(gesc_name, 12681)
    _free(sw_st, 12682)
    _free(sw_has_c, 12682)
    _free(fn_name, 12683)
    _free(fn_hnext, 12683)
    _free(fn_ret, 12683)
    _free(fn_ret_bt, 12683)
    _free(fn_def, 12683)
    _free(fn_file, 12683)
    _free(fn_line, 12683)
    _free(fn_stat, 12683)
    _free(fn_called, 12684)
    _free(fn_cfile, 12684)
    _free(fn_cline, 12684)
    _free(fn_is_inl, 12685)
    _free(fn_inl_pos, 12685)
    _free(fn_inl_end, 12685)
    _free(fn_inl_np, 12685)
    _free(fn_inl_pbase, 12685)
    _free(fn_inl_busy, 12685)
    _free(fn_has_rng, 12686)
    _free(fn_rlo, 12686)
    _free(fn_rhi, 12686)
    _free(fn_is_empty, 12686)
    _free(f32_lit_off, 12687)
    _free(td_name, 12688)
    _free(td_bt, 12688)
    _free(td_ptr, 12688)
    _free(td_dim, 12688)
    _free(td_pta, 12688)
    _free(dim_len, 12689)
    _free(dim_stride, 12689)
    _free(dim_next, 12689)
    _free(iv_buf, 12689)
    _free(inl_tok, 12690)
    _free(inl_num, 12690)
    _free(inl_id, 12690)
    _free(inl_uns, 12690)
    _free(inl_nstr, 12690)
    _free(inl_line, 12690)
    _free(inl_pname, 12691)
    _free(inl_pptr, 12691)
    _free(inl_pbt, 12691)
    _free(inl_pdim, 12691)
    _free(inl_ppta, 12691)
    _free(inl_pos_st, 12692)
    _free(inl_end_st, 12692)
    _free(inl_sbase_st, 12692)
    _free(inl_np_st, 12692)
    _free(sub_name, 12693)
    _free(sub_ebuf, 12693)
    _free(sub_first, 12693)
    _free(sub_prec, 12693)
    _free(sub_bt, 12693)
    _free(sub_ptr, 12693)
    _free(sub_dim, 12693)
    _free(sub_pta, 12693)
    _free(sub_nn, 12693)
    _free(sub_c, 12693)
    _free(sub_cv, 12693)
    _free(sub_hr, 12693)
    _free(sub_rlo, 12693)
    _free(sub_rhi, 12693)
    _free(esc_name, 12694)
    _free(nn_loc_name, 12694)
    _free(mac_name, 12695)
    _free(mac_body, 12695)
    _free(mac_blen, 12695)
    _free(mac_def, 12695)
    _free(mac_busy, 12695)
    _free(pp_active, 12696)
    _free(pp_taken, 12696)
    _free(in_is_pool, 12697)
    _free(in_pos, 12697)
    _free(in_end, 12697)
    _free(in_mac, 12697)
    _free(ft_tok, 12698)
    _free(ft_num, 12698)
    _free(ft_id, 12698)
    _free(ft_uns, 12698)
    _free(ft_nstr, 12698)
    _free(ft_line, 12698)
    _free(ft_sbuf, 12698)
    _free(ext_name, 12699)
    _free(ext_mod, 12699)
    _free(ext_ptr, 12699)
    _free(ext_bt, 12699)
    _free(imp_mod, 12699)
    _free(lmap_py, 12700)
    _free(lmap_c, 12700)
    _free(inc_dirs, 12700)
    _free(eu_calls, 12700)
    _free(eu_mod, 12700)
    _free(eu_read, 12700)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(304,377),(305,378),(306,379),(307,380),(308,382),(309,383),(311,384),(312,385),(314,388),(315,389),(316,390),(317,391),(318,393),(319,394),(321,395),(322,396),(324,399),(326,400),(327,401),(328,402),(329,404),(331,407),(333,408),(334,409),(335,410),(336,412),(338,415),(340,416),(341,417),(342,418),(343,420),(345,424),(346,425),(348,426),(349,427),(350,428),(352,429),(354,430),(355,432),(357,435),(358,436),(360,439),(361,440),(363,441),(365,442),(367,443),(369,444),(371,445),(373,446),(375,447),(377,448),(379,449),(381,450),(383,451),(385,452),(387,453),(389,454),(391,455),(393,456),(395,457),(397,460),(398,461),(399,462),(400,463),(402,464),(404,465),(406,466),(407,468),(408,469),(410,470),(412,471),(413,473),(414,474),(416,475),(418,476),(420,477),(422,478),(423,480),(424,481),(426,482),(428,483),(430,484),(431,486),(432,487),(434,488),(436,489),(438,490),(440,491),(442,492),(443,494),(447,495),(451,496),(452,497),(454,498),(456,499),(457,501),(461,502),(465,503),(469,504),(473,505),(477,506),(481,507),(483,510),(485,511),(486,512),(487,513),(488,514),(489,515),(490,516),(491,518),(492,520),(493,521),(494,522),(495,523),(496,524),(497,525),(498,526),(499,528),(500,529),(501,530),(502,531),(503,532),(504,533),(505,534),(506,535),(508,538),(510,539),(511,540),(512,541),(513,542),(514,543),(515,545),(516,546),(517,547),(518,548),(520,549),(521,551),(522,552),(523,553),(524,554),(525,555),(526,556),(527,557),(528,559),(529,560),(530,561),(531,562),(532,563),(533,564),(534,565),(535,566),(537,569),(539,570),(540,571),(541,572),(542,574),(543,575),(545,578),(546,579),(548,582),(550,583),(551,584),(552,585),(555,586),(556,587),(558,591),(560,592),(561,593),(562,594),(565,595),(566,596),(568,600),(569,601),(570,602),(571,603),(572,604),(577,605),(582,606),(583,608),(584,610),(586,611),(588,614),(589,615),(590,616),(593,619),(594,620),(595,621),(597,622),(599,623),(602,626),(603,627),(604,628),(606,629),(608,630),(610,631),(612,632),(615,635),(617,636),(618,637),(619,638),(620,639),(621,641),(622,642),(624,644),(626,648),(627,649),(628,650),(629,651),(630,652),(632,656),(633,657),(634,658),(635,659),(638,660),(639,662),(641,663),(643,666),(644,667),(645,668),(646,669),(647,670),(649,674),(650,675),(651,676),(652,677),(653,678),(655,682),(656,683),(657,686),(659,687),(661,688),(663,689),(665,690),(667,691),(669,692),(671,693),(673,694),(675,695),(677,696),(679,697),(681,698),(683,699),(685,700),(687,701),(689,702),(691,703),(693,704),(695,705),(697,706),(699,713),(700,714),(701,715),(702,716),(704,717),(705,719),(707,722),(709,723),(710,724),(713,726),(714,727),(716,731),(718,732),(719,733),(720,734),(721,735),(722,736),(723,738),(724,739),(725,740),(727,744),(728,745),(729,746),(730,747),(731,748),(733,752),(734,753),(735,754),(737,757),(739,758),(740,759),(741,760),(742,761),(744,763),(746,767),(748,768),(749,769),(750,770),(752,773),(753,774),(754,775),(755,776),(757,777),(758,779),(760,782),(762,783),(764,784),(765,785),(766,786),(767,787),(768,788),(769,790),(770,791),(772,795),(774,796),(776,797),(777,798),(778,799),(779,800),(780,801),(781,803),(782,804),(784,808),(785,809),(787,810),(789,811),(791,812),(795,813),(797,814),(799,815),(801,816),(803,817),(805,818),(807,819),(809,820),(811,821),(813,822),(815,823),(817,824),(819,825),(821,826),(823,827),(825,828),(827,829),(829,830),(831,831),(833,832),(835,833),(837,834),(839,835),(841,836),(843,837),(845,838),(848,839),(850,842),(852,843),(854,844),(855,845),(856,846),(857,847),(858,848),(859,849),(860,851),(861,852),(862,853),(863,854),(864,855),(866,858),(868,859),(869,860),(870,861),(872,862),(873,864),(874,865),(875,866),(876,867),(877,869),(878,870),(879,871),(880,872),(881,873),(883,876),(884,877),(885,878),(886,879),(887,880),(888,881),(889,882),(890,884),(892,887),(893,888),(894,889),(895,890),(896,891),(897,892),(898,893),(899,894),(901,895),(902,897),(903,898),(904,899),(905,900),(906,901),(907,904),(908,905),(909,907),(910,908),(911,909),(912,910),(913,912),(914,913),(915,915),(916,916),(917,917),(918,918),(919,919),(920,922),(922,925),(923,926),(924,927),(925,928),(926,929),(927,930),(928,932),(930,933),(931,934),(932,936),(933,937),(934,938),(935,939),(936,940),(937,943),(939,944),(941,947),(942,948),(943,949),(944,950),(945,951),(946,952),(948,956),(949,957),(950,958),(951,959),(952,960),(954,962),(956,966),(957,967),(958,968),(959,969),(960,970),(962,971),(963,973),(965,976),(966,977),(967,978),(968,979),(969,980),(970,981),(973,982),(976,983),(979,984),(982,985),(985,986),(986,987),(987,988),(988,989),(990,990),(991,991),(993,993),(994,995),(995,997),(997,1000),(998,1001),(999,1002),(1000,1003),(1002,1007),(1003,1008),(1005,1009),(1007,1010),(1009,1011),(1011,1014),(1012,1015),(1014,1016),(1016,1019),(1017,1020),(1019,1021),(1021,1022),(1023,1023),(1025,1026),(1026,1027),(1028,1028),(1030,1029),(1032,1032),(1033,1033),(1035,1036),(1037,1037),(1038,1038),(1039,1039),(1041,1040),(1043,1041),(1045,1042),(1047,1043),(1049,1044),(1051,1045),(1053,1046),(1054,1047),(1055,1048),(1056,1049),(1057,1050),(1058,1051),(1059,1052),(1060,1054),(1061,1056),(1062,1057),(1063,1058),(1064,1059),(1065,1060),(1066,1062),(1067,1064),(1069,1068),(1070,1069),(1071,1070),(1072,1071),(1074,1072),(1075,1074),(1077,1077),(1078,1078),(1079,1079),(1081,1080),(1083,1083),(1085,1084),(1086,1085),(1087,1086),(1088,1087),(1089,1088),(1090,1089),(1091,1091),(1092,1092),(1093,1093),(1094,1094),(1095,1095),(1096,1096),(1097,1097),(1098,1099),(1099,1100),(1100,1101),(1101,1102),(1102,1103),(1103,1104),(1104,1105),(1105,1106),(1107,1109),(1108,1110),(1109,1111),(1110,1112),(1113,1113),(1114,1114),(1115,1115),(1116,1116),(1119,1117),(1120,1118),(1122,1121),(1123,1122),(1124,1123),(1127,1126),(1129,1127),(1132,1130),(1134,1131),(1136,1132),(1137,1133),(1138,1134),(1140,1138),(1142,1139),(1143,1140),(1144,1141),(1145,1142),(1146,1144),(1147,1145),(1149,1148),(1151,1149),(1153,1150),(1154,1151),(1155,1152),(1156,1153),(1157,1154),(1159,1158),(1161,1159),(1162,1160),(1163,1161),(1164,1162),(1165,1163),(1166,1165),(1167,1166),(1168,1167),(1169,1168),(1170,1170),(1171,1171),(1172,1172),(1173,1173),(1174,1175),(1175,1176),(1176,1177),(1177,1178),(1179,1179),(1180,1181),(1181,1182),(1183,1184),(1184,1185),(1185,1186),(1186,1188),(1187,1190),(1189,1194),(1190,1195),(1192,1196),(1193,1197),(1195,1198),(1197,1199),(1199,1204),(1201,1205),(1202,1206),(1204,1207),(1205,1208),(1206,1209),(1207,1211),(1208,1212),(1209,1213),(1210,1214),(1211,1215),(1213,1216),(1214,1217),(1215,1218),(1216,1219),(1217,1221),(1218,1222),(1219,1224),(1220,1225),(1221,1226),(1222,1227),(1223,1228),(1224,1230),(1225,1231),(1226,1232),(1227,1233),(1228,1234),(1229,1235),(1230,1237),(1232,1239),(1233,1240),(1234,1242),(1235,1243),(1236,1244),(1237,1246),(1238,1247),(1240,1248),(1241,1249),(1242,1251),(1243,1252),(1244,1253),(1245,1254),(1246,1255),(1247,1256),(1248,1257),(1249,1258),(1250,1259),(1251,1260),(1252,1262),(1253,1263),(1254,1264),(1255,1265),(1256,1267),(1258,1268),(1259,1269),(1260,1270),(1261,1271),(1262,1272),(1263,1273),(1264,1275),(1265,1276),(1266,1277),(1267,1279),(1270,1281),(1271,1282),(1272,1283),(1273,1284),(1274,1287),(1275,1288),(1276,1289),(1277,1290),(1280,1291),(1281,1292),(1282,1294),(1283,1295),(1284,1296),(1285,1298),(1286,1299),(1287,1300),(1288,1302),(1289,1303),(1290,1305),(1291,1306),(1292,1307),(1293,1308),(1294,1309),(1295,1310),(1296,1311),(1297,1312),(1298,1313),(1299,1314),(1300,1315),(1301,1317),(1302,1318),(1303,1319),(1304,1321),(1305,1322),(1306,1323),(1307,1324),(1308,1325),(1309,1326),(1310,1327),(1311,1328),(1312,1330),(1313,1332),(1314,1333),(1315,1335),(1316,1336),(1317,1337),(1318,1339),(1319,1340),(1321,1343),(1323,1344),(1324,1345),(1326,1346),(1327,1347),(1328,1348),(1329,1350),(1330,1351),(1331,1352),(1332,1353),(1333,1354),(1335,1355),(1336,1357),(1339,1358),(1342,1359),(1347,1360),(1349,1363),(1351,1364),(1352,1365),(1353,1366),(1354,1367),(1355,1368),(1357,1369),(1358,1370),(1359,1371),(1360,1372),(1361,1373),(1362,1374),(1364,1375),(1365,1376),(1366,1377),(1369,1378),(1371,1380),(1372,1381),(1373,1382),(1374,1383),(1375,1385),(1376,1386),(1377,1387),(1378,1388),(1379,1389),(1381,1391),(1382,1394),(1384,1396),(1385,1399),(1386,1400),(1388,1403),(1390,1404),(1391,1405),(1392,1406),(1393,1407),(1394,1408),(1396,1409),(1397,1410),(1398,1411),(1399,1412),(1400,1413),(1401,1414),(1403,1415),(1404,1416),(1405,1417),(1407,1419),(1408,1421),(1410,1423),(1411,1426),(1412,1427),(1414,1430),(1416,1431),(1417,1432),(1418,1433),(1419,1434),(1420,1435),(1422,1436),(1423,1437),(1424,1438),(1425,1439),(1426,1440),(1427,1441),(1429,1442),(1432,1443),(1433,1444),(1434,1445),(1435,1446),(1436,1447),(1438,1448),(1441,1449),(1443,1451),(1444,1454),(1445,1455),(1447,1458),(1449,1459),(1450,1460),(1451,1461),(1452,1462),(1453,1463),(1455,1464),(1456,1465),(1457,1466),(1458,1467),(1461,1468),(1464,1469),(1467,1470),(1471,1471),(1472,1472),(1473,1473),(1474,1474),(1475,1475),(1477,1476),(1479,1477),(1482,1478),(1484,1480),(1486,1481),(1488,1482),(1491,1483),(1492,1485),(1493,1487),(1494,1488),(1496,1491),(1498,1492),(1499,1493),(1500,1494),(1501,1495),(1502,1496),(1504,1497),(1505,1498),(1506,1499),(1507,1500),(1508,1501),(1509,1502),(1510,1503),(1511,1504),(1512,1505),(1513,1506),(1514,1507),(1515,1508),(1517,1510),(1518,1513),(1519,1514),(1521,1517),(1523,1518),(1524,1519),(1525,1520),(1526,1521),(1527,1522),(1529,1523),(1530,1524),(1531,1525),(1532,1526),(1533,1527),(1534,1528),(1535,1529),(1537,1531),(1538,1534),(1539,1535),(1541,1538),(1543,1539),(1544,1540),(1545,1541),(1546,1542),(1547,1543),(1549,1544),(1550,1545),(1551,1546),(1552,1547),(1553,1548),(1555,1550),(1556,1553),(1557,1554),(1559,1557),(1561,1558),(1562,1559),(1563,1560),(1564,1561),(1565,1562),(1567,1563),(1568,1564),(1569,1565),(1570,1566),(1571,1567),(1572,1568),(1573,1569),(1575,1571),(1576,1574),(1577,1575),(1579,1578),(1581,1579),(1582,1580),(1583,1581),(1584,1582),(1585,1583),(1587,1584),(1588,1585),(1589,1586),(1590,1587),(1591,1588),(1592,1589),(1594,1590),(1595,1591),(1596,1592),(1597,1593),(1599,1595),(1600,1598),(1601,1599),(1603,1602),(1605,1603),(1606,1604),(1607,1605),(1608,1606),(1609,1607),(1611,1608),(1612,1609),(1613,1610),(1614,1611),(1615,1612),(1616,1613),(1618,1614),(1619,1615),(1620,1616),(1621,1617),(1623,1619),(1624,1622),(1625,1623),(1627,1626),(1629,1627),(1630,1628),(1631,1629),(1633,1630),(1634,1631),(1635,1632),(1636,1633),(1637,1634),(1639,1635),(1640,1636),(1641,1637),(1642,1638),(1644,1639),(1645,1640),(1646,1641),(1647,1642),(1648,1644),(1649,1645),(1651,1646),(1652,1647),(1653,1648),(1654,1649),(1655,1650),(1656,1652),(1657,1653),(1659,1656),(1661,1657),(1662,1658),(1663,1659),(1664,1661),(1666,1664),(1668,1665),(1669,1666),(1670,1667),(1671,1668),(1672,1669),(1673,1670),(1674,1671),(1675,1672),(1676,1673),(1677,1674),(1678,1675),(1679,1676),(1680,1677),(1681,1678),(1682,1679),(1683,1680),(1684,1681),(1685,1684),(1686,1686),(1687,1687),(1688,1688),(1689,1689),(1690,1690),(1691,1691),(1693,1692),(1694,1693),(1695,1695),(1696,1696),(1697,1697),(1698,1698),(1699,1699),(1702,1700),(1703,1701),(1704,1702),(1706,1703),(1707,1704),(1708,1706),(1709,1707),(1710,1708),(1711,1709),(1712,1710),(1713,1711),(1715,1712),(1716,1713),(1717,1716),(1718,1717),(1719,1718),(1721,1719),(1722,1720),(1723,1722),(1724,1724),(1725,1725),(1726,1726),(1727,1727),(1728,1728),(1730,1729),(1731,1730),(1732,1731),(1734,1733),(1735,1734),(1738,1736),(1739,1738),(1740,1739),(1742,1743),(1744,1744),(1745,1745),(1746,1746),(1747,1747),(1748,1748),(1749,1749),(1750,1750),(1751,1751),(1752,1752),(1753,1753),(1756,1755),(1757,1756),(1760,1758),(1761,1759),(1762,1760),(1763,1761),(1765,1762),(1766,1764),(1767,1765),(1768,1766),(1771,1767),(1773,1769),(1774,1770),(1775,1772),(1776,1774),(1777,1775),(1778,1776),(1781,1777),(1783,1778),(1784,1779),(1785,1780),(1788,1781),(1789,1782),(1790,1783),(1793,1784),(1794,1785),(1795,1786),(1796,1789),(1797,1791),(1800,1792),(1801,1793),(1802,1795),(1803,1796),(1804,1797),(1805,1798),(1806,1799),(1807,1801),(1811,1802),(1815,1803),(1816,1804),(1817,1805),(1818,1806),(1819,1807),(1820,1808),(1821,1809),(1822,1810),(1823,1811),(1824,1812),(1825,1816),(1829,1817),(1830,1818),(1831,1819),(1832,1820),(1834,1825),(1835,1826),(1836,1827),(1837,1828),(1839,1829),(1840,1831),(1842,1834),(1843,1835),(1844,1836),(1845,1837),(1848,1838),(1849,1839),(1851,1842),(1853,1843),(1855,1844),(1856,1845),(1858,1846),(1860,1847),(1862,1848),(1864,1849),(1866,1850),(1868,1851),(1870,1852),(1872,1853),(1874,1854),(1876,1855),(1878,1856),(1880,1857),(1881,1858),(1882,1859),(1883,1860),(1884,1862),(1885,1863),(1886,1864),(1887,1865),(1888,1866),(1889,1867),(1890,1868),(1891,1869),(1892,1870),(1893,1871),(1894,1872),(1895,1873),(1896,1875),(1897,1876),(1898,1877),(1899,1878),(1900,1879),(1901,1880),(1902,1881),(1903,1882),(1904,1883),(1905,1884),(1906,1885),(1907,1886),(1908,1888),(1909,1889),(1910,1890),(1911,1891),(1912,1892),(1913,1893),(1914,1894),(1915,1895),(1916,1896),(1917,1897),(1918,1898),(1919,1899),(1920,1901),(1921,1902),(1922,1903),(1923,1904),(1924,1905),(1925,1906),(1926,1907),(1928,1910),(1929,1911),(1930,1912),(1934,1913),(1935,1914),(1938,1915),(1939,1916),(1940,1917),(1941,1918),(1942,1919),(1945,1920),(1946,1921),(1947,1922),(1948,1923),(1949,1924),(1951,1927),(1953,1928),(1954,1929),(1956,1930),(1957,1931),(1958,1932),(1959,1933),(1960,1934),(1961,1935),(1962,1936),(1963,1937),(1964,1938),(1965,1939),(1966,1940),(1967,1941),(1968,1942),(1969,1943),(1970,1944),(1971,1945),(1972,1946),(1973,1947),(1974,1948),(1975,1949),(1977,1953),(1979,1954),(1980,1955),(1981,1956),(1982,1957),(1983,1958),(1984,1959),(1985,1960),(1986,1961),(1987,1962),(1988,1963),(1989,1964),(1990,1965),(1991,1967),(1992,1968),(1993,1969),(1994,1970),(1995,1971),(1996,1972),(1997,1973),(1998,1974),(1999,1975),(2000,1976),(2001,1977),(2002,1979),(2003,1980),(2004,1981),(2005,1982),(2006,1983),(2007,1984),(2009,1985),(2010,1986),(2011,1987),(2012,1988),(2013,1989),(2014,1991),(2015,1992),(2016,1993),(2017,1994),(2018,1995),(2019,1996),(2020,1997),(2021,1998),(2022,1999),(2023,2000),(2026,2002),(2027,2005),(2028,2006),(2029,2007),(2030,2008),(2031,2009),(2032,2011),(2033,2012),(2035,2013),(2036,2014),(2037,2015),(2038,2016),(2039,2017),(2040,2018),(2041,2019),(2043,2021),(2044,2022),(2045,2023),(2046,2024),(2047,2025),(2048,2026),(2049,2027),(2051,2029),(2052,2030),(2053,2031),(2054,2032),(2055,2033),(2056,2034),(2057,2035),(2058,2036),(2061,2038),(2062,2039),(2065,2041),(2066,2042),(2067,2043),(2068,2044),(2070,2045),(2071,2047),(2075,2048),(2077,2049),(2078,2051),(2079,2052),(2080,2053),(2082,2054),(2083,2055),(2084,2056),(2085,2057),(2086,2058),(2087,2059),(2088,2060),(2089,2063),(2090,2065),(2091,2066),(2092,2068),(2094,2069),(2095,2070),(2096,2071),(2098,2075),(2099,2076),(2100,2077),(2101,2078),(2102,2079),(2103,2081),(2104,2082),(2105,2083),(2106,2084),(2107,2085),(2108,2086),(2109,2087),(2110,2088),(2111,2089),(2112,2090),(2113,2091),(2114,2093),(2115,2094),(2116,2095),(2118,2096),(2119,2099),(2120,2100),(2121,2101),(2122,2102),(2124,2103),(2125,2105),(2126,2106),(2127,2107),(2128,2108),(2129,2109),(2130,2111),(2131,2113),(2132,2114),(2133,2115),(2134,2116),(2135,2117),(2136,2119),(2137,2122),(2138,2123),(2139,2124),(2140,2125),(2141,2126),(2142,2127),(2144,2128),(2145,2130),(2146,2131),(2147,2132),(2148,2133),(2151,2134),(2152,2135),(2154,2136),(2155,2137),(2156,2139),(2157,2140),(2158,2142),(2159,2143),(2160,2144),(2161,2145),(2162,2146),(2164,2147),(2166,2148),(2167,2149),(2169,2150),(2170,2151),(2171,2152),(2172,2154),(2173,2155),(2174,2156),(2175,2157),(2176,2158),(2177,2159),(2178,2160),(2179,2161),(2180,2163),(2181,2164),(2182,2165),(2183,2166),(2184,2167),(2185,2168),(2187,2169),(2188,2170),(2189,2171),(2190,2173),(2191,2174),(2192,2176),(2193,2177),(2197,2178),(2200,2179),(2202,2180),(2204,2181),(2208,2182),(2210,2183),(2211,2184),(2212,2185),(2213,2186),(2217,2187),(2220,2188),(2222,2189),(2224,2190),(2225,2191),(2226,2192),(2227,2193),(2228,2194),(2229,2195),(2230,2196),(2231,2197),(2232,2199),(2233,2200),(2235,2201),(2236,2202),(2237,2203),(2238,2204),(2239,2205),(2240,2207),(2241,2211),(2243,2214),(2244,2215),(2246,2216),(2248,2217),(2250,2218),(2252,2219),(2254,2222),(2255,2223),(2257,2224),(2259,2225),(2261,2226),(2263,2227),(2265,2230),(2267,2231),(2268,2232),(2273,2233),(2274,2235),(2275,2236),(2276,2237),(2277,2238),(2278,2239),(2279,2240),(2280,2241),(2281,2242),(2282,2244),(2283,2245),(2286,2246),(2287,2247),(2288,2248),(2289,2249),(2291,2251),(2292,2252),(2293,2253),(2294,2254),(2296,2258),(2298,2259),(2299,2260),(2300,2261),(2301,2262),(2302,2263),(2303,2264),(2305,2267),(2307,2268),(2308,2269),(2311,2270),(2317,2273),(2318,2274),(2320,2275),(2322,2278),(2323,2279),(2325,2280),(2327,2283),(2328,2284),(2330,2285),(2332,2288),(2333,2289),(2334,2290),(2335,2291),(2337,2293),(2339,2297),(2340,2298),(2342,2301),(2344,2302),(2345,2303),(2346,2304),(2347,2305),(2348,2306),(2350,2308),(2351,2310),(2352,2312),(2353,2313),(2354,2314),(2355,2315),(2356,2316),(2357,2317),(2358,2318),(2359,2319),(2360,2320),(2361,2321),(2362,2322),(2363,2324),(2365,2326),(2366,2328),(2367,2330),(2368,2331),(2369,2332),(2370,2333),(2371,2334),(2373,2335),(2375,2336),(2376,2338),(2377,2339),(2378,2340),(2379,2341),(2380,2342),(2381,2343),(2382,2344),(2383,2345),(2384,2346),(2385,2348),(2386,2349),(2387,2351),(2388,2352),(2389,2353),(2390,2355),(2391,2356),(2392,2357),(2393,2359),(2394,2360),(2396,2361),(2397,2363),(2398,2364),(2399,2365),(2400,2366),(2402,2367),(2403,2369),(2405,2370),(2406,2372),(2407,2375),(2408,2378),(2409,2379),(2410,2380),(2411,2381),(2412,2382),(2413,2383),(2414,2384),(2415,2385),(2416,2386),(2418,2387),(2420,2389),(2421,2390),(2422,2391),(2423,2392),(2424,2394),(2425,2395),(2426,2396),(2427,2397),(2428,2398),(2429,2399),(2430,2402),(2431,2403),(2432,2404),(2433,2405),(2434,2406),(2435,2407),(2436,2409),(2437,2410),(2438,2411),(2439,2414),(2440,2415),(2441,2416),(2442,2417),(2443,2418),(2446,2419),(2448,2421),(2449,2422),(2450,2423),(2451,2424),(2452,2425),(2453,2427),(2454,2428),(2455,2429),(2456,2430),(2457,2431),(2458,2432),(2459,2433),(2460,2434),(2463,2435),(2464,2436),(2465,2438),(2466,2439),(2467,2440),(2468,2441),(2469,2442),(2470,2443),(2471,2444),(2474,2445),(2475,2446),(2477,2449),(2478,2450),(2479,2451),(2481,2452),(2482,2453),(2485,2454),(2486,2455),(2487,2458),(2488,2459),(2489,2460),(2490,2461),(2491,2462),(2492,2463),(2493,2464),(2496,2465),(2499,2466),(2500,2467),(2503,2468),(2504,2470),(2505,2471),(2506,2472),(2507,2473),(2508,2475),(2509,2476),(2510,2477),(2511,2478),(2512,2479),(2513,2480),(2515,2482),(2516,2483),(2519,2484),(2523,2485),(2526,2486),(2528,2488),(2530,2490),(2531,2492),(2532,2493),(2533,2497),(2534,2498),(2535,2499),(2536,2500),(2537,2501),(2538,2502),(2540,2504),(2541,2505),(2542,2507),(2544,2508),(2546,2509),(2547,2510),(2548,2511),(2549,2512),(2550,2513),(2551,2517),(2552,2518),(2553,2519),(2554,2520),(2555,2521),(2556,2522),(2557,2523),(2558,2524),(2559,2525),(2560,2526),(2562,2527),(2563,2529),(2564,2530),(2565,2531),(2567,2532),(2568,2534),(2569,2535),(2571,2537),(2572,2538),(2574,2539),(2575,2541),(2576,2543),(2578,2544),(2579,2545),(2580,2546),(2581,2547),(2583,2548),(2585,2549),(2586,2551),(2587,2552),(2588,2553),(2589,2554),(2590,2555),(2591,2556),(2592,2557),(2593,2558),(2594,2560),(2595,2561),(2597,2562),(2598,2564),(2599,2565),(2600,2566),(2601,2567),(2603,2568),(2604,2570),(2606,2571),(2607,2573),(2608,2575),(2609,2576),(2610,2577),(2611,2579),(2612,2580),(2613,2581),(2614,2582),(2615,2583),(2616,2584),(2617,2585),(2619,2586),(2620,2587),(2621,2588),(2622,2590),(2623,2591),(2624,2592),(2625,2593),(2626,2594),(2627,2595),(2628,2596),(2629,2597),(2630,2598),(2631,2599),(2632,2600),(2634,2601),(2637,2603),(2638,2605),(2639,2607),(2640,2608),(2641,2609),(2642,2610),(2643,2611),(2644,2612),(2645,2613),(2646,2614),(2647,2615),(2648,2616),(2649,2617),(2650,2618),(2651,2619),(2653,2620),(2654,2621),(2655,2623),(2656,2625),(2657,2627),(2658,2628),(2659,2632),(2660,2633),(2661,2634),(2662,2635),(2663,2636),(2664,2637),(2666,2638),(2669,2639),(2670,2640),(2671,2641),(2672,2643),(2673,2644),(2674,2645),(2675,2646),(2676,2647),(2677,2648),(2678,2649),(2679,2650),(2680,2651),(2681,2652),(2684,2653),(2687,2655),(2689,2656),(2690,2657),(2691,2658),(2692,2661),(2695,2662),(2696,2663),(2697,2664),(2698,2667),(2699,2668),(2700,2669),(2701,2670),(2702,2671),(2703,2672),(2704,2673),(2705,2674),(2706,2676),(2707,2677),(2708,2678),(2709,2679),(2710,2680),(2711,2681),(2712,2682),(2713,2683),(2714,2684),(2715,2685),(2716,2686),(2717,2689),(2718,2690),(2719,2691),(2720,2695),(2721,2696),(2723,2697),(2727,2698),(2731,2699),(2735,2700),(2739,2701),(2743,2702),(2747,2703),(2748,2704),(2750,2705),(2754,2706),(2758,2707),(2762,2708),(2766,2709),(2770,2710),(2774,2711),(2778,2712),(2782,2713),(2786,2714),(2790,2715),(2794,2716),(2798,2717),(2802,2718),(2806,2720),(2807,2721),(2808,2722),(2810,2726),(2811,2727),(2812,2728),(2813,2729),(2814,2730),(2815,2731),(2816,2732),(2817,2733),(2818,2734),(2819,2736),(2821,2742),(2822,2743),(2823,2744),(2824,2745),(2826,2746),(2827,2748),(2829,2751),(2831,2752),(2832,2753),(2833,2754),(2834,2755),(2835,2756),(2836,2757),(2837,2758),(2838,2760),(2839,2761),(2840,2762),(2841,2763),(2842,2764),(2843,2765),(2845,2768),(2847,2769),(2848,2770),(2849,2771),(2850,2772),(2851,2773),(2852,2775),(2853,2776),(2854,2777),(2855,2778),(2856,2779),(2858,2782),(2859,2783),(2861,2784),(2863,2787),(2864,2788),(2865,2789),(2866,2790),(2867,2791),(2868,2792),(2869,2794),(2871,2797),(2872,2798),(2874,2799),(2876,2800),(2878,2803),(2879,2804),(2880,2805),(2882,2807),(2883,2808),(2884,2809),(2886,2813),(2887,2814),(2888,2815),(2893,2816),(2895,2818),(2900,2819),(2901,2820),(2902,2821),(2904,2825),(2906,2826),(2907,2827),(2908,2828),(2909,2830),(2911,2833),(2912,2834),(2914,2835),(2916,2836),(2918,2837),(2920,2838),(2922,2841),(2923,2842),(2925,2843),(2927,2844),(2929,2847),(2930,2848),(2932,2851),(2933,2852),(2935,2855),(2936,2856),(2938,2857),(2940,2858),(2942,2861),(2943,2862),(2945,2863),(2947,2864),(2949,2865),(2951,2866),(2953,2867),(2955,2868),(2957,2871),(2958,2872),(2960,2873),(2962,2874),(2963,2875),(2965,2876),(2967,2877),(2969,2878),(2971,2879),(2973,2882),(2974,2883),(2976,2886),(2977,2887),(2979,2890),(2980,2891),(2982,2894),(2983,2895),(2985,2898),(2986,2899),(2988,2902),(2989,2903),(2990,2904),(2991,2905),(2992,2906),(2993,2908),(2995,2911),(2996,2912),(2998,2913),(2999,2914),(3001,2915),(3003,2916),(3005,2917),(3007,2918),(3009,2919),(3011,2920),(3013,2921),(3014,2922),(3015,2923),(3016,2924),(3018,2925),(3020,2926),(3022,2927),(3023,2929),(3025,2932),(3026,2933),(3027,2934),(3028,2935),(3029,2937),(3030,2938),(3031,2939),(3033,2942),(3034,2943),(3035,2944),(3036,2945),(3037,2947),(3042,2948),(3043,2949),(3044,2950),(3046,2953),(3047,2954),(3048,2955),(3052,2956),(3053,2957),(3055,2960),(3056,2961),(3057,2962),(3061,2963),(3062,2964),(3064,2965),(3065,2966),(3067,2969),(3069,2970),(3070,2971),(3071,2972),(3073,2973),(3074,2975),(3075,2976),(3076,2977),(3077,2979),(3078,2980),(3079,2981),(3081,2984),(3083,2985),(3084,2986),(3085,2987),(3088,2988),(3089,2989),(3090,2990),(3092,2991),(3094,2994),(3095,2995),(3096,2996),(3097,2997),(3098,2999),(3099,3000),(3100,3001),(3104,3003),(3109,3007),(3110,3008),(3113,3009),(3114,3010),(3115,3011),(3118,3013),(3120,3017),(3121,3018),(3124,3019),(3125,3020),(3126,3021),(3130,3023),(3133,3028),(3134,3029),(3136,3030),(3138,3031),(3140,3035),(3141,3036),(3143,3037),(3145,3038),(3146,3039),(3147,3040),(3149,3041),(3150,3042),(3151,3043),(3152,3044),(3153,3045),(3154,3046),(3155,3047),(3157,3048),(3159,3049),(3160,3051),(3161,3052),(3162,3053),(3163,3054),(3164,3055),(3165,3056),(3166,3057),(3168,3058),(3170,3060),(3172,3063),(3173,3064),(3175,3065),(3177,3066),(3178,3067),(3179,3068),(3180,3069),(3181,3070),(3182,3071),(3184,3072),(3185,3074),(3187,3075),(3189,3076),(3191,3080),(3192,3081),(3194,3084),(3195,3085),(3197,3086),(3199,3089),(3200,3090),(3202,3091),(3203,3092),(3205,3093),(3207,3096),(3208,3097),(3209,3098),(3210,3099),(3212,3100),(3214,3101),(3215,3103),(3217,3104),(3219,3107),(3220,3108),(3222,3109),(3223,3110),(3224,3111),(3226,3112),(3228,3113),(3229,3115),(3231,3116),(3232,3117),(3234,3120),(3235,3121),(3237,3122),(3239,3123),(3241,3126),(3242,3127),(3244,3128),(3246,3129),(3248,3132),(3249,3133),(3251,3134),(3253,3135),(3255,3138),(3256,3139),(3258,3140),(3260,3143),(3261,3144),(3262,3145),(3264,3146),(3266,3147),(3268,3150),(3270,3151),(3271,3152),(3272,3153),(3273,3154),(3275,3156),(3276,3157),(3277,3158),(3279,3162),(3280,3163),(3281,3164),(3282,3165),(3283,3166),(3284,3167),(3285,3168),(3286,3169),(3287,3171),(3289,3175),(3290,3176),(3291,3177),(3292,3178),(3293,3179),(3294,3180),(3295,3181),(3296,3182),(3297,3184),(3299,3188),(3300,3189),(3305,3190),(3308,3191),(3310,3192),(3311,3193),(3312,3194),(3314,3196),(3315,3197),(3316,3198),(3318,3202),(3319,3203),(3322,3204),(3325,3205),(3326,3206),(3327,3207),(3328,3208),(3330,3210),(3331,3211),(3332,3212),(3334,3216),(3335,3217),(3340,3218),(3343,3219),(3345,3220),(3346,3221),(3347,3222),(3349,3224),(3350,3225),(3351,3226),(3353,3230),(3354,3231),(3357,3232),(3360,3233),(3361,3234),(3362,3235),(3363,3236),(3365,3238),(3366,3239),(3367,3240),(3369,3245),(3371,3246),(3372,3247),(3373,3248),(3374,3249),(3378,3250),(3379,3251),(3380,3252),(3386,3253),(3388,3255),(3389,3256),(3390,3257),(3391,3258),(3393,3261),(3394,3262),(3398,3263),(3399,3264),(3400,3265),(3403,3266),(3404,3267),(3405,3268),(3410,3269),(3414,3270),(3416,3272),(3417,3273),(3418,3274),(3419,3275),(3420,3276),(3421,3277),(3422,3278),(3423,3279),(3424,3280),(3426,3285),(3427,3286),(3428,3287),(3429,3288),(3430,3289),(3433,3290),(3434,3291),(3440,3293),(3445,3294),(3446,3295),(3449,3298),(3450,3299),(3453,3300),(3454,3301),(3457,3302),(3458,3303),(3466,3305),(3467,3306),(3472,3307),(3473,3308),(3475,3309),(3477,3310),(3480,3316),(3482,3317),(3483,3318),(3484,3319),(3485,3321),(3486,3322),(3487,3323),(3488,3324),(3490,3327),(3492,3328),(3494,3329),(3495,3330),(3496,3331),(3497,3332),(3499,3333),(3501,3334),(3503,3338),(3505,3339),(3506,3340),(3507,3341),(3508,3343),(3509,3344),(3512,3345),(3515,3346),(3516,3347),(3518,3348),(3519,3349),(3522,3350),(3523,3351),(3525,3352),(3528,3353),(3529,3354),(3530,3356),(3531,3357),(3533,3358),(3536,3359),(3537,3360),(3538,3362),(3539,3363),(3540,3364),(3543,3365),(3544,3366),(3546,3367),(3549,3368),(3550,3369),(3551,3371),(3552,3372),(3557,3373),(3560,3374),(3561,3375),(3562,3376),(3567,3378),(3568,3380),(3569,3381),(3570,3382),(3571,3384),(3572,3385),(3574,3386),(3575,3387),(3576,3388),(3577,3389),(3578,3390),(3579,3392),(3580,3393),(3581,3394),(3582,3395),(3587,3396),(3588,3398),(3589,3399),(3590,3400),(3591,3401),(3592,3402),(3593,3404),(3594,3405),(3596,3408),(3597,3409),(3598,3410),(3601,3411),(3602,3412),(3603,3414),(3604,3415),(3605,3416),(3606,3417),(3607,3419),(3608,3420),(3610,3421),(3611,3422),(3612,3423),(3613,3425),(3614,3426),(3615,3427),(3620,3428),(3621,3430),(3622,3431),(3624,3433),(3626,3438),(3628,3439),(3629,3440),(3630,3441),(3631,3442),(3632,3443),(3633,3444),(3634,3445),(3635,3446),(3636,3448),(3637,3449),(3638,3450),(3639,3451),(3642,3452),(3643,3453),(3648,3454),(3653,3455),(3656,3456),(3658,3457),(3660,3458),(3661,3459),(3664,3460),(3667,3461),(3669,3462),(3674,3463),(3675,3464),(3676,3466),(3677,3467),(3679,3468),(3680,3469),(3681,3470),(3684,3471),(3685,3472),(3690,3473),(3695,3474),(3698,3475),(3700,3476),(3701,3477),(3702,3478),(3703,3479),(3706,3480),(3708,3481),(3711,3482),(3716,3483),(3717,3484),(3718,3486),(3719,3487),(3720,3488),(3721,3489),(3722,3490),(3725,3491),(3726,3492),(3728,3493),(3733,3494),(3738,3495),(3741,3496),(3746,3497),(3750,3498),(3751,3499),(3754,3500),(3755,3501),(3757,3502),(3762,3503),(3767,3504),(3770,3505),(3775,3506),(3779,3507),(3780,3508),(3783,3509),(3784,3510),(3786,3511),(3791,3512),(3796,3513),(3799,3514),(3804,3515),(3807,3516),(3812,3518),(3815,3519),(3816,3520),(3821,3521),(3826,3522),(3829,3523),(3834,3524),(3835,3526),(3836,3527),(3837,3528),(3839,3529),(3840,3530),(3841,3531),(3842,3532),(3843,3533),(3844,3534),(3846,3535),(3847,3536),(3848,3537),(3850,3542),(3852,3543),(3853,3544),(3854,3545),(3855,3546),(3856,3547),(3857,3548),(3858,3549),(3859,3550),(3860,3551),(3861,3552),(3862,3553),(3863,3554),(3864,3556),(3865,3557),(3866,3558),(3867,3559),(3868,3560),(3871,3561),(3872,3563),(3873,3564),(3879,3565),(3880,3567),(3881,3568),(3882,3569),(3883,3570),(3884,3571),(3887,3572),(3888,3573),(3889,3574),(3890,3575),(3891,3576),(3892,3577),(3898,3579),(3907,3580),(3909,3581),(3910,3582),(3913,3583),(3916,3584),(3918,3585),(3923,3586),(3924,3587),(3925,3590),(3926,3591),(3928,3592),(3929,3593),(3930,3594),(3931,3595),(3932,3597),(3933,3598),(3935,3599),(3937,3600),(3938,3601),(3939,3602),(3944,3603),(3949,3604),(3954,3605),(3955,3606),(3956,3607),(3964,3609),(3968,3612),(3969,3613),(3970,3614),(3971,3615),(3972,3616),(3978,3618),(3987,3619),(3989,3620),(3990,3621),(3993,3622),(3995,3623),(3998,3624),(4003,3625),(4004,3626),(4005,3629),(4006,3630),(4007,3631),(4008,3632),(4009,3633),(4013,3634),(4014,3635),(4017,3636),(4021,3637),(4024,3639),(4028,3641),(4029,3642),(4030,3643),(4034,3644),(4035,3645),(4038,3646),(4042,3647),(4045,3649),(4049,3651),(4050,3652),(4051,3653),(4055,3654),(4056,3655),(4059,3656),(4063,3657),(4066,3659),(4070,3661),(4071,3662),(4077,3663),(4083,3664),(4089,3665),(4090,3666),(4091,3667),(4097,3668),(4098,3669),(4099,3670),(4100,3671),(4109,3672),(4110,3673),(4111,3674),(4115,3675),(4116,3676),(4120,3677),(4124,3678),(4127,3680),(4131,3682),(4132,3683),(4133,3684),(4142,3685),(4143,3686),(4144,3687),(4148,3688),(4149,3689),(4153,3690),(4157,3691),(4160,3693),(4164,3695),(4165,3696),(4169,3697),(4170,3698),(4175,3700),(4179,3702),(4180,3704),(4181,3705),(4182,3706),(4184,3707),(4185,3708),(4187,3711),(4188,3712),(4189,3713),(4190,3714),(4191,3715),(4192,3718),(4193,3719),(4194,3720),(4200,3722),(4209,3723),(4210,3724),(4211,3726),(4212,3727),(4213,3728),(4215,3729),(4216,3730),(4217,3731),(4218,3732),(4219,3733),(4220,3734),(4222,3735),(4223,3736),(4224,3737),(4226,3740),(4228,3741),(4229,3742),(4230,3743),(4231,3744),(4232,3745),(4233,3746),(4234,3747),(4235,3748),(4236,3749),(4237,3750),(4238,3751),(4239,3752),(4240,3753),(4241,3754),(4242,3755),(4243,3756),(4244,3757),(4245,3758),(4246,3759),(4247,3760),(4248,3761),(4249,3763),(4252,3764),(4254,3765),(4256,3766),(4258,3767),(4261,3768),(4264,3769),(4267,3770),(4272,3771),(4276,3772),(4279,3773),(4280,3774),(4281,3775),(4282,3776),(4283,3777),(4284,3778),(4285,3779),(4286,3780),(4287,3782),(4288,3784),(4290,3785),(4291,3786),(4292,3787),(4293,3788),(4294,3790),(4295,3791),(4296,3792),(4297,3793),(4298,3794),(4299,3795),(4300,3796),(4301,3797),(4302,3798),(4303,3799),(4304,3800),(4305,3801),(4306,3802),(4307,3803),(4308,3804),(4309,3805),(4310,3807),(4311,3809),(4313,3810),(4315,3811),(4317,3812),(4319,3813),(4321,3814),(4323,3817),(4324,3818),(4329,3821),(4330,3822),(4335,3823),(4340,3824),(4341,3825),(4342,3826),(4346,3827),(4350,3828),(4356,3829),(4360,3832),(4361,3833),(4364,3834),(4367,3835),(4368,3836),(4369,3837),(4371,3838),(4373,3839),(4376,3840),(4378,3844),(4379,3845),(4380,3846),(4381,3847),(4383,3848),(4384,3850),(4386,3853),(4387,3854),(4388,3855),(4389,3856),(4391,3857),(4392,3859),(4394,3862),(4395,3863),(4396,3864),(4397,3865),(4399,3866),(4400,3868),(4402,3871),(4404,3872),(4406,3873),(4407,3874),(4408,3875),(4409,3877),(4411,3880),(4415,3881),(4416,3882),(4417,3883),(4418,3884),(4419,3885),(4420,3886),(4421,3887),(4422,3888),(4425,3889),(4428,3890),(4429,3891),(4430,3892),(4431,3893),(4432,3894),(4433,3895),(4434,3897),(4435,3898),(4439,3901),(4443,3902),(4444,3903),(4445,3904),(4446,3905),(4447,3906),(4448,3907),(4449,3908),(4450,3909),(4453,3910),(4456,3911),(4457,3912),(4458,3913),(4459,3914),(4460,3915),(4461,3916),(4462,3918),(4463,3919),(4467,3922),(4469,3923),(4470,3924),(4471,3925),(4472,3927),(4474,3930),(4475,3931),(4476,3932),(4480,3935),(4483,3936),(4486,3937),(4489,3938),(4491,3939),(4494,3940),(4500,3943),(4501,3944),(4502,3945),(4506,3948),(4507,3949),(4508,3950),(4512,3953),(4513,3954),(4516,3955),(4519,3956),(4520,3957),(4521,3958),(4523,3959),(4525,3960),(4528,3961),(4530,3964),(4532,3965),(4533,3966),(4534,3967),(4535,3968),(4537,3969),(4539,3970),(4541,3971),(4543,3972),(4545,3974),(4546,3975),(4547,3976),(4548,3977),(4549,3978),(4550,3979),(4551,3980),(4552,3981),(4553,3982),(4554,3983),(4555,3984),(4556,3985),(4557,3986),(4558,3987),(4559,3988),(4560,3990),(4561,3991),(4562,3992),(4563,3993),(4564,3994),(4565,3995),(4566,3996),(4567,3997),(4568,3998),(4569,3999),(4570,4000),(4571,4001),(4572,4002),(4574,4004),(4575,4005),(4576,4006),(4577,4008),(4578,4009),(4581,4012),(4582,4013),(4584,4016),(4585,4017),(4586,4018),(4587,4019),(4589,4020),(4590,4022),(4592,4025),(4593,4026),(4594,4027),(4595,4028),(4597,4029),(4598,4031),(4600,4034),(4602,4035),(4603,4036),(4604,4037),(4605,4038),(4606,4039),(4607,4040),(4608,4041),(4610,4042),(4611,4044),(4612,4045),(4613,4046),(4615,4047),(4617,4048),(4618,4050),(4619,4051),(4620,4052),(4621,4053),(4622,4054),(4625,4055),(4626,4057),(4628,4058),(4629,4059),(4630,4061),(4631,4062),(4632,4063),(4633,4064),(4634,4065),(4635,4066),(4637,4067),(4638,4068),(4639,4069),(4640,4070),(4641,4071),(4642,4072),(4643,4073),(4644,4074),(4645,4075),(4646,4076),(4647,4078),(4648,4079),(4649,4080),(4651,4081),(4652,4082),(4653,4083),(4654,4084),(4655,4085),(4656,4086),(4657,4087),(4658,4089),(4660,4092),(4661,4094),(4662,4095),(4663,4096),(4664,4099),(4668,4100),(4669,4101),(4670,4102),(4671,4104),(4673,4105),(4675,4109),(4676,4110),(4677,4111),(4678,4112),(4680,4114),(4681,4115),(4683,4116),(4685,4119),(4686,4120),(4687,4121),(4688,4122),(4689,4123),(4691,4125),(4692,4126),(4694,4127),(4695,4128),(4697,4129),(4699,4132),(4700,4133),(4701,4134),(4703,4135),(4704,4136),(4706,4137),(4708,4140),(4710,4141),(4711,4142),(4712,4143),(4713,4144),(4714,4145),(4715,4146),(4716,4147),(4717,4148),(4718,4149),(4719,4150),(4720,4151),(4721,4152),(4722,4154),(4723,4155),(4724,4156),(4725,4157),(4726,4158),(4727,4159),(4728,4161),(4729,4162),(4730,4163),(4731,4164),(4732,4165),(4733,4166),(4734,4167),(4736,4170),(4737,4171),(4738,4172),(4739,4173),(4740,4175),(4741,4176),(4743,4177),(4744,4178),(4745,4179),(4747,4181),(4748,4183),(4750,4186),(4752,4187),(4753,4188),(4754,4189),(4755,4190),(4756,4191),(4759,4192),(4760,4193),(4761,4194),(4762,4195),(4763,4196),(4764,4197),(4765,4198),(4766,4199),(4767,4200),(4768,4201),(4769,4202),(4770,4203),(4771,4204),(4772,4205),(4773,4206),(4774,4207),(4775,4208),(4776,4209),(4777,4210),(4778,4212),(4779,4213),(4780,4214),(4781,4215),(4782,4216),(4783,4218),(4784,4219),(4786,4220),(4787,4221),(4788,4222),(4789,4224),(4790,4225),(4792,4226),(4793,4227),(4794,4228),(4795,4230),(4796,4231),(4798,4232),(4799,4233),(4800,4234),(4801,4236),(4802,4237),(4803,4238),(4804,4239),(4805,4241),(4806,4242),(4807,4243),(4808,4245),(4809,4246),(4810,4247),(4811,4249),(4812,4250),(4814,4251),(4817,4252),(4818,4253),(4819,4254),(4820,4255),(4822,4256),(4823,4257),(4825,4258),(4827,4259),(4828,4262),(4829,4264),(4830,4265),(4831,4266),(4832,4267),(4833,4268),(4834,4269),(4835,4270),(4836,4271),(4837,4272),(4838,4274),(4839,4275),(4840,4278),(4841,4279),(4842,4280),(4843,4282),(4844,4283),(4845,4284),(4846,4286),(4847,4287),(4848,4288),(4849,4289),(4850,4290),(4851,4291),(4852,4292),(4853,4293),(4854,4295),(4855,4296),(4856,4297),(4857,4298),(4858,4299),(4859,4301),(4861,4304),(4862,4305),(4863,4306),(4864,4307),(4865,4308),(4866,4309),(4869,4310),(4870,4312),(4871,4313),(4872,4314),(4873,4315),(4874,4316),(4876,4318),(4878,4322),(4879,4323),(4880,4324),(4881,4326),(4882,4327),(4883,4329),(4885,4332),(4886,4333),(4887,4334),(4888,4335),(4890,4336),(4891,4338),(4893,4342),(4894,4343),(4895,4344),(4898,4345),(4900,4346),(4901,4347),(4902,4348),(4904,4349),(4906,4351),(4908,4352),(4910,4356),(4911,4357),(4913,4358),(4914,4359),(4915,4360),(4916,4363),(4918,4366),(4919,4367),(4920,4368),(4921,4369),(4923,4370),(4924,4372),(4926,4378),(4928,4379),(4929,4380),(4930,4381),(4931,4382),(4932,4383),(4933,4384),(4934,4385),(4935,4386),(4936,4387),(4937,4388),(4938,4389),(4939,4390),(4940,4391),(4941,4392),(4942,4393),(4943,4395),(4944,4396),(4945,4397),(4946,4398),(4947,4399),(4948,4400),(4949,4401),(4950,4402),(4951,4403),(4952,4404),(4953,4405),(4954,4406),(4955,4407),(4956,4408),(4957,4409),(4958,4410),(4959,4411),(4960,4413),(4961,4414),(4962,4415),(4963,4416),(4964,4417),(4965,4419),(4966,4420),(4967,4421),(4968,4422),(4969,4423),(4970,4425),(4971,4426),(4972,4427),(4973,4428),(4974,4429),(4975,4430),(4976,4431),(4977,4432),(4978,4433),(4979,4434),(4981,4435),(4983,4437),(4984,4438),(4986,4440),(4987,4441),(4988,4442),(4989,4443),(4991,4444),(4992,4445),(4994,4446),(4996,4447),(4997,4450),(4998,4452),(4999,4453),(5000,4454),(5001,4455),(5002,4456),(5003,4457),(5005,4458),(5006,4460),(5007,4461),(5008,4462),(5009,4463),(5014,4465),(5015,4468),(5016,4469),(5017,4470),(5018,4471),(5020,4472),(5021,4473),(5022,4474),(5023,4475),(5024,4476),(5025,4477),(5026,4478),(5027,4479),(5028,4480),(5029,4481),(5030,4482),(5031,4483),(5032,4484),(5033,4486),(5034,4487),(5035,4488),(5037,4489),(5039,4490),(5045,4491),(5046,4492),(5049,4494),(5052,4497),(5054,4499),(5056,4500),(5057,4501),(5059,4502),(5061,4503),(5063,4504),(5066,4505),(5069,4506),(5071,4510),(5072,4511),(5073,4512),(5074,4513),(5075,4514),(5076,4515),(5077,4516),(5078,4517),(5079,4518),(5080,4519),(5081,4520),(5082,4521),(5083,4522),(5084,4523),(5085,4525),(5086,4526),(5087,4527),(5089,4528),(5091,4529),(5097,4530),(5098,4531),(5100,4533),(5101,4535),(5102,4536),(5105,4537),(5106,4538),(5107,4539),(5108,4540),(5109,4542),(5110,4543),(5111,4544),(5112,4545),(5113,4547),(5114,4548),(5115,4549),(5116,4550),(5117,4551),(5118,4552),(5119,4553),(5120,4554),(5121,4555),(5122,4556),(5126,4557),(5127,4558),(5128,4559),(5130,4561),(5132,4562),(5134,4566),(5135,4567),(5136,4568),(5137,4570),(5138,4571),(5139,4574),(5140,4575),(5141,4576),(5142,4577),(5143,4578),(5144,4579),(5145,4581),(5146,4583),(5147,4584),(5148,4585),(5149,4586),(5150,4588),(5151,4590),(5152,4592),(5153,4593),(5156,4594),(5160,4595),(5167,4598),(5168,4599),(5169,4600),(5170,4601),(5171,4602),(5173,4603),(5174,4605),(5176,4608),(5178,4609),(5179,4610),(5180,4611),(5181,4612),(5182,4613),(5183,4614),(5184,4615),(5185,4616),(5186,4617),(5187,4618),(5188,4619),(5189,4620),(5190,4621),(5192,4623),(5193,4624),(5194,4625),(5195,4626),(5196,4628),(5197,4629),(5198,4631),(5199,4633),(5200,4634),(5201,4635),(5202,4636),(5203,4637),(5204,4638),(5205,4639),(5206,4640),(5207,4641),(5208,4642),(5209,4643),(5210,4644),(5211,4645),(5212,4646),(5213,4647),(5214,4648),(5215,4649),(5216,4650),(5217,4651),(5218,4652),(5219,4653),(5220,4654),(5221,4655),(5222,4656),(5223,4657),(5224,4658),(5225,4659),(5226,4660),(5227,4661),(5228,4662),(5233,4665),(5234,4666),(5237,4667),(5238,4668),(5239,4669),(5240,4670),(5241,4671),(5242,4672),(5243,4673),(5244,4674),(5245,4675),(5246,4676),(5247,4677),(5248,4678),(5249,4679),(5250,4680),(5251,4681),(5252,4682),(5253,4683),(5254,4684),(5255,4685),(5256,4686),(5257,4687),(5259,4690),(5260,4691),(5262,4692),(5264,4693),(5266,4694),(5268,4695),(5270,4696),(5272,4697),(5274,4698),(5275,4699),(5277,4700),(5279,4703),(5280,4704),(5281,4705),(5283,4706),(5285,4709),(5286,4710),(5287,4711),(5288,4712),(5289,4713),(5291,4715),(5292,4716),(5294,4717),(5295,4718),(5297,4719),(5299,4722),(5300,4723),(5301,4724),(5302,4725),(5303,4726),(5305,4728),(5306,4729),(5308,4730),(5310,4733),(5311,4734),(5312,4735),(5313,4736),(5314,4737),(5316,4739),(5317,4740),(5319,4741),(5321,4744),(5322,4745),(5323,4746),(5324,4747),(5325,4748),(5327,4750),(5328,4751),(5330,4752),(5332,4755),(5333,4756),(5334,4757),(5335,4758),(5337,4759),(5339,4760),(5341,4761),(5342,4763),(5343,4764),(5345,4765),(5347,4766),(5349,4767),(5350,4769),(5351,4770),(5353,4771),(5355,4772),(5356,4774),(5357,4775),(5359,4776),(5361,4777),(5363,4778),(5365,4779),(5366,4781),(5367,4782),(5369,4783),(5370,4785),(5371,4786),(5373,4787),(5375,4788),(5376,4790),(5377,4791),(5379,4792),(5380,4794),(5381,4795),(5383,4796),(5385,4797),(5387,4798),(5388,4800),(5389,4801),(5391,4802),(5393,4803),(5394,4805),(5396,4808),(5397,4809),(5399,4810),(5401,4811),(5403,4812),(5405,4813),(5407,4814),(5409,4815),(5411,4816),(5413,4817),(5415,4818),(5417,4819),(5419,4820),(5421,4821),(5423,4822),(5425,4823),(5427,4824),(5429,4825),(5431,4826),(5433,4827),(5435,4834),(5437,4835),(5438,4836),(5439,4837),(5440,4838),(5441,4839),(5442,4840),(5443,4841),(5444,4842),(5446,4844),(5447,4846),(5448,4847),(5449,4848),(5452,4849),(5453,4850),(5454,4851),(5455,4852),(5456,4853),(5458,4854),(5461,4855),(5463,4856),(5464,4857),(5465,4859),(5466,4860),(5467,4861),(5470,4862),(5471,4863),(5472,4864),(5473,4865),(5475,4866),(5476,4867),(5477,4868),(5478,4869),(5479,4870),(5480,4871),(5481,4872),(5484,4873),(5488,4874),(5489,4875),(5490,4876),(5491,4877),(5492,4878),(5493,4879),(5494,4880),(5496,4881),(5497,4882),(5498,4883),(5501,4884),(5503,4885),(5505,4886),(5506,4887),(5509,4888),(5511,4889),(5513,4891),(5514,4892),(5515,4893),(5516,4894),(5517,4895),(5518,4896),(5519,4897),(5520,4898),(5521,4899),(5522,4900),(5523,4901),(5524,4902),(5531,4903),(5532,4905),(5533,4906),(5534,4907),(5535,4908),(5536,4910),(5537,4911),(5538,4912),(5539,4913),(5540,4914),(5541,4915),(5542,4916),(5543,4917),(5544,4918),(5547,4919),(5548,4920),(5549,4921),(5554,4922),(5559,4924),(5560,4925),(5563,4926),(5564,4927),(5565,4928),(5570,4929),(5573,4930),(5574,4933),(5575,4934),(5577,4935),(5578,4936),(5579,4937),(5580,4938),(5581,4939),(5582,4940),(5583,4941),(5585,4942),(5588,4943),(5589,4944),(5590,4946),(5591,4947),(5592,4948),(5593,4949),(5594,4950),(5595,4951),(5596,4952),(5597,4953),(5598,4954),(5599,4955),(5602,4956),(5603,4957),(5604,4958),(5605,4959),(5606,4960),(5607,4961),(5608,4962),(5609,4963),(5610,4964),(5611,4965),(5612,4966),(5613,4967),(5614,4968),(5615,4969),(5616,4970),(5617,4971),(5618,4972),(5619,4973),(5624,4974),(5627,4975),(5628,4976),(5629,4978),(5630,4979),(5632,4980),(5633,4981),(5636,4982),(5639,4983),(5640,4984),(5641,4985),(5642,4986),(5643,4987),(5644,4989),(5645,4990),(5646,4991),(5647,4992),(5648,4993),(5649,4994),(5650,4995),(5651,4996),(5652,4997),(5653,4998),(5654,4999),(5655,5000),(5656,5001),(5657,5002),(5658,5005),(5659,5006),(5660,5008),(5661,5009),(5662,5010),(5664,5011),(5665,5012),(5667,5013),(5670,5014),(5672,5015),(5673,5016),(5674,5017),(5675,5018),(5676,5019),(5677,5020),(5678,5021),(5679,5022),(5680,5023),(5681,5024),(5682,5025),(5684,5026),(5685,5027),(5686,5028),(5689,5029),(5691,5030),(5693,5031),(5694,5032),(5697,5033),(5699,5034),(5701,5036),(5702,5037),(5703,5038),(5704,5039),(5705,5040),(5706,5041),(5707,5042),(5708,5043),(5709,5044),(5710,5045),(5711,5046),(5712,5047),(5721,5048),(5722,5050),(5723,5051),(5724,5052),(5725,5053),(5726,5055),(5727,5056),(5728,5057),(5729,5058),(5730,5059),(5731,5060),(5732,5061),(5733,5062),(5734,5063),(5739,5064),(5740,5065),(5741,5066),(5746,5067),(5751,5069),(5752,5070),(5755,5071),(5756,5072),(5757,5073),(5762,5074),(5765,5075),(5766,5078),(5767,5079),(5769,5080),(5770,5081),(5772,5082),(5775,5083),(5777,5084),(5778,5085),(5779,5086),(5780,5087),(5781,5088),(5782,5090),(5783,5091),(5784,5092),(5785,5095),(5786,5096),(5787,5097),(5789,5098),(5791,5099),(5793,5100),(5795,5101),(5796,5102),(5797,5103),(5798,5104),(5799,5105),(5800,5106),(5803,5107),(5804,5108),(5805,5109),(5808,5111),(5811,5112),(5814,5115),(5815,5116),(5816,5117),(5818,5118),(5821,5119),(5822,5120),(5823,5121),(5824,5122),(5825,5123),(5826,5124),(5829,5126),(5830,5127),(5833,5128),(5836,5129),(5837,5130),(5838,5132),(5841,5133),(5843,5134),(5845,5135),(5847,5136),(5848,5137),(5849,5138),(5850,5139),(5851,5143),(5852,5144),(5853,5145),(5854,5146),(5855,5147),(5856,5148),(5857,5149),(5858,5150),(5859,5151),(5860,5152),(5861,5153),(5862,5154),(5863,5155),(5864,5156),(5865,5157),(5866,5158),(5867,5159),(5868,5160),(5869,5162),(5870,5163),(5871,5164),(5872,5165),(5873,5166),(5874,5167),(5875,5168),(5876,5169),(5877,5170),(5878,5171),(5879,5172),(5880,5173),(5881,5174),(5882,5175),(5884,5176),(5886,5177),(5889,5178),(5891,5179),(5892,5180),(5893,5181),(5896,5182),(5897,5185),(5898,5186),(5899,5187),(5900,5188),(5901,5190),(5902,5191),(5903,5192),(5904,5193),(5905,5194),(5906,5195),(5907,5196),(5908,5197),(5909,5198),(5910,5199),(5911,5200),(5912,5201),(5913,5202),(5914,5203),(5915,5204),(5918,5205),(5919,5208),(5920,5209),(5921,5210),(5922,5211),(5923,5212),(5924,5213),(5925,5214),(5926,5216),(5927,5217),(5928,5218),(5929,5219),(5930,5220),(5931,5222),(5932,5223),(5933,5224),(5934,5226),(5935,5227),(5936,5228),(5937,5229),(5938,5230),(5939,5232),(5941,5234),(5942,5235),(5943,5236),(5944,5237),(5945,5238),(5946,5239),(5947,5240),(5948,5241),(5949,5242),(5950,5243),(5951,5244),(5952,5245),(5953,5246),(5955,5247),(5959,5248),(5962,5249),(5963,5250),(5964,5251),(5965,5252),(5966,5253),(5967,5256),(5968,5257),(5969,5258),(5970,5259),(5971,5260),(5972,5261),(5973,5262),(5974,5263),(5975,5264),(5976,5265),(5977,5266),(5978,5267),(5979,5268),(5980,5269),(5981,5270),(5982,5271),(5983,5272),(5984,5273),(5985,5274),(5986,5275),(5988,5276),(5989,5278),(5990,5279),(5991,5280),(5992,5281),(5993,5282),(5994,5283),(5995,5284),(5996,5285),(5997,5286),(5998,5288),(5999,5289),(6000,5290),(6001,5291),(6002,5292),(6003,5293),(6005,5294),(6007,5295),(6008,5297),(6009,5298),(6011,5299),(6013,5300),(6015,5302),(6016,5303),(6017,5304),(6018,5305),(6019,5306),(6020,5307),(6021,5308),(6022,5309),(6023,5310),(6024,5311),(6025,5312),(6026,5313),(6027,5314),(6028,5315),(6029,5316),(6030,5317),(6031,5319),(6032,5320),(6033,5321),(6034,5322),(6035,5323),(6036,5324),(6037,5325),(6038,5326),(6039,5327),(6040,5328),(6041,5329),(6042,5330),(6043,5331),(6044,5332),(6049,5333),(6050,5334),(6051,5335),(6052,5336),(6053,5337),(6054,5338),(6056,5340),(6057,5341),(6058,5342),(6059,5343),(6060,5344),(6061,5345),(6062,5346),(6063,5347),(6064,5348),(6065,5349),(6066,5350),(6067,5352),(6068,5353),(6069,5354),(6070,5355),(6071,5356),(6072,5357),(6073,5358),(6076,5359),(6077,5360),(6081,5362),(6084,5364),(6085,5365),(6086,5369),(6089,5370),(6092,5371),(6093,5372),(6094,5373),(6095,5374),(6096,5375),(6097,5376),(6098,5377),(6099,5378),(6100,5379),(6101,5380),(6102,5381),(6103,5382),(6104,5383),(6105,5384),(6108,5385),(6109,5386),(6110,5387),(6111,5388),(6112,5389),(6115,5390),(6118,5392),(6119,5393),(6120,5394),(6121,5395),(6122,5396),(6123,5397),(6124,5398),(6125,5399),(6126,5400),(6131,5401),(6132,5404),(6133,5405),(6134,5406),(6135,5407),(6136,5408),(6137,5409),(6138,5410),(6139,5411),(6144,5412),(6145,5414),(6146,5415),(6147,5416),(6148,5417),(6149,5419),(6151,5420),(6152,5421),(6153,5422),(6155,5423),(6156,5424),(6157,5425),(6158,5426),(6159,5427),(6161,5428),(6163,5429),(6164,5430),(6165,5431),(6166,5432),(6167,5433),(6168,5436),(6169,5437),(6170,5438),(6171,5439),(6172,5440),(6173,5441),(6174,5442),(6175,5443),(6178,5444),(6180,5445),(6182,5447),(6184,5448),(6185,5449),(6186,5450),(6187,5451),(6188,5452),(6189,5453),(6190,5454),(6191,5455),(6194,5457),(6195,5459),(6196,5460),(6197,5461),(6198,5462),(6201,5463),(6202,5464),(6204,5465),(6207,5467),(6208,5469),(6209,5471),(6210,5472),(6213,5473),(6214,5475),(6215,5477),(6216,5478),(6217,5479),(6218,5480),(6220,5481),(6221,5482),(6222,5483),(6223,5484),(6225,5485),(6226,5486),(6227,5487),(6230,5488),(6231,5489),(6233,5491),(6236,5493),(6237,5494),(6238,5495),(6239,5496),(6240,5500),(6241,5501),(6242,5502),(6243,5503),(6244,5504),(6245,5505),(6246,5506),(6247,5507),(6248,5508),(6249,5509),(6250,5510),(6251,5511),(6252,5512),(6253,5513),(6255,5514),(6256,5515),(6257,5516),(6258,5517),(6259,5518),(6262,5519),(6263,5520),(6266,5521),(6267,5522),(6270,5523),(6274,5524),(6278,5526),(6279,5527),(6280,5528),(6281,5529),(6282,5530),(6287,5531),(6289,5532),(6290,5533),(6292,5534),(6293,5535),(6296,5536),(6297,5537),(6298,5538),(6299,5539),(6300,5540),(6301,5541),(6306,5542),(6308,5543),(6309,5544),(6311,5545),(6312,5546),(6315,5547),(6316,5548),(6319,5549),(6320,5550),(6321,5551),(6322,5552),(6324,5553),(6325,5554),(6326,5555),(6328,5556),(6331,5557),(6332,5558),(6334,5559),(6335,5560),(6338,5561),(6339,5562),(6341,5563),(6342,5564),(6344,5565),(6345,5566),(6346,5567),(6350,5568),(6351,5569),(6352,5570),(6355,5571),(6356,5572),(6360,5573),(6362,5574),(6365,5575),(6367,5577),(6369,5578),(6370,5579),(6371,5580),(6372,5581),(6375,5582),(6376,5583),(6379,5584),(6380,5586),(6381,5587),(6382,5588),(6386,5590),(6387,5591),(6388,5592),(6389,5593),(6390,5594),(6391,5595),(6393,5596),(6394,5597),(6395,5598),(6398,5599),(6400,5600),(6402,5601),(6403,5602),(6406,5603),(6408,5604),(6410,5606),(6411,5607),(6412,5608),(6413,5609),(6414,5610),(6415,5611),(6416,5612),(6417,5613),(6418,5614),(6419,5615),(6420,5616),(6421,5617),(6426,5618),(6427,5620),(6428,5621),(6429,5622),(6430,5623),(6431,5625),(6432,5626),(6433,5627),(6434,5628),(6435,5629),(6436,5630),(6437,5631),(6438,5632),(6439,5633),(6440,5634),(6441,5635),(6442,5636),(6447,5637),(6452,5639),(6453,5640),(6456,5641),(6457,5642),(6458,5643),(6463,5644),(6466,5645),(6467,5648),(6468,5649),(6470,5650),(6471,5651),(6472,5652),(6473,5653),(6474,5654),(6475,5655),(6477,5656),(6480,5657),(6481,5658),(6482,5662),(6483,5663),(6484,5664),(6485,5665),(6486,5666),(6487,5667),(6488,5668),(6489,5669),(6490,5670),(6491,5671),(6492,5672),(6493,5673),(6494,5674),(6495,5675),(6496,5676),(6497,5677),(6498,5678),(6499,5679),(6503,5680),(6504,5681),(6505,5683),(6506,5686),(6507,5687),(6508,5688),(6509,5689),(6510,5690),(6517,5692),(6518,5694),(6519,5695),(6520,5697),(6521,5698),(6522,5699),(6523,5700),(6524,5701),(6525,5702),(6526,5703),(6527,5704),(6529,5705),(6530,5706),(6531,5707),(6532,5708),(6533,5709),(6534,5710),(6535,5711),(6536,5712),(6537,5713),(6539,5714),(6541,5715),(6542,5716),(6544,5718),(6545,5719),(6546,5720),(6547,5721),(6548,5722),(6549,5723),(6551,5724),(6552,5725),(6553,5726),(6554,5729),(6555,5730),(6556,5731),(6557,5732),(6558,5734),(6559,5735),(6560,5736),(6561,5737),(6562,5738),(6563,5739),(6564,5740),(6565,5741),(6567,5742),(6568,5743),(6569,5744),(6570,5745),(6572,5746),(6574,5748),(6575,5749),(6576,5750),(6578,5753),(6579,5754),(6580,5755),(6582,5756),(6583,5757),(6584,5758),(6585,5759),(6586,5760),(6587,5761),(6589,5762),(6592,5763),(6593,5764),(6594,5766),(6595,5767),(6596,5768),(6598,5769),(6599,5770),(6600,5771),(6601,5772),(6602,5773),(6603,5774),(6605,5775),(6608,5776),(6609,5777),(6610,5779),(6611,5780),(6613,5781),(6614,5782),(6615,5783),(6616,5784),(6617,5785),(6618,5786),(6620,5787),(6621,5788),(6622,5789),(6623,5793),(6624,5794),(6625,5795),(6626,5796),(6627,5797),(6628,5798),(6629,5799),(6630,5800),(6631,5801),(6633,5802),(6634,5803),(6635,5804),(6636,5805),(6637,5806),(6638,5807),(6639,5808),(6642,5809),(6644,5810),(6645,5811),(6646,5812),(6647,5813),(6648,5814),(6649,5816),(6650,5818),(6651,5823),(6652,5824),(6653,5825),(6654,5826),(6655,5827),(6656,5828),(6657,5829),(6658,5830),(6662,5831),(6663,5832),(6665,5834),(6666,5836),(6667,5837),(6668,5838),(6669,5839),(6670,5840),(6671,5841),(6673,5842),(6674,5843),(6676,5844),(6679,5845),(6680,5846),(6681,5847),(6682,5848),(6684,5849),(6685,5850),(6686,5851),(6689,5852),(6690,5853),(6692,5855),(6695,5857),(6696,5858),(6697,5859),(6698,5862),(6699,5863),(6700,5864),(6701,5865),(6702,5866),(6703,5867),(6705,5870),(6709,5871),(6710,5872),(6711,5873),(6712,5874),(6713,5875),(6714,5876),(6717,5877),(6721,5878),(6722,5879),(6723,5880),(6724,5881),(6726,5882),(6727,5883),(6732,5884),(6733,5885),(6734,5886),(6740,5887),(6741,5889),(6742,5890),(6743,5891),(6744,5892),(6746,5893),(6747,5895),(6748,5896),(6750,5897),(6752,5898),(6755,5899),(6757,5901),(6760,5902),(6767,5903),(6768,5904),(6769,5905),(6770,5906),(6771,5907),(6772,5908),(6774,5911),(6775,5912),(6776,5913),(6777,5914),(6778,5915),(6779,5916),(6780,5918),(6781,5919),(6782,5920),(6783,5921),(6784,5922),(6786,5923),(6787,5924),(6789,5925),(6792,5926),(6794,5927),(6795,5928),(6796,5929),(6797,5930),(6798,5931),(6799,5933),(6800,5934),(6801,5935),(6802,5936),(6803,5937),(6804,5938),(6805,5939),(6806,5940),(6807,5941),(6812,5942),(6813,5943),(6814,5944),(6820,5945),(6821,5946),(6823,5947),(6824,5948),(6825,5949),(6826,5950),(6828,5951),(6829,5952),(6831,5954),(6833,5956),(6834,5957),(6835,5958),(6836,5959),(6837,5960),(6838,5961),(6839,5962),(6841,5963),(6844,5964),(6845,5965),(6846,5966),(6847,5967),(6848,5968),(6849,5969),(6851,5970),(6852,5971),(6855,5972),(6858,5973),(6859,5974),(6860,5975),(6861,5976),(6862,5977),(6863,5979),(6864,5980),(6865,5981),(6868,5982),(6870,5984),(6871,5985),(6872,5986),(6873,5987),(6875,5988),(6876,5989),(6877,5990),(6879,5991),(6882,5992),(6883,5993),(6884,5994),(6885,5995),(6886,5996),(6887,5998),(6888,5999),(6889,6000),(6891,6001),(6892,6002),(6893,6003),(6894,6004),(6895,6005),(6900,6006),(6901,6009),(6902,6010),(6903,6011),(6905,6012),(6907,6014),(6908,6015),(6909,6016),(6910,6017),(6912,6019),(6913,6021),(6914,6022),(6915,6023),(6917,6024),(6918,6025),(6919,6026),(6921,6027),(6922,6028),(6926,6030),(6927,6032),(6928,6033),(6929,6034),(6930,6035),(6931,6036),(6933,6038),(6934,6039),(6940,6040),(6943,6041),(6946,6042),(6947,6043),(6948,6046),(6949,6047),(6951,6049),(6952,6050),(6953,6051),(6954,6054),(6955,6055),(6956,6056),(6957,6057),(6958,6058),(6959,6059),(6960,6060),(6961,6061),(6963,6062),(6964,6063),(6965,6064),(6966,6065),(6967,6066),(6968,6067),(6969,6068),(6976,6070),(6977,6072),(6978,6073),(6979,6074),(6980,6075),(6981,6076),(6982,6077),(6983,6078),(6984,6079),(6985,6080),(6986,6081),(6987,6082),(6988,6083),(6989,6084),(6990,6085),(6992,6086),(6993,6087),(6995,6089),(6996,6090),(6997,6091),(6998,6092),(6999,6093),(7000,6094),(7001,6095),(7002,6096),(7004,6097),(7005,6098),(7008,6101),(7009,6102),(7010,6103),(7011,6104),(7012,6105),(7014,6106),(7015,6107),(7018,6108),(7019,6112),(7020,6113),(7021,6114),(7022,6115),(7026,6116),(7029,6117),(7030,6118),(7031,6119),(7032,6120),(7033,6121),(7034,6123),(7035,6124),(7036,6125),(7037,6126),(7038,6127),(7039,6128),(7040,6129),(7041,6130),(7042,6131),(7043,6132),(7044,6133),(7045,6134),(7046,6135),(7047,6136),(7048,6137),(7049,6138),(7050,6142),(7051,6143),(7052,6144),(7053,6145),(7054,6146),(7055,6147),(7056,6148),(7057,6149),(7058,6150),(7059,6151),(7060,6152),(7064,6153),(7067,6155),(7068,6156),(7070,6158),(7074,6159),(7077,6160),(7078,6161),(7079,6162),(7080,6163),(7081,6164),(7082,6166),(7083,6167),(7084,6168),(7085,6169),(7086,6170),(7090,6171),(7093,6172),(7094,6174),(7095,6175),(7096,6176),(7097,6178),(7098,6179),(7099,6180),(7100,6181),(7101,6182),(7102,6183),(7103,6184),(7104,6185),(7106,6186),(7109,6187),(7110,6188),(7111,6189),(7112,6191),(7114,6192),(7115,6193),(7117,6194),(7120,6195),(7121,6196),(7128,6197),(7135,6198),(7136,6199),(7138,6200),(7143,6201),(7147,6203),(7148,6204),(7149,6205),(7150,6206),(7152,6207),(7157,6208),(7160,6210),(7161,6211),(7162,6212),(7164,6213),(7165,6214),(7166,6215),(7167,6216),(7168,6217),(7169,6218),(7170,6219),(7171,6221),(7172,6222),(7173,6223),(7174,6224),(7175,6225),(7176,6226),(7177,6228),(7178,6229),(7179,6230),(7180,6231),(7181,6232),(7182,6233),(7183,6234),(7184,6235),(7185,6236),(7186,6237),(7187,6238),(7188,6239),(7189,6240),(7191,6241),(7192,6242),(7193,6243),(7194,6244),(7195,6245),(7196,6246),(7199,6247),(7201,6248),(7202,6249),(7203,6251),(7204,6252),(7205,6253),(7206,6254),(7207,6255),(7208,6256),(7209,6257),(7210,6258),(7211,6259),(7212,6260),(7213,6261),(7214,6262),(7215,6263),(7216,6264),(7218,6265),(7219,6266),(7220,6267),(7221,6268),(7222,6269),(7223,6270),(7224,6271),(7227,6272),(7228,6273),(7229,6275),(7230,6276),(7231,6277),(7232,6278),(7233,6279),(7234,6280),(7235,6281),(7236,6282),(7237,6283),(7238,6284),(7239,6285),(7240,6286),(7241,6287),(7242,6288),(7243,6289),(7244,6290),(7245,6291),(7246,6292),(7247,6293),(7249,6294),(7252,6295),(7253,6296),(7254,6298),(7255,6299),(7256,6300),(7257,6301),(7258,6302),(7259,6303),(7260,6304),(7262,6305),(7263,6306),(7264,6307),(7265,6308),(7266,6309),(7267,6310),(7269,6311),(7272,6312),(7273,6313),(7274,6315),(7275,6316),(7276,6317),(7278,6318),(7279,6319),(7280,6320),(7281,6321),(7282,6322),(7283,6323),(7285,6324),(7286,6325),(7287,6326),(7288,6328),(7289,6329),(7290,6330),(7291,6332),(7292,6333),(7293,6334),(7294,6335),(7295,6336),(7296,6338),(7297,6339),(7298,6340),(7299,6341),(7300,6342),(7301,6343),(7302,6344),(7303,6345),(7304,6348),(7305,6349),(7306,6350),(7307,6351),(7308,6352),(7309,6353),(7310,6354),(7311,6355),(7312,6356),(7313,6357),(7316,6358),(7317,6361),(7320,6363),(7321,6364),(7322,6365),(7323,6367),(7324,6368),(7325,6369),(7326,6370),(7327,6371),(7328,6372),(7329,6373),(7330,6374),(7331,6375),(7338,6377),(7339,6379),(7340,6380),(7341,6381),(7342,6382),(7343,6383),(7344,6384),(7345,6385),(7346,6386),(7347,6387),(7348,6388),(7349,6389),(7350,6390),(7351,6391),(7352,6392),(7354,6393),(7355,6394),(7356,6395),(7357,6397),(7358,6398),(7359,6399),(7360,6400),(7361,6401),(7362,6402),(7363,6403),(7364,6404),(7366,6405),(7367,6406),(7369,6407),(7370,6409),(7371,6412),(7372,6413),(7373,6414),(7374,6415),(7375,6416),(7376,6417),(7377,6418),(7378,6419),(7379,6420),(7382,6421),(7383,6422),(7384,6423),(7385,6424),(7386,6425),(7387,6426),(7388,6427),(7389,6428),(7392,6429),(7393,6430),(7394,6431),(7395,6432),(7396,6433),(7397,6434),(7398,6435),(7399,6436),(7401,6437),(7404,6438),(7405,6439),(7407,6440),(7408,6441),(7409,6442),(7410,6443),(7411,6444),(7412,6445),(7413,6446),(7416,6447),(7417,6448),(7420,6449),(7421,6450),(7422,6451),(7423,6452),(7424,6453),(7425,6454),(7426,6455),(7430,6456),(7431,6457),(7432,6458),(7435,6459),(7436,6460),(7440,6461),(7443,6463),(7444,6464),(7445,6465),(7446,6466),(7447,6467),(7450,6468),(7451,6469),(7452,6471),(7453,6472),(7454,6473),(7456,6474),(7457,6475),(7458,6476),(7459,6477),(7460,6478),(7461,6479),(7463,6480),(7469,6481),(7470,6482),(7471,6484),(7475,6488),(7477,6489),(7478,6490),(7480,6491),(7481,6492),(7482,6493),(7483,6494),(7484,6496),(7485,6498),(7486,6499),(7487,6500),(7488,6501),(7489,6503),(7490,6504),(7492,6507),(7494,6508),(7495,6509),(7496,6510),(7498,6511),(7499,6512),(7500,6513),(7501,6514),(7502,6515),(7504,6516),(7507,6517),(7509,6518),(7510,6519),(7512,6520),(7513,6521),(7514,6522),(7515,6523),(7516,6524),(7517,6525),(7518,6526),(7520,6527),(7523,6528),(7525,6529),(7526,6530),(7527,6531),(7529,6532),(7531,6533),(7532,6534),(7533,6535),(7536,6536),(7538,6538),(7539,6539),(7540,6540),(7545,6541),(7547,6543),(7550,6544),(7551,6547),(7552,6548),(7556,6549),(7564,6550),(7565,6551),(7566,6553),(7567,6554),(7568,6557),(7569,6558),(7571,6559),(7572,6560),(7576,6561),(7582,6563),(7583,6564),(7587,6565),(7594,6568),(7595,6569),(7599,6570),(7605,6572),(7606,6573),(7610,6574),(7616,6579),(7619,6580),(7620,6581),(7621,6582),(7623,6583),(7625,6584),(7632,6585),(7639,6586),(7641,6588),(7642,6589),(7643,6590),(7646,6591),(7647,6592),(7651,6595),(7652,6596),(7653,6597),(7654,6598),(7655,6599),(7656,6600),(7659,6604),(7660,6605),(7662,6606),(7663,6607),(7664,6608),(7667,6609),(7668,6610),(7669,6611),(7672,6613),(7675,6615),(7676,6616),(7680,6617),(7681,6618),(7684,6619),(7688,6620),(7691,6622),(7694,6623),(7695,6625),(7696,6626),(7697,6627),(7701,6628),(7702,6630),(7703,6631),(7706,6632),(7707,6633),(7709,6634),(7712,6635),(7713,6636),(7714,6637),(7715,6638),(7719,6639),(7720,6641),(7722,6643),(7723,6644),(7726,6645),(7727,6646),(7729,6647),(7732,6648),(7733,6649),(7734,6650),(7735,6652),(7736,6653),(7737,6654),(7738,6655),(7739,6656),(7740,6657),(7743,6658),(7745,6659),(7746,6660),(7748,6661),(7749,6663),(7750,6664),(7752,6665),(7753,6666),(7754,6667),(7755,6668),(7756,6669),(7758,6670),(7761,6671),(7763,6672),(7765,6675),(7767,6676),(7768,6677),(7769,6678),(7771,6679),(7772,6680),(7773,6681),(7774,6682),(7775,6683),(7777,6684),(7780,6685),(7782,6686),(7783,6687),(7784,6688),(7785,6689),(7786,6690),(7787,6691),(7789,6692),(7790,6693),(7791,6694),(7792,6695),(7795,6696),(7797,6697),(7798,6698),(7802,6699),(7803,6700),(7804,6701),(7805,6702),(7806,6703),(7807,6704),(7810,6705),(7812,6707),(7813,6708),(7814,6710),(7815,6711),(7816,6712),(7817,6713),(7818,6714),(7819,6716),(7820,6717),(7821,6718),(7822,6719),(7823,6720),(7825,6721),(7830,6722),(7831,6723),(7835,6724),(7836,6725),(7837,6726),(7838,6727),(7839,6728),(7840,6729),(7841,6730),(7842,6731),(7843,6732),(7844,6733),(7845,6734),(7847,6736),(7849,6738),(7850,6739),(7851,6740),(7852,6741),(7853,6742),(7855,6743),(7860,6744),(7861,6745),(7862,6746),(7863,6747),(7864,6748),(7865,6749),(7866,6750),(7874,6751),(7875,6752),(7876,6753),(7879,6754),(7881,6756),(7882,6757),(7885,6758),(7889,6759),(7890,6761),(7891,6762),(7892,6763),(7895,6764),(7896,6765),(7897,6766),(7898,6767),(7900,6768),(7906,6770),(7907,6771),(7908,6772),(7910,6773),(7912,6774),(7913,6775),(7918,6776),(7919,6777),(7925,6778),(7934,6779),(7935,6780),(7936,6782),(7937,6783),(7938,6784),(7940,6785),(7941,6786),(7945,6787),(7951,6789),(7952,6790),(7956,6791),(7962,6793),(7965,6794),(7966,6795),(7967,6796),(7970,6797),(7971,6798),(7974,6801),(7975,6802),(7977,6803),(7978,6804),(7983,6805),(7984,6806),(7985,6807),(7988,6809),(7991,6811),(7992,6812),(7996,6813),(7997,6814),(8002,6815),(8006,6816),(8009,6818),(8014,6819),(8015,6821),(8016,6822),(8017,6823),(8020,6824),(8021,6825),(8022,6826),(8025,6827),(8027,6828),(8028,6829),(8030,6830),(8031,6833),(8032,6834),(8034,6835),(8035,6836),(8036,6837),(8037,6838),(8038,6839),(8040,6840),(8043,6841),(8045,6842),(8047,6845),(8049,6846),(8050,6847),(8051,6848),(8053,6849),(8054,6850),(8055,6851),(8056,6852),(8057,6853),(8059,6854),(8062,6855),(8064,6856),(8065,6857),(8067,6858),(8068,6859),(8069,6860),(8070,6862),(8071,6863),(8072,6864),(8074,6865),(8075,6866),(8076,6867),(8077,6869),(8078,6870),(8079,6871),(8083,6872),(8089,6874),(8092,6875),(8093,6876),(8094,6877),(8095,6878),(8099,6881),(8102,6884),(8103,6885),(8105,6886),(8106,6887),(8107,6888),(8108,6889),(8111,6890),(8112,6891),(8119,6893),(8122,6894),(8123,6895),(8132,6898),(8135,6899),(8136,6900),(8144,6902),(8145,6903),(8150,6905),(8151,6906),(8154,6907),(8155,6908),(8156,6909),(8157,6910),(8158,6911),(8162,6912),(8165,6913),(8166,6914),(8169,6917),(8170,6918),(8171,6919),(8172,6920),(8173,6921),(8174,6922),(8177,6923),(8179,6924),(8180,6925),(8182,6926),(8183,6928),(8184,6929),(8186,6930),(8187,6931),(8188,6932),(8189,6933),(8190,6934),(8192,6935),(8195,6936),(8197,6937),(8199,6940),(8201,6941),(8202,6942),(8203,6943),(8205,6944),(8206,6945),(8207,6946),(8208,6947),(8209,6948),(8211,6949),(8214,6950),(8216,6951),(8217,6952),(8219,6953),(8220,6954),(8221,6955),(8222,6956),(8223,6957),(8224,6958),(8225,6959),(8226,6960),(8227,6962),(8232,6963),(8236,6964),(8237,6965),(8238,6966),(8240,6967),(8242,6968),(8245,6969),(8246,6970),(8251,6971),(8252,6972),(8257,6973),(8265,6974),(8266,6976),(8267,6977),(8268,6978),(8270,6979),(8272,6980),(8273,6981),(8274,6982),(8275,6983),(8277,6984),(8279,6985),(8282,6986),(8283,6987),(8284,6988),(8285,6989),(8287,6990),(8288,6991),(8293,6992),(8301,6993),(8302,6995),(8303,6996),(8304,6997),(8305,6998),(8306,6999),(8307,7000),(8308,7001),(8309,7002),(8310,7005),(8311,7006),(8312,7007),(8313,7008),(8314,7009),(8316,7011),(8317,7013),(8319,7014),(8321,7015),(8324,7016),(8325,7017),(8326,7018),(8327,7019),(8328,7020),(8330,7022),(8331,7024),(8332,7025),(8333,7026),(8334,7027),(8335,7028),(8336,7029),(8337,7030),(8340,7031),(8345,7033),(8346,7034),(8348,7035),(8349,7036),(8350,7037),(8351,7038),(8352,7039),(8354,7040),(8357,7041),(8359,7042),(8362,7043),(8364,7046),(8366,7047),(8367,7048),(8368,7049),(8370,7050),(8371,7051),(8372,7052),(8373,7053),(8374,7054),(8376,7055),(8379,7056),(8381,7057),(8382,7058),(8384,7059),(8385,7060),(8386,7061),(8387,7062),(8388,7063),(8389,7064),(8390,7065),(8391,7066),(8396,7067),(8400,7068),(8401,7069),(8402,7070),(8404,7071),(8406,7072),(8407,7073),(8408,7074),(8409,7075),(8412,7076),(8413,7077),(8414,7078),(8415,7079),(8417,7080),(8418,7081),(8423,7082),(8431,7083),(8432,7085),(8433,7086),(8434,7087),(8435,7088),(8436,7089),(8437,7090),(8438,7091),(8439,7092),(8440,7095),(8441,7096),(8442,7097),(8443,7098),(8444,7099),(8446,7101),(8447,7103),(8450,7104),(8451,7105),(8452,7106),(8453,7107),(8454,7108),(8456,7110),(8457,7112),(8458,7113),(8459,7114),(8460,7115),(8461,7116),(8462,7117),(8463,7118),(8466,7119),(8471,7121),(8472,7122),(8474,7123),(8475,7124),(8476,7125),(8477,7126),(8478,7127),(8480,7128),(8483,7129),(8485,7130),(8488,7131),(8490,7134),(8492,7135),(8493,7136),(8494,7137),(8496,7138),(8497,7139),(8498,7140),(8499,7141),(8500,7142),(8502,7143),(8505,7144),(8507,7145),(8508,7146),(8510,7147),(8511,7148),(8512,7149),(8513,7150),(8514,7151),(8515,7152),(8517,7153),(8520,7154),(8522,7155),(8523,7156),(8524,7158),(8525,7159),(8526,7160),(8529,7161),(8530,7162),(8534,7164),(8535,7165),(8539,7167),(8540,7168),(8543,7169),(8544,7170),(8545,7171),(8548,7172),(8549,7173),(8550,7174),(8553,7175),(8555,7176),(8556,7177),(8561,7178),(8562,7179),(8568,7181),(8569,7182),(8570,7183),(8571,7184),(8572,7185),(8575,7186),(8576,7187),(8579,7188),(8580,7189),(8583,7190),(8584,7191),(8587,7195),(8588,7196),(8589,7197),(8590,7198),(8591,7199),(8592,7200),(8595,7201),(8597,7202),(8598,7203),(8600,7204),(8601,7206),(8602,7207),(8604,7208),(8605,7209),(8606,7210),(8607,7211),(8608,7212),(8610,7213),(8613,7214),(8615,7215),(8617,7218),(8619,7219),(8620,7220),(8621,7221),(8623,7222),(8624,7223),(8625,7224),(8626,7225),(8627,7226),(8629,7227),(8632,7228),(8634,7229),(8635,7230),(8637,7231),(8638,7232),(8639,7233),(8640,7234),(8641,7235),(8642,7236),(8645,7237),(8647,7238),(8648,7239),(8649,7240),(8652,7241),(8653,7242),(8657,7244),(8658,7245),(8662,7247),(8663,7248),(8666,7249),(8667,7250),(8668,7251),(8671,7252),(8672,7253),(8673,7254),(8674,7255),(8675,7256),(8678,7257),(8679,7258),(8680,7259),(8681,7260),(8684,7261),(8685,7262),(8688,7265),(8689,7266),(8690,7267),(8691,7268),(8692,7269),(8693,7270),(8696,7271),(8698,7272),(8699,7273),(8701,7274),(8702,7276),(8703,7277),(8705,7278),(8706,7279),(8707,7280),(8708,7281),(8709,7282),(8711,7283),(8714,7284),(8716,7285),(8718,7288),(8720,7289),(8721,7290),(8722,7291),(8724,7292),(8725,7293),(8726,7294),(8727,7295),(8728,7296),(8730,7297),(8733,7298),(8735,7299),(8736,7300),(8738,7301),(8739,7302),(8740,7303),(8741,7304),(8742,7305),(8743,7306),(8746,7307),(8748,7308),(8749,7309),(8750,7310),(8753,7311),(8754,7312),(8758,7314),(8759,7315),(8763,7317),(8764,7318),(8767,7319),(8768,7320),(8769,7321),(8772,7322),(8773,7323),(8774,7324),(8775,7325),(8776,7326),(8779,7327),(8780,7328),(8781,7329),(8782,7330),(8785,7331),(8786,7332),(8789,7335),(8790,7336),(8791,7337),(8792,7338),(8793,7339),(8794,7340),(8797,7341),(8799,7342),(8800,7343),(8802,7344),(8803,7346),(8804,7347),(8806,7348),(8807,7349),(8808,7350),(8809,7351),(8810,7352),(8812,7353),(8815,7354),(8817,7355),(8819,7358),(8821,7359),(8822,7360),(8823,7361),(8825,7362),(8826,7363),(8827,7364),(8828,7365),(8829,7366),(8831,7367),(8834,7368),(8836,7369),(8837,7370),(8839,7371),(8844,7372),(8845,7373),(8846,7374),(8847,7375),(8848,7376),(8849,7377),(8850,7378),(8851,7379),(8852,7380),(8853,7381),(8854,7382),(8855,7383),(8856,7384),(8857,7385),(8858,7386),(8859,7387),(8860,7388),(8861,7389),(8862,7390),(8865,7391),(8870,7392),(8871,7394),(8872,7395),(8874,7396),(8875,7397),(8876,7398),(8877,7399),(8878,7400),(8880,7401),(8883,7402),(8885,7403),(8887,7406),(8889,7407),(8890,7408),(8891,7409),(8893,7410),(8894,7411),(8895,7412),(8896,7413),(8897,7414),(8899,7415),(8902,7416),(8904,7417),(8905,7418),(8907,7419),(8912,7420),(8913,7421),(8914,7422),(8915,7423),(8916,7424),(8917,7425),(8918,7426),(8919,7427),(8920,7428),(8921,7429),(8922,7430),(8923,7431),(8924,7432),(8925,7433),(8926,7434),(8927,7435),(8928,7436),(8929,7437),(8930,7438),(8933,7439),(8938,7440),(8939,7442),(8940,7443),(8942,7444),(8943,7445),(8944,7446),(8945,7447),(8946,7448),(8948,7449),(8951,7450),(8953,7451),(8955,7454),(8957,7455),(8958,7456),(8959,7457),(8961,7458),(8962,7459),(8963,7460),(8964,7461),(8965,7462),(8967,7463),(8970,7464),(8972,7465),(8973,7466),(8978,7467),(8979,7468),(8980,7469),(8981,7470),(8982,7471),(8983,7472),(8985,7473),(8986,7474),(8987,7475),(8988,7476),(8991,7477),(8992,7478),(8993,7479),(8994,7480),(8995,7481),(8996,7482),(8998,7483),(8999,7484),(9000,7485),(9001,7486),(9004,7487),(9005,7488),(9008,7490),(9009,7491),(9010,7492),(9011,7493),(9013,7494),(9015,7496),(9016,7497),(9019,7498),(9020,7499),(9021,7500),(9022,7501),(9023,7502),(9026,7503),(9027,7504),(9028,7505),(9029,7506),(9031,7507),(9032,7508),(9033,7509),(9034,7510),(9036,7511),(9037,7512),(9038,7513),(9039,7514),(9040,7515),(9041,7516),(9043,7518),(9046,7520),(9047,7521),(9048,7522),(9049,7523),(9050,7525),(9051,7526),(9053,7527),(9054,7528),(9055,7529),(9056,7530),(9057,7531),(9059,7532),(9062,7533),(9064,7534),(9066,7537),(9068,7538),(9069,7539),(9070,7540),(9071,7541),(9072,7542),(9073,7543),(9074,7544),(9075,7545),(9076,7546),(9077,7547),(9078,7548),(9079,7549),(9081,7550),(9084,7551),(9085,7552),(9086,7553),(9088,7554),(9089,7556),(9090,7557),(9091,7558),(9092,7559),(9093,7560),(9094,7561),(9095,7562),(9096,7563),(9098,7564),(9101,7565),(9105,7566),(9109,7567),(9110,7569),(9111,7570),(9113,7571),(9114,7572),(9115,7573),(9116,7574),(9117,7575),(9118,7576),(9121,7577),(9122,7578),(9123,7579),(9124,7581),(9125,7582),(9126,7584),(9127,7585),(9128,7586),(9129,7587),(9130,7588),(9133,7589),(9134,7590),(9135,7591),(9136,7592),(9137,7593),(9138,7594),(9139,7595),(9140,7596),(9141,7597),(9143,7598),(9145,7599),(9146,7601),(9147,7602),(9148,7603),(9149,7604),(9150,7605),(9151,7606),(9152,7607),(9153,7608),(9154,7609),(9155,7610),(9156,7611),(9158,7612),(9161,7613),(9162,7614),(9163,7615),(9165,7616),(9172,7617),(9173,7619),(9174,7620),(9175,7621),(9176,7622),(9177,7623),(9178,7624),(9179,7625),(9180,7626),(9181,7627),(9182,7628),(9183,7629),(9184,7630),(9186,7631),(9189,7632),(9193,7633),(9197,7634),(9198,7636),(9199,7637),(9201,7638),(9202,7639),(9203,7640),(9204,7641),(9205,7642),(9206,7643),(9209,7644),(9210,7645),(9211,7646),(9212,7649),(9213,7650),(9214,7652),(9215,7653),(9216,7654),(9217,7655),(9218,7656),(9219,7657),(9220,7658),(9221,7659),(9223,7660),(9225,7661),(9226,7663),(9227,7664),(9228,7665),(9229,7666),(9230,7667),(9231,7668),(9232,7669),(9234,7670),(9236,7671),(9237,7673),(9238,7675),(9239,7676),(9240,7677),(9241,7678),(9242,7679),(9246,7680),(9247,7681),(9252,7682),(9254,7683),(9255,7684),(9256,7685),(9257,7686),(9258,7687),(9259,7688),(9262,7689),(9263,7690),(9264,7691),(9265,7692),(9267,7693),(9272,7694),(9274,7696),(9275,7697),(9276,7698),(9277,7699),(9278,7700),(9279,7701),(9280,7702),(9282,7703),(9285,7705),(9286,7706),(9287,7707),(9288,7708),(9289,7709),(9290,7710),(9291,7711),(9292,7712),(9294,7713),(9296,7716),(9298,7718),(9299,7720),(9300,7721),(9301,7722),(9302,7723),(9304,7724),(9307,7725),(9308,7726),(9309,7727),(9311,7728),(9318,7729),(9319,7731),(9320,7732),(9321,7733),(9322,7734),(9323,7735),(9324,7736),(9325,7737),(9326,7738),(9327,7739),(9328,7740),(9329,7741),(9330,7742),(9332,7743),(9335,7744),(9339,7745),(9343,7746),(9344,7748),(9345,7749),(9347,7750),(9348,7751),(9349,7752),(9350,7753),(9351,7754),(9352,7755),(9355,7756),(9356,7757),(9357,7758),(9358,7761),(9359,7762),(9360,7764),(9361,7765),(9362,7766),(9363,7767),(9364,7770),(9365,7771),(9366,7772),(9367,7773),(9368,7774),(9369,7775),(9370,7776),(9371,7777),(9372,7778),(9373,7780),(9375,7781),(9376,7782),(9377,7783),(9380,7784),(9381,7785),(9385,7786),(9386,7787),(9387,7788),(9388,7789),(9389,7790),(9390,7791),(9391,7792),(9392,7793),(9393,7794),(9394,7795),(9395,7796),(9396,7797),(9397,7798),(9398,7799),(9400,7801),(9402,7804),(9403,7805),(9411,7806),(9412,7807),(9413,7808),(9414,7809),(9415,7810),(9416,7811),(9417,7812),(9423,7814),(9425,7815),(9427,7816),(9429,7817),(9434,7818),(9439,7819),(9445,7821),(9446,7822),(9454,7824),(9458,7827),(9459,7828),(9460,7829),(9461,7830),(9462,7831),(9463,7832),(9466,7833),(9467,7834),(9468,7835),(9469,7836),(9470,7837),(9472,7838),(9475,7839),(9476,7840),(9477,7841),(9478,7842),(9479,7843),(9480,7844),(9481,7845),(9485,7846),(9486,7847),(9490,7848),(9494,7849),(9495,7850),(9496,7851),(9500,7852),(9501,7853),(9505,7854),(9509,7855),(9511,7857),(9515,7858),(9516,7859),(9517,7860),(9524,7862),(9525,7863),(9527,7864),(9530,7865),(9531,7866),(9532,7868),(9536,7869),(9537,7871),(9538,7872),(9539,7873),(9540,7874),(9541,7875),(9543,7877),(9544,7879),(9545,7880),(9546,7881),(9547,7882),(9550,7883),(9551,7884),(9559,7885),(9560,7886),(9561,7887),(9565,7889),(9567,7892),(9569,7893),(9574,7894),(9579,7895),(9584,7896),(9592,7897),(9600,7898),(9605,7899),(9610,7900),(9615,7901),(9621,7902),(9625,7903),(9626,7904),(9627,7905),(9628,7906),(9629,7907),(9631,7909),(9632,7913),(9633,7914),(9634,7915),(9638,7916),(9639,7917),(9641,7918),(9642,7919),(9644,7921),(9645,7922),(9646,7923),(9647,7924),(9648,7925),(9649,7927),(9650,7928),(9651,7929),(9653,7930),(9654,7931),(9655,7932),(9656,7933),(9657,7934),(9660,7935),(9666,7936),(9667,7937),(9668,7941),(9669,7942),(9670,7943),(9671,7944),(9672,7945),(9673,7946),(9674,7947),(9675,7948),(9677,7949),(9679,7950),(9680,7952),(9681,7953),(9684,7954),(9685,7956),(9686,7957),(9687,7958),(9688,7959),(9689,7960),(9690,7961),(9691,7962),(9699,7963),(9700,7964),(9701,7965),(9704,7966),(9706,7967),(9707,7968),(9708,7969),(9709,7970),(9710,7971),(9711,7972),(9714,7973),(9715,7974),(9716,7975),(9717,7976),(9719,7977),(9722,7978),(9724,7979),(9727,7981),(9728,7982),(9729,7983),(9730,7984),(9731,7985),(9732,7986),(9733,7987),(9736,7988),(9737,7989),(9739,7991),(9740,7992),(9741,7993),(9742,7994),(9743,7995),(9744,7996),(9745,7997),(9746,7998),(9749,7999),(9751,8002),(9753,8004),(9754,8006),(9755,8007),(9756,8008),(9757,8009),(9759,8010),(9762,8011),(9763,8012),(9764,8013),(9766,8014),(9773,8015),(9774,8017),(9775,8018),(9776,8019),(9777,8020),(9778,8021),(9779,8022),(9780,8023),(9781,8024),(9782,8025),(9783,8026),(9784,8027),(9785,8028),(9787,8029),(9790,8030),(9794,8031),(9798,8032),(9799,8034),(9800,8035),(9802,8036),(9803,8037),(9804,8038),(9805,8039),(9806,8040),(9807,8041),(9810,8042),(9811,8043),(9812,8044),(9813,8049),(9814,8051),(9816,8054),(9818,8055),(9819,8056),(9821,8057),(9822,8058),(9823,8059),(9824,8060),(9825,8061),(9826,8062),(9827,8063),(9828,8064),(9829,8065),(9830,8066),(9831,8067),(9834,8068),(9835,8070),(9836,8071),(9837,8072),(9838,8073),(9839,8074),(9842,8075),(9843,8076),(9844,8078),(9845,8079),(9846,8080),(9847,8081),(9848,8082),(9849,8083),(9851,8084),(9852,8085),(9854,8089),(9856,8090),(9857,8091),(9858,8092),(9859,8093),(9860,8094),(9861,8095),(9862,8096),(9863,8097),(9864,8098),(9865,8099),(9867,8100),(9870,8101),(9871,8102),(9872,8103),(9873,8104),(9877,8105),(9878,8106),(9879,8107),(9883,8108),(9884,8109),(9885,8110),(9886,8112),(9887,8113),(9888,8115),(9889,8116),(9890,8117),(9891,8118),(9892,8119),(9895,8120),(9896,8121),(9897,8122),(9898,8123),(9899,8124),(9900,8125),(9901,8126),(9902,8127),(9904,8128),(9906,8129),(9907,8131),(9908,8132),(9909,8133),(9910,8134),(9911,8135),(9912,8136),(9913,8137),(9914,8138),(9915,8139),(9916,8140),(9918,8141),(9921,8142),(9922,8143),(9923,8144),(9924,8145),(9925,8146),(9929,8147),(9930,8148),(9931,8149),(9935,8150),(9936,8151),(9937,8152),(9938,8155),(9939,8156),(9940,8158),(9941,8159),(9942,8160),(9943,8161),(9944,8164),(9945,8165),(9946,8166),(9949,8168),(9950,8169),(9952,8171),(9953,8172),(9954,8173),(9955,8174),(9956,8175),(9958,8176),(9960,8177),(9961,8179),(9962,8180),(9963,8181),(9964,8182),(9965,8183),(9966,8184),(9967,8185),(9968,8186),(9969,8187),(9970,8188),(9971,8189),(9972,8190),(9973,8191),(9976,8192),(9979,8193),(9980,8195),(9981,8196),(9983,8197),(9984,8198),(9985,8199),(9986,8201),(9989,8202),(9990,8205),(9991,8206),(9993,8207),(9994,8213),(9995,8214),(9996,8215),(9997,8216),(9998,8217),(9999,8218),(10000,8219),(10001,8220),(10002,8221),(10003,8222),(10004,8223),(10005,8224),(10006,8225),(10007,8226),(10008,8227),(10012,8228),(10014,8229),(10015,8230),(10016,8231),(10019,8232),(10023,8233),(10024,8234),(10025,8235),(10030,8236),(10034,8237),(10035,8238),(10036,8239),(10038,8240),(10043,8241),(10045,8242),(10049,8243),(10050,8244),(10051,8245),(10054,8247),(10055,8249),(10056,8250),(10060,8251),(10065,8252),(10069,8253),(10072,8254),(10074,8256),(10079,8257),(10083,8259),(10084,8260),(10085,8262),(10086,8263),(10087,8264),(10088,8265),(10092,8266),(10093,8267),(10094,8268),(10095,8269),(10096,8270),(10099,8271),(10100,8272),(10101,8273),(10102,8274),(10103,8275),(10104,8276),(10107,8277),(10108,8278),(10109,8279),(10110,8280),(10113,8282),(10114,8284),(10115,8285),(10118,8286),(10119,8287),(10120,8288),(10123,8289),(10124,8290),(10127,8291),(10129,8293),(10132,8294),(10133,8296),(10134,8301),(10135,8302),(10136,8303),(10137,8304),(10138,8305),(10139,8306),(10140,8307),(10141,8308),(10142,8309),(10143,8311),(10145,8312),(10148,8313),(10149,8314),(10153,8315),(10154,8316),(10155,8317),(10156,8318),(10157,8319),(10158,8320),(10159,8321),(10160,8322),(10161,8323),(10162,8324),(10163,8325),(10164,8326),(10168,8327),(10170,8328),(10171,8329),(10174,8330),(10177,8332),(10178,8333),(10184,8334),(10185,8335),(10186,8336),(10187,8337),(10188,8338),(10189,8339),(10195,8341),(10197,8342),(10199,8343),(10201,8344),(10206,8345),(10211,8346),(10217,8348),(10218,8349),(10226,8351),(10230,8354),(10231,8355),(10232,8356),(10233,8357),(10234,8358),(10237,8359),(10238,8360),(10239,8361),(10241,8362),(10243,8363),(10248,8364),(10250,8366),(10252,8367),(10257,8368),(10262,8369),(10267,8370),(10275,8371),(10283,8372),(10288,8373),(10293,8374),(10298,8375),(10304,8376),(10308,8377),(10309,8378),(10310,8379),(10314,8380),(10319,8381),(10320,8382),(10326,8383),(10330,8384),(10333,8385),(10337,8386),(10338,8387),(10342,8388),(10348,8389),(10349,8390),(10351,8392),(10352,8396),(10353,8397),(10354,8399),(10355,8400),(10356,8401),(10357,8402),(10358,8403),(10359,8404),(10360,8405),(10361,8406),(10362,8407),(10363,8408),(10364,8409),(10365,8410),(10366,8411),(10367,8412),(10368,8413),(10370,8415),(10372,8419),(10373,8420),(10375,8423),(10376,8424),(10377,8425),(10378,8426),(10379,8427),(10380,8428),(10382,8429),(10384,8430),(10386,8431),(10391,8432),(10396,8433),(10402,8435),(10403,8436),(10411,8438),(10415,8441),(10416,8442),(10417,8443),(10418,8445),(10419,8446),(10423,8447),(10435,8448),(10451,8449),(10464,8450),(10466,8452),(10467,8453),(10471,8454),(10483,8455),(10499,8456),(10512,8457),(10514,8459),(10515,8460),(10527,8461),(10543,8462),(10556,8463),(10558,8465),(10559,8466),(10567,8467),(10568,8468),(10572,8469),(10577,8470),(10578,8471),(10581,8473),(10583,8476),(10584,8477),(10592,8478),(10596,8479),(10598,8481),(10599,8482),(10607,8483),(10619,8484),(10631,8485),(10648,8486),(10650,8488),(10651,8489),(10659,8490),(10671,8491),(10688,8492),(10690,8494),(10691,8495),(10708,8496),(10710,8498),(10711,8499),(10723,8500),(10740,8501),(10743,8504),(10755,8505),(10772,8506),(10774,8508),(10775,8512),(10776,8513),(10777,8514),(10778,8515),(10779,8516),(10780,8517),(10781,8518),(10783,8519),(10785,8520),(10786,8522),(10787,8523),(10790,8524),(10791,8526),(10792,8527),(10793,8528),(10794,8529),(10795,8530),(10796,8531),(10797,8532),(10805,8533),(10806,8534),(10807,8535),(10808,8536),(10810,8537),(10811,8538),(10812,8539),(10813,8540),(10814,8541),(10815,8542),(10818,8543),(10819,8544),(10820,8545),(10821,8546),(10823,8547),(10825,8548),(10827,8549),(10830,8551),(10831,8552),(10832,8553),(10833,8554),(10834,8555),(10835,8556),(10836,8557),(10838,8558),(10839,8559),(10841,8561),(10842,8562),(10843,8563),(10844,8564),(10845,8565),(10846,8566),(10847,8567),(10848,8568),(10850,8569),(10852,8572),(10854,8574),(10855,8576),(10856,8577),(10857,8578),(10859,8579),(10862,8580),(10863,8581),(10864,8582),(10865,8583),(10866,8584),(10870,8585),(10871,8586),(10872,8587),(10876,8588),(10877,8589),(10878,8590),(10879,8595),(10880,8598),(10881,8599),(10882,8600),(10884,8603),(10886,8604),(10887,8605),(10888,8606),(10889,8607),(10890,8608),(10891,8609),(10892,8610),(10893,8611),(10894,8612),(10896,8614),(10897,8615),(10898,8617),(10899,8618),(10900,8619),(10901,8620),(10902,8621),(10903,8622),(10904,8624),(10905,8626),(10906,8627),(10907,8628),(10908,8629),(10909,8630),(10911,8632),(10913,8640),(10914,8641),(10915,8642),(10916,8643),(10917,8644),(10918,8645),(10919,8647),(10921,8648),(10922,8649),(10923,8650),(10925,8653),(10926,8654),(10929,8655),(10932,8656),(10935,8657),(10938,8658),(10940,8661),(10941,8662),(10942,8663),(10943,8664),(10945,8665),(10946,8666),(10948,8667),(10950,8669),(10952,8672),(10953,8673),(10954,8674),(10955,8675),(10957,8676),(10958,8677),(10959,8679),(10961,8682),(10962,8683),(10963,8684),(10964,8685),(10966,8686),(10967,8687),(10968,8689),(10970,8692),(10971,8693),(10972,8694),(10973,8695),(10975,8696),(10976,8697),(10978,8698),(10981,8699),(10982,8701),(10984,8705),(10985,8706),(10986,8707),(10987,8708),(10990,8709),(10991,8710),(10992,8711),(10993,8712),(10994,8713),(10995,8714),(10996,8715),(10997,8716),(10999,8718),(11000,8719),(11001,8720),(11002,8721),(11005,8722),(11006,8723),(11007,8725),(11008,8727),(11009,8728),(11010,8729),(11011,8730),(11012,8731),(11013,8732),(11015,8733),(11018,8734),(11019,8735),(11020,8737),(11023,8738),(11025,8740),(11026,8741),(11029,8742),(11030,8743),(11031,8745),(11036,8746),(11037,8748),(11038,8749),(11039,8750),(11042,8754),(11045,8755),(11046,8756),(11047,8757),(11048,8758),(11049,8759),(11050,8760),(11051,8761),(11056,8762),(11057,8763),(11058,8764),(11059,8765),(11065,8766),(11067,8767),(11068,8768),(11069,8769),(11071,8771),(11073,8772),(11074,8773),(11075,8775),(11076,8776),(11077,8777),(11078,8778),(11079,8779),(11080,8780),(11082,8781),(11083,8782),(11085,8784),(11087,8785),(11088,8786),(11089,8787),(11090,8788),(11091,8790),(11094,8791),(11095,8793),(11099,8796),(11100,8797),(11101,8798),(11102,8799),(11103,8800),(11105,8801),(11107,8802),(11109,8806),(11113,8807),(11114,8808),(11115,8809),(11116,8810),(11117,8811),(11118,8812),(11119,8813),(11120,8814),(11121,8815),(11122,8816),(11123,8817),(11128,8818),(11129,8819),(11130,8820),(11131,8821),(11137,8822),(11139,8823),(11140,8824),(11141,8825),(11143,8827),(11145,8828),(11146,8829),(11147,8831),(11148,8832),(11149,8833),(11150,8834),(11151,8835),(11154,8836),(11155,8838),(11156,8839),(11157,8840),(11158,8841),(11159,8842),(11160,8843),(11161,8844),(11165,8845),(11166,8846),(11167,8847),(11169,8849),(11170,8850),(11171,8851),(11172,8852),(11173,8853),(11174,8854),(11175,8855),(11176,8856),(11177,8857),(11178,8858),(11179,8859),(11180,8860),(11182,8861),(11183,8862),(11184,8863),(11186,8864),(11187,8865),(11188,8866),(11189,8867),(11190,8869),(11191,8870),(11192,8871),(11194,8873),(11195,8874),(11196,8875),(11197,8876),(11198,8877),(11199,8878),(11200,8879),(11201,8880),(11202,8881),(11203,8882),(11204,8883),(11205,8884),(11206,8885),(11207,8886),(11208,8887),(11209,8888),(11210,8889),(11211,8890),(11212,8891),(11213,8892),(11214,8893),(11215,8894),(11216,8895),(11217,8896),(11219,8897),(11221,8898),(11224,8899),(11225,8900),(11226,8901),(11230,8902),(11233,8903),(11234,8904),(11235,8905),(11237,8906),(11239,8907),(11240,8909),(11241,8910),(11242,8911),(11243,8912),(11244,8913),(11245,8914),(11246,8915),(11248,8916),(11251,8917),(11252,8918),(11254,8919),(11255,8920),(11256,8921),(11258,8923),(11259,8925),(11260,8927),(11263,8928),(11264,8929),(11265,8930),(11266,8931),(11270,8932),(11273,8933),(11276,8935),(11278,8939),(11280,8940),(11284,8943),(11285,8944),(11286,8945),(11287,8946),(11288,8947),(11289,8948),(11290,8949),(11291,8950),(11293,8951),(11296,8952),(11297,8953),(11298,8954),(11299,8955),(11300,8956),(11301,8957),(11304,8958),(11305,8961),(11306,8962),(11307,8963),(11308,8964),(11309,8965),(11310,8966),(11311,8968),(11312,8969),(11314,8971),(11315,8974),(11316,8975),(11317,8976),(11321,8977),(11322,8978),(11325,8979),(11326,8980),(11327,8981),(11328,8982),(11332,8984),(11334,8985),(11337,8986),(11338,8989),(11339,8990),(11342,8991),(11343,8993),(11344,8994),(11345,8995),(11346,8996),(11347,8997),(11348,8998),(11349,8999),(11350,9000),(11351,9001),(11353,9002),(11355,9003),(11357,9004),(11360,9005),(11361,9006),(11362,9007),(11363,9008),(11364,9009),(11369,9010),(11372,9011),(11373,9012),(11374,9013),(11376,9014),(11379,9015),(11380,9017),(11381,9018),(11382,9019),(11383,9020),(11384,9021),(11385,9022),(11386,9023),(11388,9024),(11391,9025),(11392,9026),(11394,9027),(11395,9028),(11396,9029),(11398,9031),(11399,9033),(11400,9035),(11402,9036),(11405,9037),(11406,9038),(11407,9039),(11408,9040),(11409,9041),(11410,9042),(11415,9043),(11418,9044),(11422,9046),(11424,9050),(11426,9051),(11428,9052),(11431,9053),(11432,9054),(11433,9056),(11434,9057),(11435,9058),(11436,9059),(11437,9060),(11439,9061),(11442,9062),(11443,9063),(11444,9064),(11448,9065),(11449,9066),(11452,9067),(11454,9068),(11457,9069),(11458,9070),(11460,9072),(11461,9073),(11465,9074),(11468,9075),(11469,9076),(11470,9078),(11471,9079),(11472,9080),(11473,9081),(11474,9082),(11476,9083),(11479,9084),(11480,9085),(11481,9086),(11482,9087),(11483,9088),(11484,9089),(11485,9090),(11486,9091),(11487,9092),(11490,9093),(11491,9094),(11495,9096),(11497,9100),(11498,9101),(11499,9102),(11500,9103),(11502,9106),(11505,9107),(11508,9108),(11509,9109),(11510,9111),(11511,9112),(11514,9113),(11515,9115),(11517,9116),(11521,9119),(11523,9120),(11524,9121),(11525,9122),(11526,9123),(11527,9124),(11528,9125),(11529,9126),(11532,9127),(11533,9128),(11536,9129),(11539,9130),(11540,9131),(11542,9133),(11543,9134),(11544,9135),(11545,9136),(11546,9138),(11547,9139),(11548,9140),(11549,9141),(11551,9144),(11552,9145),(11554,9146),(11556,9147),(11557,9148),(11558,9149),(11559,9150),(11560,9151),(11562,9152),(11564,9153),(11566,9154),(11567,9156),(11569,9159),(11570,9160),(11571,9161),(11572,9162),(11573,9163),(11574,9164),(11576,9165),(11578,9166),(11579,9168),(11580,9170),(11582,9171),(11583,9172),(11584,9173),(11585,9174),(11586,9175),(11588,9176),(11590,9177),(11592,9178),(11594,9179),(11595,9181),(11597,9184),(11598,9185),(11599,9186),(11600,9187),(11601,9188),(11602,9189),(11603,9190),(11604,9191),(11605,9192),(11606,9193),(11608,9194),(11609,9195),(11610,9196),(11611,9198),(11612,9199),(11613,9200),(11614,9202),(11615,9203),(11616,9204),(11617,9205),(11619,9206),(11620,9207),(11621,9208),(11623,9211),(11624,9212),(11625,9213),(11626,9215),(11627,9216),(11628,9218),(11630,9221),(11631,9222),(11632,9223),(11633,9224),(11634,9225),(11635,9226),(11636,9227),(11637,9228),(11643,9229),(11649,9230),(11653,9231),(11654,9232),(11655,9233),(11656,9234),(11657,9235),(11658,9237),(11659,9238),(11660,9239),(11661,9241),(11662,9242),(11663,9243),(11664,9244),(11665,9245),(11666,9247),(11667,9248),(11668,9249),(11669,9250),(11670,9251),(11671,9252),(11672,9253),(11675,9254),(11678,9255),(11679,9257),(11681,9259),(11682,9261),(11685,9263),(11686,9265),(11688,9268),(11689,9269),(11691,9270),(11692,9271),(11693,9272),(11694,9273),(11696,9274),(11698,9275),(11700,9279),(11701,9280),(11702,9281),(11703,9282),(11704,9283),(11705,9284),(11707,9285),(11709,9286),(11710,9288),(11711,9290),(11714,9291),(11715,9292),(11718,9293),(11721,9294),(11722,9296),(11723,9297),(11726,9298),(11727,9300),(11728,9301),(11730,9302),(11733,9303),(11735,9304),(11736,9306),(11738,9307),(11741,9310),(11743,9311),(11744,9312),(11745,9313),(11746,9314),(11747,9315),(11748,9316),(11751,9318),(11752,9319),(11753,9320),(11754,9321),(11755,9322),(11757,9323),(11759,9328),(11761,9329),(11762,9330),(11763,9331),(11766,9332),(11769,9333),(11770,9335),(11771,9336),(11772,9337),(11773,9338),(11774,9339),(11775,9340),(11776,9341),(11777,9342),(11778,9343),(11779,9344),(11780,9345),(11782,9346),(11783,9347),(11784,9348),(11785,9349),(11786,9350),(11787,9351),(11788,9352),(11789,9353),(11790,9354),(11791,9355),(11792,9356),(11793,9357),(11794,9358),(11795,9359),(11796,9360),(11797,9361),(11798,9362),(11799,9363),(11800,9364),(11802,9365),(11803,9366),(11804,9367),(11805,9368),(11807,9370),(11808,9371),(11810,9372),(11811,9373),(11812,9374),(11813,9375),(11814,9378),(11815,9381),(11816,9382),(11817,9383),(11818,9384),(11819,9385),(11820,9386),(11821,9387),(11822,9388),(11823,9389),(11824,9390),(11825,9391),(11827,9392),(11828,9393),(11829,9394),(11831,9395),(11832,9396),(11833,9397),(11834,9398),(11835,9399),(11836,9400),(11837,9401),(11838,9402),(11839,9403),(11840,9406),(11841,9407),(11842,9408),(11843,9409),(11844,9410),(11845,9411),(11846,9414),(11847,9415),(11848,9416),(11849,9417),(11850,9418),(11853,9419),(11854,9420),(11855,9421),(11856,9422),(11857,9423),(11860,9425),(11862,9427),(11864,9428),(11865,9429),(11869,9430),(11872,9431),(11873,9432),(11876,9433),(11881,9434),(11882,9436),(11886,9437),(11890,9438),(11894,9439),(11897,9440),(11898,9441),(11901,9442),(11906,9443),(11907,9445),(11911,9446),(11912,9447),(11913,9448),(11914,9449),(11918,9450),(11919,9451),(11920,9452),(11922,9453),(11923,9454),(11924,9455),(11928,9456),(11929,9457),(11930,9458),(11934,9459),(11938,9460),(11943,9461),(11945,9462),(11946,9464),(11950,9465),(11951,9466),(11952,9467),(11954,9468),(11956,9469),(11957,9470),(11959,9471),(11961,9474),(11962,9475),(11964,9476),(11965,9477),(11966,9478),(11967,9479),(11968,9480),(11969,9481),(11970,9482),(11973,9483),(11975,9485),(11978,9486),(11979,9487),(11980,9488),(11983,9489),(11984,9491),(11986,9492),(11987,9493),(11989,9494),(11990,9495),(11991,9496),(11992,9497),(11993,9498),(11994,9499),(11995,9500),(11996,9501),(11997,9502),(11998,9503),(11999,9504),(12000,9506),(12001,9508),(12002,9509),(12003,9510),(12004,9511),(12005,9512),(12006,9513),(12008,9515),(12009,9518),(12010,9519),(12011,9520),(12012,9521),(12013,9522),(12014,9523),(12015,9524),(12016,9525),(12017,9527),(12018,9530),(12019,9531),(12020,9532),(12022,9534),(12023,9535),(12024,9536),(12025,9537),(12028,9538),(12029,9540),(12030,9543),(12031,9544),(12032,9545),(12033,9546),(12034,9547),(12035,9548),(12037,9549),(12039,9550),(12040,9552),(12041,9554),(12042,9555),(12043,9556),(12044,9557),(12045,9558),(12046,9559),(12050,9560),(12051,9561),(12053,9562),(12054,9563),(12055,9564),(12059,9565),(12060,9566),(12061,9567),(12065,9568),(12066,9569),(12067,9570),(12069,9571),(12070,9573),(12071,9574),(12072,9575),(12073,9576),(12074,9577),(12075,9578),(12076,9579),(12077,9580),(12078,9581),(12079,9582),(12080,9583),(12081,9584),(12082,9585),(12085,9586),(12087,9588),(12088,9589),(12090,9590),(12091,9591),(12092,9592),(12093,9593),(12094,9594),(12095,9595),(12096,9596),(12097,9597),(12098,9598),(12099,9599),(12100,9600),(12101,9601),(12102,9602),(12103,9603),(12106,9604),(12109,9606),(12111,9608),(12112,9609),(12114,9610),(12115,9611),(12116,9612),(12117,9613),(12118,9614),(12119,9615),(12120,9616),(12121,9618),(12122,9619),(12123,9620),(12124,9621),(12125,9622),(12126,9623),(12127,9624),(12129,9626),(12130,9627),(12131,9628),(12132,9629),(12133,9630),(12134,9631),(12137,9632),(12140,9634),(12142,9636),(12143,9637),(12145,9638),(12146,9639),(12147,9640),(12148,9641),(12149,9642),(12150,9643),(12151,9644),(12152,9645),(12153,9647),(12154,9648),(12155,9649),(12156,9650),(12157,9653),(12158,9654),(12159,9655),(12160,9656),(12161,9657),(12162,9658),(12163,9659),(12166,9661),(12167,9662),(12169,9663),(12172,9664),(12173,9665),(12174,9666),(12175,9667),(12176,9668),(12177,9670),(12180,9671),(12181,9672),(12184,9673),(12185,9674),(12188,9676),(12189,9677),(12194,9678),(12199,9680),(12201,9683),(12202,9684),(12203,9685),(12204,9687),(12205,9689),(12206,9690),(12207,9693),(12208,9694),(12209,9695),(12210,9696),(12211,9697),(12212,9698),(12213,9699),(12214,9700),(12215,9701),(12216,9702),(12217,9703),(12218,9704),(12219,9705),(12220,9706),(12221,9707),(12222,9708),(12223,9709),(12227,9710),(12228,9711),(12231,9712),(12232,9713),(12234,9714),(12235,9715),(12236,9716),(12237,9717),(12241,9718),(12242,9719),(12244,9720),(12245,9721),(12246,9722),(12247,9723),(12248,9724),(12249,9725),(12250,9726),(12251,9727),(12252,9728),(12253,9729),(12254,9732),(12255,9733),(12256,9734),(12257,9735),(12258,9738),(12259,9739),(12260,9740),(12261,9741),(12262,9742),(12263,9743),(12264,9744),(12265,9745),(12266,9746),(12267,9747),(12268,9748),(12269,9749),(12272,9750),(12274,9751),(12275,9752),(12276,9753),(12277,9754),(12278,9757),(12279,9758),(12280,9759),(12281,9760),(12282,9761),(12283,9762),(12284,9763),(12285,9764),(12286,9765),(12287,9766),(12288,9767),(12289,9768),(12292,9769),(12293,9770),(12294,9772),(12295,9773),(12296,9774),(12297,9775),(12298,9777),(12299,9778),(12300,9779),(12301,9780),(12302,9782),(12303,9783),(12304,9784),(12305,9785),(12306,9786),(12307,9787),(12308,9788),(12309,9789),(12310,9790),(12313,9791),(12315,9792),(12316,9794),(12317,9795),(12318,9797),(12319,9799),(12320,9800),(12321,9801),(12322,9802),(12323,9803),(12324,9804),(12327,9805),(12328,9806),(12329,9807),(12330,9808),(12331,9810),(12332,9812),(12333,9813),(12334,9815),(12338,9816),(12343,9817),(12345,9818),(12346,9820),(12347,9822),(12348,9823),(12349,9824),(12350,9825),(12351,9826),(12352,9827),(12356,9828),(12357,9829),(12358,9830),(12359,9833),(12360,9834),(12363,9835),(12366,9836),(12369,9838),(12370,9841),(12371,9842),(12372,9843),(12376,9844),(12377,9845),(12378,9846),(12382,9848),(12383,9849),(12385,9850),(12386,9851),(12387,9852),(12388,9853),(12389,9854),(12390,9855),(12391,9856),(12392,9857),(12393,9858),(12394,9859),(12395,9860),(12396,9861),(12397,9862),(12398,9863),(12401,9864),(12403,9866),(12404,9867),(12405,9868),(12406,9871),(12407,9872),(12408,9873),(12409,9875),(12410,9876),(12411,9877),(12412,9878),(12413,9879),(12414,9880),(12419,9881),(12421,9882),(12422,9884),(12423,9885),(12425,9887),(12426,9888),(12430,9889),(12432,9890),(12433,9891),(12434,9892),(12435,9893),(12436,9894),(12437,9895),(12438,9896),(12443,9897),(12446,9898),(12447,9900),(12449,9902),(12450,9903),(12451,9904),(12452,9905),(12453,9906),(12454,9907),(12455,9908),(12460,9909),(12461,9910),(12463,9911),(12464,9912),(12465,9914),(12466,9916),(12468,9920),(12469,9921),(12473,9922),(12475,9923),(12476,9924),(12480,9926),(12481,9927),(12482,9928),(12483,9929),(12485,9930),(12486,9931),(12487,9933),(12488,9936),(12489,9937),(12490,9938),(12491,9939),(12492,9940),(12496,9941),(12497,9942),(12500,9943),(12501,9944),(12504,9945),(12507,9946),(12508,9948),(12509,9949),(12510,9951),(12511,9952),(12513,9953),(12514,9954),(12515,9955),(12516,9956),(12519,9957),(12520,9958),(12524,9960),(12525,9962),(12526,9965),(12527,9966),(12528,9967),(12529,9968),(12530,9969),(12531,9970),(12532,9971),(12533,9972),(12534,9975),(12535,9976),(12536,9977),(12537,9978),(12538,9979),(12539,9980),(12541,9981),(12542,9984),(12543,9985),(12544,9986),(12545,9987),(12546,9988),(12547,9989),(12548,9990),(12553,9992),(12555,9994),(12556,9997),(12557,9998),(12559,10002),(12560,10003),(12561,10004),(12562,10005),(12563,10006),(12564,10007),(12565,10008),(12566,10009),(12568,10010),(12569,10012),(12570,10013),(12571,10014),(12572,10015),(12573,10016),(12575,10018),(12576,10020),(12577,10022),(12578,10024),(12581,10027),(12585,10028),(12586,10029),(12589,10030),(12590,10031),(12591,10032),(12592,10034),(12593,10035),(12594,10036),(12595,10037),(12596,10038),(12598,10039),(12600,10040),(12602,10041),(12603,10043),(12604,10044),(12605,10045),(12606,10046),(12607,10047),(12608,10048),(12609,10049),(12610,10051),(12611,10052),(12613,10054),(12614,10055),(12615,10056),(12616,10057),(12617,10058),(12618,10060),(12619,10061),(12620,10062),(12621,10063),(12626,10064),(12627,10065),(12628,10066),(12629,10067),(12635,10068),(12637,10069),(12638,10070),(12639,10071),(12641,10073),(12643,10074),(12644,10075),(12645,10078),(12646,10079),(12647,10080),(12648,10081),(12649,10082),(12650,10083),(12651,10084),(12652,10085),(12653,10086),(12654,10087),(12655,10088),(12656,10089),(12657,10090),(12658,10091),(12659,10092),(12660,10093),(12661,10094),(12662,10095),(12663,10096),(12664,10098),(12669,10099),(12670,10100),(12671,10101),(12672,10102),(12678,10103),(12681,10104),(12682,10105),(12683,10106),(12684,10107),(12685,10109),(12686,10110),(12687,10111),(12688,10112),(12689,10113),(12690,10114),(12692,10115),(12693,10116),(12695,10118),(12697,10119),(12698,10120),(12699,10121),(12700,10122),(12701,10123),(12702,10124),(12703,10125),(12704,10126),(12705,10127),(12706,10129),(12707,10130),(12708,10131),(12709,10132),(12710,10133),(12711,10135),(12712,10136),(12713,10137),(12714,10138),(12715,10139),(12716,10140),(12717,10142),(12720,10143),(12721,10146),(12722,10149),(12723,10150),(12724,10151),(12725,10152),(12726,10153),(12727,10154),(12728,10155),(12729,10156),(12730,10157),(12735,10158),(12736,10159),(12737,10160),(12738,10161),(12744,10162),(12746,10163),(12747,10164),(12748,10165),(12750,10167),(12752,10168),(12753,10169),(12754,10171),(12755,10172),(12756,10173),(12757,10174),(12758,10175),(12759,10176),(12761,10177),(12762,10178),(12764,10180),(12766,10181),(12767,10182),(12768,10183),(12769,10184),(12770,10185),(12771,10186),(12772,10187),(12773,10188),(12774,10190),(12775,10191),(12776,10192),(12777,10193),(12778,10194),(12779,10195),(12780,10196),(12781,10197),(12782,10198),(12783,10200),(12784,10202),(12787,10203),(12788,10205),(12789,10209),(12790,10210),(12791,10211),(12792,10212),(12793,10213),(12794,10214),(12795,10215),(12796,10216),(12797,10217),(12798,10218),(12799,10219),(12800,10220),(12801,10221),(12802,10222),(12805,10223),(12807,10225),(12808,10227),(12809,10228),(12810,10229),(12811,10230),(12812,10231),(12813,10232),(12815,10233),(12816,10234),(12817,10235),(12822,10236),(12824,10237),(12825,10238),(12826,10239),(12827,10240),(12828,10241),(12829,10242),(12830,10243),(12831,10244),(12832,10245),(12835,10246),(12838,10247),(12843,10249),(12845,10252),(12848,10253),(12849,10254),(12850,10255),(12853,10256),(12854,10257),(12855,10258),(12857,10259),(12858,10261),(12860,10262),(12861,10263),(12862,10264),(12863,10265),(12864,10266),(12865,10267),(12866,10268),(12867,10269),(12868,10270),(12869,10271),(12870,10272),(12871,10273),(12872,10274),(12873,10275),(12874,10276),(12875,10277),(12876,10279),(12877,10280),(12880,10281),(12884,10282),(12886,10283),(12889,10284),(12890,10285),(12891,10286),(12892,10287),(12893,10288),(12894,10289),(12895,10290),(12899,10291),(12900,10292),(12908,10294),(12910,10298),(12913,10299),(12914,10301),(12915,10302),(12916,10305),(12917,10306),(12918,10307),(12919,10308),(12920,10309),(12922,10310),(12924,10311),(12925,10312),(12926,10313),(12927,10314),(12928,10315),(12929,10316),(12930,10317),(12933,10318),(12936,10319),(12937,10320),(12938,10321),(12939,10322),(12942,10323),(12945,10325),(12946,10326),(12947,10327),(12948,10328),(12951,10329),(12952,10331),(12953,10333),(12954,10334),(12955,10335),(12957,10336),(12958,10338),(12959,10339),(12960,10340),(12961,10342),(12962,10343),(12963,10344),(12964,10345),(12969,10346),(12970,10347),(12971,10348),(12973,10349),(12974,10351),(12975,10352),(12976,10353),(12977,10354),(12978,10355),(12979,10356),(12980,10357),(12981,10358),(12982,10359),(12983,10360),(12984,10361),(12985,10362),(12986,10364),(12987,10365),(12988,10366),(12989,10367),(12990,10368),(12991,10369),(12992,10370),(12993,10371),(12994,10373),(12995,10374),(12996,10375),(12997,10376),(12998,10377),(12999,10378),(13000,10379),(13001,10380),(13002,10381),(13003,10382),(13004,10384),(13005,10385),(13006,10386),(13007,10387),(13008,10388),(13009,10389),(13010,10390),(13011,10392),(13012,10393),(13013,10394),(13014,10395),(13015,10396),(13016,10399),(13017,10400),(13018,10401),(13019,10402),(13021,10404),(13025,10406),(13026,10407),(13027,10408),(13028,10409),(13029,10410),(13030,10411),(13031,10412),(13032,10413),(13034,10414),(13035,10415),(13036,10416),(13037,10417),(13038,10418),(13039,10419),(13040,10421),(13042,10422),(13043,10423),(13044,10424),(13045,10425),(13046,10426),(13049,10427),(13052,10428),(13053,10430),(13054,10431),(13055,10432),(13056,10433),(13057,10434),(13058,10435),(13059,10436),(13060,10437),(13061,10438),(13062,10439),(13063,10440),(13064,10441),(13065,10442),(13066,10443),(13067,10444),(13068,10445),(13069,10446),(13070,10447),(13071,10448),(13072,10449),(13073,10450),(13074,10451),(13075,10452),(13076,10453),(13078,10455),(13079,10456),(13080,10457),(13081,10458),(13082,10459),(13083,10460),(13084,10461),(13085,10462),(13086,10464),(13087,10466),(13088,10468),(13089,10469),(13090,10470),(13091,10471),(13092,10472),(13093,10473),(13094,10474),(13095,10475),(13099,10476),(13100,10477),(13101,10478),(13105,10479),(13107,10481),(13108,10484),(13109,10485),(13110,10486),(13111,10487),(13112,10488),(13113,10489),(13117,10490),(13118,10491),(13119,10492),(13120,10493),(13121,10494),(13122,10495),(13123,10497),(13124,10498),(13125,10499),(13128,10500),(13131,10502),(13132,10503),(13133,10504),(13134,10505),(13136,10506),(13137,10507),(13140,10508),(13141,10510),(13142,10511),(13143,10512),(13144,10513),(13145,10514),(13148,10515),(13149,10516),(13150,10518),(13152,10519),(13154,10522),(13155,10523),(13156,10524),(13157,10525),(13158,10526),(13159,10527),(13160,10528),(13165,10529),(13166,10530),(13167,10531),(13173,10532),(13175,10533),(13176,10534),(13177,10535),(13179,10537),(13181,10538),(13182,10539),(13183,10542),(13184,10543),(13185,10544),(13186,10545),(13187,10546),(13188,10547),(13189,10548),(13190,10549),(13193,10550),(13196,10551),(13201,10553),(13202,10555),(13205,10556),(13206,10558),(13207,10559),(13208,10560),(13209,10561),(13210,10562),(13211,10563),(13212,10564),(13216,10565),(13217,10566),(13218,10567),(13220,10569),(13221,10570),(13222,10571),(13223,10572),(13224,10573),(13225,10574),(13226,10575),(13227,10576),(13228,10577),(13229,10578),(13230,10579),(13231,10580),(13233,10581),(13234,10582),(13235,10583),(13237,10584),(13238,10585),(13239,10586),(13240,10587),(13241,10589),(13242,10590),(13243,10591),(13245,10593),(13246,10594),(13247,10595),(13250,10596),(13254,10597),(13256,10598),(13257,10599),(13258,10600),(13259,10601),(13260,10602),(13261,10603),(13262,10604),(13263,10605),(13264,10606),(13265,10607),(13266,10608),(13268,10609),(13271,10610),(13272,10611),(13274,10612),(13275,10613),(13277,10615),(13278,10618),(13279,10619),(13280,10620),(13281,10621),(13283,10622),(13285,10624),(13286,10625),(13287,10626),(13288,10627),(13291,10628),(13292,10631),(13294,10632),(13295,10633),(13296,10634),(13297,10635),(13298,10636),(13299,10637),(13300,10638),(13301,10639),(13302,10640),(13305,10641),(13306,10642),(13307,10643),(13308,10644),(13309,10645),(13310,10646),(13311,10647),(13312,10648),(13313,10649),(13314,10650),(13315,10651),(13316,10652),(13318,10654),(13319,10655),(13320,10656),(13321,10657),(13322,10658),(13323,10659),(13324,10660),(13325,10661),(13326,10662),(13327,10663),(13328,10664),(13329,10665),(13330,10666),(13331,10667),(13332,10668),(13333,10670),(13334,10671),(13337,10672),(13338,10673),(13339,10674),(13340,10675),(13341,10676),(13342,10677),(13343,10678),(13344,10679),(13345,10680),(13346,10681),(13347,10682),(13348,10683),(13349,10684),(13350,10685),(13351,10686),(13352,10687),(13353,10688),(13357,10689),(13358,10690),(13359,10691),(13360,10692),(13364,10693),(13367,10694),(13368,10695),(13369,10696),(13371,10697),(13374,10698),(13375,10700),(13376,10701),(13377,10702),(13378,10703),(13379,10704),(13383,10705),(13386,10706),(13390,10708),(13391,10711),(13392,10712),(13393,10713),(13397,10714),(13398,10715),(13399,10716),(13400,10717),(13401,10718),(13403,10720),(13404,10721),(13405,10723),(13408,10725),(13409,10726),(13410,10727),(13412,10728),(13415,10729),(13416,10730),(13417,10731),(13419,10733),(13420,10734),(13421,10736),(13422,10740),(13425,10741),(13426,10743),(13427,10746),(13428,10747),(13429,10748),(13430,10749),(13433,10750),(13434,10751),(13436,10752),(13440,10758),(13441,10759),(13443,10760),(13445,10761),(13446,10762),(13449,10763),(13450,10765),(13451,10766),(13452,10767),(13456,10768),(13457,10777),(13458,10778),(13459,10779),(13464,10780),(13465,10784),(13466,10786),(13468,10789),(13470,10790),(13471,10791),(13472,10792),(13473,10793),(13474,10794),(13476,10795),(13477,10797),(13478,10798),(13479,10799),(13481,10800),(13483,10801),(13484,10803),(13485,10804),(13487,10805),(13488,10806),(13491,10807),(13492,10809),(13494,10810),(13495,10812),(13496,10813),(13497,10814),(13499,10815),(13500,10816),(13503,10817),(13505,10818),(13506,10820),(13507,10821),(13508,10822),(13509,10823),(13511,10824),(13512,10826),(13514,10827),(13515,10828),(13516,10829),(13518,10830),(13520,10832),(13521,10833),(13523,10834),(13525,10835),(13527,10837),(13528,10838),(13529,10839),(13532,10841),(13533,10843),(13535,10847),(13536,10848),(13538,10849),(13539,10850),(13540,10851),(13541,10852),(13542,10853),(13543,10854),(13544,10855),(13545,10856),(13546,10857),(13547,10858),(13548,10859),(13549,10860),(13551,10862),(13553,10865),(13554,10867),(13555,10868),(13556,10869),(13557,10870),(13558,10871),(13559,10872),(13560,10873),(13561,10874),(13562,10875),(13563,10876),(13564,10877),(13565,10878),(13566,10879),(13567,10880),(13568,10881),(13569,10882),(13570,10883),(13571,10884),(13572,10885),(13573,10886),(13574,10887),(13576,10889),(13577,10890),(13578,10891),(13579,10892),(13580,10893),(13581,10894),(13582,10895),(13583,10896),(13584,10897),(13585,10898),(13586,10899),(13587,10900),(13588,10901),(13589,10902),(13590,10903),(13591,10904),(13592,10906),(13593,10907),(13594,10908),(13595,10909),(13596,10910),(13597,10911),(13598,10912),(13599,10913),(13600,10914),(13601,10915),(13602,10916),(13603,10917),(13604,10918),(13605,10919),(13606,10920),(13607,10921),(13608,10922),(13609,10923),(13610,10924),(13611,10925),(13612,10926),(13613,10927),(13614,10928),(13615,10929),(13616,10930),(13617,10931),(13618,10932),(13619,10933),(13620,10934),(13621,10935),(13622,10936),(13623,10937),(13624,10938),(13625,10939),(13626,10940),(13627,10941),(13628,10942),(13629,10943),(13630,10944),(13631,10945),(13632,10946),(13633,10947),(13634,10948),(13635,10949),(13636,10950),(13637,10951),(13638,10952),(13639,10953),(13640,10954),(13641,10955),(13642,10956),(13643,10957),(13644,10958),(13645,10959),(13646,10960),(13647,10961),(13648,10962),(13649,10963),(13650,10964),(13651,10965),(13652,10966),(13653,10967),(13654,10968),(13655,10969),(13656,10970),(13657,10971),(13658,10972),(13659,10973),(13660,10974),(13661,10975),(13662,10976),(13663,10977),(13664,10978),(13665,10979),(13666,10980),(13667,10981),(13668,10982),(13669,10983),(13670,10984),(13671,10985),(13672,10986),(13673,10987),(13674,10988),(13675,10989),(13676,10990),(13677,10991),(13678,10992),(13679,10993),(13680,10994),(13681,10995),(13682,10996),(13683,10997),(13684,10998),(13685,10999),(13686,11000),(13687,11001),(13688,11002),(13689,11003),(13690,11004),(13691,11005),(13692,11006),(13693,11007),(13694,11008),(13695,11009),(13696,11010),(13697,11011),(13698,11012),(13699,11013),(13700,11014),(13701,11015),(13702,11016),(13703,11017),(13704,11018),(13705,11019),(13706,11020),(13707,11021),(13708,11022),(13709,11023),(13710,11024),(13711,11025),(13712,11026),(13713,11027),(13714,11028),(13715,11029),(13716,11030),(13717,11031),(13718,11032),(13719,11033),(13720,11034),(13721,11035),(13722,11036),(13723,11037),(13724,11038),(13725,11039),(13726,11040),(13727,11041),(13728,11042),(13730,11045),(13731,11046),(13732,11047),(13733,11048),(13734,11049),(13735,11050),(13736,11051),(13737,11052),(13738,11053),(13739,11054),(13740,11055),(13741,11056),(13742,11057),(13743,11058),(13744,11059),(13745,11060),(13746,11061),(13747,11062),(13748,11063),(13749,11064),(13750,11065),(13751,11066),(13752,11067),(13753,11068),(13754,11069),(13755,11070),(13756,11071),(13757,11072),(13758,11073),(13759,11074),(13760,11075),(13761,11077),(13762,11078),(13763,11079),(13764,11080),(13765,11081),(13766,11082),(13767,11083),(13768,11084),(13769,11085),(13770,11086),(13771,11087),(13772,11088),(13773,11089),(13774,11090),(13775,11091),(13776,11092),(13777,11093),(13778,11094),(13779,11095),(13780,11096),(13781,11097),(13782,11099),(13783,11100),(13784,11101),(13785,11102),(13786,11103),(13787,11104),(13788,11105),(13789,11106),(13790,11107),(13791,11109),(13792,11110),(13793,11111),(13794,11112),(13795,11113),(13796,11114),(13797,11115),(13798,11116),(13799,11117),(13800,11118),(13801,11120),(13802,11121),(13803,11122),(13804,11123),(13805,11124),(13806,11125),(13807,11126),(13808,11127),(13809,11128),(13810,11129),(13811,11130),(13812,11131),(13813,11132),(13814,11133),(13815,11134),(13816,11135),(13817,11136),(13818,11137),(13819,11138),(13820,11139),(13821,11140),(13822,11141),(13823,11142),(13824,11143),(13825,11144),(13826,11145),(13827,11146),(13828,11147),(13829,11148),(13830,11149),(13831,11150),(13832,11151),(13833,11152),(13834,11153),(13835,11154),(13836,11155),(13837,11156),(13838,11157),(13839,11158),(13840,11159),(13841,11160),(13842,11161),(13843,11162),(13844,11163),(13845,11164),(13846,11165),(13847,11166),(13848,11167),(13849,11168),(13850,11169),(13851,11170),(13852,11171),(13853,11172),(13854,11173),(13855,11174),(13856,11175),(13857,11176),(13858,11177),(13859,11178),(13860,11179),(13861,11180),(13862,11181),(13863,11182),(13864,11183),(13865,11184),(13866,11185),(13867,11186),(13868,11187),(13869,11188),(13870,11189),(13871,11190),(13872,11191),(13873,11192),(13874,11193),(13875,11194),(13876,11195),(13877,11196),(13878,11197),(13879,11198),(13880,11199),(13881,11201),(13882,11202),(13883,11203),(13884,11204),(13885,11205),(13886,11206),(13887,11207),(13888,11208),(13889,11209),(13890,11210),(13891,11211),(13892,11212),(13893,11213),(13894,11215),(13895,11216),(13896,11218),(13897,11219),(13898,11220),(13899,11221),(13900,11223),(13901,11224),(13902,11225),(13903,11226),(13904,11228),(13905,11229),(13906,11231),(13907,11232),(13908,11234),(13909,11235),(13910,11236),(13911,11237),(13912,11238),(13913,11239),(13914,11240),(13915,11241),(13916,11242),(13917,11243),(13918,11244),(13919,11245),(13920,11246),(13921,11247),(13922,11248),(13923,11249),(13924,11251),(13925,11252),(13926,11253),(13927,11254),(13928,11255),(13929,11256),(13930,11257),(13931,11258),(13932,11259),(13933,11260),(13934,11261),(13935,11262),(13936,11263),(13937,11264),(13938,11265),(13939,11266),(13940,11267),(13941,11269),(13942,11270),(13943,11271),(13944,11272),(13945,11273),(13946,11274),(13947,11275),(13948,11276),(13949,11277),(13950,11278),(13951,11280),(13952,11281),(13953,11282),(13954,11283),(13955,11284),(13956,11285),(13957,11286),(13958,11287),(13959,11289),(13960,11290),(13961,11291),(13962,11292),(13963,11293),(13965,11295),(13966,11296),(13967,11297),(13968,11298),(13969,11299),(13970,11301),(13971,11302),(13972,11303),(13973,11304),(13974,11305),(13975,11306),(13976,11308),(13977,11309),(13978,11310),(13979,11311),(13980,11312),(13981,11313),(13982,11314),(13983,11315),(13984,11316),(13985,11317),(13986,11318),(13987,11319),(13988,11320),(13989,11321),(13990,11322),(13991,11323),(13992,11324),(13993,11325),(13994,11326),(13995,11327),(13996,11328),(13997,11329),(13998,11330),(13999,11331),(14000,11332),(14001,11333),(14002,11334),(14003,11335),(14004,11336),(14005,11337),(14006,11338),(14007,11339),(14008,11340),(14009,11341),(14010,11342),(14011,11343),(14012,11344),(14013,11345),(14014,11346),(14015,11347),(14016,11348),(14017,11349),(14018,11350),(14019,11351),(14020,11352),(14021,11353),(14022,11354),(14023,11355),(14024,11356),(14025,11357),(14026,11358),(14027,11359),(14028,11360),(14029,11361),(14030,11362),(14031,11363),(14032,11364),(14033,11365),(14034,11367),(14035,11368),(14036,11369),(14037,11370),(14038,11371),(14039,11372),(14040,11373),(14041,11374),(14042,11376),(14043,11377),(14044,11378),(14045,11379),(14046,11380),(14047,11381),(14048,11382),(14049,11383),(14050,11384),(14051,11385),(14052,11386),(14053,11387),(14054,11388),(14055,11390),(14056,11391),(14057,11394),(14058,11395),(14059,11396),(14060,11397),(14061,11398),(14062,11399),(14063,11400),(14064,11401),(14065,11402),(14066,11403),(14067,11404),(14068,11405),(14069,11406),(14070,11408),(14071,11409),(14072,11410),(14073,11412),(14074,11413),(14075,11414),(14077,11416),(14078,11418),(14079,11419),(14080,11420),(14081,11421),(14082,11422),(14083,11423),(14084,11424),(14085,11425),(14086,11426),(14087,11427),(14088,11428),(14089,11429),(14090,11431),(14091,11432),(14092,11433),(14093,11434),(14094,11435),(14095,11436),(14096,11437),(14097,11438),(14098,11439),(14099,11440),(14100,11442),(14101,11443),(14102,11445),(14103,11446),(14104,11448),(14105,11449),(14106,11451),(14107,11452),(14108,11453),(14109,11454),(14110,11456),(14111,11457),(14112,11458),(14113,11459),(14114,11460),(14115,11461),(14116,11462),(14117,11463),(14118,11464),(14119,11466),(14120,11467),(14121,11468),(14122,11469),(14123,11471),(14124,11472),(14125,11473),(14126,11474),(14127,11475),(14128,11477),(14129,11478),(14130,11479),(14131,11480),(14132,11481),(14133,11482),(14134,11483),(14135,11484),(14136,11485),(14137,11487),(14138,11488),(14139,11489),(14140,11490),(14141,11492),(14142,11493),(14143,11494),(14144,11495),(14145,11497),(14146,11498),(14147,11499),(14148,11500),(14149,11502),(14150,11503),(14151,11504),(14152,11505),(14153,11506),(14154,11508),(14155,11509),(14156,11510),(14157,11511),(14158,11512),(14159,11514),(14160,11515),(14161,11517),(14162,11518),(14163,11520),(14164,11521),(14165,11522),(14166,11523),(14167,11524),(14168,11525),(14169,11526),(14170,11527),(14171,11528),(14172,11529),(14173,11530),(14174,11531),(14175,11532),(14176,11533),(14177,11534),(14178,11535),(14179,11537),(14180,11538),(14181,11539),(14182,11540),(14183,11541),(14184,11542),(14185,11544),(14186,11545),(14187,11546),(14188,11547),(14189,11548),(14190,11549),(14191,11551),(14192,11552),(14193,11553),(14194,11554),(14195,11555),(14196,11557),(14197,11558),(14198,11559),(14199,11560),(14200,11561),(14201,11562),(14202,11563),(14203,11564),(14204,11565),(14205,11566),(14206,11567),(14207,11568),(14208,11569),(14209,11570),(14210,11572),(14211,11573),(14212,11574),(14213,11575),(14214,11576),(14215,11577),(14216,11578),(14217,11580),(14218,11581),(14219,11582),(14220,11583),(14221,11584),(14223,11586),(14224,11588),(14225,11590),(14226,11591),(14227,11592),(14228,11593),(14229,11594),(14230,11595),(14231,11596),(14232,11597),(14233,11598),(14234,11599),(14235,11600),(14236,11601),(14237,11603),(14238,11604),(14239,11605),(14240,11606),(14241,11607),(14242,11609),(14243,11610),(14244,11611),(14245,11612),(14246,11613),(14247,11614),(14248,11615),(14249,11616),(14250,11617),(14251,11618),(14252,11620),(14253,11621),(14254,11622),(14255,11624),(14256,11625),(14257,11626),(14258,11628),(14259,11629),(14260,11630),(14261,11632),(14262,11633),(14263,11634),(14264,11635),(14265,11636),(14266,11637),(14267,11638),(14268,11639),(14269,11640),(14270,11641),(14271,11642),(14272,11643),(14273,11644),(14274,11645),(14275,11646),(14276,11647),(14277,11649),(14278,11650),(14279,11651),(14280,11652),(14281,11653),(14282,11654),(14283,11656),(14284,11657),(14285,11658),(14286,11659),(14287,11660),(14288,11661),(14289,11662),(14290,11663),(14291,11664),(14292,11665),(14293,11666),(14294,11667),(14295,11668),(14296,11669),(14297,11670),(14298,11671),(14299,11672),(14300,11673),(14301,11674),(14302,11675),(14303,11676),(14304,11677),(14305,11678),(14306,11679),(14307,11680),(14308,11681),(14309,11682),(14310,11683),(14311,11684),(14312,11685),(14313,11686),(14314,11687),(14315,11688),(14316,11689),(14317,11690),(14318,11691),(14319,11692),(14320,11693),(14321,11694),(14322,11695),(14323,11696),(14324,11697),(14325,11698),(14326,11699),(14327,11700),(14328,11701),(14329,11702),(14330,11703),(14331,11704),(14332,11705),(14333,11706),(14334,11707),(14335,11708),(14336,11709),(14337,11710),(14338,11711),(14339,11712),(14340,11713),(14341,11714),(14342,11715),(14343,11716),(14344,11717),(14345,11718),(14346,11719),(14347,11720),(14348,11721),(14349,11722),(14350,11723),(14351,11724),(14352,11725),(14353,11726),(14354,11727),(14355,11728),(14356,11729),(14357,11731),(14358,11732),(14359,11733),(14360,11734),(14361,11735),(14362,11736),(14363,11738),(14364,11739),(14365,11740),(14366,11741),(14367,11742),(14368,11743),(14369,11744),(14370,11745),(14371,11746),(14372,11747),(14373,11749),(14374,11750),(14375,11751),(14376,11752),(14377,11753),(14378,11755),(14379,11757),(14380,11758),(14381,11759),(14382,11760),(14383,11761),(14384,11762),(14385,11764),(14386,11765),(14387,11766),(14388,11767),(14389,11768),(14390,11769),(14391,11770),(14392,11771),(14393,11772),(14394,11773),(14395,11774),(14396,11775),(14397,11776),(14398,11777),(14399,11778),(14400,11779),(14401,11780),(14402,11781),(14403,11782),(14404,11783),(14405,11784),(14406,11785),(14407,11786),(14408,11787),(14409,11788),(14410,11789),(14411,11790),(14412,11791),(14413,11792),(14414,11793),(14415,11794),(14416,11795),(14417,11796),(14418,11797),(14419,11798),(14420,11799),(14421,11800),(14422,11801),(14423,11802),(14424,11803),(14425,11804),(14426,11805),(14427,11806),(14428,11807),(14429,11808),(14430,11809),(14431,11810),(14432,11811),(14433,11812),(14434,11813),(14435,11814),(14436,11815),(14437,11816),(14438,11817),(14439,11818),(14441,11820),(14443,11823),(14444,11824),(14446,11831),(14448,11832),(14450,11833),(14451,11834),(14452,11835),(14455,11836),(14456,11837),(14457,11838),(14458,11839),(14459,11840),(14462,11842),(14463,11844),(14465,11847),(14466,11848),(14468,11849),(14470,11850),(14472,11853),(14473,11854),(14474,11855),(14476,11856),(14477,11857),(14478,11858),(14479,11859),(14482,11860),(14483,11861),(14484,11862),(14486,11863),(14488,11864),(14489,11865),(14490,11866),(14491,11867),(14494,11868),(14495,11870),(14497,11873),(14498,11875),(14500,11878),(14501,11879),(14502,11880),(14503,11881),(14504,11882),(14507,11883),(14508,11884),(14510,11888),(14512,11889),(14513,11890),(14516,11891),(14517,11892),(14518,11893),(14519,11894),(14522,11896),(14524,11898),(14525,11900),(14526,11901),(14527,11902),(14528,11903),(14529,11904),(14530,11905),(14531,11906),(14532,11907),(14533,11908),(14534,11909),(14535,11911),(14536,11914),(14540,11917),(14541,11918),(14542,11919),(14543,11920),(14544,11921),(14545,11922),(14546,11923),(14547,11924),(14548,11925),(14549,11926),(14550,11927),(14551,11928),(14552,11929),(14553,11930),(14554,11931),(14555,11932),(14556,11933),(14557,11934),(14558,11935),(14559,11936),(14560,11937),(14561,11938),(14562,11939),(14563,11940),(14564,11941),(14565,11942),(14566,11943),(14567,11944),(14568,11945),(14569,11946),(14570,11947),(14571,11948),(14572,11949),(14573,11950),(14574,11951),(14575,11952),(14576,11953),(14577,11954),(14578,11955),(14579,11956),(14580,11957),(14581,11958),(14582,11959),(14583,11960),(14584,11961),(14585,11962),(14586,11963),(14587,11964),(14588,11965),(14589,11966),(14590,11967),(14591,11968),(14592,11969),(14593,11971),(14594,11972),(14595,11973),(14596,11974),(14597,11975),(14601,11976),(14603,11977),(14605,11978),(14607,11980),(14608,11981),(14611,11982),(14612,11983),(14613,11984),(14614,11985),(14615,11986),(14616,11987),(14617,11988),(14618,11989),(14619,11990),(14620,11991),(14621,11992),(14622,11993),(14623,11994),(14624,11995),(14625,11996),(14626,11997),(14627,11998),(14628,11999),(14629,12000),(14630,12001),(14631,12002),(14632,12003),(14633,12004),(14634,12005),(14635,12006),(14636,12007),(14637,12008),(14638,12009),(14639,12010),(14640,12012),(14642,12013),(14644,12014),(14646,12015),(14648,12016),(14650,12017),(14652,12018),(14654,12019),(14656,12020),(14658,12021),(14660,12022),(14662,12023),(14664,12024),(14666,12025),(14668,12026),(14670,12027),(14672,12028),(14674,12029),(14676,12030),(14678,12031),(14680,12032),(14682,12033),(14684,12034),(14686,12035),(14688,12036),(14690,12037),(14692,12038),(14694,12039),(14696,12040),(14697,12041),(14698,12043),(14699,12044),(14700,12045),(14702,12046),(14703,12048),(14705,12049),(14707,12050),(14709,12051),(14711,12052),(14713,12053),(14715,12054),(14716,12055),(14717,12057),(14719,12058),(14721,12059),(14723,12060),(14724,12061),(14725,12063),(14727,12066),(14729,12067),(14730,12068),(14731,12069),(14732,12070),(14733,12071),(14734,12072),(14735,12073),(14736,12074),(14737,12075),(14738,12076),(14739,12077),(14740,12078),(14741,12079),(14742,12081),(14743,12082),(14744,12083),(14745,12084),(14746,12085),(14747,12086),(14749,12087),(14750,12088),(14751,12089),(14752,12090),(14753,12091),(14754,12092),(14755,12093),(14756,12094),(14758,12095),(14759,12097),(14760,12098),(14761,12101),(14762,12102),(14763,12103),(14764,12104),(14765,12105),(14766,12106),(14767,12107),(14768,12108),(14769,12109),(14770,12110),(14771,12111),(14772,12112),(14773,12113),(14774,12114),(14775,12115),(14776,12116),(14777,12117),(14778,12118),(14779,12119),(14780,12120),(14781,12121),(14782,12122),(14783,12123),(14784,12124),(14785,12125),(14786,12126),(14787,12127),(14788,12128),(14789,12129),(14790,12130),(14791,12131),(14792,12132),(14794,12133),(14795,12134),(14796,12135),(14797,12136),(14798,12137),(14799,12138),(14800,12139),(14801,12140),(14807,12141),(14809,12142),(14810,12143),(14811,12144),(14812,12145),(14813,12146),(14814,12147),(14816,12148),(14820,12149),(14823,12150),(14827,12151),(14828,12152),(14832,12153),(14833,12155),(14834,12156),(14835,12157),(14837,12158),(14839,12159),(14842,12160),(14843,12161),(14844,12164),(14845,12165),(14846,12166),(14847,12167),(14848,12168),(14849,12169),(14850,12170),(14851,12171),(14852,12172),(14853,12173),(14854,12174),(14855,12175),(14857,12176),(14858,12177),(14859,12178),(14860,12179),(14861,12180),(14862,12181),(14863,12182),(14864,12183),(14865,12184),(14866,12185),(14867,12186),(14868,12187),(14869,12188),(14870,12189),(14871,12190),(14872,12191),(14873,12192),(14874,12193),(14875,12194),(14876,12195),(14877,12196),(14878,12197),(14879,12198),(14880,12199),(14882,12200),(14883,12201),(14885,12202),(14886,12203),(14887,12204),(14888,12205),(14889,12206),(14890,12207),(14891,12208),(14892,12209),(14893,12210),(14894,12211),(14895,12212),(14896,12213),(14897,12214),(14900,12215),(14901,12216),(14903,12217),(14904,12218),(14905,12219),(14906,12220),(14907,12221),(14908,12222),(14909,12223),(14910,12224),(14911,12225),(14912,12226),(14913,12227),(14914,12228),(14915,12229),(14916,12230),(14917,12231),(14918,12232),(14919,12233),(14920,12234),(14921,12235),(14922,12236),(14923,12237),(14924,12238),(14925,12239),(14926,12240),(14927,12241),(14928,12242),(14929,12243),(14930,12244),(14931,12245),(14932,12246),(14933,12247),(14934,12248),(14935,12249),(14936,12250),(14937,12251),(14938,12252),(14939,12253),(14940,12254),(14941,12255),(14942,12256),(14943,12257),(14944,12258),(14945,12259),(14946,12260),(14947,12261),(14948,12262),(14949,12263),(14950,12264),(14951,12265),(14952,12266),(14953,12267),(14954,12268),(14955,12269),(14956,12270),(14957,12271),(14958,12272),(14959,12273),(14960,12274),(14961,12275),(14962,12276),(14963,12277),(14964,12278),(14965,12279),(14966,12280),(14967,12281),(14968,12282),(14969,12283),(14970,12284),(14971,12285),(14972,12286),(14973,12287),(14974,12288),(14975,12289),(14976,12290),(14977,12291),(14978,12292),(14979,12293),(14980,12294),(14981,12295),(14982,12296),(14983,12297),(14984,12298),(14985,12299),(14986,12300),(14987,12301),(14988,12302),(14989,12303),(14990,12304),(14991,12305),(14992,12306),(14993,12307),(14994,12308),(14995,12309),(14996,12310),(14997,12311),(14998,12312),(14999,12313),(15000,12314),(15001,12315),(15002,12316),(15003,12317),(15004,12318),(15005,12321),(15006,12322),(15007,12323),(15008,12324),(15009,12325),(15010,12326),(15011,12327),(15012,12329),(15013,12330),(15014,12331),(15015,12332),(15016,12333),(15017,12334),(15018,12335),(15019,12336),(15020,12337),(15023,12338),(15024,12339),(15025,12340),(15026,12341),(15029,12342),(15030,12343),(15031,12344),(15032,12345),(15033,12346),(15034,12347),(15035,12348),(15036,12349),(15037,12350),(15038,12351),(15039,12352),(15040,12353),(15041,12354),(15042,12355),(15043,12356),(15044,12357),(15045,12358),(15046,12359),(15047,12360),(15048,12361),(15049,12362),(15050,12363),(15051,12364),(15052,12365),(15053,12367),(15054,12368),(15055,12369),(15056,12371),(15057,12372),(15058,12373),(15059,12375),(15061,12377),(15062,12378),(15063,12380),(15064,12381),(15065,12382),(15066,12383),(15067,12384),(15068,12385),(15069,12386),(15070,12387),(15071,12388),(15072,12390),(15073,12391),(15074,12392),(15075,12394),(15076,12395),(15077,12396),(15078,12397),(15079,12399),(15080,12400),(15082,12401),(15083,12402),(15084,12403),(15085,12404),(15086,12405),(15088,12406),(15089,12407),(15091,12409),(15092,12410),(15093,12411),(15094,12412),(15095,12413),(15096,12414),(15098,12415),(15100,12416),(15101,12417),(15102,12418),(15103,12420),(15104,12421),(15105,12422),(15106,12423),(15107,12425),(15108,12426),(15109,12427),(15110,12428),(15111,12429),(15112,12430),(15113,12431),(15114,12432),(15116,12435),(15117,12436),(15118,12438),(15119,12439),(15121,12442),(15122,12443),(15124,12446),(15125,12448),(15126,12451),(15127,12452),(15128,12453),(15129,12454),(15130,12455),(15131,12457),(15132,12461),(15133,12462),(15134,12463),(15135,12464),(15137,12465),(15138,12466),(15139,12467),(15140,12468),(15142,12469),(15143,12470),(15144,12471),(15145,12472),(15147,12473),(15151,12475),(15154,12476),(15157,12477),(15159,12482),(15160,12483),(15161,12484),(15162,12485),(15163,12486),(15164,12487),(15165,12489),(15166,12490),(15167,12491),(15169,12492),(15172,12493),(15173,12495),(15175,12497),(15176,12498),(15177,12499),(15179,12500),(15182,12501),(15183,12504),(15184,12505),(15185,12506),(15186,12507),(15187,12510),(15188,12511),(15189,12512),(15190,12513),(15191,12514),(15192,12515),(15193,12516),(15194,12517),(15195,12518),(15196,12519),(15197,12520),(15198,12521),(15199,12522),(15200,12523),(15201,12524),(15207,12526),(15208,12527),(15209,12528),(15211,12530),(15212,12531),(15213,12532),(15214,12533),(15215,12534),(15216,12536),(15218,12537),(15219,12538),(15220,12539),(15221,12540),(15222,12542),(15223,12543),(15224,12545),(15225,12546),(15226,12547),(15227,12550),(15228,12551),(15229,12552),(15230,12553),(15231,12554),(15232,12555),(15233,12556),(15234,12557),(15235,12559),(15236,12562),(15237,12563),(15238,12564),(15239,12565),(15240,12566),(15243,12567),(15244,12569),(15245,12570),(15246,12571),(15247,12572),(15248,12576),(15249,12577),(15250,12578),(15251,12579),(15252,12580),(15253,12581),(15255,12583),(15256,12584),(15257,12586),(15258,12587),(15259,12588),(15260,12589),(15261,12590),(15262,12591),(15263,12592),(15264,12593),(15265,12594),(15266,12595),(15268,12596),(15271,12597),(15272,12599),(15273,12601),(15274,12602),(15275,12603),(15276,12604),(15278,12605),(15281,12606),(15282,12608),(15283,12610),(15284,12611),(15286,12613),(15287,12614),(15288,12615),(15290,12616),(15292,12618),(15293,12619),(15296,12620),(15297,12622),(15298,12623),(15301,12624),(15302,12625),(15305,12626),(15306,12627),(15308,12631),(15309,12632),(15310,12633),(15311,12634),(15312,12635),(15314,12636),(15315,12637),(15316,12639),(15317,12642),(15318,12643),(15319,12644),(15320,12645),(15321,12646),(15322,12647),(15323,12648),(15325,12649),(15328,12650),(15329,12652),(15330,12654),(15331,12655),(15332,12656),(15333,12657),(15335,12658),(15338,12659),(15339,12661),(15340,12663),(15341,12666),(15342,12667),(15343,12668),(15345,12669),(15346,12673),(15349,12674),(15356,12675),(15360,12676),(15369,12677),(15374,12678),(15378,12679),(15386,12680),(15397,12681),(15410,12682),(15412,12683),(15420,12684),(15423,12685),(15429,12686),(15433,12687),(15434,12688),(15439,12689),(15443,12690),(15449,12691),(15454,12692),(15458,12693),(15472,12694),(15474,12695),(15479,12696),(15481,12697),(15485,12698),(15492,12699),(15497,12700),(15503,12701),(15505,12702)]
if __name__ == '__main__':
    _run_main(main, 2)
