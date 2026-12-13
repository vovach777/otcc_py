#!/usr/bin/env python3
import bisect as _bisect, math as _math, os as _os, struct as _struct, sys as _sys
_len,_int,_float_t,_str_t,_bytes,_bytearray,_memoryview,_any,_tuple = len,int,float,str,bytes,bytearray,memoryview,any,tuple
_isinstance,_hasattr,_getattr,_id,_list,_sum,_min = isinstance,hasattr,getattr,id,list,sum,min
_chr,_ord,_format,_open,_reversed,_frozenset,_enumerate = chr,ord,format,open,reversed,frozenset,enumerate
_BaseException,_SystemExit,_KeyboardInterrupt = BaseException,SystemExit,KeyboardInterrupt
_IndexError,_OverflowError,_RuntimeError,_OSError,_TypeError = IndexError,OverflowError,RuntimeError,OSError,TypeError
_ZeroDivisionError,_ValueError,_BrokenPipeError,_RecursionError,_Exception = ZeroDivisionError,ValueError,BrokenPipeError,RecursionError,Exception
_sys.setrecursionlimit(32768)
_I32 = 'i'
_U32 = 'I'
_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, 'i': 4, 'I': 4, 'q': 8, 'Q': 8}
_S_b = _struct.Struct('<b'); _pb = _S_b.pack_into; _ub = _S_b.unpack_from
_S_h = _struct.Struct('<h'); _ph = _S_h.pack_into; _uh = _S_h.unpack_from
_S_H = _struct.Struct('<H'); _pH = _S_H.pack_into; _uH = _S_H.unpack_from
_S_i = _struct.Struct('<i'); _pi = _S_i.pack_into; _ui = _S_i.unpack_from
_S_I = _struct.Struct('<I'); _pI = _S_I.pack_into; _uI = _S_I.unpack_from
_S_q = _struct.Struct('<q'); _pq = _S_q.pack_into; _uq = _S_q.unpack_from
_S_Q = _struct.Struct('<Q'); _pQ = _S_Q.pack_into; _uQ = _S_Q.unpack_from
stdout = 1
stderr = 2

_IN = b''
_INLEN = 0
_IPOS = 0
_OUT = _bytearray()
_LINEBUF = -1
try:
    _OUTBS = _os.fstat(_sys.stdout.fileno()).st_blksize or 8192
except _Exception:
    _OUTBS = 8192
_FILES = [None]

_ASAN = 0
_STRS = {}
def _mem_avail():
    p = _os.environ.get('OTCC_MEMINFO', '/proc/meminfo')
    if not p: return -1
    try:
        with _open(p, 'r') as f:
            for line in f:
                if line.startswith('MemAvailable:'):
                    return _int(line.split()[1]) * 1024
    except (_OSError, _ValueError, _IndexError):
        pass
    return -1

_HEAP_MAX = 0 * 1048576
_STK_SZ = 8 * 1048576
_STK_END = 4096 + _STK_SZ
_MEM_MAX = (_STK_END + _HEAP_MAX) if _HEAP_MAX else 0
_MEM_RES = -1
_MEM_NO = [0]
_MEM_AV0 = [-2]
_M = _bytearray(65536)
_Z256 = _bytes(262144)
_VBASE = [None]; _VSL = []; _VCS = []
_Vb = []; _VB = []; _Vh = []; _VH = []; _Vi = []; _VI = []; _Vq = []; _VQ = []; _Vf = []; _Vd = []
_SP = [4096]
_BRK = _STK_END
_FB = {}
_BM = 0
_FS = {}
_FE = {}

def _rel_views():
    for mv in _VCS: mv.release()
    _VCS.clear()
    for mv in _VSL: mv.release()
    _VSL.clear()
    if _VBASE[0] is not None:
        _VBASE[0].release()
        _VBASE[0] = None

def _build_views():
    base = _memoryview(_M)
    _VBASE[0] = base
    n = _len(_M)
    for lst, f, sz in ((_Vb,'b',1),(_VB,'B',1),(_Vh,'h',2),(_VH,'H',2),(_Vi,'i',4),(_VI,'I',4),(_Vq,'q',8),(_VQ,'Q',8),(_Vf,'f',4),(_Vd,'d',8)):
        lst.clear()
        k = 0
        while k < sz:
            end = k + ((n - k) // sz) * sz
            sl = base[k:end]
            _VSL.append(sl)
            cv = sl.cast(f)
            _VCS.append(cv)
            lst.append(cv)
            k += 1

_build_views()

def _grow(need):
    global _MEM_RES
    if _MEM_MAX and need > _MEM_MAX:
        return 0
    cur = _len(_M)
    if need <= cur:
        return 1
    g = cur + (cur >> 1)
    nl = need if need > g else g
    nl = (nl + 65535) & ~65535
    if _MEM_MAX and nl > _MEM_MAX:
        nl = _MEM_MAX
    if not _MEM_NO[0]:
        av = _mem_avail()
        if av < 0:
            _MEM_NO[0] = 1
        else:
            if _MEM_AV0[0] == -2:
                _MEM_AV0[0] = av
            if _MEM_RES < 0:
                r = av // 10
                _MEM_RES = r if r > 33554432 else 33554432
            eff = av - (cur - 65536) if ('OTCC_MEMINFO' in _os.environ and av == _MEM_AV0[0]) else av
            if eff - (nl - cur) < _MEM_RES:
                if eff - (need - cur) < _MEM_RES:
                    return 0
                nl = need
    _rel_views()
    rem = nl - cur
    while rem >= 262144:
        _M.extend(_Z256)
        rem -= 262144
    if rem:
        _M.extend(_bytes(rem))
    _build_views()
    return 1

def _rb(p): return _Vb[0][p]
def _wb(p, v): _M[p] = v & 255; return v
def _rB(p): return _M[p]
def _wB(p, v): _M[p] = v & 255; return v
def _rh(p): return _Vh[p & 1][p >> 1]
def _wh(p, v): _VH[p & 1][p >> 1] = v & 65535; return v
def _rH(p): return _VH[p & 1][p >> 1]
def _wH(p, v): _VH[p & 1][p >> 1] = v & 65535; return v
def _ri(p): return _Vi[p & 3][p >> 2]
def _wi(p, v): _VI[p & 3][p >> 2] = v & 4294967295; return v
def _rI(p): return _VI[p & 3][p >> 2]
def _wI(p, v): _VI[p & 3][p >> 2] = v & 4294967295; return v
def _rq(p): return _Vq[p & 7][p >> 3]
def _wq(p, v): _VQ[p & 7][p >> 3] = v & 18446744073709551615; return v
def _rQ(p): return _VQ[p & 7][p >> 3]
def _wQ(p, v): _VQ[p & 7][p >> 3] = v & 18446744073709551615; return v

def _fbin(sz):
    if sz < 256: return (sz >> 4) - 2
    fl = sz.bit_length() - 1
    return 14 + ((fl - 8) << 3) + ((sz >> (fl - 3)) & 7)

def _fadd(blk, tot):
    global _BM
    _FS[blk] = tot
    _FE[blk + tot] = blk
    i = _fbin(tot)
    b = _FB.get(i)
    if b is None: _FB[i] = {blk: 1}
    else: b[blk] = 1
    _BM |= 1 << i

def _fdel(blk, tot):
    global _BM
    del _FS[blk]
    del _FE[blk + tot]
    i = _fbin(tot)
    b = _FB[i]
    del b[blk]
    if not b: _BM &= ~(1 << i)

def _alloc(n):
    global _BRK, _BM
    tot = ((n + 15) & ~15) + 16 if n > 0 else 32
    if tot < 256:
        si = (tot >> 4) - 2
    else:
        fl = tot.bit_length() - 1
        si = _fbin(tot + (1 << (fl - 3)) - 1)
    m = _BM >> si
    if m:
        bi = si + (m & -m).bit_length() - 1
        b = _FB[bi]
        blk = b.popitem()[0]
        if not b: _BM &= ~(1 << bi)
        ftot = _FS.pop(blk)
        del _FE[blk + ftot]
        rem = ftot - tot
        if rem >= 32:
            _fadd(blk + tot, rem)
            ftot = tot
        _pq(_M, blk, ftot)
        return blk + 16
    need = _BRK + tot
    if not _grow(need):
        return 0
    blk = _BRK
    _pq(_M, blk, tot)
    _BRK = need
    return blk + 16

def _galloc(n):
    global _BRK
    tot = ((n + 15) & ~15) + 16 if n > 0 else 32
    need = _BRK + tot
    if not _grow(need): return 0
    blk = _BRK
    _pq(_M, blk, tot)
    _BRK = need
    return blk + 16

def _salloc(n, _x=None):
    p = _SP[0]
    np = p + (((n + 15) & ~15) if n > 0 else 16)
    if np > _STK_END: raise _RuntimeError('stack overflow')
    if np > _len(_M) and not _grow(np): raise _RuntimeError('stack overflow')
    _SP[0] = np
    if n > 0: _M[p:p + n] = _bytes(n)
    return p

def _malloc(n, _ln=0): return _alloc(n)
def _calloc(n, sz, _ln=0):
    tot = n * sz
    p = _alloc(tot)
    if p and tot > 0: _M[p:p + tot] = _bytes(tot)
    return p

def _free(p, _ln=0):
    global _BRK
    if p == 0: return
    blk = p - 16
    tot = _uq(_M, blk)[0]
    pb = _FE.get(blk)
    if pb is not None:
        pt = _FS[pb]
        _fdel(pb, pt)
        blk = pb
        tot += pt
    nb = blk + tot
    nt = _FS.get(nb)
    if nt is not None:
        _fdel(nb, nt)
        tot += nt
    if blk + tot == _BRK:
        _BRK = blk
    else:
        _fadd(blk, tot)

def _realloc(p, n, _ln=0):
    global _BRK
    if p == 0: return _alloc(n)
    if n <= 0: _free(p); return 0
    blk = p - 16
    otot = _uq(_M, blk)[0]
    ntot = ((n + 15) & ~15) + 16
    if ntot <= otot:
        rem = otot - ntot
        if rem >= 32:
            _pq(_M, blk, ntot)
            _pq(_M, blk + ntot, rem)
            _free(blk + ntot + 16)
        return p
    end = blk + otot
    nt = _FS.get(end)
    if nt is not None and otot + nt >= ntot:
        _fdel(end, nt)
        ctot = otot + nt
        rem = ctot - ntot
        if rem >= 32:
            _fadd(blk + ntot, rem)
            ctot = ntot
        _pq(_M, blk, ctot)
        return p
    if end == _BRK:
        nd = blk + ntot
        if _grow(nd):
            _BRK = nd
            _pq(_M, blk, ntot)
            return p
    np = _alloc(n)
    if np == 0: return 0
    _M[np:np + otot - 16] = _M[p:p + otot - 16]
    _free(p)
    return np

def _str(b):
    p = _STRS.get(b)
    if p is not None: return p
    buf = b + b'\x00'
    n = _len(buf)
    p = _galloc(n)
    _M[p:p + n] = buf
    _STRS[b] = p
    return p

def _init_argv():
    n = _len(_sys.argv)
    ap = _galloc((n + 1) * 8)
    for i, a in _enumerate(_sys.argv):
        bs = _os.fsencode(a) + b'\x00'
        sp = _galloc(_len(bs))
        _M[sp:sp + _len(bs)] = bs
        _wq(ap + i * 8, sp)
    return n, ap
def _slot(fmt, v=0, _s=None):
    p = _salloc(_FMTSZ[fmt]) if _s is not None else _galloc(_FMTSZ[fmt])
    if v:
        if fmt == 'b': _wb(p, v)
        elif fmt == 'B': _wB(p, v)
        elif fmt == 'h': _wh(p, v)
        elif fmt == 'H': _wH(p, v)
        elif fmt == 'i': _wi(p, v)
        elif fmt == 'I': _wI(p, v)
        elif fmt == 'q': _wq(p, v)
        elif fmt == 'Q': _wQ(p, v)
        elif fmt == 'f': _wf(p, v)
        elif fmt == 'd': _wF(p, v)
    return p

_ARGC = 0
_ARGV = 0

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
    if n > 0: _M[dst:dst + n] = _M[src:src + n]
    return dst

def _memmove(dst, src, n):
    if n > 0: _M[dst:dst + n] = _bytes(_M[src:src + n])
    return dst

def _memset(dst, c, n):
    if n > 0: _M[dst:dst + n] = _bytes([c & 255]) * n
    return dst

def _getchar():
    global _IN, _INLEN, _IPOS
    if _IPOS >= _INLEN:
        if _OUT:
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
    z = _M.find(0, p)
    if z < 0: z = _len(_M)
    return _bytes(_M[p:z]).decode('latin1')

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
    z = _M.find(0, p)
    if z < 0: z = _len(_M)
    raw = _bytes(_M[p:z])
    try:
        f = _open(raw, 'rb')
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

_RUN_FD1 = -1
_RUN_TMP = ''

def ___out_to(p):
    _flush_out()
    z = _M.find(0, p)
    if z < 0: z = _len(_M)
    raw = _bytes(_M[p:z])
    try:
        fd = _os.open(raw, _os.O_WRONLY | _os.O_CREAT | _os.O_TRUNC, 438)
        _os.dup2(fd, 1)
        _os.close(fd)
        return 1
    except _OSError:
        return 0

def ___run_bg():
    global _RUN_FD1, _RUN_TMP
    _flush_out()
    try:
        _RUN_FD1 = _os.dup(1)
        _RUN_TMP = '/tmp/otcc_run_' + _str_t(_os.getpid()) + '.py'
        fd = _os.open(_RUN_TMP, _os.O_WRONLY | _os.O_CREAT | _os.O_TRUNC, 384)
        _os.dup2(fd, 1)
        _os.close(fd)
        return 1
    except _OSError:
        return 0

def ___run_go(argc, argv, first_arg, do_exec):
    global _RUN_FD1, _RUN_TMP
    _flush_out()
    if _RUN_FD1 >= 0:
        _os.dup2(_RUN_FD1, 1)
        _os.close(_RUN_FD1)
        _RUN_FD1 = -1
    if not do_exec:
        try: _os.unlink(_RUN_TMP)
        except _OSError: pass
        return 1
    import subprocess as _sp
    prog_args = _sys.argv[first_arg:] if first_arg >= 0 else []
    try:
        r = _sp.run([_sys.executable, _RUN_TMP] + prog_args)
        rc = r.returncode
    finally:
        try: _os.unlink(_RUN_TMP)
        except _OSError: pass
    return rc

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
    if (_LINEBUF == 1 and b == 10) or _len(_OUT) >= _OUTBS:
        _flush_out()
    return b

_CRT_FMT_CACHE_MAX = 512
_CRT_FMT_CACHE = {}
_CRT_S_F64_PACK = _struct.Struct('<d').pack
_CRT_S_U64_UNPACK = _struct.Struct('<Q').unpack
def _crt_on_error(msg):
    raise _RuntimeError(msg)
def _crt_hex_round_up(raw, prec, lead, frac):
    if prec >= _len(raw):
        return False
    digit = raw[prec]
    if digit < '8':
        return False
    if digit > '8' or _any((c != '0' for c in raw[prec + 1:])):
        return True
    if prec == 0:
        return lead & 1 == 1
    return _int(frac[-1], 16) & 1 == 1
def _crt_hex_float(x, prec, alt):
    bits = _CRT_S_U64_UNPACK(_CRT_S_F64_PACK(_float_t(x)))[0]
    bexp = bits >> 52 & 2047
    mant = bits & (1 << 52) - 1
    if bexp == 0 and mant == 0:
        exp = 0
        lead = 0
        raw = ''
    elif bexp == 0:
        exp = -1022
        lead = 0
        raw = f'{mant:013x}'
    else:
        exp = bexp - 1023
        lead = 1
        raw = f'{mant:013x}'
    if prec < 0:
        frac = raw.rstrip('0')
        if not frac:
            return f'0x{lead:x}.p{exp:+d}' if alt else f'0x{lead:x}p{exp:+d}'
        return f'0x{lead:x}.{frac}p{exp:+d}'
    if prec == 0:
        round_up = _crt_hex_round_up(raw, 0, lead, '')
        frac = ''
    elif _len(raw) <= prec:
        round_up = False
        frac = raw + '0' * (prec - _len(raw))
    else:
        frac = raw[:prec]
        round_up = _crt_hex_round_up(raw, prec, lead, frac)
    if round_up:
        if prec == 0:
            lead += 1
        else:
            n = _int(frac, 16) + 1
            if n >= 1 << 4 * prec:
                lead += 1
                frac = '0' * prec
            else:
                frac = f'{n:0{prec}x}'
    if prec == 0:
        return f'0x{lead:x}.p{exp:+d}' if alt else f'0x{lead:x}p{exp:+d}'
    return f'0x{lead:x}.{frac}p{exp:+d}'
def _crt_pad_raw(raw, flags, width):
    if width is None or _len(raw) >= width:
        return raw
    pad = b' ' * (width - _len(raw))
    return raw + pad if '-' in flags else pad + raw
def _crt_pad_num_parts(prefix, body, flags, width, allow_zero):
    raw = (prefix + body).encode('latin1')
    if width is None or _len(raw) >= width:
        return raw
    pad = width - _len(raw)
    if '-' in flags:
        return raw + b' ' * pad
    if allow_zero and '0' in flags:
        return (prefix + '0' * pad + body).encode('latin1')
    return b' ' * pad + raw
def _crt_parse_fmt(raw):
    if _isinstance(raw, _str_t):
        raw = raw.encode('latin1')
    parts = []
    lit = _bytearray()
    i = 0
    n = _len(raw)
    while i < n:
        ch = raw[i]
        if ch != 37:
            j = raw.find(37, i)
            if j < 0:
                lit.extend(raw[i:])
                break
            lit.extend(raw[i:j])
            i = j
            continue
        if i + 1 >= n:
            lit.append(37)
            break
        if raw[i + 1] == 37:
            lit.append(37)
            i += 2
            continue
        if lit:
            parts.append(_bytes(lit))
            lit.clear()
        j = i + 1
        flags = ''
        while j < n and raw[j] in b'-+ #0':
            c = _chr(raw[j])
            if c not in flags:
                flags += c
            j += 1
        width = None
        if j < n and raw[j] == 42:
            width = '*'
            j += 1
        else:
            ws = j
            while j < n and 48 <= raw[j] <= 57:
                j += 1
            if j > ws:
                width = _int(raw[ws:j])
        prec = None
        if j < n and raw[j] == 46:
            j += 1
            if j < n and raw[j] == 42:
                prec = '*'
                j += 1
            else:
                ps = j
                while j < n and 48 <= raw[j] <= 57:
                    j += 1
                prec = _int(raw[ps:j]) if j > ps else 0
        length = ''
        if j + 1 < n and raw[j:j + 2] in (b'hh', b'll'):
            length = raw[j:j + 2].decode('ascii')
            j += 2
        elif j < n and raw[j] in b'hlLzjt':
            length = _chr(raw[j])
            j += 1
        if j >= n:
            parts.append(('__trunc__', '', '', None, None))
            break
        spec = _chr(raw[j])
        parts.append((spec, length, flags, width, prec))
        i = j + 1
    if lit:
        parts.append(_bytes(lit))
    return _tuple(parts)
def _crt_format_parsed(parsed, args, read_cstr, mlong=64, on_error=None):
    if on_error is None:
        on_error = _crt_on_error
    out = _bytearray()
    ai = 0
    nargs = _len(args)
    for item in parsed:
        if _isinstance(item, _bytes):
            out.extend(item)
            continue
        spec, length, flags, width, prec = item
        if spec == '__trunc__':
            on_error('truncated format string')
            return _bytes(out)
        if width == '*':
            if ai >= nargs:
                on_error(f'missing printf width argument for %{spec}')
                return _bytes(out)
            w = _int(args[ai])
            ai += 1
            if w < 0:
                if '-' not in flags:
                    flags = flags + '-'
                w = -w
            width = w
        if prec == '*':
            if ai >= nargs:
                on_error(f'missing printf precision argument for %{spec}')
                return _bytes(out)
            pr = _int(args[ai])
            ai += 1
            prec = None if pr < 0 else pr
        if ai >= nargs:
            on_error(f'missing printf argument for %{spec}')
            return _bytes(out)
        arg = args[ai]
        ai += 1
        if spec in ('d', 'i'):
            if length == 'hh':
                bits = 8
            elif length == 'h':
                bits = 16
            elif length in ('ll', 'j'):
                bits = 64
            elif length in ('l', 'z', 't'):
                bits = mlong
            else:
                bits = 32
            mask = (1 << bits) - 1
            v = _int(arg) & mask
            sign_bit = 1 << bits - 1
            if v >= sign_bit:
                v -= 1 << bits
            if v < 0:
                prefix = '-'
                av = -v
            elif '+' in flags:
                prefix = '+'
                av = v
            elif ' ' in flags:
                prefix = ' '
                av = v
            else:
                prefix = ''
                av = v
            if av == 0 and prec == 0:
                body = ''
            else:
                body = _str_t(av)
                if prec is not None and _len(body) < prec:
                    body = '0' * (prec - _len(body)) + body
            out.extend(_crt_pad_num_parts(prefix, body, flags, width, allow_zero=prec is None))
        elif spec in ('u', 'x', 'X', 'o'):
            if length == 'hh':
                bits = 8
            elif length == 'h':
                bits = 16
            elif length in ('ll', 'j'):
                bits = 64
            elif length in ('l', 'z', 't'):
                bits = mlong
            else:
                bits = 32
            v = _int(arg) & (1 << bits) - 1
            if v == 0 and prec == 0:
                body = '0' if spec == 'o' and '#' in flags else ''
                prefix = ''
            else:
                if spec == 'u':
                    body = _str_t(v)
                    prefix = ''
                elif spec == 'o':
                    body = _format(v, 'o')
                    prefix = ''
                    if prec is not None and _len(body) < prec:
                        body = '0' * (prec - _len(body)) + body
                    if '#' in flags and (not body or body[0] != '0'):
                        body = '0' + body
                else:
                    body = _format(v, 'x' if spec == 'x' else 'X')
                    if prec is not None and _len(body) < prec:
                        body = '0' * (prec - _len(body)) + body
                    prefix = ('0x' if spec == 'x' else '0X') if '#' in flags and v != 0 else ''
                if spec == 'u' and prec is not None and (_len(body) < prec):
                    body = '0' * (prec - _len(body)) + body
            out.extend(_crt_pad_num_parts(prefix, body, flags, width, allow_zero=prec is None))
        elif spec == 'c':
            out.extend(_crt_pad_raw(_bytes([_int(arg) & 255]), flags, width))
        elif spec == 's':
            if _isinstance(arg, _bytes):
                data = arg
            elif _isinstance(arg, _str_t):
                data = arg.encode('latin1')
            elif arg == 0 or arg is None:
                data = b'(null)' if prec is None or prec >= 6 else b''
            else:
                data = read_cstr(arg)
            if prec is not None:
                data = data[:prec]
            out.extend(_crt_pad_raw(data, flags, width))
        elif spec == 'p':
            iv = 0 if arg is None else _int(arg)
            if iv == 0:
                data = b'(nil)'
            else:
                data = f'0x{iv & 18446744073709551615:x}'.encode('ascii')
            out.extend(_crt_pad_raw(data, flags, width))
        elif spec in ('f', 'F', 'e', 'E', 'g', 'G', 'a', 'A'):
            x = _float_t(arg)
            upper = spec in ('F', 'E', 'G', 'A')
            is_special = False
            if x != x:
                body = 'NAN' if upper else 'nan'
                neg = False
                is_special = True
            elif _math.isinf(x):
                body = 'INF' if upper else 'inf'
                neg = x < 0
                is_special = True
            else:
                neg = x < 0 or (x == 0.0 and _math.copysign(1.0, x) < 0)
                ax = -x if neg else x
                if spec in ('a', 'A'):
                    body = _crt_hex_float(ax, -1 if prec is None else prec, '#' in flags)
                else:
                    p = 6 if prec is None else prec
                    alt = '#' if '#' in flags else ''
                    if spec in ('f', 'F'):
                        body = _format(ax, f'{alt}.{p}f')
                    elif spec in ('e', 'E'):
                        body = _format(ax, f'{alt}.{p}e')
                    else:
                        gp = 1 if p == 0 else p
                        body = _format(ax, f'{alt}.{gp}g')
                if upper:
                    body = body.upper()
            if neg:
                prefix = '-'
            elif '+' in flags:
                prefix = '+'
            elif ' ' in flags:
                prefix = ' '
            else:
                prefix = ''
            if spec in ('a', 'A') and (not is_special):
                prefix = prefix + body[:2]
                body = body[2:]
            out.extend(_crt_pad_num_parts(prefix, body, flags, width, allow_zero=not is_special))
        else:
            on_error(f'unsupported format %{spec}')
            return _bytes(out)
    return _bytes(out)
def _crt_format_c(fmt, args, read_cstr, mlong=64, on_error=None):
    if _isinstance(fmt, _bytes):
        raw = fmt
    elif _isinstance(fmt, _str_t):
        raw = fmt.encode('latin1')
    else:
        raw = read_cstr(fmt)
    parsed = _CRT_FMT_CACHE.get(raw)
    if parsed is None:
        parsed = _crt_parse_fmt(raw)
        if _len(_CRT_FMT_CACHE) >= _CRT_FMT_CACHE_MAX:
            _CRT_FMT_CACHE.clear()
        _CRT_FMT_CACHE[raw] = parsed
    return _crt_format_parsed(parsed, args, read_cstr, mlong=mlong, on_error=on_error)
def _cstr_b(p):
    return p if _isinstance(p, _bytes) else _cstr(p).encode('latin1')
def _fmt_c(fmt, args):
    return _crt_format_c(fmt, args, _cstr_b)
def _printf(fmt, *args):
    data = _fmt_c(fmt, args)
    _OUT.extend(data)
    if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= _OUTBS:
        _flush_out()
    return _len(data)

def _fprintf(stream, fmt, *args):
    data = _fmt_c(fmt, args)
    if stream == 2:
        _flush_out()
        _sys.stderr.buffer.write(data)
        _sys.stderr.buffer.flush()
    else:
        _OUT.extend(data)
        if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= _OUTBS:
            _flush_out()
    return _len(data)

def _scanf(fmt, *args):
    global _IPOS
    if not _isinstance(fmt, _str_t):
        fmt = _cstr(fmt)
    ai = 0
    cnt = 0
    i = 0
    n = _len(fmt)
    while i < n:
        fc = fmt[i]
        if fc in ' \t\n\r\f\v':
            while i < n and fmt[i] in ' \t\n\r\f\v':
                i += 1
            while True:
                ch = _getchar()
                if ch < 0:
                    break
                if ch not in (32, 9, 10, 13, 12, 11):
                    _IPOS -= 1
                    break
            continue
        if fc != '%':
            ch = _getchar()
            if ch < 0:
                return cnt if cnt > 0 else -1
            if ch != _ord(fc):
                _IPOS -= 1
                return cnt
            i += 1
            continue
        i += 1
        if i >= n:
            break
        if fmt[i] == '%':
            ch = _getchar()
            if ch < 0:
                return cnt if cnt > 0 else -1
            if ch != 37:
                _IPOS -= 1
                return cnt
            i += 1
            continue
        sup = False
        if i < n and fmt[i] == '*':
            sup = True
            i += 1
        ws = i
        while i < n and '0' <= fmt[i] <= '9':
            i += 1
        mw = _int(fmt[ws:i]) if i > ws else 0
        ls = i
        while i < n and fmt[i] in 'hlLzjt':
            i += 1
        lm = fmt[ls:i]
        if i >= n:
            break
        c = fmt[i]
        i += 1
        if c == 'c':
            k = mw if mw > 0 else 1
            p = 0 if sup else args[ai]
            if not sup:
                ai += 1
            got = 0
            while got < k:
                ch = _getchar()
                if ch < 0:
                    return cnt if cnt > 0 else -1
                if not sup:
                    _wB(p + got, ch)
                got += 1
            if not sup:
                cnt += 1
            continue
        while True:
            ch = _getchar()
            if ch < 0:
                return cnt if cnt > 0 else -1
            if ch not in (32, 9, 10, 13, 12, 11):
                _IPOS -= 1
                break
        if c == 's':
            p = 0 if sup else args[ai]
            if not sup:
                ai += 1
            got = 0
            while mw == 0 or got < mw:
                ch = _getchar()
                if ch < 0:
                    break
                if ch in (32, 9, 10, 13, 12, 11):
                    _IPOS -= 1
                    break
                if not sup:
                    _wB(p + got, ch)
                got += 1
            if got == 0:
                return cnt
            if not sup:
                _wB(p + got, 0)
                cnt += 1
            continue
        if c in 'diuxXo':
            rem = mw if mw > 0 else 1000000
            sg = 1
            ch = _getchar()
            if ch < 0:
                return cnt if cnt > 0 else -1
            if ch == 45 and rem > 0:
                sg = -1; rem -= 1; ch = _getchar() if rem > 0 else -1
            elif ch == 43 and rem > 0:
                rem -= 1; ch = _getchar() if rem > 0 else -1
            base = 10
            if c in 'xX':
                base = 16
            elif c == 'o':
                base = 8
            elif c == 'i':
                base = 0
            val = 0
            nd = 0
            if ch == 48 and (base == 0 or base == 16):
                nd = 1; rem -= 1
                ch2 = _getchar() if rem > 0 else -1
                if ch2 in (120, 88):
                    base = 16; rem -= 1; ch = _getchar() if rem > 0 else -1
                else:
                    if base == 0:
                        base = 8
                    ch = ch2
            elif base == 0:
                base = 10
            while ch >= 0 and rem > 0:
                if 48 <= ch <= 57:
                    d = ch - 48
                elif 97 <= ch <= 102:
                    d = ch - 87
                elif 65 <= ch <= 70:
                    d = ch - 55
                else:
                    d = 99
                if d >= base:
                    _IPOS -= 1
                    break
                val = val * base + d
                nd += 1; rem -= 1
                ch = _getchar() if rem > 0 else -1
            if nd == 0:
                return cnt
            v = sg * val
            if not sup:
                p = args[ai]; ai += 1
                if lm == 'hh':
                    if c in 'uxXo': _wB(p, v & 255)
                    else: _wb(p, ((v & 255) ^ 128) - 128)
                elif lm == 'h':
                    if c in 'uxXo': _wH(p, v & 65535)
                    else: _wh(p, ((v & 65535) ^ 32768) - 32768)
                elif lm == 'l' or lm == 'll' or lm == 'j' or lm == 'z' or lm == 't':
                    if c in 'uxXo': _wQ(p, v & 18446744073709551615)
                    else: _wq(p, ((v & 18446744073709551615) ^ 9223372036854775808) - 9223372036854775808)
                else:
                    if c in 'uxXo': _wI(p, v & 4294967295)
                    else: _wi(p, ((v & 4294967295) ^ 2147483648) - 2147483648)
                cnt += 1
            continue
        return cnt
    return cnt

def _exit(code):
    _flush_out()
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
        if nparams == 2:
            _ac, _av = _init_argv()
            rc = fn(_ac, _av)
        else:
            rc = fn()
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
        elif _isinstance(e, _RecursionError):
            msg = 'stack overflow'
        else:
            msg = _str_t(e)
        if msg.startswith('out of memory:'):
            _sys.stderr.write(f'{msg} at {cfile}:{cline}\n')
        else:
            _sys.stderr.write(f'{cfile}:{cline}: in {cfunc}(): runtime error: {msg}\n')
        _sys.exit(1)
    _flush_out()
    if _isinstance(rc, _int) and rc != 0:
        _sys.exit(rc)

__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_memoryview','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_VBASE','_VSL','_VCS','_Vb','_VB','_Vh','_VH','_Vi','_VI','_Vq','_VQ','_Vf','_Vd','_rel_views','_build_views','_SP','_BRK','_FB','_BM','_FS','_FE','_STRS','_fbin','_fadd','_fdel','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']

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
    BWT = _malloc(8192 * 1)
    _M[BWT + 0] = 0
    v = 1
    n = 1
    while v < 8192:
        if v == 1 << n:
            n = n + 1
        _M[BWT + v] = n & 255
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
    _M[obuf + opos] = b & 255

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
    enc_sym(_VH[freq & 1][(freq >> 1) + s], _VH[start & 1][(start >> 1) + s])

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
    while 1 if m < NSYM - 1 and _VH[start & 1][(start >> 1) + m] < W else 0:
        m = m + 1
    i = m - 1
    while i >= 0:
        f = _VH[freq & 1][(freq >> 1) + i]
        left = W - _VH[start & 1][(start >> 1) + i]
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
    val = _malloc(W * 2 & 0xffffffffffffffff)
    sym = _malloc(W * 1 & 0xffffffffffffffff)
    spl = _malloc(W * 2 & 0xffffffffffffffff)
    freq = _malloc(16 * 2)
    start = _malloc(16 * 2)
    rs = RANS_L
    nwin = _cdiv(n + W - 1, W)
    win = nwin - 1
    while win >= 0:
        base = win * W
        count = min_int(W, n - base)
        i = 0
        while i < W:
            if i < count:
                _VH[val & 1][(val >> 1) + i] = _VH[zz & 1][(zz >> 1) + base + i]
                if split:
                    _VH[spl & 1][(spl >> 1) + i] = _VH[split & 1][(split >> 1) + base + i]
                else:
                    _VH[spl & 1][(spl >> 1) + i] = 0
            else:
                _VH[val & 1][(val >> 1) + i] = 0
                _VH[spl & 1][(spl >> 1) + i] = 0
            _M[sym + i] = bit_width(_VH[val & 1][(val >> 1) + i])
            i = i + 1
        _memset(freq, 0, 16 * 2)
        _memset(start, 0, 16 * 2)
        i = 0
        while i < W:
            _VH[freq & 1][(freq >> 1) + _M[sym + i]] = _VH[freq & 1][(freq >> 1) + _M[sym + i]] + 1 & 65535
            i = i + 1
        c = 0
        s = 0
        while s < NSYM:
            _VH[start & 1][(start >> 1) + s] = c & 65535
            c = c + _VH[freq & 1][(freq >> 1) + s]
            s = s + 1
        j = W - 1
        while j >= 0:
            if split:
                enc_split(_VH[spl & 1][(spl >> 1) + j], _VH[val & 1][(val >> 1) + j] + 1)
            enc_value(_M[sym + j], _VH[val & 1][(val >> 1) + j], freq, start)
            j = j - 1
        enc_histogram(freq, start)
        win = win - 1
    x = rs
    enc_emit(x & 255)
    enc_emit(x >> 8 & 255)
    enc_emit(x >> 16 & 255)
    enc_emit(x >> 24)
    _free(val)
    _free(sym)
    _free(spl)
    _free(freq)
    _free(start)

def rd():
    global ipos
    b = 0
    if ipos >= iend:
        return 0
    b = _M[ibuf + ipos]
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
        _VH[start & 1][(start >> 1) + i] = cum & 65535
        f = 0
        if left:
            if dec_raw(1) == 0:
                f = dec_raw(bit_width(left))
        _VH[freq & 1][(freq >> 1) + i] = f & 65535
        cum = cum + f
        left = left - f
        i = i + 1
    _VH[start & 1][(start >> 1) + NSYM - 1] = cum & 65535
    _VH[freq & 1][(freq >> 1) + NSYM - 1] = left & 65535
    _VH[start & 1][(start >> 1) + NSYM] = W & 65535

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
    while 1 if s < NSYM - 1 and _VH[start & 1][(start >> 1) + s + 1] <= r else 0:
        s = s + 1
    x = _VH[freq & 1][(freq >> 1) + s] * (x >> WLOG) + r - _VH[start & 1][(start >> 1) + s]
    while x < RANS_L:
        x = x << 8 | rd()
    rs = x
    z = s
    if s > 1:
        z = (1 << s - 1) + dec_raw(s - 1)
    _VH[dst & 1][(dst >> 1) + di] = z & 65535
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
            _VH[sp & 1][(sp >> 1) + di] = t - u & 65535
        else:
            _VH[sp & 1][(sp >> 1) + di] = prefix & 65535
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
    freq = _malloc(16 * 2)
    start = _malloc(16 * 2)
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
    _free(freq)
    _free(start)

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

def zz9(u):
    u = u & 0x1ff
    return (u << 1 ^ -(u >> 8)) & 0x1ff

def zz8(u):
    u = u & 255
    return (u << 1 ^ -(u >> 7)) & 255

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
    inb = _malloc(cap)
    inlen = 0
    c = _getchar()
    while c != -1:
        if inlen == cap:
            nb = _malloc(cap * 2)
            _memcpy(nb, inb, cap)
            _free(inb)
            inb = nb
            cap = cap * 2
        _M[inb + inlen] = c & 255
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
        c = _M[inb + hpos]
        if c == 35:
            while 1 if hpos < inlen and _M[inb + hpos] != 10 else 0:
                hpos = hpos + 1
        elif is_space(c):
            hpos = hpos + 1
        else:
            v = 0
            while 1 if (1 if hpos < inlen and _M[inb + hpos] >= 48 else 0) and _M[inb + hpos] <= 57 else 0:
                v = v * 10 + _M[inb + hpos] - 48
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
        v = v << 8 | _M[inb + (at + i)]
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
    S = _malloc(npad * 2 & 0xffffffffffffffff)
    ZU = _malloc(npad * 2 & 0xffffffffffffffff)
    ZY = _malloc(npad * 2 & 0xffffffffffffffff)
    zu = _malloc(width * 2 & 0xffffffffffffffff)
    zv = _malloc(width * 2 & 0xffffffffffffffff)
    zl = _malloc(width * 1 & 0xffffffffffffffff)
    cu = _malloc(width * 2 & 0xffffffffffffffff)
    cv = _malloc(width * 2 & 0xffffffffffffffff)
    cy = _malloc(width * 1 & 0xffffffffffffffff)
    pu = _malloc(width * 2 & 0xffffffffffffffff)
    pv = _malloc(width * 2 & 0xffffffffffffffff)
    py = _malloc(width * 1 & 0xffffffffffffffff)
    y = 0
    while y < height:
        x = 0
        while x < width:
            i = hpos + (y * width + x) * 3
            R = _M[inb + i]
            G = _M[inb + (i + 1)]
            B = _M[inb + (i + 2)]
            U = R - G
            V = B - G
            _Vh[cu & 1][(cu >> 1) + x] = U
            _Vh[cv & 1][(cv >> 1) + x] = (V - asr2(U) & 65535 ^ 32768) - 32768
            _M[cy + x] = G + asr2(U + V + 2) & 255
            x = x + 1
        if y == 0:
            _VH[zu & 1][(zu >> 1) + 0] = ((_ia0 := _Vh[cu & 1][(cu >> 1) + 0] & 0x1ff) << 1 ^ -(_ia0 >> 8)) & 0x1ff
            _VH[zv & 1][(zv >> 1) + 0] = ((_ia1 := _Vh[cv & 1][(cv >> 1) + 0] & 0x1ff) << 1 ^ -(_ia1 >> 8)) & 0x1ff
            _M[zl + 0] = ((_ia2 := _M[cy + 0]) << 1 ^ -(_ia2 >> 7)) & 255
            x = 1
            while x < width:
                _VH[zu & 1][(zu >> 1) + x] = ((_ia3 := _Vh[cu & 1][(cu >> 1) + x] - _Vh[cu & 1][(cu >> 1) + x - 1] & 0x1ff) << 1 ^ -(_ia3 >> 8)) & 0x1ff
                _VH[zv & 1][(zv >> 1) + x] = ((_ia4 := _Vh[cv & 1][(cv >> 1) + x] - _Vh[cv & 1][(cv >> 1) + x - 1] & 0x1ff) << 1 ^ -(_ia4 >> 8)) & 0x1ff
                _M[zl + x] = ((_ia5 := _M[cy + x] - _M[cy + (x - 1)] & 255) << 1 ^ -(_ia5 >> 7)) & 255
                x = x + 1
        else:
            _VH[zu & 1][(zu >> 1) + 0] = ((_ia6 := _Vh[cu & 1][(cu >> 1) + 0] - _Vh[pu & 1][(pu >> 1) + 0] & 0x1ff) << 1 ^ -(_ia6 >> 8)) & 0x1ff
            _VH[zv & 1][(zv >> 1) + 0] = ((_ia7 := _Vh[cv & 1][(cv >> 1) + 0] - _Vh[pv & 1][(pv >> 1) + 0] & 0x1ff) << 1 ^ -(_ia7 >> 8)) & 0x1ff
            _M[zl + 0] = ((_ia8 := _M[cy + 0] - _M[py + 0] & 255) << 1 ^ -(_ia8 >> 7)) & 255
            x = 1
            while x < width:
                _VH[zu & 1][(zu >> 1) + x] = ((_ia9 := _Vh[cu & 1][(cu >> 1) + x] - med(_Vh[cu & 1][(cu >> 1) + x - 1], _Vh[pu & 1][(pu >> 1) + x], _Vh[pu & 1][(pu >> 1) + x - 1]) & 0x1ff) << 1 ^ -(_ia9 >> 8)) & 0x1ff
                _VH[zv & 1][(zv >> 1) + x] = ((_ia10 := _Vh[cv & 1][(cv >> 1) + x] - med(_Vh[cv & 1][(cv >> 1) + x - 1], _Vh[pv & 1][(pv >> 1) + x], _Vh[pv & 1][(pv >> 1) + x - 1]) & 0x1ff) << 1 ^ -(_ia10 >> 8)) & 0x1ff
                _M[zl + x] = ((_ia11 := _M[cy + x] - med(_M[cy + (x - 1)], _M[py + x], _M[py + (x - 1)]) & 255) << 1 ^ -(_ia11 >> 7)) & 255
                x = x + 1
        x0 = 0
        while x0 < width:
            len = min_int(TILE, width - x0)
            pos = seg_pos(y, x0, width, height)
            i = 0
            while i < len:
                _VH[S & 1][(S >> 1) + pos + i] = _VH[zu & 1][(zu >> 1) + x0 + i] + _VH[zv & 1][(zv >> 1) + x0 + i] & 65535
                _VH[ZU & 1][(ZU >> 1) + pos + i] = _VH[zu & 1][(zu >> 1) + x0 + i]
                _VH[ZY & 1][(ZY >> 1) + pos + i] = _M[zl + (x0 + i)]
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
    obuf = _malloc(cap)
    opos = cap
    encode_plane(S, n, ZU)
    clen = cap - opos
    cstart = opos
    cbytes = obuf
    obuf = _malloc(cap)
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
        _putchar(_M[cbytes + i])
        i = i + 1
    i = opos
    while i < cap:
        _putchar(_M[obuf + i])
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
    S = _malloc(npad * 2 & 0xffffffffffffffff)
    ZU = _malloc(npad * 2 & 0xffffffffffffffff)
    ZY = _malloc(npad * 2 & 0xffffffffffffffff)
    ibuf = inb
    ipos = 12
    iend = 12 + clen
    decode_plane(n, S, ZU)
    ipos = 12 + clen
    iend = inlen
    decode_plane(n, ZY, 0)
    cu = _malloc(width * 2 & 0xffffffffffffffff)
    cv = _malloc(width * 2 & 0xffffffffffffffff)
    cy = _malloc(width * 1 & 0xffffffffffffffff)
    pu = _malloc(width * 2 & 0xffffffffffffffff)
    pv = _malloc(width * 2 & 0xffffffffffffffff)
    py = _malloc(width * 1 & 0xffffffffffffffff)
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
                eu = unzz(_VH[ZU & 1][(ZU >> 1) + pos + i])
                ev = unzz(_VH[S & 1][(S >> 1) + pos + i] - _VH[ZU & 1][(ZU >> 1) + pos + i])
                el = unzz(_VH[ZY & 1][(ZY >> 1) + pos + i])
                if y == 0:
                    if x == 0:
                        u = eu
                        v = ev
                        l = el
                    else:
                        u = _Vh[cu & 1][(cu >> 1) + x - 1] + eu
                        v = _Vh[cv & 1][(cv >> 1) + x - 1] + ev
                        l = _M[cy + (x - 1)] + el
                elif x == 0:
                    u = _Vh[pu & 1][(pu >> 1) + 0] + eu
                    v = _Vh[pv & 1][(pv >> 1) + 0] + ev
                    l = _M[py + 0] + el
                else:
                    u = med(_Vh[cu & 1][(cu >> 1) + x - 1], _Vh[pu & 1][(pu >> 1) + x], _Vh[pu & 1][(pu >> 1) + x - 1]) + eu
                    v = med(_Vh[cv & 1][(cv >> 1) + x - 1], _Vh[pv & 1][(pv >> 1) + x], _Vh[pv & 1][(pv >> 1) + x - 1]) + ev
                    l = med(_M[cy + (x - 1)], _M[py + x], _M[py + (x - 1)]) + el
                _Vh[cu & 1][(cu >> 1) + x] = (u + 1280 & 511) - 256
                _Vh[cv & 1][(cv >> 1) + x] = (v + 1280 & 511) - 256
                _M[cy + x] = l + 512 & 255
                i = i + 1
            x0 = x0 + TILE
        x = 0
        while x < width:
            V = _Vh[cv & 1][(cv >> 1) + x] + asr2(_Vh[cu & 1][(cu >> 1) + x])
            g = _M[cy + x] - asr2(_Vh[cu & 1][(cu >> 1) + x] + V + 2)
            _putchar(_Vh[cu & 1][(cu >> 1) + x] + g)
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
    if 1 if (1 if inlen >= 2 and _M[inb + 0] == 80 else 0) and _M[inb + 1] == 54 else 0:
        return compress()
    if 1 if (1 if (1 if (1 if inlen >= 4 and _M[inb + 0] == 80 else 0) and _M[inb + 1] == 56 else 0) and _M[inb + 2] == 57 else 0) and _M[inb + 3] == 0 else 0:
        return decompress()
    _printf("palic89: input is neither PPM P6 nor P89\n")
    return 1

_LMAP = [(13,58),(15,59),(16,60),(17,61),(18,62),(19,63),(20,64),(21,65),(22,66),(24,67),(25,68),(27,74),(28,76),(30,84),(31,85),(33,86),(35,90),(36,91),(38,92),(40,98),(42,99),(43,100),(45,105),(47,106),(48,107),(50,108),(51,109),(52,110),(53,111),(54,113),(56,118),(58,119),(59,120),(60,121),(61,122),(62,123),(63,125),(65,129),(66,130),(68,131),(70,136),(71,137),(72,138),(73,139),(74,140),(75,141),(76,142),(77,143),(78,144),(79,145),(81,146),(82,147),(83,148),(85,149),(87,153),(88,154),(89,155),(90,156),(91,157),(92,158),(93,159),(95,160),(96,161),(97,162),(98,163),(99,164),(101,165),(104,166),(105,167),(107,174),(109,175),(110,176),(111,177),(112,178),(113,179),(114,180),(115,181),(116,182),(117,183),(118,184),(119,185),(120,186),(121,187),(122,188),(123,190),(124,191),(125,192),(126,193),(127,194),(128,195),(129,197),(130,198),(131,199),(132,200),(133,201),(134,202),(135,203),(136,204),(137,205),(138,206),(141,207),(143,209),(144,210),(145,212),(146,213),(147,215),(148,216),(149,217),(150,218),(151,219),(152,220),(153,222),(154,223),(155,224),(156,225),(157,226),(158,227),(159,231),(160,232),(161,233),(163,234),(164,235),(165,237),(166,238),(167,242),(168,243),(169,244),(170,245),(171,246),(172,247),(173,248),(174,249),(175,250),(176,251),(178,257),(180,258),(181,259),(183,260),(184,261),(185,262),(187,266),(189,267),(190,268),(191,269),(193,270),(194,271),(195,272),(196,273),(198,274),(199,275),(201,279),(202,280),(203,281),(204,282),(205,283),(206,284),(207,285),(208,286),(209,287),(210,288),(211,289),(212,290),(213,291),(215,293),(216,294),(217,295),(218,296),(219,298),(220,299),(221,300),(223,305),(225,306),(226,307),(227,308),(228,309),(229,310),(230,311),(231,312),(232,313),(233,314),(234,315),(235,317),(236,318),(237,319),(238,320),(240,321),(241,322),(243,323),(244,325),(245,326),(247,327),(248,329),(249,330),(250,331),(251,332),(252,333),(253,334),(254,335),(255,336),(257,337),(258,338),(261,339),(262,340),(263,341),(265,342),(267,348),(269,349),(270,350),(271,351),(272,352),(273,353),(274,355),(275,356),(276,357),(277,358),(278,359),(279,360),(280,361),(281,362),(282,363),(283,364),(284,365),(285,366),(286,367),(287,368),(288,370),(289,372),(290,373),(292,380),(293,381),(294,382),(295,383),(296,384),(297,385),(298,386),(299,387),(300,388),(301,389),(303,393),(304,394),(305,395),(306,396),(307,397),(308,398),(309,399),(310,400),(311,401),(312,403),(313,404),(315,405),(317,406),(319,411),(321,412),(323,417),(325,418),(327,422),(328,423),(330,424),(334,433),(336,434),(337,435),(338,436),(339,437),(340,438),(341,439),(342,440),(343,441),(344,442),(345,443),(346,444),(347,445),(348,446),(349,447),(350,449),(351,450),(352,451),(355,458),(356,459),(358,464),(360,465),(361,466),(362,467),(363,468),(364,469),(365,470),(367,471),(368,472),(370,474),(371,475),(372,476),(373,477),(374,479),(375,482),(377,486),(378,487),(379,488),(380,489),(381,490),(382,491),(383,492),(385,497),(386,498),(387,499),(388,500),(389,501),(390,502),(391,503),(392,504),(393,506),(395,512),(397,513),(398,514),(399,515),(400,516),(401,517),(402,518),(403,519),(404,520),(405,521),(406,522),(407,523),(408,524),(409,525),(410,526),(411,527),(412,528),(413,529),(414,530),(415,531),(416,532),(417,533),(418,534),(419,535),(420,536),(421,537),(422,538),(423,539),(424,540),(425,541),(426,542),(427,543),(428,544),(429,545),(430,546),(431,548),(432,549),(433,550),(434,551),(435,552),(436,553),(437,554),(438,555),(439,557),(440,558),(441,559),(442,561),(443,562),(444,563),(445,564),(446,566),(447,567),(448,568),(449,569),(450,570),(451,571),(452,572),(453,573),(454,574),(455,575),(456,576),(457,577),(458,578),(459,580),(460,581),(461,583),(462,584),(463,585),(464,586),(465,587),(466,588),(467,589),(468,590),(469,591),(470,592),(471,593),(472,594),(473,597),(474,598),(475,599),(476,600),(477,601),(478,602),(479,603),(480,604),(481,605),(482,606),(484,609),(485,610),(486,611),(487,612),(488,613),(489,614),(490,615),(491,616),(492,617),(493,621),(494,622),(495,623),(496,624),(497,625),(498,626),(499,627),(500,628),(501,629),(502,630),(503,632),(504,635),(507,636),(510,637),(513,638),(514,642),(515,643),(516,644),(517,645),(518,646),(519,647),(520,648),(521,649),(522,650),(523,651),(524,653),(528,654),(529,655),(530,656),(531,657),(532,658),(533,659),(534,660),(535,662),(536,663),(537,664),(538,665),(539,667),(541,671),(543,672),(544,673),(545,674),(546,675),(547,676),(548,677),(549,678),(550,679),(551,680),(552,681),(553,682),(554,683),(555,684),(556,685),(557,686),(558,687),(559,688),(560,689),(561,690),(562,691),(563,692),(564,693),(565,694),(566,695),(567,696),(568,697),(569,698),(570,699),(571,700),(572,701),(573,703),(574,704),(575,705),(576,707),(577,708),(578,709),(579,710),(580,711),(581,712),(582,713),(583,714),(584,716),(585,717),(586,718),(587,719),(588,720),(589,721),(590,722),(591,724),(592,725),(593,726),(594,727),(595,728),(596,729),(597,731),(598,732),(599,733),(600,734),(601,735),(602,736),(603,737),(604,738),(605,739),(606,740),(607,741),(608,742),(609,743),(610,744),(611,745),(612,746),(613,747),(614,748),(616,750),(617,751),(618,752),(619,754),(620,755),(621,756),(622,757),(624,759),(625,760),(626,761),(627,763),(628,764),(629,765),(630,766),(631,768),(632,771),(633,772),(634,773),(635,774),(636,775),(637,776),(638,777),(639,778),(640,780),(643,781),(646,782),(649,783),(650,785),(652,789),(653,790),(654,791),(655,792),(657,793),(659,794),(660,795)]
if __name__ == '__main__':
    _run_main(main, 0)
