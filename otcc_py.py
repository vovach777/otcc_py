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
has_heap = 0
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
opt_use_libpy = 0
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
opt_heap_mb = 0
opt_stack_mb = 0
opt_mem_reserve_mb = 0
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
    nb = _malloc(new_cap * 4)
    if old_n > 0:
        _memcpy(nb, old, old_n * 4)
    _free(old)
    return nb

def grow_u8(old, old_n, new_cap):
    if 1 if new_cap <= 0 or new_cap > 268435456 else 0:
        _fprintf(stderr, "error: compiler buffer overflow\n")
        _exit(1)
    nb = _malloc(new_cap)
    if old_n > 0:
        _memcpy(nb, old, old_n)
    _free(old)
    return nb

def src_push(ch):
    global src, src_len, src_cap
    if src_len >= src_cap:
        src_cap = src_cap * 2
        src = grow_i32(src, src_len, src_cap)
    _Vi[src & 3][(src >> 2) + ((src_len := src_len + 1) - 1)] = ch

def pool_push(ch):
    global pool, pool_len, pool_cap
    if pool_len >= pool_cap:
        pool_cap = pool_cap * 2
        pool = grow_i32(pool, pool_len, pool_cap)
    _Vi[pool & 3][(pool >> 2) + ((pool_len := pool_len + 1) - 1)] = ch

def str_push(ch):
    global str_buf, str_len, str_cap
    if str_len >= str_cap:
        str_cap = str_cap * 2
        str_buf = grow_i32(str_buf, str_len, str_cap)
    _Vi[str_buf & 3][(str_buf >> 2) + ((str_len := str_len + 1) - 1)] = ch

def pool_eq(a, b):
    if a == b:
        return 1
    i = 0
    while 1:
        if _Vi[pool & 3][(pool >> 2) + a + i] != _Vi[pool & 3][(pool >> 2) + b + i]:
            return 0
        if _Vi[pool & 3][(pool >> 2) + a + i] == 0:
            return 1
        i += 1
    return 0

def id_bucket(off):
    return (off * 31 ^ off >> 4) & 4095

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    if _Vi[pool & 3][(pool >> 2) + a] != c0:
        return 0
    if c0 == 0:
        return 1
    if _Vi[pool & 3][(pool >> 2) + a + 1] != c1:
        return 0
    if c1 == 0:
        return 1
    if _Vi[pool & 3][(pool >> 2) + a + 2] != c2:
        return 0
    if c2 == 0:
        return 1
    if _Vi[pool & 3][(pool >> 2) + a + 3] != c3:
        return 0
    if c3 == 0:
        return 1
    if _Vi[pool & 3][(pool >> 2) + a + 4] != c4:
        return 0
    if c4 == 0:
        return 1
    if _Vi[pool & 3][(pool >> 2) + a + 5] != c5:
        return 0
    if c5 == 0:
        return 1
    if _Vi[pool & 3][(pool >> 2) + a + 6] != c6:
        return 0
    if c6 == 0:
        return 1
    if _Vi[pool & 3][(pool >> 2) + a + 7] != c7:
        return 0
    if c7 == 0:
        return 1
    if _Vi[pool & 3][(pool >> 2) + a + 8] != 0:
        return 0
    return 1

def c_kw_tok(start):
    c = _Vi[pool & 3][(pool >> 2) + start]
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
    c0 = _Vi[pool & 3][(pool >> 2) + start]
    i = _Vi[id_hhead & 3][(id_hhead >> 2) + h]
    while i >= 0:
        if 1 if (1 if _Vi[id_len & 3][(id_len >> 2) + i] == len and _Vi[pool & 3][(pool >> 2) + _Vi[id_off & 3][(id_off >> 2) + i]] == c0 else 0) and pool_eq(_Vi[id_off & 3][(id_off >> 2) + i], start) else 0:
            pool_len = start
            return i
        i = _Vi[id_hnext & 3][(id_hnext >> 2) + i]
    if n_id >= id_cap:
        id_cap = id_cap * 2
        id_hnext = grow_i32(id_hnext, n_id, id_cap)
        id_off = grow_i32(id_off, n_id, id_cap)
        id_len = grow_i32(id_len, n_id, id_cap)
        id_tok = grow_i32(id_tok, n_id, id_cap)
        id_mac = grow_i32(id_mac, n_id, id_cap)
    idx = ((n_id := n_id + 1) - 1)
    _Vi[id_off & 3][(id_off >> 2) + idx] = start
    _Vi[id_len & 3][(id_len >> 2) + idx] = len
    _Vi[id_tok & 3][(id_tok >> 2) + idx] = c_kw_tok(start)
    _Vi[id_mac & 3][(id_mac >> 2) + idx] = -1
    _Vi[id_hnext & 3][(id_hnext >> 2) + idx] = _Vi[id_hhead & 3][(id_hhead >> 2) + h]
    _Vi[id_hhead & 3][(id_hhead >> 2) + h] = idx
    return idx

def intern_existing(off):
    global id_hnext, id_off, id_len, id_tok, id_mac, n_id, id_cap
    h = 0
    k = 0
    while _Vi[pool & 3][(pool >> 2) + off + k] != 0:
        h = h * 31 + _Vi[pool & 3][(pool >> 2) + off + k] & 4095
        k += 1
    c0 = _Vi[pool & 3][(pool >> 2) + off]
    i = _Vi[id_hhead & 3][(id_hhead >> 2) + h]
    while i >= 0:
        if 1 if (1 if _Vi[id_len & 3][(id_len >> 2) + i] == k and _Vi[pool & 3][(pool >> 2) + _Vi[id_off & 3][(id_off >> 2) + i]] == c0 else 0) and pool_eq(_Vi[id_off & 3][(id_off >> 2) + i], off) else 0:
            return i
        i = _Vi[id_hnext & 3][(id_hnext >> 2) + i]
    if n_id >= id_cap:
        id_cap = id_cap * 2
        id_hnext = grow_i32(id_hnext, n_id, id_cap)
        id_off = grow_i32(id_off, n_id, id_cap)
        id_len = grow_i32(id_len, n_id, id_cap)
        id_tok = grow_i32(id_tok, n_id, id_cap)
        id_mac = grow_i32(id_mac, n_id, id_cap)
    idx = ((n_id := n_id + 1) - 1)
    _Vi[id_off & 3][(id_off >> 2) + idx] = off
    _Vi[id_len & 3][(id_len >> 2) + idx] = k
    _Vi[id_tok & 3][(id_tok >> 2) + idx] = c_kw_tok(off)
    _Vi[id_mac & 3][(id_mac >> 2) + idx] = -1
    _Vi[id_hnext & 3][(id_hnext >> 2) + idx] = _Vi[id_hhead & 3][(id_hhead >> 2) + h]
    _Vi[id_hhead & 3][(id_hhead >> 2) + h] = idx
    return idx

def ech(c):
    global ebuf, epos, ebuf_cap
    if epos >= ebuf_cap:
        ebuf_cap = ebuf_cap * 2
        ebuf = grow_i32(ebuf, epos, ebuf_cap)
    _Vi[ebuf & 3][(ebuf >> 2) + epos] = c
    epos += 1

def eend():
    ech(0)

def ecopy(off):
    global ebuf, epos, ebuf_cap
    i = 0
    while _Vi[ebuf & 3][(ebuf >> 2) + off + i] != 0:
        if epos >= ebuf_cap:
            ebuf_cap = ebuf_cap * 2
            ebuf = grow_i32(ebuf, epos, ebuf_cap)
        _Vi[ebuf & 3][(ebuf >> 2) + ((epos := epos + 1) - 1)] = _Vi[ebuf & 3][(ebuf >> 2) + off + i]
        i += 1

def epool(off):
    global ebuf, epos, ebuf_cap
    i = 0
    while _Vi[pool & 3][(pool >> 2) + off + i] != 0:
        if epos >= ebuf_cap:
            ebuf_cap = ebuf_cap * 2
            ebuf = grow_i32(ebuf, epos, ebuf_cap)
        _Vi[ebuf & 3][(ebuf >> 2) + ((epos := epos + 1) - 1)] = _Vi[pool & 3][(pool >> 2) + off + i]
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
        _M[out_buf + out_len] = c & 255
        out_len += 1
    else:
        _putchar(c)

def o_str(s):
    i = 0
    while _Vb[0][s + i] != 0:
        o_ch(_Vb[0][s + i] & 255)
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
    while _Vi[ebuf & 3][(ebuf >> 2) + off + i] != 0:
        o_ch(_Vi[ebuf & 3][(ebuf >> 2) + off + i])
        i += 1

def print_pool(off):
    i = 0
    while _Vi[pool & 3][(pool >> 2) + off + i] != 0:
        o_ch(_Vi[pool & 3][(pool >> 2) + off + i])
        i += 1

def is_py_kw(off):
    c = _Vi[pool & 3][(pool >> 2) + off]
    if c == 95:
        return 1
    if c == 118:
        return _Vi[pool & 3][(pool >> 2) + off + 1] == 95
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
        if pool_eq(_Vi[ext_name & 3][(ext_name >> 2) + i], name_off):
            return i
        i += 1
    return -1

def nl():
    global out_line
    if opt_compact:
        if 1 if out_len > 0 and _M[out_buf + (out_len - 1)] != 10 else 0:
            o_ch(10)
    else:
        _putchar(10)
        out_line += 1

def rec_line(c_ln):
    global lmap_py, lmap_c, n_lmap, lmap_cap
    if 1 if n_lmap == 0 or _Vi[lmap_c & 3][(lmap_c >> 2) + n_lmap - 1] != c_ln else 0:
        if n_lmap >= lmap_cap:
            lmap_cap = lmap_cap * 2
            lmap_py = grow_i32(lmap_py, n_lmap, lmap_cap)
            lmap_c = grow_i32(lmap_c, n_lmap, lmap_cap)
        _Vi[lmap_py & 3][(lmap_py >> 2) + n_lmap] = out_line + 1
        _Vi[lmap_c & 3][(lmap_c >> 2) + n_lmap] = c_ln
        n_lmap += 1

def err_str(off):
    i = off
    while _Vi[pool & 3][(pool >> 2) + i] != 0:
        _fprintf(stderr, "%c", _Vi[pool & 3][(pool >> 2) + i])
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
        if pool_eq(_Vi[arr & 3][(arr >> 2) + i], name_off):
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
        _Vi[eu_read & 3][(eu_read >> 2) + ((n_eu_read := n_eu_read + 1) - 1)] = name_off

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
        _Vi[eu_mod & 3][(eu_mod >> 2) + ((n_eu_mod := n_eu_mod + 1) - 1)] = name_off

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
    _Vi[ext_name & 3][(ext_name >> 2) + n_ext] = name_off
    _Vi[ext_mod & 3][(ext_mod >> 2) + n_ext] = mod_off
    _Vi[ext_ptr & 3][(ext_ptr >> 2) + n_ext] = is_ptr
    _Vi[ext_bt & 3][(ext_bt >> 2) + n_ext] = bt
    n_ext += 1

def ensure_mod_import(mod_off):
    global n_imp
    i = 0
    while i < n_imp:
        if pool_eq(_Vi[imp_mod & 3][(imp_mod >> 2) + i], mod_off):
            return
        i += 1
    if n_imp >= 64:
        err_loc()
        _fprintf(stderr, "too many imported modules (limit 64)\n")
        _exit(1)
    _Vi[imp_mod & 3][(imp_mod >> 2) + n_imp] = mod_off
    n_imp += 1
    o_str(_str(b"import "))
    print_pool(mod_off)
    nl()

def e_raw_py_ident(off):
    if is_py_kw(off):
        ech(118)
        ech(95)
    elif _Vi[pool & 3][(pool >> 2) + off] == 95:
        _fprintf(stderr, "internal compiler error: unescaped user identifier\n")
        _exit(1)
    epool(off)

def e_py_ident(off):
    li = find_loc(off)
    if inl_sp > 0:
        if 1 if li >= 0 and _Vi[loc_py & 3][(loc_py >> 2) + li] < 0 else 0:
            e_s6(103, 108, 111, 98, 97, 108)
            e_s6(115, 40, 41, 91, 39, 0)
            e_raw_py_ident(off)
            ech(39)
            ech(93)
            return
        if find_glb(off) < 0:
            ei = find_ext(off)
            if ei >= 0:
                epool(_Vi[ext_mod & 3][(ext_mod >> 2) + ei])
                ech(46)
        e_raw_py_ident(off)
        return
    if li >= 0:
        if _Vi[loc_py & 3][(loc_py >> 2) + li] >= 0:
            epool(_Vi[loc_py & 3][(loc_py >> 2) + li])
            return
        e_raw_py_ident(off)
        return
    if find_glb(off) < 0:
        _L1_ei = find_ext(off)
        if _L1_ei >= 0:
            epool(_Vi[ext_mod & 3][(ext_mod >> 2) + _L1_ei])
            ech(46)
    e_raw_py_ident(off)

def print_py_ident(off):
    li = find_loc(off)
    if li >= 0:
        if _Vi[loc_py & 3][(loc_py >> 2) + li] >= 0:
            print_pool(_Vi[loc_py & 3][(loc_py >> 2) + li])
            return
        if is_py_kw(off):
            o_str(_str(b"v_"))
        print_pool(off)
        return
    if find_glb(off) < 0:
        ei = find_ext(off)
        if ei >= 0:
            print_pool(_Vi[ext_mod & 3][(ext_mod >> 2) + ei])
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
        c = _Vi[str_buf & 3][(str_buf >> 2) + i] & 255
        if 1 if c == 0 or c >= 128 else 0:
            return 0
        i += 1
    return 1

def e_py_str_body():
    ech(34)
    i = 0
    while i < str_len:
        c = _Vi[str_buf & 3][(str_buf >> 2) + i] & 255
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
    return _Vi[pool & 3][(pool >> 2) + p] if cur_in_pool else _Vi[src & 3][(src >> 2) + p]

def parse_esc():
    global src_pos
    c = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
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
        while 1 if (1 if (1 if k < 2 and src_pos < src_len else 0) and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) >= 48 else 0) and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) <= 55 else 0:
            v = v * 8 + ((_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) - 48)
            src_pos += 1
            k += 1
        return v & 255
    if c == 120:
        _L1_v = 0
        while 1 if src_pos < src_len and is_hex(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) else 0:
            _L1_v = _L1_v * 16 + hex_val(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos])
            src_pos += 1
        return _L1_v & 255
    return c

def find_mac(name_off):
    i = 0
    while i < n_mac:
        if pool_eq(_Vi[mac_name & 3][(mac_name >> 2) + i], name_off):
            return i
        i += 1
    return -1

def is_mac_def(name_off):
    i = find_mac(name_off)
    if 1 if i >= 0 and _Vi[mac_def & 3][(mac_def >> 2) + i] else 0:
        return 1
    return 0

def def_mac_text(name_off, body_off, body_len):
    global mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap
    i = find_mac(name_off)
    if i >= 0:
        _Vi[mac_body & 3][(mac_body >> 2) + i] = body_off
        _Vi[mac_blen & 3][(mac_blen >> 2) + i] = body_len
        _Vi[mac_def & 3][(mac_def >> 2) + i] = 1
        return
    if n_mac >= mac_cap:
        mac_cap = mac_cap * 2
        mac_name = grow_i32(mac_name, n_mac, mac_cap)
        mac_body = grow_i32(mac_body, n_mac, mac_cap)
        mac_blen = grow_i32(mac_blen, n_mac, mac_cap)
        mac_def = grow_i32(mac_def, n_mac, mac_cap)
        mac_busy = grow_i32(mac_busy, n_mac, mac_cap)
    mid = intern_existing(name_off)
    _Vi[id_mac & 3][(id_mac >> 2) + mid] = n_mac
    _Vi[mac_name & 3][(mac_name >> 2) + n_mac] = _Vi[id_off & 3][(id_off >> 2) + mid]
    _Vi[mac_body & 3][(mac_body >> 2) + n_mac] = body_off
    _Vi[mac_blen & 3][(mac_blen >> 2) + n_mac] = body_len
    _Vi[mac_def & 3][(mac_def >> 2) + n_mac] = 1
    _Vi[mac_busy & 3][(mac_busy >> 2) + n_mac] = 0
    n_mac += 1

def def_mac_cstr(name, body):
    ns = pool_len
    i = 0
    while _Vb[0][name + i] != 0:
        pool_push(_Vb[0][name + i] & 255)
        i += 1
    pool_push(0)
    bs = pool_len
    bl = 0
    while _Vb[0][body + bl] != 0:
        pool_push(_Vb[0][body + bl] & 255)
        bl += 1
    pool_push(0)
    def_mac_text(ns, bs, bl)

def undef_mac(name_off):
    i = find_mac(name_off)
    if i >= 0:
        _Vi[mac_def & 3][(mac_def >> 2) + i] = 0

def pp_skip_hspace():
    global src_pos
    while 1 if src_pos < src_len and (1 if _Vi[src & 3][(src >> 2) + src_pos] == 32 or _Vi[src & 3][(src >> 2) + src_pos] == 9 else 0) else 0:
        src_pos += 1

def pp_skip_line():
    global src_pos, src_line
    while 1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] != 10 else 0:
        src_pos += 1
    if src_pos < src_len:
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src_pos
    start = pool_len
    while 1 if src_pos < src_len and (1 if is_alpha(_Vi[src & 3][(src >> 2) + src_pos]) or is_digit(_Vi[src & 3][(src >> 2) + src_pos]) else 0) else 0:
        pool_push(_Vi[src & 3][(src >> 2) + src_pos])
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
        if 1 if c == 32 or c == 9 else 0:
            src_pos += 1
            continue
        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 10 else 0:
            src_pos += 2
            src_line += 1
            continue
        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 13 else 0) and _Vi[src & 3][(src >> 2) + src_pos + 2] == 10 else 0:
            src_pos += 3
            src_line += 1
            continue
        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if _Vi[src & 3][(src >> 2) + src_pos] == 42 and _Vi[src & 3][(src >> 2) + src_pos + 1] == 47 else 0) else 1) else 0:
                if _Vi[src & 3][(src >> 2) + src_pos] == 10:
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
    c = _Vi[src & 3][(src >> 2) + src_pos]
    if 1 if c == 10 or c == 13 else 0:
        return 1
    if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 47 else 0:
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
    c = _Vi[src & 3][(src >> 2) + src_pos]
    if c == 40:
        src_pos += 1
        v = pp_e_tern()
        if pp_err:
            return 0
        pp_skip_hws()
        if 1 if pp_at_eol() or _Vi[src & 3][(src >> 2) + src_pos] != 41 else 0:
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
        if _Vi[src & 3][(src >> 2) + src_pos] == 92:
            src_pos += 1
            if pp_at_eol():
                pp_fail(_str(b"unterminated escape in character literal"))
                return 0
            _L1_v = parse_esc()
        else:
            _L1_v = _Vi[src & 3][(src >> 2) + src_pos]
            src_pos += 1
        if 1 if src_pos >= src_len or _Vi[src & 3][(src >> 2) + src_pos] != 39 else 0:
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
        if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if _Vi[src & 3][(src >> 2) + src_pos + 1] == 120 or _Vi[src & 3][(src >> 2) + src_pos + 1] == 88 else 0) else 0:
            is_hex_lit = 1
            src_pos += 2
            if 1 if src_pos >= src_len or (0 if is_hex(_Vi[src & 3][(src >> 2) + src_pos]) else 1) else 0:
                pp_fail(_str(b"invalid hex literal in preprocessor expression"))
                return 0
            while 1 if src_pos < src_len and is_hex(_Vi[src & 3][(src >> 2) + src_pos]) else 0:
                d = hex_val(_Vi[src & 3][(src >> 2) + src_pos])
                _L2_v = _i32(_u32(_L2_v) << 4 | _u32(d))
                src_pos += 1
            if _u32(_L2_v) >= 0x80000000:
                hi_bit = 1
        elif c == 48:
            is_hex_lit = 1
            while 1 if (1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] >= 48 else 0) and _Vi[src & 3][(src >> 2) + src_pos] <= 55 else 0:
                _L3_d = _Vi[src & 3][(src >> 2) + src_pos] - 48
                _L2_v = _i32(_u32(_L2_v) << 3 | _u32(_L3_d))
                src_pos += 1
            if 1 if src_pos < src_len and (1 if _Vi[src & 3][(src >> 2) + src_pos] == 56 or _Vi[src & 3][(src >> 2) + src_pos] == 57 else 0) else 0:
                pp_fail(_str(b"invalid octal literal in preprocessor expression"))
                return 0
            if _u32(_L2_v) >= 0x80000000:
                hi_bit = 1
        else:
            while 1 if src_pos < src_len and is_digit(_Vi[src & 3][(src >> 2) + src_pos]) else 0:
                _L4_d = _Vi[src & 3][(src >> 2) + src_pos] - 48
                _L2_v = _i32(_u32(_L2_v) * 10 + _u32(_L4_d))
                src_pos += 1
        u_cnt = 0
        l_cnt = 0
        while 1 if src_pos < src_len and (1 if (1 if (1 if _Vi[src & 3][(src >> 2) + src_pos] == 117 or _Vi[src & 3][(src >> 2) + src_pos] == 85 else 0) or _Vi[src & 3][(src >> 2) + src_pos] == 108 else 0) or _Vi[src & 3][(src >> 2) + src_pos] == 76 else 0) else 0:
            if 1 if _Vi[src & 3][(src >> 2) + src_pos] == 117 or _Vi[src & 3][(src >> 2) + src_pos] == 85 else 0:
                u_cnt += 1
            else:
                l_cnt += 1
            src_pos += 1
        if 1 if u_cnt > 1 or l_cnt > 2 else 0:
            pp_fail(_str(b"unsupported integer literal suffix in preprocessor expression"))
            return 0
        if 1 if src_pos < src_len and (1 if (1 if is_alpha(_Vi[src & 3][(src >> 2) + src_pos]) or is_digit(_Vi[src & 3][(src >> 2) + src_pos]) else 0) or _Vi[src & 3][(src >> 2) + src_pos] == 46 else 0) else 0:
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
            if 1 if (0 if pp_at_eol() else 1) and _Vi[src & 3][(src >> 2) + src_pos] == 40 else 0:
                has_p = 1
                src_pos += 1
                pp_skip_hws()
            if 1 if pp_at_eol() or (0 if is_alpha(_Vi[src & 3][(src >> 2) + src_pos]) else 1) else 0:
                pp_fail(_str(b"expected macro name after 'defined'"))
                return 0
            mid = pp_read_ident()
            res = is_mac_def(mid)
            pool_len = spl
            if has_p:
                pp_skip_hws()
                if 1 if pp_at_eol() or _Vi[src & 3][(src >> 2) + src_pos] != 41 else 0:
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
    c = _Vi[src & 3][(src >> 2) + src_pos]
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
        c2 = _Vi[src & 3][(src >> 2) + src_pos + 1] if src_pos + 1 < src_len else 0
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
        c2 = _Vi[src & 3][(src >> 2) + src_pos + 1] if src_pos + 1 < src_len else 0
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
        c2 = _Vi[src & 3][(src >> 2) + src_pos + 1] if src_pos + 1 < src_len else 0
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
        c2 = _Vi[src & 3][(src >> 2) + src_pos + 1] if src_pos + 1 < src_len else 0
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
        if _Vi[src & 3][(src >> 2) + src_pos] == 94:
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
        c2 = _Vi[src & 3][(src >> 2) + src_pos + 1] if src_pos + 1 < src_len else 0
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
        c2 = _Vi[src & 3][(src >> 2) + src_pos + 1] if src_pos + 1 < src_len else 0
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
        c = _Vi[src & 3][(src >> 2) + src_pos]
        c2 = _Vi[src & 3][(src >> 2) + src_pos + 1] if src_pos + 1 < src_len else 0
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
    if 1 if (0 if pp_at_eol() else 1) and _Vi[src & 3][(src >> 2) + src_pos] == 63 else 0:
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
        if 1 if pp_at_eol() or _Vi[src & 3][(src >> 2) + src_pos] != 58 else 0:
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
    _Vi[if_exp_buf & 3][(if_exp_buf >> 2) + ((if_exp_len := if_exp_len + 1) - 1)] = ch

def pp_expand_buf(is_pool, buf, start, end):
    global pool_len
    i = start
    while i < end:
        c = _Vi[pool & 3][(pool >> 2) + i] if is_pool else _Vi[buf & 3][(buf >> 2) + i]
        if 1 if c == 39 or c == 34 else 0:
            q = c
            if_exp_push(c)
            i += 1
            while i < end:
                ch = _Vi[pool & 3][(pool >> 2) + i] if is_pool else _Vi[buf & 3][(buf >> 2) + i]
                i += 1
                if_exp_push(ch)
                if 1 if ch == 92 and i < end else 0:
                    ch2 = _Vi[pool & 3][(pool >> 2) + i] if is_pool else _Vi[buf & 3][(buf >> 2) + i]
                    i += 1
                    if_exp_push(ch2)
                elif ch == q:
                    break
            continue
        if is_alpha(c):
            spl = pool_len
            v_is = i
            while i < end:
                _L1_ch = _Vi[pool & 3][(pool >> 2) + i] if is_pool else _Vi[buf & 3][(buf >> 2) + i]
                if 1 if (0 if is_alpha(_L1_ch) else 1) and (0 if is_digit(_L1_ch) else 1) else 0:
                    break
                pool_push(_L1_ch)
                i += 1
            pool_push(0)
            if pool_eq_lit(spl, 100, 101, 102, 105, 110, 101, 100, 0):
                pool_len = spl
                k = v_is
                while k < i:
                    if_exp_push(_Vi[pool & 3][(pool >> 2) + k] if is_pool else _Vi[buf & 3][(buf >> 2) + k])
                    k += 1
                while i < end:
                    _L2_ch = _Vi[pool & 3][(pool >> 2) + i] if is_pool else _Vi[buf & 3][(buf >> 2) + i]
                    if 1 if _L2_ch != 32 and _L2_ch != 9 else 0:
                        break
                    if_exp_push(_L2_ch)
                    i += 1
                if 1 if i < end and (_Vi[pool & 3][(pool >> 2) + i] if is_pool else _Vi[buf & 3][(buf >> 2) + i]) == 40 else 0:
                    if_exp_push(40)
                    i += 1
                    while i < end:
                        _L3_ch = _Vi[pool & 3][(pool >> 2) + i] if is_pool else _Vi[buf & 3][(buf >> 2) + i]
                        if 1 if _L3_ch != 32 and _L3_ch != 9 else 0:
                            break
                        if_exp_push(_L3_ch)
                        i += 1
                while i < end:
                    _L4_ch = _Vi[pool & 3][(pool >> 2) + i] if is_pool else _Vi[buf & 3][(buf >> 2) + i]
                    if 1 if (0 if is_alpha(_L4_ch) else 1) and (0 if is_digit(_L4_ch) else 1) else 0:
                        break
                    if_exp_push(_L4_ch)
                    i += 1
                continue
            midx = find_mac(spl)
            pool_len = spl
            if 1 if (1 if midx >= 0 and _Vi[mac_def & 3][(mac_def >> 2) + midx] else 0) and (0 if _Vi[mac_busy & 3][(mac_busy >> 2) + midx] else 1) else 0:
                _Vi[mac_busy & 3][(mac_busy >> 2) + midx] = 1
                if if_exp_len > 0:
                    if_exp_push(32)
                pp_expand_buf(1, buf, _Vi[mac_body & 3][(mac_body >> 2) + midx], _Vi[mac_body & 3][(mac_body >> 2) + midx] + _Vi[mac_blen & 3][(mac_blen >> 2) + midx])
                if_exp_push(32)
                _Vi[mac_busy & 3][(mac_busy >> 2) + midx] = 0
            else:
                _L5_k = v_is
                while _L5_k < i:
                    if_exp_push(_Vi[pool & 3][(pool >> 2) + _L5_k] if is_pool else _Vi[buf & 3][(buf >> 2) + _L5_k])
                    _L5_k += 1
            continue
        if_exp_push(c)
        i += 1

def pp_eval_if():
    global src, src_pos, src_len, src_line, pp_allow_undef, pp_err, pp_report_err, pp_eval_live, pp_uns, cur_in_pool, if_exp_buf, if_exp_len, if_exp_cap
    rcap = 4096
    if_raw = _malloc(rcap * 4)
    rlen = 0
    pp_err = 0
    pp_report_err = 1
    pp_skip_hws()
    while 1 if (0 if pp_err else 1) and (0 if pp_at_eol() else 1) else 0:
        c = _Vi[src & 3][(src >> 2) + src_pos]
        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 10 else 0:
            src_pos += 2
            src_line += 1
            continue
        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 13 else 0) and _Vi[src & 3][(src >> 2) + src_pos + 2] == 10 else 0:
            src_pos += 3
            src_line += 1
            continue
        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if _Vi[src & 3][(src >> 2) + src_pos] == 42 and _Vi[src & 3][(src >> 2) + src_pos + 1] == 47 else 0) else 1) else 0:
                if _Vi[src & 3][(src >> 2) + src_pos] == 10:
                    src_line += 1
                src_pos += 1
            if src_pos + 1 < src_len:
                src_pos += 2
                if rlen >= rcap:
                    rcap = rcap * 2
                    if_raw = grow_i32(if_raw, rlen, rcap)
                _Vi[if_raw & 3][(if_raw >> 2) + ((rlen := rlen + 1) - 1)] = 32
            else:
                src_pos = src_len
                pp_fail(_str(b"unterminated comment in #if"))
            continue
        if 1 if c == 39 or c == 34 else 0:
            q = c
            if rlen >= rcap:
                rcap = rcap * 2
                if_raw = grow_i32(if_raw, rlen, rcap)
            _Vi[if_raw & 3][(if_raw >> 2) + ((rlen := rlen + 1) - 1)] = c
            src_pos += 1
            while 1 if (1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] != 10 else 0) and _Vi[src & 3][(src >> 2) + src_pos] != 13 else 0:
                ch = _Vi[src & 3][(src >> 2) + ((src_pos := src_pos + 1) - 1)]
                if rlen >= rcap:
                    rcap = rcap * 2
                    if_raw = grow_i32(if_raw, rlen, rcap)
                _Vi[if_raw & 3][(if_raw >> 2) + ((rlen := rlen + 1) - 1)] = ch
                if 1 if (1 if ch == 92 and src_pos < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos] != 10 else 0:
                    if rlen >= rcap:
                        rcap = rcap * 2
                        if_raw = grow_i32(if_raw, rlen, rcap)
                    _Vi[if_raw & 3][(if_raw >> 2) + ((rlen := rlen + 1) - 1)] = _Vi[src & 3][(src >> 2) + ((src_pos := src_pos + 1) - 1)]
                elif ch == q:
                    break
            continue
        if rlen >= rcap:
            rcap = rcap * 2
            if_raw = grow_i32(if_raw, rlen, rcap)
        _Vi[if_raw & 3][(if_raw >> 2) + ((rlen := rlen + 1) - 1)] = c
        src_pos += 1
    if_exp_cap = 16384
    if_exp_buf = _malloc(if_exp_cap * 4)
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
    _free(if_raw)
    _free(if_exp_buf)
    if_exp_buf = 0
    return v != 0

def pool_eq_cstr(a, b):
    i = 0
    while _Vb[0][b + i] != 0:
        if _Vi[pool & 3][(pool >> 2) + a + i] != _Vb[0][b + i] & 255:
            return 0
        i += 1
    return 1 if _Vi[pool & 3][(pool >> 2) + a + i] == 0 else 0

def add_td_cstr(nm, bt):
    noff = pool_len
    i = 0
    while _Vb[0][nm + i] != 0:
        pool_push(_Vb[0][nm + i] & 255)
        i += 1
    pool_push(0)
    add_td(_Vi[id_off & 3][(id_off >> 2) + intern_existing(noff)], bt, 0)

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
    while _Vb[0][suf + i] != 0:
        pool_push(_Vb[0][suf + i] & 255)
        i += 1
    pool_push(0)
    boff = pool_len
    pool_push(34)
    i = 0
    while _Vb[0][lenmod + i] != 0:
        pool_push(_Vb[0][lenmod + i] & 255)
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
    while _Vb[0][convs + ci] != 0:
        c = _Vb[0][convs + ci] & 255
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
    cur_act = 1 if pp_sp == 0 or _Vi[pp_active & 3][(pp_active >> 2) + pp_sp - 1] else 0
    if pool_eq_lit(dir, 105, 102, 100, 101, 102, 0, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        a = 1 if (1 if cur_act and is_mac_def(id) else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        _Vi[pp_active & 3][(pp_active >> 2) + pp_sp] = a
        _Vi[pp_taken & 3][(pp_taken >> 2) + pp_sp] = a
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 110, 100, 101, 102, 0, 0):
        pp_skip_hspace()
        _L1_id = pp_read_ident()
        _L2_a = 1 if (1 if cur_act and (0 if is_mac_def(_L1_id) else 1) else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        _Vi[pp_active & 3][(pp_active >> 2) + pp_sp] = _L2_a
        _Vi[pp_taken & 3][(pp_taken >> 2) + pp_sp] = _L2_a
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
        _Vi[pp_active & 3][(pp_active >> 2) + pp_sp] = _L3_a
        _Vi[pp_taken & 3][(pp_taken >> 2) + pp_sp] = _L3_a
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 105, 102, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = _Vi[pp_active & 3][(pp_active >> 2) + pp_sp - 2] if pp_sp > 1 else 1
            if 1 if parent and (0 if _Vi[pp_taken & 3][(pp_taken >> 2) + pp_sp - 1] else 1) else 0:
                _L4_cond = pp_eval_if()
                _Vi[pp_active & 3][(pp_active >> 2) + pp_sp - 1] = 1 if _L4_cond else 0
                if _L4_cond:
                    _Vi[pp_taken & 3][(pp_taken >> 2) + pp_sp - 1] = 1
            else:
                _Vi[pp_active & 3][(pp_active >> 2) + pp_sp - 1] = 0
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if pp_sp > 0:
            _L5_parent = _Vi[pp_active & 3][(pp_active >> 2) + pp_sp - 2] if pp_sp > 1 else 1
            _Vi[pp_active & 3][(pp_active >> 2) + pp_sp - 1] = 1 if (1 if _L5_parent and (0 if _Vi[pp_taken & 3][(pp_taken >> 2) + pp_sp - 1] else 1) else 0) else 0
            _Vi[pp_taken & 3][(pp_taken >> 2) + pp_sp - 1] = 1
    elif pool_eq_lit(dir, 101, 110, 100, 105, 102, 0, 0, 0):
        if pp_sp > 0:
            pp_sp -= 1
    elif pool_eq_lit(dir, 100, 101, 102, 105, 110, 101, 0, 0):
        if cur_act:
            pp_skip_hspace()
            if 1 if pp_at_eol() or (0 if is_alpha(_Vi[src & 3][(src >> 2) + src_pos]) else 1) else 0:
                err_loc()
                _fprintf(stderr, "expected macro name after '#define'\n")
                err_count += 1
            else:
                _L6_id = pp_read_ident()
                if 1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] == 40 else 0:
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
                        c = _Vi[src & 3][(src >> 2) + src_pos]
                        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 10 else 0:
                            src_pos += 2
                            src_line += 1
                            continue
                        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 13 else 0) and _Vi[src & 3][(src >> 2) + src_pos + 2] == 10 else 0:
                            src_pos += 3
                            src_line += 1
                            continue
                        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos + 1] == 42 else 0:
                            src_pos += 2
                            while 1 if src_pos + 1 < src_len and (0 if (1 if _Vi[src & 3][(src >> 2) + src_pos] == 42 and _Vi[src & 3][(src >> 2) + src_pos + 1] == 47 else 0) else 1) else 0:
                                if _Vi[src & 3][(src >> 2) + src_pos] == 10:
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
                            while 1 if (1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] != 10 else 0) and _Vi[src & 3][(src >> 2) + src_pos] != 13 else 0:
                                ch = _Vi[src & 3][(src >> 2) + ((src_pos := src_pos + 1) - 1)]
                                pool_push(ch)
                                if 1 if (1 if ch == 92 and src_pos < src_len else 0) and _Vi[src & 3][(src >> 2) + src_pos] != 10 else 0:
                                    pool_push(_Vi[src & 3][(src >> 2) + ((src_pos := src_pos + 1) - 1)])
                                elif ch == q:
                                    break
                            continue
                        pool_push(c)
                        src_pos += 1
                    while 1 if pool_len > bs and (1 if _Vi[pool & 3][(pool >> 2) + pool_len - 1] == 32 or _Vi[pool & 3][(pool >> 2) + pool_len - 1] == 9 else 0) else 0:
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
            if 1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] == 34 else 0:
                src_pos += 1
                fname = _malloc(256)
                fl = 0
                while 1 if (1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] != 34 else 0) and fl < 250 else 0:
                    _M[fname + fl] = _Vi[src & 3][(src >> 2) + src_pos] & 255
                    fl += 1
                    src_pos += 1
                _M[fname + fl] = 0
                inc_line = src_line
                if 1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] == 34 else 0:
                    src_pos += 1
                pp_skip_line()
                base = 0
                k = 0
                while k < fl:
                    if 1 if _M[fname + k] == 47 or _M[fname + k] == 92 else 0:
                        base = k + 1
                    k += 1
                mod_off = pool_len
                k = base
                while 1 if k < fl and _M[fname + k] != 46 else 0:
                    pool_push(_M[fname + k])
                    k += 1
                pool_push(0)
                hfile_off = pool_len
                k = 0
                while k < fl:
                    pool_push(_M[fname + k])
                    k += 1
                pool_push(0)
                fp = 0
                pbuf = _malloc(512)
                last_sl = -1
                k = 0
                while _Vi[pool & 3][(pool >> 2) + cur_file + k] != 0:
                    if 1 if _Vi[pool & 3][(pool >> 2) + cur_file + k] == 47 or _Vi[pool & 3][(pool >> 2) + cur_file + k] == 92 else 0:
                        last_sl = k
                    k += 1
                if 1 if last_sl >= 0 and _M[fname + 0] != 47 else 0:
                    pl = 0
                    k = 0
                    while 1 if k <= last_sl and pl < 250 else 0:
                        _M[pbuf + ((pl := pl + 1) - 1)] = _Vi[pool & 3][(pool >> 2) + cur_file + k] & 255
                        k += 1
                    k = 0
                    while 1 if k < fl and pl < 500 else 0:
                        _M[pbuf + ((pl := pl + 1) - 1)] = _M[fname + ((k := k + 1) - 1)]
                    _M[pbuf + pl] = 0
                    fp = ___fopen_r(pbuf)
                if fp == 0:
                    fp = ___fopen_r(fname)
                ii = 0
                while 1 if fp == 0 and ii < n_inc else 0:
                    _L8_pl = 0
                    d = _Vi[inc_dirs & 3][(inc_dirs >> 2) + ii]
                    while 1 if _Vi[pool & 3][(pool >> 2) + d] != 0 and _L8_pl < 250 else 0:
                        _M[pbuf + ((_L8_pl := _L8_pl + 1) - 1)] = _Vi[pool & 3][(pool >> 2) + ((d := d + 1) - 1)] & 255
                    if 1 if _L8_pl > 0 and _M[pbuf + (_L8_pl - 1)] != 47 else 0:
                        _M[pbuf + ((_L8_pl := _L8_pl + 1) - 1)] = 47
                    k = 0
                    while 1 if k < fl and _L8_pl < 500 else 0:
                        _M[pbuf + ((_L8_pl := _L8_pl + 1) - 1)] = _M[fname + ((k := k + 1) - 1)]
                    _M[pbuf + _L8_pl] = 0
                    fp = ___fopen_r(pbuf)
                    ii += 1
                _free(pbuf)
                _free(fname)
                if fp == 0:
                    err_str(cur_file)
                    _fprintf(stderr, ":%d: error: cannot open include file '", inc_line)
                    err_str(hfile_off)
                    _fprintf(stderr, "'\n")
                    _exit(1)
                hcap = 65536
                hbuf = _malloc(hcap * 4)
                hlen = 0
                while 1:
                    _L9_ch = ___fgetc(fp)
                    if _L9_ch < 0:
                        break
                    if hlen >= hcap:
                        hcap = hcap * 2
                        hbuf = grow_i32(hbuf, hlen, hcap)
                    _Vi[hbuf & 3][(hbuf >> 2) + hlen] = _L9_ch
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
                _free(hbuf)
                return
            elif 1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] == 60 else 0:
                src_pos += 1
                hstart = pool_len
                while 1 if (1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] != 62 else 0) and _Vi[src & 3][(src >> 2) + src_pos] != 10 else 0:
                    pool_push(_Vi[src & 3][(src >> 2) + src_pos])
                    src_pos += 1
                pool_push(0)
                if 1 if src_pos < src_len and _Vi[src & 3][(src >> 2) + src_pos] == 62 else 0:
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
    if 1 if _Vi[pool & 3][(pool >> 2) + a] != 95 or _Vi[pool & 3][(pool >> 2) + a + 1] != 95 else 0:
        return 0
    if 1 if (1 if _Vi[pool & 3][(pool >> 2) + a + 2] != 98 or _Vi[pool & 3][(pool >> 2) + a + 3] != 105 else 0) or _Vi[pool & 3][(pool >> 2) + a + 4] != 116 else 0:
        return 0
    if 1 if (1 if _Vi[pool & 3][(pool >> 2) + a + 5] != 119 or _Vi[pool & 3][(pool >> 2) + a + 6] != 105 else 0) or _Vi[pool & 3][(pool >> 2) + a + 7] != 100 else 0:
        return 0
    if 1 if (1 if _Vi[pool & 3][(pool >> 2) + a + 8] != 116 or _Vi[pool & 3][(pool >> 2) + a + 9] != 104 else 0) or _Vi[pool & 3][(pool >> 2) + a + 10] != 0 else 0:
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
    tok = _Vi[ft_tok & 3][(ft_tok >> 2) + idx]
    src_line = _Vi[ft_line & 3][(ft_line >> 2) + idx]
    if tok == 2:
        off = _Vi[ft_id & 3][(ft_id >> 2) + idx]
        str_len = _Vi[ft_num & 3][(ft_num >> 2) + idx]
        while str_cap < str_len:
            str_cap = str_cap * 2
            str_buf = grow_i32(str_buf, 0, str_cap)
        k = 0
        while k < str_len:
            _Vi[str_buf & 3][(str_buf >> 2) + k] = _Vi[ft_sbuf & 3][(ft_sbuf >> 2) + off + k]
            k += 1
        tok_num = 0
        tok_id = 0
        tok_is_uns = 0
        tok_num_str = -1
    else:
        tok_num = _Vi[ft_num & 3][(ft_num >> 2) + idx]
        tok_id = _Vi[ft_id & 3][(ft_id >> 2) + idx]
        tok_is_uns = _Vi[ft_uns & 3][(ft_uns >> 2) + idx]
        tok_num_str = _Vi[ft_nstr & 3][(ft_nstr >> 2) + idx]

def inl_load(idx):
    global src_line, tok, tok_num, tok_id, tok_is_uns, tok_num_str
    tok = _Vi[inl_tok & 3][(inl_tok >> 2) + idx]
    tok_num = _Vi[inl_num & 3][(inl_num >> 2) + idx]
    tok_id = _Vi[inl_id & 3][(inl_id >> 2) + idx]
    tok_is_uns = _Vi[inl_uns & 3][(inl_uns >> 2) + idx]
    tok_num_str = _Vi[inl_nstr & 3][(inl_nstr >> 2) + idx]
    src_line = _Vi[inl_line & 3][(inl_line >> 2) + idx]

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
        return _Vi[inl_pos_st & 3][(inl_pos_st >> 2) + inl_sp - 1]
    return ft_pos

def cur_tok_end():
    if inl_sp > 0:
        return _Vi[inl_end_st & 3][(inl_end_st >> 2) + inl_sp - 1]
    return n_ft

def tok_at(p):
    if inl_sp > 0:
        return _Vi[inl_tok & 3][(inl_tok >> 2) + p]
    return _Vi[ft_tok & 3][(ft_tok >> 2) + p]

def tok_restore(pos):
    if inl_sp > 0:
        _Vi[inl_pos_st & 3][(inl_pos_st >> 2) + inl_sp - 1] = pos
        inl_load(pos - 1)
    else:
        ft_restore(pos)

def is_assign_op(t):
    return 1 if (1 if (1 if t == 61 or (1 if t >= 30 and t <= 36 else 0) else 0) or (1 if t >= 141 and t <= 143 else 0) else 0) else 0

def next_tok():
    global src_pos, src_len, src_line, pool, pool_len, pool_cap, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, cur_in_pool, cur_mac, in_sp, ft_pos, err_count
    if inl_sp > 0:
        ip = _Vi[inl_pos_st & 3][(inl_pos_st >> 2) + inl_sp - 1]
        if ip < _Vi[inl_end_st & 3][(inl_end_st >> 2) + inl_sp - 1]:
            inl_load(ip)
            _Vi[inl_pos_st & 3][(inl_pos_st >> 2) + inl_sp - 1] = ip + 1
        else:
            tok = 59
        return
    if ft_mode:
        if ft_pos < n_ft:
            fi = ((ft_pos := ft_pos + 1) - 1)
            tok = _Vi[ft_tok & 3][(ft_tok >> 2) + fi]
            src_line = _Vi[ft_line & 3][(ft_line >> 2) + fi]
            if tok != 2:
                tok_num = _Vi[ft_num & 3][(ft_num >> 2) + fi]
                tok_id = _Vi[ft_id & 3][(ft_id >> 2) + fi]
                tok_is_uns = _Vi[ft_uns & 3][(ft_uns >> 2) + fi]
                tok_num_str = _Vi[ft_nstr & 3][(ft_nstr >> 2) + fi]
                return
            ft_load(fi)
        else:
            tok = 0
        return
    while 1:
        while 1:
            while src_pos < src_len:
                wc = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
                if _Vi[ch_cls & 3][(ch_cls >> 2) + (wc & 255)] != 1:
                    break
                if 1 if wc == 10 and in_sp == 0 else 0:
                    src_line += 1
                src_pos += 1
            if src_pos >= src_len:
                if in_sp > 0:
                    _Vi[mac_busy & 3][(mac_busy >> 2) + cur_mac] = 0
                    in_sp -= 1
                    cur_in_pool = _Vi[in_is_pool & 3][(in_is_pool >> 2) + in_sp]
                    src_pos = _Vi[in_pos & 3][(in_pos >> 2) + in_sp]
                    src_len = _Vi[in_end & 3][(in_end >> 2) + in_sp]
                    cur_mac = _Vi[in_mac & 3][(in_mac >> 2) + in_sp]
                    continue
                tok = 0
                return
            if 1 if in_sp == 0 and _Vi[src & 3][(src >> 2) + src_pos] == 35 else 0:
                handle_pp()
                continue
            if 1 if (1 if in_sp == 0 and pp_sp > 0 else 0) and (0 if _Vi[pp_active & 3][(pp_active >> 2) + pp_sp - 1] else 1) else 0:
                pp_skip_line()
                continue
            if 1 if (1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 47 and src_pos + 1 < src_len else 0) and ((_ia0 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia0] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia0])[-1] == 47 else 0:
                while 1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) != 10 else 0:
                    src_pos += 1
                continue
            if 1 if (1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 47 and src_pos + 1 < src_len else 0) and ((_ia1 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia1] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia1])[-1] == 42 else 0:
                src_pos += 2
                while 1 if src_pos + 1 < src_len and (0 if (1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 42 and ((_ia2 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia2] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia2])[-1] == 47 else 0) else 1) else 0:
                    if 1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 10 and in_sp == 0 else 0:
                        src_line += 1
                    src_pos += 1
                if src_pos + 1 < src_len:
                    src_pos += 2
                continue
            break
        c = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
        if 1 if _Vi[ch_cls & 3][(ch_cls >> 2) + (c & 255)] == 2 or (1 if (1 if c == 46 and src_pos + 1 < src_len else 0) and _Vi[ch_cls & 3][(ch_cls >> 2) + (((_ia3 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia3] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia3])[-1] & 255)] == 2 else 0) else 0:
            v = 0
            nstart = pool_len
            is_fp_lit = 0
            if c == 46:
                is_fp_lit = 1
            elif 0 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia4 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia4] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia4])[-1] == 120 or ((_ia5 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia5] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia5])[-1] == 88 else 0) else 0) else 1:
                sp = src_pos
                while 1 if sp < src_len and _Vi[ch_cls & 3][(ch_cls >> 2) + ((_Vi[pool & 3][(pool >> 2) + sp] if cur_in_pool else _Vi[src & 3][(src >> 2) + sp]) & 255)] == 2 else 0:
                    sp += 1
                if 1 if sp < src_len and (1 if (1 if (_Vi[pool & 3][(pool >> 2) + sp] if cur_in_pool else _Vi[src & 3][(src >> 2) + sp]) == 46 or (_Vi[pool & 3][(pool >> 2) + sp] if cur_in_pool else _Vi[src & 3][(src >> 2) + sp]) == 101 else 0) or (_Vi[pool & 3][(pool >> 2) + sp] if cur_in_pool else _Vi[src & 3][(src >> 2) + sp]) == 69 else 0) else 0:
                    is_fp_lit = 1
            if is_fp_lit:
                while 1 if src_pos < src_len and _Vi[ch_cls & 3][(ch_cls >> 2) + ((_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) & 255)] == 2 else 0:
                    pool_push(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos])
                    src_pos += 1
                if 1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 46 else 0:
                    pool_push(46)
                    src_pos += 1
                    while 1 if src_pos < src_len and _Vi[ch_cls & 3][(ch_cls >> 2) + ((_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) & 255)] == 2 else 0:
                        pool_push(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos])
                        src_pos += 1
                if 1 if src_pos < src_len and (1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 101 or (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 69 else 0) else 0:
                    pool_push(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos])
                    src_pos += 1
                    if 1 if src_pos < src_len and (1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 43 or (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 45 else 0) else 0:
                        pool_push(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos])
                        src_pos += 1
                    while 1 if src_pos < src_len and _Vi[ch_cls & 3][(ch_cls >> 2) + ((_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) & 255)] == 2 else 0:
                        pool_push(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos])
                        src_pos += 1
                pool_push(0)
                is_f_suf = 0
                if src_pos < src_len:
                    fc = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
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
            hi64 = 0
            lo64 = 0
            ovf64 = 0
            is_hex_oct = 0
            if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia6 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia6] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia6])[-1] == 120 or ((_ia7 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia7] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia7])[-1] == 88 else 0) else 0:
                is_hex_oct = 1
                pool_push(48)
                pool_push(120)
                src_pos += 2
                while 1 if src_pos < src_len and is_hex(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) else 0:
                    hd = hex_val(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos])
                    pool_push(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos])
                    if v < 134217728:
                        v = v * 16 + hd
                    else:
                        v_v_ovf = 1
                    if hi64 >= 0x10000000:
                        ovf64 = 1
                    hi64 = _u32(hi64 << 4 | lo64 >> 28)
                    lo64 = _u32(lo64 << 4 | _u32(hd))
                    src_pos += 1
            elif 1 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and ((_ia8 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia8] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia8])[-1] >= 48 else 0) and ((_ia9 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia9] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia9])[-1] <= 55 else 0:
                is_hex_oct = 1
                pool_push(48)
                pool_push(111)
                src_pos += 1
                while 1 if (1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) >= 48 else 0) and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) <= 55 else 0:
                    od = (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) - 48
                    pool_push(_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos])
                    if v < 268435456:
                        v = v * 8 + od
                    else:
                        v_v_ovf = 1
                    if hi64 >= 0x20000000:
                        ovf64 = 1
                    hi64 = _u32(hi64 << 3 | lo64 >> 29)
                    lo64 = _u32(lo64 << 3 | _u32(od))
                    src_pos += 1
            else:
                while src_pos < src_len:
                    dc = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
                    if _Vi[ch_cls & 3][(ch_cls >> 2) + (dc & 255)] != 2:
                        break
                    dd = dc - 48
                    pool_push(dc)
                    if v < 214748364:
                        v = v * 10 + dd
                    else:
                        v_v_ovf = 1
                    t0 = _u32((lo64 & 65535) * 10 + _u32(dd))
                    t1 = _u32((lo64 >> 16) * 10 + (t0 >> 16))
                    cry = t1 >> 16
                    if 1 if hi64 > 429496729 or (1 if hi64 == 429496729 and cry > 5 else 0) else 0:
                        ovf64 = 1
                    hi64 = _u32(hi64 * 10 + cry)
                    lo64 = _u32((t1 & 65535) << 16 | t0 & 65535)
                    src_pos += 1
            if v_v_ovf:
                v = 214748364
            pool_push(0)
            is_u = 0
            l_cnt = 0
            is_wb = 0
            while src_pos < src_len:
                sc = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
                if 1 if sc == 117 or sc == 85 else 0:
                    is_u = 1
                    src_pos += 1
                elif 1 if sc == 108 or sc == 76 else 0:
                    l_cnt += 1
                    src_pos += 1
                elif 1 if (1 if (1 if sc == 119 or sc == 87 else 0) and src_pos + 1 < src_len else 0) and (1 if ((_ia10 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia10] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia10])[-1] == 98 or ((_ia11 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia11] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia11])[-1] == 66 else 0) else 0:
                    is_wb = 1
                    src_pos += 2
                else:
                    break
            if l_cnt > 2:
                err_loc()
                _fprintf(stderr, "too many 'l' suffixes in integer literal\n")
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
                fits_i32 = 1 if (1 if (1 if (0 if ovf64 else 1) and hi64 == 0 else 0) and lo64 <= 0x7fffffff else 0) else 0
                fits_u32 = 1 if (1 if (0 if ovf64 else 1) and hi64 == 0 else 0) else 0
                fits_i64 = 1 if (1 if (0 if ovf64 else 1) and hi64 <= 0x7fffffff else 0) else 0
                if l_cnt > 0:
                    if is_u:
                        tok_is_uns = 2064
                    else:
                        tok_is_uns = 1064 if fits_i64 else 2064
                elif is_u:
                    tok_is_uns = 1 if fits_u32 else 2064
                elif is_hex_oct:
                    if fits_i32:
                        tok_is_uns = 0
                    elif fits_u32:
                        tok_is_uns = 1
                    elif fits_i64:
                        tok_is_uns = 1064
                    else:
                        tok_is_uns = 2064
                else:
                    if fits_i32:
                        tok_is_uns = 0
                    elif fits_i64:
                        tok_is_uns = 1064
                    else:
                        tok_is_uns = 2064
            tok_num_str = nstart
            return
        if c == 39:
            src_pos += 1
            _L1_v = 0
            if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 92:
                src_pos += 1
                _L1_v = parse_esc()
            else:
                _L1_v = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
                src_pos += 1
            if 1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 39 else 0:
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
                while 1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) != 34 else 0:
                    ch = 0
                    if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 92:
                        if 1 if src_pos + 1 < src_len and ((_ia12 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia12] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia12])[-1] == 10 else 0:
                            src_pos += 2
                            if in_sp == 0:
                                src_line += 1
                            continue
                        if 1 if (1 if src_pos + 2 < src_len and ((_ia13 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia13] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia13])[-1] == 13 else 0) and ((_ia14 := src_pos + 2), _Vi[pool & 3][(pool >> 2) + _ia14] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia14])[-1] == 10 else 0:
                            src_pos += 3
                            if in_sp == 0:
                                src_line += 1
                            continue
                        src_pos += 1
                        ch = parse_esc()
                    else:
                        ch = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
                        if 1 if ch == 10 and in_sp == 0 else 0:
                            src_line += 1
                        src_pos += 1
                    str_push(ch)
                if 1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 34 else 0:
                    src_pos += 1
                while 1:
                    while src_pos < src_len:
                        _L2_wc = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
                        if _Vi[ch_cls & 3][(ch_cls >> 2) + (_L2_wc & 255)] != 1:
                            break
                        if 1 if _L2_wc == 10 and in_sp == 0 else 0:
                            src_line += 1
                        src_pos += 1
                    if 1 if src_pos >= src_len and in_sp > 0 else 0:
                        _Vi[mac_busy & 3][(mac_busy >> 2) + cur_mac] = 0
                        in_sp -= 1
                        cur_in_pool = _Vi[in_is_pool & 3][(in_is_pool >> 2) + in_sp]
                        src_pos = _Vi[in_pos & 3][(in_pos >> 2) + in_sp]
                        src_len = _Vi[in_end & 3][(in_end >> 2) + in_sp]
                        cur_mac = _Vi[in_mac & 3][(in_mac >> 2) + in_sp]
                        continue
                    if 1 if (1 if src_pos + 1 < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 47 else 0) and ((_ia15 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia15] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia15])[-1] == 47 else 0:
                        while 1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) != 10 else 0:
                            src_pos += 1
                        continue
                    if 1 if (1 if src_pos + 1 < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 47 else 0) and ((_ia16 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia16] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia16])[-1] == 42 else 0:
                        src_pos += 2
                        while 1 if src_pos + 1 < src_len and (0 if (1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 42 and ((_ia17 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia17] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia17])[-1] == 47 else 0) else 1) else 0:
                            if 1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 10 and in_sp == 0 else 0:
                                src_line += 1
                            src_pos += 1
                        if src_pos + 1 < src_len:
                            src_pos += 2
                        continue
                    break
                if 1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 34 else 0:
                    src_pos += 1
                    continue
                if 1 if (1 if src_pos < src_len and _Vi[ch_cls & 3][(ch_cls >> 2) + ((_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) & 255)] == 3 else 0) and in_sp < 32 else 0:
                    sp0 = src_pos
                    st0 = pool_len
                    h0 = 0
                    while src_pos < src_len:
                        mch = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
                        if _Vi[ch_cls & 3][(ch_cls >> 2) + (mch & 255)] < 2:
                            break
                        pool_push(mch)
                        h0 = h0 * 31 + mch & 4095
                        src_pos += 1
                    ml0 = pool_len - st0
                    pool_push(0)
                    ii = _Vi[id_hhead & 3][(id_hhead >> 2) + h0]
                    mfound = -1
                    while ii >= 0:
                        if 1 if (1 if _Vi[id_len & 3][(id_len >> 2) + ii] == ml0 and _Vi[pool & 3][(pool >> 2) + _Vi[id_off & 3][(id_off >> 2) + ii]] == _Vi[pool & 3][(pool >> 2) + st0] else 0) and pool_eq(_Vi[id_off & 3][(id_off >> 2) + ii], st0) else 0:
                            midx = _Vi[id_mac & 3][(id_mac >> 2) + ii]
                            if 1 if (1 if midx >= 0 and _Vi[mac_def & 3][(mac_def >> 2) + midx] else 0) and (0 if _Vi[mac_busy & 3][(mac_busy >> 2) + midx] else 1) else 0:
                                bp = _Vi[mac_body & 3][(mac_body >> 2) + midx]
                                be = bp + _Vi[mac_blen & 3][(mac_blen >> 2) + midx]
                                while 1 if bp < be and (1 if _Vi[pool & 3][(pool >> 2) + bp] == 32 or _Vi[pool & 3][(pool >> 2) + bp] == 9 else 0) else 0:
                                    bp += 1
                                if 1 if bp < be and _Vi[pool & 3][(pool >> 2) + bp] == 34 else 0:
                                    mfound = midx
                                    break
                            break
                        ii = _Vi[id_hnext & 3][(id_hnext >> 2) + ii]
                    pool_len = st0
                    if mfound >= 0:
                        _Vi[in_is_pool & 3][(in_is_pool >> 2) + in_sp] = cur_in_pool
                        _Vi[in_pos & 3][(in_pos >> 2) + in_sp] = src_pos
                        _Vi[in_end & 3][(in_end >> 2) + in_sp] = src_len
                        _Vi[in_mac & 3][(in_mac >> 2) + in_sp] = cur_mac
                        in_sp += 1
                        _Vi[mac_busy & 3][(mac_busy >> 2) + mfound] = 1
                        cur_in_pool = 1
                        src_pos = _Vi[mac_body & 3][(mac_body >> 2) + mfound]
                        src_len = src_pos + _Vi[mac_blen & 3][(mac_blen >> 2) + mfound]
                        cur_mac = mfound
                        while 1 if src_pos < src_len and (1 if _Vi[pool & 3][(pool >> 2) + src_pos] == 32 or _Vi[pool & 3][(pool >> 2) + src_pos] == 9 else 0) else 0:
                            src_pos += 1
                        src_pos += 1
                        continue
                    src_pos = sp0
                break
            tok = 2
            return
        if _Vi[ch_cls & 3][(ch_cls >> 2) + (c & 255)] == 3:
            start = pool_len
            h = 0
            while src_pos < src_len:
                _L3_ch = _Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]
                if _Vi[ch_cls & 3][(ch_cls >> 2) + (_L3_ch & 255)] < 2:
                    break
                if pool_len >= pool_cap:
                    pool_cap = pool_cap * 2
                    pool = grow_i32(pool, pool_len, pool_cap)
                _Vi[pool & 3][(pool >> 2) + ((pool_len := pool_len + 1) - 1)] = _L3_ch
                h = h * 31 + _L3_ch & 4095
                src_pos += 1
            ilen = pool_len - start
            if 1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 34 else 0:
                if 1 if (1 if ilen == 1 and (1 if (1 if c == 85 or c == 117 else 0) or c == 76 else 0) else 0) or (1 if (1 if ilen == 2 and c == 117 else 0) and _Vi[pool & 3][(pool >> 2) + start + 1] == 56 else 0) else 0:
                    pool_len = start
                    err_loc()
                    _fprintf(stderr, "wide/UTF string literal prefix is not supported\n")
                    err_count += 1
                    src_pos += 1
                    while 1 if src_pos < src_len and (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) != 34 else 0:
                        if 1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 92 and src_pos + 1 < src_len else 0:
                            src_pos += 2
                        else:
                            if 1 if (_Vi[pool & 3][(pool >> 2) + src_pos] if cur_in_pool else _Vi[src & 3][(src >> 2) + src_pos]) == 10 and in_sp == 0 else 0:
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
            _Vi[pool & 3][(pool >> 2) + ((pool_len := pool_len + 1) - 1)] = 0
            id = intern_id(start, h, ilen)
            ioff = _Vi[id_off & 3][(id_off >> 2) + id]
            _L4_midx = _Vi[id_mac & 3][(id_mac >> 2) + id]
            if 1 if (1 if _L4_midx >= 0 and _Vi[mac_def & 3][(mac_def >> 2) + _L4_midx] else 0) and (0 if _Vi[mac_busy & 3][(mac_busy >> 2) + _L4_midx] else 1) else 0:
                if in_sp >= 32:
                    err_loc()
                    _fprintf(stderr, "macro expansion nesting too deep\n")
                    err_count += 1
                    tok = 0
                    return
                _Vi[in_is_pool & 3][(in_is_pool >> 2) + in_sp] = cur_in_pool
                _Vi[in_pos & 3][(in_pos >> 2) + in_sp] = src_pos
                _Vi[in_end & 3][(in_end >> 2) + in_sp] = src_len
                _Vi[in_mac & 3][(in_mac >> 2) + in_sp] = cur_mac
                in_sp += 1
                _Vi[mac_busy & 3][(mac_busy >> 2) + _L4_midx] = 1
                cur_in_pool = 1
                src_pos = _Vi[mac_body & 3][(mac_body >> 2) + _L4_midx]
                src_len = _Vi[mac_body & 3][(mac_body >> 2) + _L4_midx] + _Vi[mac_blen & 3][(mac_blen >> 2) + _L4_midx]
                cur_mac = _L4_midx
                continue
            tok_id = ioff
            tok = _Vi[id_tok & 3][(id_tok >> 2) + id]
            return
        c2 = 0
        if src_pos + 1 < src_len:
            c2 = ((_ia18 := src_pos + 1), _Vi[pool & 3][(pool >> 2) + _ia18] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia18])[-1]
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
            c3 = ((_ia19 := src_pos + 2), _Vi[pool & 3][(pool >> 2) + _ia19] if cur_in_pool else _Vi[src & 3][(src >> 2) + _ia19])[-1]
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
        if _Vi[td_name & 3][(td_name >> 2) + i] == name_off:
            return -1 if _Vi[td_bt & 3][(td_bt >> 2) + i] < 0 else i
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
    _Vi[td_name & 3][(td_name >> 2) + n_td] = name_off
    _Vi[td_bt & 3][(td_bt >> 2) + n_td] = bt
    _Vi[td_ptr & 3][(td_ptr >> 2) + n_td] = ptr
    _Vi[td_dim & 3][(td_dim >> 2) + n_td] = 0
    _Vi[td_pta & 3][(td_pta >> 2) + n_td] = 0
    n_td += 1

def dim_new(len, next_id):
    global dim_len, dim_stride, dim_next, n_dim, dim_cap
    if n_dim >= dim_cap:
        dim_cap = dim_cap * 2
        dim_len = grow_i32(dim_len, n_dim, dim_cap)
        dim_stride = grow_i32(dim_stride, n_dim, dim_cap)
        dim_next = grow_i32(dim_next, n_dim, dim_cap)
    id = ((n_dim := n_dim + 1) - 1)
    _Vi[dim_len & 3][(dim_len >> 2) + id] = len
    _Vi[dim_stride & 3][(dim_stride >> 2) + id] = _Vi[dim_len & 3][(dim_len >> 2) + next_id] * _Vi[dim_stride & 3][(dim_stride >> 2) + next_id] if next_id > 0 else 1
    _Vi[dim_next & 3][(dim_next >> 2) + id] = next_id
    return id

def dim_total(d):
    if d <= 0:
        return 1
    return _Vi[dim_len & 3][(dim_len >> 2) + d] * _Vi[dim_stride & 3][(dim_stride >> 2) + d]

def dim_build(dims, start_i, nd):
    d = 0
    i = nd - 1
    while i >= start_i:
        d = dim_new(_Vi[dims & 3][(dims >> 2) + i], d)
        i -= 1
    return d

def ptr_elem_stride(d, pta):
    if d <= 0:
        return 1
    if pta != 0:
        return dim_total(d)
    return _Vi[dim_stride & 3][(dim_stride >> 2) + d]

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
    _Vi[iv_buf & 3][(iv_buf >> 2) + ((iv_len := iv_len + 1) - 1)] = v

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

def rw_ch_shift(ch):
    if 1 if ch == 98 or ch == 66 else 0:
        return 0
    if 1 if ch == 104 or ch == 72 else 0:
        return 1
    if 1 if (1 if ch == 113 or ch == 81 else 0) or ch == 70 else 0:
        return 3
    return 2

def rw_ch_size(ch):
    if 1 if ch == 98 or ch == 66 else 0:
        return 1
    if 1 if ch == 104 or ch == 72 else 0:
        return 2
    if 1 if (1 if ch == 113 or ch == 81 else 0) or ch == 70 else 0:
        return 8
    return 4

def e_vname(ch):
    ech(95)
    ech(86)
    if ch == 70:
        ech(100)
    else:
        ech(ch)

def o_vname(ch):
    o_ch(95)
    o_ch(86)
    if ch == 70:
        o_ch(100)
    else:
        o_ch(ch)

def e_rd_esc(name, ch):
    if 0 if opt_no_asan else 1:
        ech(95)
        ech(114)
        ech(ch)
        ech(40)
        e_py_ident(name)
        ech(41)
        return
    if ch == 66:
        ech(95)
        ech(77)
        ech(91)
        e_py_ident(name)
        ech(93)
        return
    if ch == 98:
        e_s6(95, 86, 98, 91, 48, 93)
        ech(91)
        e_py_ident(name)
        ech(93)
        return
    e_vname(ch)
    e_s4(91, 48, 93, 91)
    e_py_ident(name)
    e_s4(32, 62, 62, 32)
    e_int(rw_ch_shift(ch))
    ech(93)

def e_rd_addr(addr_e, pk, bt):
    ch = bt_rw_ch(pk, bt)
    if opt_no_asan:
        if ch == 66:
            ech(95)
            ech(77)
            ech(91)
            ecopy(addr_e)
            ech(93)
            return
        if ch == 98:
            e_s6(95, 86, 98, 91, 48, 93)
            ech(91)
            ecopy(addr_e)
            ech(93)
            return
    ech(95)
    ech(114)
    ech(ch)
    ech(40)
    ecopy(addr_e)
    ech(41)

def e_rd_view(base_e, base_prec, base_var, base_aligned, idx_e, idx_prec, step, pk, bt):
    ch = bt_rw_ch(pk, bt)
    if 0 if opt_no_asan else 1:
        ech(95)
        ech(114)
        ech(ch)
        ech(40)
        e_addr_add(base_e, base_prec, idx_e, idx_prec, step)
        ech(41)
        return
    if ch == 66:
        ech(95)
        ech(77)
        ech(91)
        e_addr_add(base_e, base_prec, idx_e, idx_prec, step)
        ech(93)
        return
    if ch == 98:
        e_s6(95, 86, 98, 91, 48, 93)
        ech(91)
        e_addr_add(base_e, base_prec, idx_e, idx_prec, step)
        ech(93)
        return
    sz = rw_ch_size(ch)
    sh = rw_ch_shift(ch)
    mask = sz - 1
    if 1 if base_aligned and (1 if idx_e < 0 or step == sz else 0) else 0:
        e_vname(ch)
        e_s4(91, 48, 93, 91)
        if idx_e < 0:
            ecopy_p(base_e, base_prec, 10)
            e_s4(32, 62, 62, 32)
            e_int(sh)
        else:
            ech(40)
            ecopy_p(base_e, base_prec, 10)
            e_s4(32, 62, 62, 32)
            e_int(sh)
            e_s4(41, 32, 43, 32)
            ecopy_p(idx_e, idx_prec, 10)
        ech(93)
        return
    if 1 if base_aligned and step & mask == 0 else 0:
        e_vname(ch)
        e_s4(91, 48, 93, 91)
        ech(40)
        e_addr_add(base_e, base_prec, idx_e, idx_prec, step)
        ech(41)
        e_s4(32, 62, 62, 32)
        e_int(sh)
        ech(93)
        return
    if 1 if base_var and (1 if idx_e < 0 or step == sz else 0) else 0:
        e_vname(ch)
        ech(91)
        ecopy(base_e)
        e_s4(32, 38, 32, 0)
        e_int(mask)
        ech(93)
        ech(91)
        if idx_e < 0:
            ecopy(base_e)
            e_s4(32, 62, 62, 32)
            e_int(sh)
        else:
            ech(40)
            ecopy(base_e)
            e_s4(32, 62, 62, 32)
            e_int(sh)
            e_s4(41, 32, 43, 32)
            ecopy_p(idx_e, idx_prec, 10)
        ech(93)
        return
    ech(95)
    ech(114)
    ech(ch)
    ech(40)
    e_addr_add(base_e, base_prec, idx_e, idx_prec, step)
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
        if pool_eq(_Vi[f32_lit_off & 3][(f32_lit_off >> 2) + i], lit_off):
            return i
        i += 1
    if n_f32_lit >= f32_lit_cap:
        f32_lit_cap = f32_lit_cap * 2
        f32_lit_off = grow_i32(f32_lit_off, n_f32_lit, f32_lit_cap)
    idx = ((n_f32_lit := n_f32_lit + 1) - 1)
    _Vi[f32_lit_off & 3][(f32_lit_off >> 2) + idx] = lit_off
    return idx

def f32_intern_cstr(s):
    global pool_len
    start = pool_len
    i = 0
    while _Vb[0][s + i] != 0:
        pool_push(_Vb[0][s + i] & 255)
        i += 1
    pool_push(0)
    idx = f32_intern(start)
    if _Vi[f32_lit_off & 3][(f32_lit_off >> 2) + idx] != start:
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
    o_str(_str(b"0.0"))

def e_f32_one():
    e_s4(49, 46, 48, 0)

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
            if src_bt == 8:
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

def o_wr_view_stmt(base_e, base_prec, base_var, base_aligned, idx_e, idx_prec, step, pk, dpk, rhs, rprec, rbt, rdir, rhr, rlo, rhi):
    ch = bt_rw_ch(pk, 1)
    if 0 if opt_no_asan else 1:
        o_ch(95)
        o_ch(119)
        o_ch(ch)
        o_ch(40)
        o_addr_add(base_e, base_prec, idx_e, idx_prec, step)
        o_str(_str(b", "))
        if dpk != 0:
            rhs = e_mat(rhs, rprec, rbt, rdir)
            print_ebuf(rhs)
        else:
            o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk))
        o_ch(41)
        return
    if 1 if ch == 66 or ch == 98 else 0:
        if ch == 66:
            o_str(_str(b"_M["))
        else:
            o_str(_str(b"_Vb[0]["))
        o_addr_add(base_e, base_prec, idx_e, idx_prec, step)
        o_str(_str(b"] = "))
        if dpk != 0:
            rhs = e_mat(rhs, rprec, rbt, rdir)
            print_ebuf(rhs)
        else:
            o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk))
        return
    sz = rw_ch_size(ch)
    sh = rw_ch_shift(ch)
    mask = sz - 1
    need_mask64 = 1 if (1 if ch == 81 or (1 if ch == 113 and dpk == 0 else 0) else 0) else 0
    wch = 81 if need_mask64 else ch
    if 1 if base_aligned and (1 if (1 if idx_e < 0 or step == sz else 0) or step & mask == 0 else 0) else 0:
        o_vname(wch)
        o_str(_str(b"[0]["))
        if idx_e < 0:
            if base_prec < 10:
                o_ch(40)
                print_ebuf(base_e)
                o_ch(41)
            else:
                print_ebuf(base_e)
            o_str(_str(b" >> "))
            o_int(sh)
        elif step == sz:
            o_ch(40)
            if base_prec < 10:
                o_ch(40)
                print_ebuf(base_e)
                o_ch(41)
            else:
                print_ebuf(base_e)
            o_str(_str(b" >> "))
            o_int(sh)
            o_str(_str(b") + "))
            if idx_prec < 10:
                o_ch(40)
                print_ebuf(idx_e)
                o_ch(41)
            else:
                print_ebuf(idx_e)
        else:
            o_ch(40)
            o_addr_add(base_e, base_prec, idx_e, idx_prec, step)
            o_str(_str(b") >> "))
            o_int(sh)
        o_str(_str(b"] = "))
        if need_mask64:
            o_ch(40)
        if dpk != 0:
            rhs = e_mat(rhs, rprec, rbt, rdir)
            print_ebuf(rhs)
        else:
            o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk))
        if need_mask64:
            o_str(_str(b") & 18446744073709551615"))
        return
    if 1 if base_var and (1 if idx_e < 0 or step == sz else 0) else 0:
        o_vname(wch)
        o_ch(91)
        print_ebuf(base_e)
        o_str(_str(b" & "))
        o_int(mask)
        o_str(_str(b"]["))
        if idx_e < 0:
            print_ebuf(base_e)
            o_str(_str(b" >> "))
            o_int(sh)
        else:
            o_ch(40)
            print_ebuf(base_e)
            o_str(_str(b" >> "))
            o_int(sh)
            o_str(_str(b") + "))
            if idx_prec < 10:
                o_ch(40)
                print_ebuf(idx_e)
                o_ch(41)
            else:
                print_ebuf(idx_e)
        o_str(_str(b"] = "))
        if need_mask64:
            o_ch(40)
        if dpk != 0:
            rhs = e_mat(rhs, rprec, rbt, rdir)
            print_ebuf(rhs)
        else:
            o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk))
        if need_mask64:
            o_str(_str(b") & 18446744073709551615"))
        return
    o_ch(95)
    o_ch(119)
    o_ch(ch)
    o_ch(40)
    o_addr_add(base_e, base_prec, idx_e, idx_prec, step)
    o_str(_str(b", "))
    if dpk != 0:
        rhs = e_mat(rhs, rprec, rbt, rdir)
        print_ebuf(rhs)
    else:
        o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk))
    o_ch(41)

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
            if 1 if ebt == 8 and (0 if opt_float_eval_double else 1) else 0:
                e_s6(95, 109, 112, 114, 101, 95)
                e_s4(102, 40, 0, 0)
            else:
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
        w32 = 1 if (1 if (1 if ubt == 8 and (0 if opt_float_eval_double else 1) else 0) and ebt != 8 else 0) else 0
        if op == 30:
            if w32:
                e_s4(95, 102, 51, 50)
                ech(40)
            ecopy_p(oe, oprec, 10)
            e_s4(32, 43, 32, 0)
            ecopy_p(re, rrprec, 11)
            if w32:
                ech(41)
                raw_prec = 100
            else:
                raw_prec = 10
        elif op == 31:
            if w32:
                e_s4(95, 102, 51, 50)
                ech(40)
            ecopy_p(oe, oprec, 10)
            e_s4(32, 45, 32, 0)
            ecopy_p(re, rrprec, 11)
            if w32:
                ech(41)
                raw_prec = 100
            else:
                raw_prec = 10
        elif op == 32:
            if w32:
                e_s4(95, 102, 51, 50)
                ech(40)
            ecopy_p(oe, oprec, 11)
            e_s4(32, 42, 32, 0)
            ecopy_p(re, rrprec, 12)
            if w32:
                ech(41)
                raw_prec = 100
            else:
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
                e_s6(95, 102, 100, 105, 118, 51)
                e_s4(50, 40, 0, 0)
                ecopy(oe)
                ech(44)
                ech(32)
                ecopy(re)
                ech(41)
                raw_prec = 100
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
            td_res_bt = _Vi[td_bt & 3][(td_bt >> 2) + tdi]
            last_td_ptr = _Vi[td_ptr & 3][(td_ptr >> 2) + tdi]
            last_td_dim = _Vi[td_dim & 3][(td_dim >> 2) + tdi]
            last_td_pta = _Vi[td_pta & 3][(td_pta >> 2) + tdi]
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
    if l_cnt > 2:
        err_loc()
        _fprintf(stderr, "too many 'long' specifiers\n")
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
    if l_cnt > 0:
        return 2064 if is_uns else 1064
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
        if _Vi[loc_name & 3][(loc_name >> 2) + i] == name_off:
            return i
        i -= 1
    return -1

def find_glb(name_off):
    i = _Vi[glb_hhead & 3][(glb_hhead >> 2) + id_bucket(name_off)]
    while i >= 0:
        if _Vi[glb_name & 3][(glb_name >> 2) + i] == name_off:
            return i
        i = _Vi[glb_hnext & 3][(glb_hnext >> 2) + i]
    return -1

def is_seen_loc(name_off):
    i = 0
    while i < n_seen_loc:
        if _Vi[seen_loc & 3][(seen_loc >> 2) + i] == name_off:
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
    _Vi[seen_loc & 3][(seen_loc >> 2) + ((n_seen_loc := n_seen_loc + 1) - 1)] = name_off

def make_renamed_ident(name_off):
    global loc_uid
    _sp0 = _SP[0]
    try:
        loc_uid += 1
        start = pool_len
        pool_push(95)
        pool_push(76)
        u = loc_uid
        digs = _salloc(48)
        nd = 0
        while u > 0:
            _Vi[0][(digs >> 2) + ((nd := nd + 1) - 1)] = 48 + _cmod(u, 10)
            u = _cdiv(u, 10)
        while nd > 0:
            nd -= 1
            pool_push(_Vi[0][(digs >> 2) + nd])
        pool_push(95)
        k = 0
        while _Vi[pool & 3][(pool >> 2) + name_off + k] != 0:
            ch = _Vi[pool & 3][(pool >> 2) + name_off + k]
            pool_push(ch)
            k += 1
        pool_push(0)
        return start
    finally:
        _SP[0] = _sp0

def make_static_ident(name_off):
    global stat_loc_uid
    _sp0 = _SP[0]
    try:
        stat_loc_uid += 1
        start = pool_len
        pool_push(95)
        pool_push(83)
        u = stat_loc_uid
        digs = _salloc(48)
        nd = 0
        while u > 0:
            _Vi[0][(digs >> 2) + ((nd := nd + 1) - 1)] = 48 + _cmod(u, 10)
            u = _cdiv(u, 10)
        while nd > 0:
            nd -= 1
            pool_push(_Vi[0][(digs >> 2) + nd])
        pool_push(95)
        k = 0
        while _Vi[pool & 3][(pool >> 2) + name_off + k] != 0:
            ch = _Vi[pool & 3][(pool >> 2) + name_off + k]
            pool_push(ch)
            k += 1
        pool_push(0)
        return start
    finally:
        _SP[0] = _sp0

def sl_ch(c):
    global sl_buf, sl_len, sl_cap
    if sl_len >= sl_cap:
        sl_cap = sl_cap * 2
        sl_buf = grow_u8(sl_buf, sl_len, sl_cap)
    _M[sl_buf + ((sl_len := sl_len + 1) - 1)] = c & 255

def sl_str(st):
    i = 0
    while _Vb[0][st + i] != 0:
        sl_ch(_Vb[0][st + i] & 255)
        i += 1

def sl_int(v):
    _sp0 = _SP[0]
    try:
        if v < 0:
            sl_ch(45)
            v = -v
        if v == 0:
            sl_ch(48)
            return
        d = _salloc(48)
        nd = 0
        while v > 0:
            _Vi[0][(d >> 2) + ((nd := nd + 1) - 1)] = 48 + _cmod(v, 10)
            v = _cdiv(v, 10)
        while nd > 0:
            nd -= 1
            sl_ch(_Vi[0][(d >> 2) + nd])
    finally:
        _SP[0] = _sp0

def sl_pool(off):
    i = 0
    while _Vi[pool & 3][(pool >> 2) + off + i] != 0:
        sl_ch(_Vi[pool & 3][(pool >> 2) + off + i])
        i += 1

def sl_ebuf(off):
    i = 0
    while _Vi[ebuf & 3][(ebuf >> 2) + off + i] != 0:
        sl_ch(_Vi[ebuf & 3][(ebuf >> 2) + off + i])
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
    _Vi[loc_name & 3][(loc_name >> 2) + n_loc] = name_off
    _Vi[loc_ptr & 3][(loc_ptr >> 2) + n_loc] = is_ptr
    _Vi[loc_bt & 3][(loc_bt >> 2) + n_loc] = bt
    _Vi[loc_arr & 3][(loc_arr >> 2) + n_loc] = arr_n
    _Vi[loc_parr & 3][(loc_parr >> 2) + n_loc] = 0
    _Vi[loc_dim & 3][(loc_dim >> 2) + n_loc] = 0
    _Vi[loc_pta & 3][(loc_pta >> 2) + n_loc] = 0
    _Vi[loc_esc & 3][(loc_esc >> 2) + n_loc] = is_esc
    _Vi[loc_py & 3][(loc_py >> 2) + n_loc] = py_off
    if 1 if is_ptr == 0 and bt_has_safe_rng(bt) else 0:
        _Vi[loc_has_rng & 3][(loc_has_rng >> 2) + n_loc] = 1
        _Vi[loc_rlo & 3][(loc_rlo >> 2) + n_loc] = bt_rng_lo(bt)
        _Vi[loc_rhi & 3][(loc_rhi >> 2) + n_loc] = bt_rng_hi(bt)
    else:
        _Vi[loc_has_rng & 3][(loc_has_rng >> 2) + n_loc] = 0
        _Vi[loc_rlo & 3][(loc_rlo >> 2) + n_loc] = 0
        _Vi[loc_rhi & 3][(loc_rhi >> 2) + n_loc] = 0
    n_loc += 1
    if find_td(name_off) >= 0:
        add_td(name_off, -1, 0)

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    add_loc_ex(name_off, is_ptr, bt, arr_n, is_esc, 0)

def is_esc_name(name_off):
    i = 0
    while i < n_esc:
        if _Vi[esc_name & 3][(esc_name >> 2) + i] == name_off:
            return 1
        i += 1
    return 0

def is_gesc_name(name_off):
    i = 0
    while i < n_gesc:
        if _Vi[gesc_name & 3][(gesc_name >> 2) + i] == name_off:
            return 1
        i += 1
    return 0

def prescan_addr_of():
    global pool_len, gesc_name, n_gesc, gesc_cap
    p = 0
    prev_c = 0
    while p < src_len:
        c = _Vi[src & 3][(src >> 2) + p] & 255
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + p + 1] & 255 == 47 else 0:
            p = p + 2
            while 1 if p < src_len and _Vi[src & 3][(src >> 2) + p] & 255 != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + p + 1] & 255 == 42 else 0:
            p = p + 2
            while 1 if p + 1 < src_len and (0 if (1 if _Vi[src & 3][(src >> 2) + p] & 255 == 42 and _Vi[src & 3][(src >> 2) + p + 1] & 255 == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p = p + 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and _Vi[src & 3][(src >> 2) + p] & 255 != q else 0:
                if 1 if _Vi[src & 3][(src >> 2) + p] & 255 == 92 and p + 1 < src_len else 0:
                    p = p + 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            prev_c = q
            continue
        if c == 38:
            nc = _Vi[src & 3][(src >> 2) + p + 1] & 255 if p + 1 < src_len else 0
            is_un = 1 if (1 if (1 if (1 if (1 if nc != 38 and nc != 61 else 0) and (0 if is_alpha(prev_c) else 1) else 0) and (0 if is_digit(prev_c) else 1) else 0) and prev_c != 41 else 0) and prev_c != 93 else 0
            if is_un:
                _L1_q = p + 1
                while 1 if _L1_q < src_len and (1 if (1 if (1 if _Vi[src & 3][(src >> 2) + _L1_q] & 255 == 32 or _Vi[src & 3][(src >> 2) + _L1_q] & 255 == 9 else 0) or _Vi[src & 3][(src >> 2) + _L1_q] & 255 == 10 else 0) or _Vi[src & 3][(src >> 2) + _L1_q] & 255 == 13 else 0) else 0:
                    _L1_q += 1
                if 1 if _L1_q < src_len and is_alpha(_Vi[src & 3][(src >> 2) + _L1_q] & 255) else 0:
                    start = pool_len
                    h = 0
                    ilen = 0
                    while 1 if _L1_q < src_len and (1 if is_alpha(_Vi[src & 3][(src >> 2) + _L1_q] & 255) or is_digit(_Vi[src & 3][(src >> 2) + _L1_q] & 255) else 0) else 0:
                        ch = _Vi[src & 3][(src >> 2) + _L1_q] & 255
                        pool_push(ch)
                        h = h * 31 + ch & 4095
                        ilen += 1
                        _L1_q += 1
                    pool_push(0)
                    r = _L1_q
                    while 1 if r < src_len and (1 if _Vi[src & 3][(src >> 2) + r] & 255 == 32 or _Vi[src & 3][(src >> 2) + r] & 255 == 9 else 0) else 0:
                        r += 1
                    if 1 if r >= src_len or _Vi[src & 3][(src >> 2) + r] & 255 != 91 else 0:
                        idx_v = intern_id(start, h, ilen)
                        id_off_v = _Vi[id_off & 3][(id_off >> 2) + idx_v]
                        if 0 if is_gesc_name(id_off_v) else 1:
                            if n_gesc >= gesc_cap:
                                gesc_cap = gesc_cap * 2
                                gesc_name = grow_i32(gesc_name, n_gesc, gesc_cap)
                            _Vi[gesc_name & 3][(gesc_name >> 2) + ((n_gesc := n_gesc + 1) - 1)] = id_off_v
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
            return _Vi[loc_esc & 3][(loc_esc >> 2) + idx]
    g = find_glb(name_off)
    if g >= 0:
        return _Vi[glb_esc & 3][(glb_esc >> 2) + g]
    return 0

def get_sym_bt(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _Vi[loc_bt & 3][(loc_bt >> 2) + idx]
    idx = find_glb(name_off)
    if idx >= 0:
        return _Vi[glb_bt & 3][(glb_bt >> 2) + idx]
    idx = find_ext(name_off)
    if idx >= 0:
        return _Vi[ext_bt & 3][(ext_bt >> 2) + idx]
    return 1

def get_sym_arr(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return _Vi[loc_arr & 3][(loc_arr >> 2) + idx]
    idx = find_glb(name_off)
    if idx >= 0:
        return _Vi[glb_arr & 3][(glb_arr >> 2) + idx]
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
        _Vi[ft_tok & 3][(ft_tok >> 2) + n_ft] = tok
        _Vi[ft_line & 3][(ft_line >> 2) + n_ft] = src_line
        if tok == 2:
            while ft_slen + str_len > ft_scap:
                ft_scap = ft_scap * 2
                ft_sbuf = grow_i32(ft_sbuf, ft_slen, ft_scap)
            _Vi[ft_id & 3][(ft_id >> 2) + n_ft] = ft_slen
            _Vi[ft_num & 3][(ft_num >> 2) + n_ft] = str_len
            _Vi[ft_uns & 3][(ft_uns >> 2) + n_ft] = 0
            _Vi[ft_nstr & 3][(ft_nstr >> 2) + n_ft] = -1
            k = 0
            while k < str_len:
                _Vi[ft_sbuf & 3][(ft_sbuf >> 2) + ((ft_slen := ft_slen + 1) - 1)] = _Vi[str_buf & 3][(str_buf >> 2) + ((k := k + 1) - 1)]
        else:
            _Vi[ft_num & 3][(ft_num >> 2) + n_ft] = tok_num
            _Vi[ft_id & 3][(ft_id >> 2) + n_ft] = tok_id
            _Vi[ft_uns & 3][(ft_uns >> 2) + n_ft] = tok_is_uns
            _Vi[ft_nstr & 3][(ft_nstr >> 2) + n_ft] = tok_num_str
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
        _Vi[glb_written & 3][(glb_written >> 2) + gi] = 0
        gi += 1
    floc_cap = 256
    floc = _malloc(floc_cap * 4)
    n_floc = 0
    k = 1
    k_end = fn_end_pos
    prev_t = 123
    in_decl_stmt = 0
    in_decl_init = 0
    paren_d = 0
    saw_static = 0
    while k < k_end:
        t = _Vi[ft_tok & 3][(ft_tok >> 2) + k]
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
            if 1 if (1 if t == 139 and k < k_end else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + k] == 40 else 0:
                pd = 1
                k += 1
                while 1 if k < k_end and pd > 0 else 0:
                    if _Vi[ft_tok & 3][(ft_tok >> 2) + k] == 40:
                        pd += 1
                    elif _Vi[ft_tok & 3][(ft_tok >> 2) + k] == 41:
                        pd -= 1
                    k += 1
            continue
        if t == 38:
            is_u = 0 if (1 if (1 if (1 if prev_t == 3 or prev_t == 1 else 0) or prev_t == 41 else 0) or prev_t == 93 else 0) else 1
            if 1 if (1 if is_u and k + 1 < k_end else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + k + 1] == 3 else 0:
                id_s = _Vi[ft_id & 3][(ft_id >> 2) + k + 1]
                if 1 if k + 2 >= k_end or _Vi[ft_tok & 3][(ft_tok >> 2) + k + 2] != 91 else 0:
                    if 0 if is_esc_name(id_s) else 1:
                        if n_esc >= esc_cap:
                            esc_cap = esc_cap * 2
                            esc_name = grow_i32(esc_name, n_esc, esc_cap)
                        _Vi[esc_name & 3][(esc_name >> 2) + ((n_esc := n_esc + 1) - 1)] = id_s
                        fn_has_stack = 1
                prev_t = 3
                k += 2
                continue
            prev_t = 38
            k += 1
            continue
        if t == 3:
            _L1_id_s = _Vi[ft_id & 3][(ft_id >> 2) + k]
            if 1 if (1 if (1 if (0 if in_decl_stmt else 1) and paren_d == 0 else 0) and (1 if (1 if prev_t == 123 or prev_t == 59 else 0) or prev_t == 125 else 0) else 0) and find_td(_L1_id_s) >= 0 else 0:
                in_decl_stmt = 1
                in_decl_init = 0
                prev_t = 3
                k += 1
                continue
            if 1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and (1 if paren_d == 0 or (1 if paren_d == 1 and prev_t == 42 else 0) else 0) else 0:
                if 1 if (1 if paren_d == 1 or k + 1 >= k_end else 0) or (1 if _Vi[ft_tok & 3][(ft_tok >> 2) + k + 1] != 41 and _Vi[ft_tok & 3][(ft_tok >> 2) + k + 1] != 40 else 0) else 0:
                    if n_floc >= floc_cap:
                        floc_cap = floc_cap * 2
                        floc = grow_i32(floc, n_floc, floc_cap)
                    _Vi[floc & 3][(floc >> 2) + ((n_floc := n_floc + 1) - 1)] = _L1_id_s
            else:
                gidx = find_glb(_L1_id_s)
                if 1 if gidx >= 0 and _Vi[glb_arr & 3][(glb_arr >> 2) + gidx] == 0 else 0:
                    is_fl = 0
                    fi = 0
                    while fi < n_floc:
                        if _Vi[floc & 3][(floc >> 2) + fi] == _L1_id_s:
                            is_fl = 1
                            break
                        fi += 1
                    if 0 if is_fl else 1:
                        wr = 1 if (1 if prev_t == 28 or prev_t == 29 else 0) else 0
                        if 1 if (0 if wr else 1) and k + 1 < k_end else 0:
                            nt = _Vi[ft_tok & 3][(ft_tok >> 2) + k + 1]
                            if 1 if (1 if nt == 61 or (1 if nt >= 28 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                                wr = 1
                        if wr:
                            _Vi[glb_written & 3][(glb_written >> 2) + gidx] = 1
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    _free(floc)

def is_nn_loc(name_off):
    i = 0
    while i < n_nn_loc:
        if _Vi[nn_loc_name & 3][(nn_loc_name >> 2) + i] == name_off:
            return 1
        i += 1
    return 0

def is_nonneg_atom_tok(q, p_end):
    np = 0
    while 1 if q < p_end and _Vi[ft_tok & 3][(ft_tok >> 2) + q] == 40 else 0:
        np += 1
        q += 1
    if 1 if (1 if q >= p_end or _Vi[ft_tok & 3][(ft_tok >> 2) + q] != 1 else 0) or _Vi[ft_num & 3][(ft_num >> 2) + q] < 0 else 0:
        return 0
    q += 1
    while np > 0:
        if 1 if q >= p_end or _Vi[ft_tok & 3][(ft_tok >> 2) + q] != 41 else 0:
            return 0
        q += 1
        np -= 1
    if 1 if q < p_end and (1 if (1 if _Vi[ft_tok & 3][(ft_tok >> 2) + q] == 59 or _Vi[ft_tok & 3][(ft_tok >> 2) + q] == 44 else 0) or _Vi[ft_tok & 3][(ft_tok >> 2) + q] == 41 else 0) else 0:
        return 1
    return 0

def is_nonneg_rhs_tok(q, p_end, vname):
    if is_nonneg_atom_tok(q, p_end):
        return 1
    if 1 if (1 if q < p_end and _Vi[ft_tok & 3][(ft_tok >> 2) + q] == 3 else 0) and _Vi[ft_id & 3][(ft_id >> 2) + q] == vname else 0:
        if 1 if q + 1 < p_end and _Vi[ft_tok & 3][(ft_tok >> 2) + q + 1] == 43 else 0:
            return is_nonneg_atom_tok(q + 2, p_end)
    return 0

def is_ssa_loc(name_off):
    i = 0
    while i < n_ssa_loc:
        if _Vi[ssa_loc_name & 3][(ssa_loc_name >> 2) + i] == name_off:
            return 1
        i += 1
    return 0

def scan_fn_nonneg_ssa(pnames, nparams):
    global ssa_loc_name, n_ssa_loc, ssa_loc_cap, nn_loc_name, n_nn_loc, nn_loc_cap
    n_nn_loc = 0
    n_ssa_loc = 0
    cap = 128
    nm = _malloc(cap * 4)
    hnext = _malloc(cap * 4)
    nn_seen = _malloc(cap * 4)
    cok = _malloc(cap * 4)
    ssa_seen = _malloc(cap * 4)
    wcnt = _malloc(cap * 4)
    wpos = _malloc(cap * 4)
    wstmt = _malloc(cap * 4)
    fpos = _malloc(cap * 4)
    bad = _malloc(cap * 4)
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
        t = _Vi[ft_tok & 3][(ft_tok >> 2) + k]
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
                if 1 if (1 if k + 1 < k_end and _Vi[ft_tok & 3][(ft_tok >> 2) + k + 1] != 41 else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + k + 1] != 42 else 0:
                    in_int_decl = 1
                in_ssa_decl = 1
            else:
                in_int_decl = 0
                if t != 11:
                    in_ssa_decl = 1
            prev_t = t
            k += 1
            if 1 if (1 if t == 139 and k < k_end else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + k] == 40 else 0:
                pd = 1
                k += 1
                while 1 if k < k_end and pd > 0 else 0:
                    if _Vi[ft_tok & 3][(ft_tok >> 2) + k] == 40:
                        pd += 1
                    elif _Vi[ft_tok & 3][(ft_tok >> 2) + k] == 41:
                        pd -= 1
                    k += 1
            continue
        if t == 3:
            id = _Vi[ft_id & 3][(ft_id >> 2) + k]
            hb = id_bucket(id) & 255
            ci = _Vi[hhead & 3][(hhead >> 2) + hb]
            while ci >= 0:
                if _Vi[nm & 3][(nm >> 2) + ci] == id:
                    break
                ci = _Vi[hnext & 3][(hnext >> 2) + ci]
            is_p = 0
            if 1 if in_int_decl or in_ssa_decl else 0:
                pi = 0
                while pi < nparams:
                    if _Vi[pnames & 3][(pnames >> 2) + pi] == id:
                        is_p = 1
                        break
                    pi += 1
            nt = _Vi[ft_tok & 3][(ft_tok >> 2) + k + 1] if k + 1 < k_end else 0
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
                        _Vi[nm & 3][(nm >> 2) + ci] = id
                        _Vi[hnext & 3][(hnext >> 2) + ci] = _Vi[hhead & 3][(hhead >> 2) + hb]
                        _Vi[hhead & 3][(hhead >> 2) + hb] = ci
                        _Vi[nn_seen & 3][(nn_seen >> 2) + ci] = 1
                        _Vi[cok & 3][(cok >> 2) + ci] = ok_init
                        _Vi[ssa_seen & 3][(ssa_seen >> 2) + ci] = 0
                        _Vi[wcnt & 3][(wcnt >> 2) + ci] = 0
                        _Vi[wpos & 3][(wpos >> 2) + ci] = -1
                        _Vi[wstmt & 3][(wstmt >> 2) + ci] = -1
                        _Vi[fpos & 3][(fpos >> 2) + ci] = -1
                        _Vi[bad & 3][(bad >> 2) + ci] = 0
                    elif 0 if _Vi[nn_seen & 3][(nn_seen >> 2) + ci] else 1:
                        _Vi[nn_seen & 3][(nn_seen >> 2) + ci] = 1
                        _Vi[cok & 3][(cok >> 2) + ci] = ok_init
                    else:
                        if 0 if ok_init else 1:
                            _Vi[cok & 3][(cok >> 2) + ci] = 0
                else:
                    if 1 if ci >= 0 and _Vi[nn_seen & 3][(nn_seen >> 2) + ci] else 0:
                        _Vi[cok & 3][(cok >> 2) + ci] = 0
                if nt == 61:
                    in_int_decl = 0
            elif 1 if (1 if ci >= 0 and _Vi[nn_seen & 3][(nn_seen >> 2) + ci] else 0) and _Vi[cok & 3][(cok >> 2) + ci] else 0:
                if prev_t == 29:
                    _Vi[cok & 3][(cok >> 2) + ci] = 0
                elif nt == 29:
                    _Vi[cok & 3][(cok >> 2) + ci] = 0
                elif nt == 28:
                    pass
                elif nt == 30:
                    if 0 if is_nonneg_atom_tok(k + 2, k_end) else 1:
                        _Vi[cok & 3][(cok >> 2) + ci] = 0
                elif nt == 61:
                    if 0 if is_nonneg_rhs_tok(k + 2, k_end, id) else 1:
                        _Vi[cok & 3][(cok >> 2) + ci] = 0
                elif 1 if (1 if nt >= 31 and nt <= 36 else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                    _Vi[cok & 3][(cok >> 2) + ci] = 0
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
                    _Vi[nm & 3][(nm >> 2) + ci] = id
                    _Vi[hnext & 3][(hnext >> 2) + ci] = _Vi[hhead & 3][(hhead >> 2) + hb]
                    _Vi[hhead & 3][(hhead >> 2) + hb] = ci
                    _Vi[nn_seen & 3][(nn_seen >> 2) + ci] = 0
                    _Vi[cok & 3][(cok >> 2) + ci] = 0
                    _Vi[ssa_seen & 3][(ssa_seen >> 2) + ci] = 1
                    _Vi[wcnt & 3][(wcnt >> 2) + ci] = 0
                    _Vi[wpos & 3][(wpos >> 2) + ci] = -1
                    _Vi[wstmt & 3][(wstmt >> 2) + ci] = -1
                    _Vi[fpos & 3][(fpos >> 2) + ci] = -1
                    _Vi[bad & 3][(bad >> 2) + ci] = 0
                elif 0 if _Vi[ssa_seen & 3][(ssa_seen >> 2) + ci] else 1:
                    _Vi[ssa_seen & 3][(ssa_seen >> 2) + ci] = 1
                else:
                    _Vi[bad & 3][(bad >> 2) + ci] = 1
                if nt == 61:
                    _minc(_ri, _wi, wcnt + ci * 4, 1)
                    _Vi[wpos & 3][(wpos >> 2) + ci] = k
                    _Vi[wstmt & 3][(wstmt >> 2) + ci] = stmt_id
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
            elif 1 if ci >= 0 and _Vi[ssa_seen & 3][(ssa_seen >> 2) + ci] else 0:
                if 1 if prev_t == 28 or prev_t == 29 else 0:
                    _Vi[bad & 3][(bad >> 2) + ci] = 1
                elif nt == 61:
                    _minc(_ri, _wi, wcnt + ci * 4, 1)
                    if _Vi[wcnt & 3][(wcnt >> 2) + ci] == 1:
                        _Vi[wpos & 3][(wpos >> 2) + ci] = k
                        _Vi[wstmt & 3][(wstmt >> 2) + ci] = stmt_id
                    else:
                        _Vi[bad & 3][(bad >> 2) + ci] = 1
                elif 1 if (1 if (1 if nt == 28 or nt == 29 else 0) or (1 if nt >= 30 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                    _Vi[bad & 3][(bad >> 2) + ci] = 1
                else:
                    if _Vi[fpos & 3][(fpos >> 2) + ci] < 0:
                        _Vi[fpos & 3][(fpos >> 2) + ci] = k
                    if 1 if (1 if _Vi[wpos & 3][(wpos >> 2) + ci] >= 0 and k > _Vi[wpos & 3][(wpos >> 2) + ci] else 0) and _Vi[wstmt & 3][(wstmt >> 2) + ci] == stmt_id else 0:
                        _Vi[bad & 3][(bad >> 2) + ci] = 1
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    i = 0
    while i < nc:
        if 1 if (1 if _Vi[nn_seen & 3][(nn_seen >> 2) + i] and _Vi[cok & 3][(cok >> 2) + i] else 0) and (0 if is_esc_name(_Vi[nm & 3][(nm >> 2) + i]) else 1) else 0:
            if n_nn_loc >= nn_loc_cap:
                nn_loc_cap = nn_loc_cap * 2
                nn_loc_name = grow_i32(nn_loc_name, n_nn_loc, nn_loc_cap)
            _Vi[nn_loc_name & 3][(nn_loc_name >> 2) + ((n_nn_loc := n_nn_loc + 1) - 1)] = _Vi[nm & 3][(nm >> 2) + i]
        if 1 if (1 if (1 if _Vi[ssa_seen & 3][(ssa_seen >> 2) + i] and (0 if _Vi[bad & 3][(bad >> 2) + i] else 1) else 0) and _Vi[wcnt & 3][(wcnt >> 2) + i] == 1 else 0) and (1 if _Vi[fpos & 3][(fpos >> 2) + i] < 0 or _Vi[fpos & 3][(fpos >> 2) + i] > _Vi[wpos & 3][(wpos >> 2) + i] else 0) else 0:
            if n_ssa_loc >= ssa_loc_cap:
                ssa_loc_cap = ssa_loc_cap * 2
                ssa_loc_name = grow_i32(ssa_loc_name, n_ssa_loc, ssa_loc_cap)
            _Vi[ssa_loc_name & 3][(ssa_loc_name >> 2) + ((n_ssa_loc := n_ssa_loc + 1) - 1)] = _Vi[nm & 3][(nm >> 2) + i]
        i += 1
    i = 0
    while i < nc:
        _Vi[hhead & 3][(hhead >> 2) + (id_bucket(_Vi[nm & 3][(nm >> 2) + i]) & 255)] = -1
        i += 1
    _free(nm)
    _free(hnext)
    _free(nn_seen)
    _free(cok)
    _free(ssa_seen)
    _free(wcnt)
    _free(wpos)
    _free(wstmt)
    _free(fpos)
    _free(bad)

def find_fn(name_off):
    i = _Vi[fn_hhead & 3][(fn_hhead >> 2) + id_bucket(name_off)]
    r = -1
    while i >= 0:
        if _Vi[fn_name & 3][(fn_name >> 2) + i] == name_off:
            r = i
        i = _Vi[fn_hnext & 3][(fn_hnext >> 2) + i]
    return r

def reg_fn(name_off, ret_kind, ret_bt, def_kind, is_stat, dline):
    global fn_hnext, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, n_fn, fn_cap, err_count, fn_out_s, fn_out_e, fn_live
    i = find_fn(name_off)
    if i >= 0:
        _Vi[fn_ret & 3][(fn_ret >> 2) + i] = ret_kind
        _Vi[fn_ret_bt & 3][(fn_ret_bt >> 2) + i] = ret_bt
        if def_kind == 1:
            if _Vi[fn_def & 3][(fn_def >> 2) + i] == 1:
                err_str(cur_file)
                _fprintf(stderr, ":%d: error: redefinition of '", dline)
                err_str(name_off)
                _fprintf(stderr, "'\n")
                err_str(_Vi[fn_file & 3][(fn_file >> 2) + i])
                _fprintf(stderr, ":%d: note: previous definition is here\n", _Vi[fn_line & 3][(fn_line >> 2) + i])
                err_count += 1
            else:
                _Vi[fn_def & 3][(fn_def >> 2) + i] = 1
                _Vi[fn_file & 3][(fn_file >> 2) + i] = cur_file
                _Vi[fn_line & 3][(fn_line >> 2) + i] = dline
                _Vi[fn_stat & 3][(fn_stat >> 2) + i] = is_stat
        elif 1 if def_kind == 2 and _Vi[fn_def & 3][(fn_def >> 2) + i] == 0 else 0:
            _Vi[fn_def & 3][(fn_def >> 2) + i] = 2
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
                _Vi[fn_out_s & 3][(fn_out_s >> 2) + ci] = -1
                _Vi[fn_out_e & 3][(fn_out_e >> 2) + ci] = -1
                _Vi[fn_live & 3][(fn_live >> 2) + ci] = 0
                ci += 1
    _Vi[fn_name & 3][(fn_name >> 2) + n_fn] = name_off
    fh = id_bucket(name_off)
    _Vi[fn_hnext & 3][(fn_hnext >> 2) + n_fn] = _Vi[fn_hhead & 3][(fn_hhead >> 2) + fh]
    _Vi[fn_hhead & 3][(fn_hhead >> 2) + fh] = n_fn
    _Vi[fn_ret & 3][(fn_ret >> 2) + n_fn] = ret_kind
    _Vi[fn_ret_bt & 3][(fn_ret_bt >> 2) + n_fn] = ret_bt
    _Vi[fn_def & 3][(fn_def >> 2) + n_fn] = def_kind
    _Vi[fn_file & 3][(fn_file >> 2) + n_fn] = cur_file
    _Vi[fn_line & 3][(fn_line >> 2) + n_fn] = dline
    _Vi[fn_stat & 3][(fn_stat >> 2) + n_fn] = is_stat
    _Vi[fn_called & 3][(fn_called >> 2) + n_fn] = 0
    _Vi[fn_cfile & 3][(fn_cfile >> 2) + n_fn] = cur_file
    _Vi[fn_cline & 3][(fn_cline >> 2) + n_fn] = dline
    _Vi[fn_is_inl & 3][(fn_is_inl >> 2) + n_fn] = 0
    _Vi[fn_inl_pos & 3][(fn_inl_pos >> 2) + n_fn] = 0
    _Vi[fn_inl_end & 3][(fn_inl_end >> 2) + n_fn] = 0
    _Vi[fn_inl_np & 3][(fn_inl_np >> 2) + n_fn] = 0
    _Vi[fn_inl_pbase & 3][(fn_inl_pbase >> 2) + n_fn] = 0
    _Vi[fn_inl_busy & 3][(fn_inl_busy >> 2) + n_fn] = 0
    _Vi[fn_has_rng & 3][(fn_has_rng >> 2) + n_fn] = 0
    _Vi[fn_rlo & 3][(fn_rlo >> 2) + n_fn] = 0
    _Vi[fn_rhi & 3][(fn_rhi >> 2) + n_fn] = 0
    _Vi[fn_is_empty & 3][(fn_is_empty >> 2) + n_fn] = 0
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vi[pool & 3][(pool >> 2) + name_off] == 95 and _Vi[pool & 3][(pool >> 2) + name_off + 1] == 95 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 2] == 102 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 3] == 111 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 4] == 112 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 5] == 101 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 6] == 110 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 7] == 95 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 8] == 114 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 9] == 0 else 0:
        return 7
    i = find_fn(name_off)
    if i >= 0:
        return _Vi[fn_ret & 3][(fn_ret >> 2) + i]
    return 0

def get_fn_ret_bt(name_off):
    i = find_fn(name_off)
    if i >= 0:
        return _Vi[fn_ret_bt & 3][(fn_ret_bt >> 2) + i]
    return 1

def is_sym_ptr(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _Vi[loc_ptr & 3][(loc_ptr >> 2) + idx]
    idx = find_glb(name_off)
    if idx >= 0:
        return _Vi[glb_ptr & 3][(glb_ptr >> 2) + idx]
    idx = find_ext(name_off)
    if idx >= 0:
        return _Vi[ext_ptr & 3][(ext_ptr >> 2) + idx]
    return 0

def is_sym_parr(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _Vi[loc_parr & 3][(loc_parr >> 2) + idx]
    idx = find_glb(name_off)
    if idx >= 0:
        return _Vi[glb_parr & 3][(glb_parr >> 2) + idx]
    return 0

def get_sym_dim(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _Vi[loc_dim & 3][(loc_dim >> 2) + idx]
    idx = find_glb(name_off)
    if idx >= 0:
        return _Vi[glb_dim & 3][(glb_dim >> 2) + idx]
    return 0

def get_sym_pta(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _Vi[loc_pta & 3][(loc_pta >> 2) + idx]
    idx = find_glb(name_off)
    if idx >= 0:
        return _Vi[glb_pta & 3][(glb_pta >> 2) + idx]
    return 0

def math_fn_ret(name_off):
    c = _Vi[pool & 3][(pool >> 2) + name_off]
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
    if pool_eq_lit(name_off, 115, 99, 97, 110, 102, 0, 0, 0):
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vi[pool & 3][(pool >> 2) + name_off] == 95 and _Vi[pool & 3][(pool >> 2) + name_off + 1] == 95 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 2] == 102 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 3] == 111 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 4] == 112 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 5] == 101 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 6] == 110 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 7] == 95 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 8] == 114 else 0) and _Vi[pool & 3][(pool >> 2) + name_off + 9] == 0 else 0:
        return 1
    if pool_eq_lit(name_off, 95, 95, 111, 117, 116, 95, 116, 111):
        return 1
    if pool_eq_lit(name_off, 95, 95, 114, 117, 110, 95, 98, 103):
        return 1
    if pool_eq_lit(name_off, 95, 95, 114, 117, 110, 95, 103, 111):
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
            if 1 if bdim > 0 and (1 if bpta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + bdim] > 0 else 0) else 0:
                step = ptr_elem_bytes(base_p, bdim, bpta)
                nxt = epos
                e_addr_add(base, base_prec, sub, ix_prec, step)
                eend()
                _L1_cur = nxt
                ip = base_p
                idim = bdim if bpta else _Vi[dim_next & 3][(dim_next >> 2) + bdim]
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
            if 1 if _L39_bdim > 0 and (1 if _L40_bpta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + _L39_bdim] > 0 else 0) else 0:
                _L43_step = ptr_elem_bytes(_L37_base_p, _L39_bdim, _L40_bpta)
                _L44_nxt = epos
                e_addr_add(_L36_base, _L38_base_prec, _L41_sub, _L42_ix_prec, _L43_step)
                eend()
                _L18_cur = _L44_nxt
                _L19_ip = _L37_base_p
                _L20_idim = _L39_bdim if _L40_bpta else _Vi[dim_next & 3][(dim_next >> 2) + _L39_bdim]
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
        if 1 if (1 if tok == 40 and inc_stdint else 0) and (1 if _Vi[pool & 3][(pool >> 2) + name] == 73 or _Vi[pool & 3][(pool >> 2) + name] == 85 else 0) else 0:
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
                        if 1 if (1 if inl_sp == 0 and ft_pos < n_ft else 0) and (1 if _Vi[ft_tok & 3][(ft_tok >> 2) + ft_pos] == 44 or _Vi[ft_tok & 3][(ft_tok >> 2) + ft_pos] == 41 else 0) else 0:
                            ps = epos
                            e_py_str_body()
                            eend()
                            _Vi[ca_e & 3][(ca_e >> 2) + abase + nargs] = ps
                            _Vi[ca_prec & 3][(ca_prec >> 2) + abase + nargs] = 100
                            _Vi[ca_bt & 3][(ca_bt >> 2) + abase + nargs] = 2
                            _Vi[ca_ptr & 3][(ca_ptr >> 2) + abase + nargs] = 2
                            _Vi[ca_c & 3][(ca_c >> 2) + abase + nargs] = 0
                            _Vi[ca_cv & 3][(ca_cv >> 2) + abase + nargs] = 0
                            _Vi[ca_hr & 3][(ca_hr >> 2) + abase + nargs] = 0
                            _Vi[ca_rlo & 3][(ca_rlo >> 2) + abase + nargs] = 0
                            _Vi[ca_rhi & 3][(ca_rhi >> 2) + abase + nargs] = 0
                            _Vi[ca_nn & 3][(ca_nn >> 2) + abase + nargs] = 0
                            _Vi[ca_var & 3][(ca_var >> 2) + abase + nargs] = 0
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
                    _Vi[ca_e & 3][(ca_e >> 2) + abase + nargs] = ae_arg
                    _Vi[ca_prec & 3][(ca_prec >> 2) + abase + nargs] = expr_prec
                    _Vi[ca_bt & 3][(ca_bt >> 2) + abase + nargs] = expr_bt
                    _Vi[ca_ptr & 3][(ca_ptr >> 2) + abase + nargs] = expr_is_ptr
                    _Vi[ca_c & 3][(ca_c >> 2) + abase + nargs] = expr_is_const
                    _Vi[ca_cv & 3][(ca_cv >> 2) + abase + nargs] = expr_cval
                    _Vi[ca_hr & 3][(ca_hr >> 2) + abase + nargs] = expr_has_rng
                    _Vi[ca_rlo & 3][(ca_rlo >> 2) + abase + nargs] = expr_lo
                    _Vi[ca_rhi & 3][(ca_rhi >> 2) + abase + nargs] = expr_hi
                    _Vi[ca_nn & 3][(ca_nn >> 2) + abase + nargs] = expr_nonneg
                    _Vi[ca_var & 3][(ca_var >> 2) + abase + nargs] = expr_is_var
                    nargs += 1
                    if tok == 44:
                        next_tok()
                        continue
                    break
            expect(41)
            if 1 if (0 if in_sizeof else 1) and (0 if is_bitwidth(name) else 1) else 0:
                fidx = find_fn(name)
                if 1 if fidx >= 0 and (0 if _Vi[fn_called & 3][(fn_called >> 2) + fidx] else 1) else 0:
                    _Vi[fn_called & 3][(fn_called >> 2) + fidx] = 1
                    _Vi[fn_cfile & 3][(fn_cfile >> 2) + fidx] = cur_file
                    _Vi[fn_cline & 3][(fn_cline >> 2) + fidx] = call_line
                if 1 if (1 if opt_compact and fidx >= 0 else 0) and cur_fn_idx >= 0 else 0:
                    if n_cg >= cg_cap:
                        cg_cap = cg_cap * 2
                        cg_from = grow_i32(cg_from, n_cg, cg_cap)
                        cg_to = grow_i32(cg_to, n_cg, cg_cap)
                    _Vi[cg_from & 3][(cg_from >> 2) + n_cg] = cur_fn_idx
                    _Vi[cg_to & 3][(cg_to >> 2) + n_cg] = fidx
                    n_cg += 1
                if 1 if opt_pedantic and eu_has(eu_calls, prev_calls, name) else 0:
                    warn_loc()
                    _fprintf(stderr, "unsequenced side effects: '")
                    err_str(name)
                    _fprintf(stderr, "' called twice; evaluation order is unspecified in C\n")
                if n_eu_calls < 120:
                    _Vi[eu_calls & 3][(eu_calls >> 2) + ((n_eu_calls := n_eu_calls + 1) - 1)] = name
            if 1 if is_bitwidth(name) and nargs == 1 else 0:
                _L51_s = epos
                ech(40)
                ecopy_p(_Vi[ca_e & 3][(ca_e >> 2) + abase + 0], _Vi[ca_prec & 3][(ca_prec >> 2) + abase + 0], 8)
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
            if 1 if (1 if (1 if (1 if (1 if (1 if (0 if opt_no_inline else 1) and (0 if in_sizeof else 1) else 0) and inl_fi >= 0 else 0) and _Vi[fn_is_inl & 3][(fn_is_inl >> 2) + inl_fi] else 0) and (0 if _Vi[fn_inl_busy & 3][(fn_inl_busy >> 2) + inl_fi] else 1) else 0) and nargs == _Vi[fn_inl_np & 3][(fn_inl_np >> 2) + inl_fi] else 0) and inl_sp < 16 else 0:
                pbase = _Vi[fn_inl_pbase & 3][(fn_inl_pbase >> 2) + inl_fi]
                ipos = _Vi[fn_inl_pos & 3][(fn_inl_pos >> 2) + inl_fi]
                iend = _Vi[fn_inl_end & 3][(fn_inl_end >> 2) + inl_fi]
                sbase = sub_len
                bind_names = _malloc(32 * 4)
                bind_exprs = _malloc(32 * 4)
                nbind = 0
                k = 0
                while k < nargs:
                    pn = _Vi[inl_pname & 3][(inl_pname >> 2) + pbase + k]
                    pp = _Vi[inl_pptr & 3][(inl_pptr >> 2) + pbase + k]
                    pb = _Vi[inl_pbt & 3][(inl_pbt >> 2) + pbase + k]
                    pdim_k = _Vi[inl_pdim & 3][(inl_pdim >> 2) + pbase + k]
                    ppta_k = _Vi[inl_ppta & 3][(inl_ppta >> 2) + pbase + k]
                    uses = 0
                    ti = ipos
                    while ti < iend:
                        if 1 if _Vi[inl_tok & 3][(inl_tok >> 2) + ti] == 3 and pool_eq(_Vi[inl_id & 3][(inl_id >> 2) + ti], pn) else 0:
                            uses += 1
                        ti += 1
                    need_pconv = 1 if (1 if (1 if (1 if (1 if pp == 0 and pb != 1 else 0) and pb != 7 else 0) and needs_conv(_Vi[ca_bt & 3][(ca_bt >> 2) + abase + k], pb) else 0) and (0 if (1 if _Vi[ca_hr & 3][(ca_hr >> 2) + abase + k] and rng_fits_bt(_Vi[ca_rlo & 3][(ca_rlo >> 2) + abase + k], _Vi[ca_rhi & 3][(ca_rhi >> 2) + abase + k], pb) else 0) else 1) else 0) else 0
                    ae = _Vi[ca_e & 3][(ca_e >> 2) + abase + k]
                    _L52_aprec = _Vi[ca_prec & 3][(ca_prec >> 2) + abase + k]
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
                        bt_t = _Vi[inl_tok & 3][(inl_tok >> 2) + ti]
                        if 1 if (1 if bt_t == 63 or bt_t == 24 else 0) or bt_t == 25 else 0:
                            body_br = 1
                        if 1 if (1 if (1 if (1 if (1 if bt_t == 61 or bt_t == 40 else 0) or bt_t == 28 else 0) or bt_t == 29 else 0) or (1 if bt_t >= 30 and bt_t <= 35 else 0) else 0) or (1 if bt_t >= 141 and bt_t <= 143 else 0) else 0:
                            body_impure = 1
                        ti += 1
                    can_direct = 0
                    if 1 if (1 if _Vi[ca_c & 3][(ca_c >> 2) + abase + k] and (0 if need_pconv else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if _Vi[ca_var & 3][(ca_var >> 2) + abase + k] and (0 if need_pconv else 1) else 0) and (0 if body_impure else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if (0 if need_pconv else 1) and uses == 1 else 0) and nargs == 1 else 0) and (1 if _Vi[ca_var & 3][(ca_var >> 2) + abase + k] or (0 if body_br else 1) else 0) else 0:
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
                    _Vi[sub_name & 3][(sub_name >> 2) + sub_len] = pn
                    _Vi[sub_first & 3][(sub_first >> 2) + sub_len] = -1
                    if can_direct:
                        _Vi[sub_ebuf & 3][(sub_ebuf >> 2) + sub_len] = ae
                        _Vi[sub_prec & 3][(sub_prec >> 2) + sub_len] = _L52_aprec
                        _Vi[sub_c & 3][(sub_c >> 2) + sub_len] = _Vi[ca_c & 3][(ca_c >> 2) + abase + k]
                        _Vi[sub_cv & 3][(sub_cv >> 2) + sub_len] = _Vi[ca_cv & 3][(ca_cv >> 2) + abase + k]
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
                        _Vi[sub_first & 3][(sub_first >> 2) + sub_len] = fe
                        _Vi[sub_ebuf & 3][(sub_ebuf >> 2) + sub_len] = tname
                        _Vi[sub_prec & 3][(sub_prec >> 2) + sub_len] = 100
                        _Vi[sub_c & 3][(sub_c >> 2) + sub_len] = 0
                        _Vi[sub_cv & 3][(sub_cv >> 2) + sub_len] = 0
                    else:
                        _L53_tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        _Vi[bind_names & 3][(bind_names >> 2) + nbind] = _L53_tname
                        _Vi[bind_exprs & 3][(bind_exprs >> 2) + nbind] = ae
                        nbind += 1
                        _Vi[sub_ebuf & 3][(sub_ebuf >> 2) + sub_len] = _L53_tname
                        _Vi[sub_prec & 3][(sub_prec >> 2) + sub_len] = 100
                        _Vi[sub_c & 3][(sub_c >> 2) + sub_len] = 0
                        _Vi[sub_cv & 3][(sub_cv >> 2) + sub_len] = 0
                    _Vi[sub_bt & 3][(sub_bt >> 2) + sub_len] = 1 if pp else pb
                    _Vi[sub_ptr & 3][(sub_ptr >> 2) + sub_len] = pp
                    _Vi[sub_dim & 3][(sub_dim >> 2) + sub_len] = pdim_k
                    _Vi[sub_pta & 3][(sub_pta >> 2) + sub_len] = ppta_k
                    _Vi[sub_nn & 3][(sub_nn >> 2) + sub_len] = 1 if (1 if pp == 0 and (1 if bt_is_uns(pb) or (1 if (0 if need_pconv else 1) and _Vi[ca_nn & 3][(ca_nn >> 2) + abase + k] else 0) else 0) else 0) else 0
                    if 1 if (1 if pp == 0 and (0 if need_pconv else 1) else 0) and _Vi[ca_hr & 3][(ca_hr >> 2) + abase + k] else 0:
                        _Vi[sub_hr & 3][(sub_hr >> 2) + sub_len] = 1
                        _Vi[sub_rlo & 3][(sub_rlo >> 2) + sub_len] = _Vi[ca_rlo & 3][(ca_rlo >> 2) + abase + k]
                        _Vi[sub_rhi & 3][(sub_rhi >> 2) + sub_len] = _Vi[ca_rhi & 3][(ca_rhi >> 2) + abase + k]
                    elif 1 if pp == 0 and bt_has_safe_rng(pb) else 0:
                        _Vi[sub_hr & 3][(sub_hr >> 2) + sub_len] = 1
                        _Vi[sub_rlo & 3][(sub_rlo >> 2) + sub_len] = bt_rng_lo(pb)
                        _Vi[sub_rhi & 3][(sub_rhi >> 2) + sub_len] = bt_rng_hi(pb)
                    else:
                        _Vi[sub_hr & 3][(sub_hr >> 2) + sub_len] = 0
                        _Vi[sub_rlo & 3][(sub_rlo >> 2) + sub_len] = 0
                        _Vi[sub_rhi & 3][(sub_rhi >> 2) + sub_len] = 0
                    sub_len += 1
                    k += 1
                sv_tok = tok
                sv_num = tok_num
                sv_id = tok_id
                sv_uns = tok_is_uns
                sv_nstr = tok_num_str
                _L54_sv_line = src_line
                _Vi[fn_inl_busy & 3][(fn_inl_busy >> 2) + inl_fi] = 1
                _Vi[inl_pos_st & 3][(inl_pos_st >> 2) + inl_sp] = ipos
                _Vi[inl_end_st & 3][(inl_end_st >> 2) + inl_sp] = iend
                _Vi[inl_sbase_st & 3][(inl_sbase_st >> 2) + inl_sp] = sbase
                _Vi[inl_np_st & 3][(inl_np_st >> 2) + inl_sp] = nargs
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
                _Vi[fn_inl_busy & 3][(fn_inl_busy >> 2) + inl_fi] = 0
                sub_len = sbase
                tok = sv_tok
                tok_num = sv_num
                tok_id = sv_id
                tok_is_uns = sv_uns
                tok_num_str = sv_nstr
                src_line = _L54_sv_line
                rptr = _Vi[fn_ret & 3][(fn_ret >> 2) + inl_fi]
                rbt = 1 if rptr else _Vi[fn_ret_bt & 3][(fn_ret_bt >> 2) + inl_fi]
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
                        ecopy(_Vi[bind_names & 3][(bind_names >> 2) + bi])
                        e_s4(32, 58, 61, 32)
                        ecopy(_Vi[bind_exprs & 3][(bind_exprs >> 2) + bi])
                        e_s4(41, 44, 32, 0)
                        bi += 1
                    ecopy(body_e)
                    e_s6(41, 91, 45, 49, 93, 0)
                    eend()
                    res_prec = 100
                _free(bind_names)
                _free(bind_exprs)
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
                    ecopy(_Vi[ca_e & 3][(ca_e >> 2) + abase])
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
                elif 1 if (1 if inl_sp > 0 and find_loc(name) >= 0 else 0) and _Vi[loc_py & 3][(loc_py >> 2) + find_loc(name)] < 0 else 0:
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
                    if 1 if mret != 0 and _Vi[ca_bt & 3][(ca_bt >> 2) + abase + i] != 9 else 0:
                        e_s6(95, 102, 108, 111, 97, 116)
                        e_s4(95, 116, 40, 0)
                        ecopy(_Vi[ca_e & 3][(ca_e >> 2) + abase + i])
                        ech(41)
                    else:
                        ecopy(_Vi[ca_e & 3][(ca_e >> 2) + abase + i])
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
            if 1 if (1 if (0 if expr_is_ptr else 1) and rfi >= 0 else 0) and _Vi[fn_has_rng & 3][(fn_has_rng >> 2) + rfi] else 0:
                expr_has_rng = 1
                expr_lo = _Vi[fn_rlo & 3][(fn_rlo >> 2) + rfi]
                expr_hi = _Vi[fn_rhi & 3][(fn_rhi >> 2) + rfi]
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
                    if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                        e_s4(95, 102, 51, 50)
                        ech(40)
                    e_py_ident(name)
                    if _L56_is_inc:
                        e_s4(32, 43, 32, 0)
                    else:
                        e_s4(32, 45, 32, 0)
                    e_s4(49, 46, 48, 0)
                    if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                        ech(41)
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
                if 1 if _L78_bdim > 0 and (1 if _L79_bpta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + _L78_bdim] > 0 else 0) else 0:
                    _L82_step = ptr_elem_bytes(_L76_base_p, _L78_bdim, _L79_bpta)
                    _L83_nxt = epos
                    e_addr_add(_L75_base, _L77_base_prec, _L80_sub, _L81_ix_prec, _L82_step)
                    eend()
                    _L57_cur = _L83_nxt
                    _L58_ip = _L76_base_p
                    _L59_idim = _L78_bdim if _L79_bpta else _Vi[dim_next & 3][(dim_next >> 2) + _L78_bdim]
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
                sb = _Vi[inl_sbase_st & 3][(inl_sbase_st >> 2) + inl_sp - 1]
                snp = _Vi[inl_np_st & 3][(inl_np_st >> 2) + inl_sp - 1]
                si = 0
                while si < snp:
                    if _Vi[sub_name & 3][(sub_name >> 2) + sb + si] == name:
                        sk = sb + si
                        apk = _Vi[sub_ptr & 3][(sub_ptr >> 2) + sk]
                        adim = _Vi[sub_dim & 3][(sub_dim >> 2) + sk]
                        apta = _Vi[sub_pta & 3][(sub_pta >> 2) + sk]
                        cur_prec = _Vi[sub_prec & 3][(sub_prec >> 2) + sk]
                        if _Vi[sub_first & 3][(sub_first >> 2) + sk] >= 0:
                            _L89_cur = _Vi[sub_first & 3][(sub_first >> 2) + sk]
                            _Vi[sub_first & 3][(sub_first >> 2) + sk] = -1
                        else:
                            _L89_cur = _Vi[sub_ebuf & 3][(sub_ebuf >> 2) + sk]
                        break
                    si += 1
            cur_var = 0
            cur_aligned = 0
            if _L89_cur < 0:
                _L89_cur = epos
                if is_loc_esc(name):
                    ch_ = 113 if apk != 0 else bt_rw_ch(0, get_sym_bt(name))
                    e_rd_esc(name, ch_)
                else:
                    e_py_ident(name)
                    cur_var = 1
                    if 1 if get_sym_arr(name) > 0 or (1 if adim > 0 and (0 if apta else 1) else 0) else 0:
                        cur_aligned = 1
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
                idx_var = expr_is_var
                expect(93)
                depth += 1
                _L95_base = _L89_cur
                _L96_base_prec = cur_prec
                base_var = cur_var
                base_al = cur_aligned
                _L97_sub = _L90_idx
                _L98_ix_prec = _L94_idx_prec
                if 1 if (1 if depth == 1 and apk == 0 else 0) and _L91_idx_p != 0 else 0:
                    _L95_base = _L90_idx
                    _L96_base_prec = _L94_idx_prec
                    base_var = idx_var
                    base_al = 0
                    _L97_sub = _L89_cur
                    _L98_ix_prec = cur_prec
                    apk = _L91_idx_p
                    adim = _L92_idx_dim
                    apta = _L93_idx_pta
                if 1 if adim > 0 and (1 if apta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + adim] > 0 else 0) else 0:
                    _L99_step = ptr_elem_bytes(apk, adim, apta)
                    _L100_nxt = epos
                    e_addr_add(_L95_base, _L96_base_prec, _L97_sub, _L98_ix_prec, _L99_step)
                    eend()
                    _L89_cur = _L100_nxt
                    cur_prec = 10
                    cur_var = 0
                    cur_aligned = base_al
                    adim = adim if apta else _Vi[dim_next & 3][(dim_next >> 2) + adim]
                    apta = 0
                    continue
                if 1 if tok == 28 or tok == 29 else 0:
                    _L101_is_inc = tok == 28
                    next_tok()
                    return e_mem_inc(_L95_base, _L97_sub, _L98_ix_prec, apk, _L101_is_inc, 0)
                _L102_step = ptr_elem_bytes(apk, 0, 0)
                _L103_nxt = epos
                e_rd_view(_L95_base, _L96_base_prec, base_var, base_al, _L97_sub, _L98_ix_prec, _L102_step, apk, 1)
                eend()
                _L89_cur = _L103_nxt
                cur_prec = 100
                cur_var = 0
                cur_aligned = 0
                _L104_dpk = ptr_deref(apk)
                if _L104_dpk != 0:
                    apk = _L104_dpk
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
            _L105_sb = _Vi[inl_sbase_st & 3][(inl_sbase_st >> 2) + inl_sp - 1]
            _L106_snp = _Vi[inl_np_st & 3][(inl_np_st >> 2) + inl_sp - 1]
            _L107_si = 0
            while _L107_si < _L106_snp:
                if _Vi[sub_name & 3][(sub_name >> 2) + _L105_sb + _L107_si] == name:
                    _L108_k = _L105_sb + _L107_si
                    expr_is_ptr = _Vi[sub_ptr & 3][(sub_ptr >> 2) + _L108_k]
                    expr_dim = _Vi[sub_dim & 3][(sub_dim >> 2) + _L108_k]
                    expr_pta = _Vi[sub_pta & 3][(sub_pta >> 2) + _L108_k]
                    expr_bt = _Vi[sub_bt & 3][(sub_bt >> 2) + _L108_k]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = _Vi[sub_prec & 3][(sub_prec >> 2) + _L108_k]
                    expr_nonneg = _Vi[sub_nn & 3][(sub_nn >> 2) + _L108_k]
                    expr_is_const = _Vi[sub_c & 3][(sub_c >> 2) + _L108_k]
                    expr_cval = _Vi[sub_cv & 3][(sub_cv >> 2) + _L108_k]
                    expr_has_rng = _Vi[sub_hr & 3][(sub_hr >> 2) + _L108_k]
                    expr_lo = _Vi[sub_rlo & 3][(sub_rlo >> 2) + _L108_k]
                    expr_hi = _Vi[sub_rhi & 3][(sub_rhi >> 2) + _L108_k]
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_is_var = 0
                    if _Vi[sub_first & 3][(sub_first >> 2) + _L108_k] >= 0:
                        _L109_fe = _Vi[sub_first & 3][(sub_first >> 2) + _L108_k]
                        _Vi[sub_first & 3][(sub_first >> 2) + _L108_k] = -1
                        return _L109_fe
                    return _Vi[sub_ebuf & 3][(sub_ebuf >> 2) + _L108_k]
                _L107_si += 1
        eu_note_read(name)
        _L110_s = epos
        lesc = is_loc_esc(name)
        spk = is_sym_ptr(name)
        sbt = get_sym_bt(name)
        if lesc:
            _L111_ch_ = 113 if spk != 0 else bt_rw_ch(0, sbt)
            e_rd_esc(name, _L111_ch_)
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
        if 1 if (1 if spk == 0 and v_v_li >= 0 else 0) and _Vi[loc_has_rng & 3][(loc_has_rng >> 2) + v_v_li] else 0:
            expr_has_rng = 1
            expr_lo = _Vi[loc_rlo & 3][(loc_rlo >> 2) + v_v_li]
            expr_hi = _Vi[loc_rhi & 3][(loc_rhi >> 2) + v_v_li]
        elif spk == 0:
            set_expr_bt_rng(sbt)
        else:
            expr_has_rng = 0
            expr_lo = 0
            expr_hi = 0
        expr_is_var = 1 if (1 if (0 if lesc else 1) and spk == 0 else 0) else 0
        expr_nonneg = 1 if (1 if spk == 0 and (1 if (1 if bt_is_uns(sbt) or (1 if expr_has_rng and expr_lo >= 0 else 0) else 0) or (1 if (1 if (0 if lesc else 1) and v_v_li >= 0 else 0) and is_nn_loc(name) else 0) else 0) else 0) else 0
        return _L110_s
    err_loc()
    _fprintf(stderr, "unexpected ")
    err_tok_name(tok)
    _fprintf(stderr, " in expression\n")
    _exit(1)
    return 0

def parse_unary():
    global src_pos, src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, err_count, expr_is_ptr, expr_dim, expr_pta, expr_bt, expr_is_const, expr_cval, expr_has_rng, expr_lo, expr_hi, expr_dirty, expr_dmul, expr_sz, expr_prec, expr_nonneg, expr_is_var, in_sizeof
    _sp0 = _SP[0]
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
                    cdims = _salloc(64)
                    cnd = 0
                    while tok == 91:
                        next_tok()
                        dv = 0
                        if tok != 93:
                            dv = pc_bor()
                        expect(93)
                        if cnd < 16:
                            _Vi[0][(cdims >> 2) + ((cnd := cnd + 1) - 1)] = dv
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
                        e_rd_esc(name, ch_)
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
                            if 1 if adim > 0 and (1 if apta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + adim] > 0 else 0) else 0:
                                step = ptr_elem_bytes(apk, adim, apta)
                                nxt = epos
                                e_addr_add(_L6_cur, cur_prec, idx, idx_prec, step)
                                eend()
                                _L6_cur = nxt
                                cur_prec = 10
                                adim = adim if apta else _Vi[dim_next & 3][(dim_next >> 2) + adim]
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
                                    adim = _Vi[dim_next & 3][(dim_next >> 2) + adim]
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
                    if 1 if (1 if g_i >= 0 and _Vi[glb_arr & 3][(glb_arr >> 2) + g_i] == 0 else 0) and (0 if _Vi[glb_esc & 3][(glb_esc >> 2) + g_i] else 1) else 0:
                        err_loc()
                        _fprintf(stderr, "address of global scalar '")
                        err_str(name)
                        _fprintf(stderr, "' is not supported\n")
                        err_count += 1
                    elif 1 if g_i < 0 and find_ext(name) >= 0 else 0:
                        e_i = find_ext(name)
                        if _Vi[ext_ptr & 3][(ext_ptr >> 2) + e_i] == 0:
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
            a_var = expr_is_var
            if 1 if _L35_adim > 0 and (1 if _L36_apta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + _L35_adim] > 0 else 0) else 0:
                ndim = _L35_adim if _L36_apta else _Vi[dim_next & 3][(dim_next >> 2) + _L35_adim]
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
            e_rd_view(_L34_a, _L37_aprec, a_var, 0, -1, 100, 0, ap, 1)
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
                    e_rd_esc(_L44_name, _L50_ch_)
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
                        if 1 if _L46_adim > 0 and (1 if _L47_apta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + _L46_adim] > 0 else 0) else 0:
                            _L53_step = ptr_elem_bytes(_L45_apk, _L46_adim, _L47_apta)
                            _L54_nxt = epos
                            e_addr_add(_L48_cur, _L49_cur_prec, _L51_idx, _L52_idx_prec, _L53_step)
                            eend()
                            _L48_cur = _L54_nxt
                            _L49_cur_prec = 10
                            _L46_adim = _L46_adim if _L47_apta else _Vi[dim_next & 3][(dim_next >> 2) + _L46_adim]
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
                if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                    e_s4(95, 102, 51, 50)
                    ech(40)
                e_py_ident(_L44_name)
                if is_inc:
                    e_s4(32, 43, 32, 0)
                else:
                    e_s4(32, 45, 32, 0)
                e_s4(49, 46, 48, 0)
                if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                    ech(41)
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
        _SP[0] = _sp0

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
                if 1 if res_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                    e_s4(95, 102, 51, 50)
                    ech(40)
                    ecopy_p(a, lprec, 11)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(b, rprec, 12)
                    ech(41)
                    lprec = 100
                else:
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
                    e_s6(95, 102, 100, 105, 118, 51)
                    e_s4(50, 40, 0, 0)
                    ecopy(a)
                    ech(44)
                    ech(32)
                    ecopy(b)
                    ech(41)
                    lprec = 100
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
                ldim = _Vi[dim_next & 3][(dim_next >> 2) + ldim]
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
                ldim = _Vi[dim_next & 3][(dim_next >> 2) + rdim]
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
                if 1 if res_bt == 8 and (0 if opt_float_eval_double else 1) else 0:
                    e_s4(95, 102, 51, 50)
                    ech(40)
                    ecopy_p(a, lprec, 10)
                    ech(32)
                    ech(op)
                    ech(32)
                    ecopy_p(b, rprec, 11)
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
                a = _L5_s
                lp = 0
                ldim = 0
                lpta = 0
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
                        if 1 if bdim > 0 and (1 if bpta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + bdim] > 0 else 0) else 0:
                            _L22_step = ptr_elem_bytes(_L20_bpk, bdim, bpta)
                            nxt = epos
                            e_addr_add(cur, cur_prec, idx, idx_prec, _L22_step)
                            eend()
                            cur = nxt
                            cur_prec = 10
                            bdim = bdim if bpta else _Vi[dim_next & 3][(dim_next >> 2) + bdim]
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
                _Vi[eu_mod & 3][(eu_mod >> 2) + ((n_eu_mod := n_eu_mod + 1) - 1)] = name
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
                    e_rd_esc(name, esc_ch)
                else:
                    e_py_ident(name)
                eend()
                if 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L44_rbt) else 0) else 0) and (1 if _L42_op >= 30 and _L42_op <= 33 else 0) else 0:
                    ubt = bt_uac(lbt, _L44_rbt)
                    le = e_conv_to(lhs_e, 100, lbt, 0, 0, 0, 0, ubt)
                    lp2 = expr_prec
                    re = e_conv_to(_L43_rhs, _L45_rprec, _L44_rbt, 0, 0, 0, 0, ubt)
                    rp2 = expr_prec
                    raw = epos
                    rawp = 10
                    w32 = 1 if (1 if (1 if ubt == 8 and (0 if opt_float_eval_double else 1) else 0) and (0 if (1 if lesc and lbt == 8 else 0) else 1) else 0) else 0
                    if _L42_op == 30:
                        if w32:
                            e_s4(95, 102, 51, 50)
                            ech(40)
                        ecopy_p(le, lp2, 10)
                        e_s4(32, 43, 32, 0)
                        ecopy_p(re, rp2, 11)
                        if w32:
                            ech(41)
                            rawp = 100
                        else:
                            rawp = 10
                    elif _L42_op == 31:
                        if w32:
                            e_s4(95, 102, 51, 50)
                            ech(40)
                        ecopy_p(le, lp2, 10)
                        e_s4(32, 45, 32, 0)
                        ecopy_p(re, rp2, 11)
                        if w32:
                            ech(41)
                            rawp = 100
                        else:
                            rawp = 10
                    elif _L42_op == 32:
                        if w32:
                            e_s4(95, 102, 51, 50)
                            ech(40)
                        ecopy_p(le, lp2, 11)
                        e_s4(32, 42, 32, 0)
                        ecopy_p(re, rp2, 12)
                        if w32:
                            ech(41)
                            rawp = 100
                        else:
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
                            e_s6(95, 102, 100, 105, 118, 51)
                            e_s4(50, 40, 0, 0)
                            ecopy(le)
                            ech(44)
                            ech(32)
                            ecopy(re)
                            ech(41)
                            rawp = 100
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
                    e_rd_esc(name, ach)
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
                        if 1 if adim > 0 and (1 if apta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + adim] > 0 else 0) else 0:
                            _L70_step = ptr_elem_bytes(apk, adim, apta)
                            _L71_nxt = epos
                            e_addr_add(base_e, base_prec, _L64_idx, _L68_idx_prec, _L70_step)
                            eend()
                            base_e = _L71_nxt
                            base_prec = 10
                            base_var = 0
                            adim = adim if apta else _Vi[dim_next & 3][(dim_next >> 2) + adim]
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
    ce = _malloc(cap * 4)
    n = 0
    _Vi[ce & 3][(ce >> 2) + ((n := n + 1) - 1)] = a
    while tok == 44:
        next_tok()
        eu_reset()
        b = parse_assign()
        b = e_mat_cur(b)
        if n >= cap:
            cap = cap * 2
            ce = grow_i32(ce, n, cap)
        _Vi[ce & 3][(ce >> 2) + ((n := n + 1) - 1)] = b
    s = epos
    ech(40)
    i = 0
    while i < n:
        if i > 0:
            ech(44)
            ech(32)
        ecopy(_Vi[ce & 3][(ce >> 2) + i])
        i += 1
    e_s6(41, 91, 45, 49, 93, 0)
    eend()
    _free(ce)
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
        lhs_prec = expr_prec
        lhs_var = expr_is_var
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
            o_wr_view_stmt(lhs, lhs_prec, lhs_var, 0, -1, 100, 0, lptr_bt, dpk, rhs, rprec, rbt, rdir, rhr, rlo, rhi)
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
                if _Vi[ft_tok & 3][(ft_tok >> 2) + p] == 91:
                    depth += 1
                elif _Vi[ft_tok & 3][(ft_tok >> 2) + p] == 93:
                    depth -= 1
                p += 1
            if 1 if p < n_ft and _Vi[ft_tok & 3][(ft_tok >> 2) + p] == 61 else 0:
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
                ch = bt_rw_ch(bpk, 1)
                step = ptr_elem_bytes(bpk, 0, 0)
                o_ch(95)
                o_ch(119)
                o_ch(ch)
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
        _L11_saved_ft = ft_pos
        name = tok_id
        next_tok()
        if 1 if opt_compact and tok == 40 else 0:
            is_emp_call = 0
            if pool_eq_lit(name, 102, 114, 101, 101, 0, 0, 0, 0):
                is_emp_call = 1
            else:
                efi = find_fn(name)
                if 1 if (1 if efi >= 0 and _Vi[fn_def & 3][(fn_def >> 2) + efi] == 1 else 0) and _Vi[fn_is_empty & 3][(fn_is_empty >> 2) + efi] else 0:
                    is_emp_call = 1
            if is_emp_call:
                p_scan = ft_pos
                pd = 1
                while 1 if p_scan < n_ft and pd > 0 else 0:
                    if _Vi[ft_tok & 3][(ft_tok >> 2) + p_scan] == 40:
                        pd += 1
                    elif _Vi[ft_tok & 3][(ft_tok >> 2) + p_scan] == 41:
                        pd -= 1
                    p_scan += 1
                if 1 if p_scan < n_ft and (1 if (1 if _Vi[ft_tok & 3][(ft_tok >> 2) + p_scan] == 59 or _Vi[ft_tok & 3][(ft_tok >> 2) + p_scan] == 41 else 0) or _Vi[ft_tok & 3][(ft_tok >> 2) + p_scan] == 44 else 0) else 0:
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
                                qt = _Vi[ft_tok & 3][(ft_tok >> 2) + qi]
                                if 1 if (1 if (1 if (1 if qt == 61 or qt == 28 else 0) or qt == 29 else 0) or (1 if qt >= 30 and qt <= 36 else 0) else 0) or (1 if qt >= 141 and qt <= 143 else 0) else 0:
                                    has_se = 1
                                    break
                                if 1 if (1 if qt == 3 and qi + 1 < a_end else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + qi + 1] == 40 else 0:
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
                        _L12_step = ptr_elem_bytes(vpk, vdim, vpta)
                        o_str(_str(b"_rq("))
                        print_py_ident(name)
                        o_ch(41)
                        if is_inc:
                            o_str(_str(b" + "))
                        else:
                            o_str(_str(b" - "))
                        o_int(_L12_step)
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
                        o_str(_str(b"_r"))
                        o_ch(ech_c)
                        o_ch(40)
                        print_py_ident(name)
                        o_ch(41)
                        if is_inc:
                            o_str(_str(b" + 1.0"))
                        else:
                            o_str(_str(b" - 1.0"))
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
                    _L13_step = ptr_elem_bytes(vpk, vdim, vpta)
                    if is_inc:
                        o_str(_str(b" += "))
                    else:
                        o_str(_str(b" -= "))
                    o_int(_L13_step)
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
                    if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                        o_str(_str(b"_f32("))
                    print_py_ident(name)
                    if is_inc:
                        o_str(_str(b" + 1.0"))
                    else:
                        o_str(_str(b" - 1.0"))
                    if 1 if vbt == 8 and (0 if opt_float_eval_double else 1) else 0:
                        o_ch(41)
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
            _L14_rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            _L15_rbt = expr_bt
            _L16_rprec = expr_prec
            _L17_rhr = expr_has_rng
            _L18_rlo = expr_lo
            _L19_rhi = expr_hi
            _L20_rdir = expr_dirty
            if op != 61:
                _L14_rhs = e_mat(_L14_rhs, _L16_rprec, _L15_rbt, _L20_rdir)
                _L16_rprec = expr_prec
                _L20_rdir = 0
            _L21_lesc = is_loc_esc(name)
            lpk = is_sym_ptr(name)
            ldim = get_sym_dim(name)
            lpta = get_sym_pta(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            _L22_do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            snr = 1 if (1 if (1 if (0 if lu else 1) and lpk == 0 else 0) and needs_conv(bt_uac(lbt, _L15_rbt), lbt) else 0) else 0
            if _L21_lesc:
                _L23_ech_c = 113 if lpk else bt_rw_ch(0, lbt)
                o_ch(95)
                o_ch(119)
                o_ch(_L23_ech_c)
                o_ch(40)
                print_py_ident(name)
                o_str(_str(b", "))
                if op == 61:
                    if lpk == 0:
                        o_conv_to(_L14_rhs, _L16_rprec, _L15_rbt, _L20_rdir, _L17_rhr, _L18_rlo, _L19_rhi, lbt)
                    else:
                        _L14_rhs = e_mat(_L14_rhs, _L16_rprec, _L15_rbt, _L20_rdir)
                        print_ebuf(_L14_rhs)
                else:
                    lhs_e = epos
                    ech(95)
                    ech(114)
                    ech(_L23_ech_c)
                    ech(40)
                    e_py_ident(name)
                    ech(41)
                    eend()
                    if 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L15_rbt) else 0) else 0) and (1 if op >= 30 and op <= 33 else 0) else 0:
                        ubt = bt_uac(lbt, _L15_rbt)
                        le = e_conv_to(lhs_e, 100, lbt, 0, 0, 0, 0, ubt)
                        lp2 = expr_prec
                        re = e_conv_to(_L14_rhs, _L16_rprec, _L15_rbt, 0, 0, 0, 0, ubt)
                        rp2 = expr_prec
                        raw = epos
                        rawp = 10
                        w32 = 1 if (1 if (1 if ubt == 8 and (0 if opt_float_eval_double else 1) else 0) and lbt != 8 else 0) else 0
                        if op == 30:
                            if w32:
                                e_s4(95, 102, 51, 50)
                                ech(40)
                            ecopy_p(le, lp2, 10)
                            e_s4(32, 43, 32, 0)
                            ecopy_p(re, rp2, 11)
                            if w32:
                                ech(41)
                                rawp = 100
                            else:
                                rawp = 10
                        elif op == 31:
                            if w32:
                                e_s4(95, 102, 51, 50)
                                ech(40)
                            ecopy_p(le, lp2, 10)
                            e_s4(32, 45, 32, 0)
                            ecopy_p(re, rp2, 11)
                            if w32:
                                ech(41)
                                rawp = 100
                            else:
                                rawp = 10
                        elif op == 32:
                            if w32:
                                e_s4(95, 102, 51, 50)
                                ech(40)
                            ecopy_p(le, lp2, 11)
                            e_s4(32, 42, 32, 0)
                            ecopy_p(re, rp2, 12)
                            if w32:
                                ech(41)
                                rawp = 100
                            else:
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
                                e_s6(95, 102, 100, 105, 118, 51)
                                e_s4(50, 40, 0, 0)
                                ecopy(le)
                                ech(44)
                                ech(32)
                                ecopy(re)
                                ech(41)
                                rawp = 100
                        eend()
                        o_conv_to(raw, rawp, ubt, 0, 0, 0, 0, lbt)
                    elif 1 if op == 30 and lpk != 0 else 0:
                        _L24_step = ptr_elem_bytes(lpk, ldim, lpta)
                        print_ebuf(lhs_e)
                        o_str(_str(b" + "))
                        o_mul_stride(_L14_rhs, _L16_rprec, _L24_step)
                    elif 1 if op == 31 and lpk != 0 else 0:
                        _L25_step = ptr_elem_bytes(lpk, ldim, lpta)
                        print_ebuf(lhs_e)
                        o_str(_str(b" - "))
                        if _L25_step > 1:
                            o_mul_stride(_L14_rhs, _L16_rprec, _L25_step)
                        elif _L16_rprec < 11:
                            o_ch(40)
                            print_ebuf(_L14_rhs)
                            o_ch(41)
                        else:
                            print_ebuf(_L14_rhs)
                    else:
                        _L26_raw = epos
                        _L27_rawp = 10
                        if op == 30:
                            ecopy(lhs_e)
                            e_s4(32, 43, 32, 0)
                            ecopy_p(_L14_rhs, _L16_rprec, 11)
                            _L27_rawp = 10
                        elif op == 31:
                            ecopy(lhs_e)
                            e_s4(32, 45, 32, 0)
                            ecopy_p(_L14_rhs, _L16_rprec, 11)
                            _L27_rawp = 10
                        elif op == 32:
                            ecopy(lhs_e)
                            e_s4(32, 42, 32, 0)
                            ecopy_p(_L14_rhs, _L16_rprec, 12)
                            _L27_rawp = 11
                        elif op == 33:
                            e_s6(95, 99, 100, 105, 118, 40)
                            ecopy(lhs_e)
                            ech(44)
                            ech(32)
                            ecopy(_L14_rhs)
                            ech(41)
                            _L27_rawp = 100
                        elif op == 34:
                            e_s6(95, 99, 109, 111, 100, 40)
                            ecopy(lhs_e)
                            ech(44)
                            ech(32)
                            ecopy(_L14_rhs)
                            ech(41)
                            _L27_rawp = 100
                        elif op == 35:
                            ecopy(lhs_e)
                            e_s4(32, 60, 60, 32)
                            ecopy_p(_L14_rhs, _L16_rprec, 10)
                            _L27_rawp = 9
                        elif op == 36:
                            ecopy(lhs_e)
                            e_s4(32, 62, 62, 32)
                            ecopy_p(_L14_rhs, _L16_rprec, 10)
                            _L27_rawp = 9
                        elif op == 141:
                            ecopy(lhs_e)
                            e_s4(32, 38, 32, 0)
                            ecopy_p(_L14_rhs, _L16_rprec, 8)
                            _L27_rawp = 8
                        elif op == 142:
                            ecopy(lhs_e)
                            e_s4(32, 124, 32, 0)
                            ecopy_p(_L14_rhs, _L16_rprec, 6)
                            _L27_rawp = 6
                        else:
                            ecopy(lhs_e)
                            e_s4(32, 94, 32, 0)
                            ecopy_p(_L14_rhs, _L16_rprec, 7)
                            _L27_rawp = 7
                        eend()
                        if 1 if _L22_do_t and (1 if (1 if (1 if op == 30 or op == 31 else 0) or op == 32 else 0) or op == 33 else 0) else 0:
                            if ln == 32:
                                o_str(_str(b"_chk32("))
                            else:
                                o_str(_str(b"_chks("))
                            print_ebuf(_L26_raw)
                            if ln != 32:
                                o_str(_str(b", "))
                                o_int(ln)
                            o_ch(41)
                        elif 1 if _L22_do_t and (1 if op == 35 or op == 36 else 0) else 0:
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
                            print_ebuf(_L14_rhs)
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
                            print_ebuf(_L14_rhs)
                            o_str(_str(b", "))
                            o_int(ln)
                            o_ch(41)
                        elif 1 if (1 if lu and op != 141 else 0) or snr else 0:
                            o_wrap_bt(_L26_raw, _L27_rawp, lbt)
                        else:
                            print_ebuf(_L26_raw)
                o_ch(41)
                return
            print_py_ident(name)
            if op == 61:
                if lpk == 0:
                    o_str(_str(b" = "))
                    o_conv_to(_L14_rhs, _L16_rprec, _L15_rbt, _L20_rdir, _L17_rhr, _L18_rlo, _L19_rhi, lbt)
                    s_li = find_loc(name)
                    if 1 if s_li >= 0 and is_ssa_loc(name) else 0:
                        if 1 if (1 if _L17_rhr and (0 if _L20_rdir else 1) else 0) and (1 if (0 if needs_conv(_L15_rbt, lbt) else 1) or rng_fits_bt(_L18_rlo, _L19_rhi, lbt) else 0) else 0:
                            _Vi[loc_has_rng & 3][(loc_has_rng >> 2) + s_li] = 1
                            _Vi[loc_rlo & 3][(loc_rlo >> 2) + s_li] = _L18_rlo if _L18_rlo < 0 else 0
                            _Vi[loc_rhi & 3][(loc_rhi >> 2) + s_li] = _L19_rhi if _L19_rhi > 0 else 0
                        elif bt_has_safe_rng(lbt):
                            _Vi[loc_has_rng & 3][(loc_has_rng >> 2) + s_li] = 1
                            _Vi[loc_rlo & 3][(loc_rlo >> 2) + s_li] = bt_rng_lo(lbt)
                            _Vi[loc_rhi & 3][(loc_rhi >> 2) + s_li] = bt_rng_hi(lbt)
                        else:
                            _Vi[loc_has_rng & 3][(loc_has_rng >> 2) + s_li] = 0
                else:
                    _L14_rhs = e_mat(_L14_rhs, _L16_rprec, _L15_rbt, _L20_rdir)
                    o_str(_str(b" = "))
                    print_ebuf(_L14_rhs)
            elif 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L15_rbt) else 0) else 0) and (1 if op >= 30 and op <= 33 else 0) else 0:
                _L28_ubt = bt_uac(lbt, _L15_rbt)
                _L29_le = epos
                e_py_ident(name)
                eend()
                _L29_le = e_conv_to(_L29_le, 100, lbt, 0, 0, 0, 0, _L28_ubt)
                _L30_lp2 = expr_prec
                _L31_re = e_conv_to(_L14_rhs, _L16_rprec, _L15_rbt, 0, 0, 0, 0, _L28_ubt)
                _L32_rp2 = expr_prec
                _L33_raw = epos
                _L34_rawp = 10
                _L35_w32 = 1 if (1 if _L28_ubt == 8 and (0 if opt_float_eval_double else 1) else 0) else 0
                if op == 30:
                    if _L35_w32:
                        e_s4(95, 102, 51, 50)
                        ech(40)
                    ecopy_p(_L29_le, _L30_lp2, 10)
                    e_s4(32, 43, 32, 0)
                    ecopy_p(_L31_re, _L32_rp2, 11)
                    if _L35_w32:
                        ech(41)
                        _L34_rawp = 100
                    else:
                        _L34_rawp = 10
                elif op == 31:
                    if _L35_w32:
                        e_s4(95, 102, 51, 50)
                        ech(40)
                    ecopy_p(_L29_le, _L30_lp2, 10)
                    e_s4(32, 45, 32, 0)
                    ecopy_p(_L31_re, _L32_rp2, 11)
                    if _L35_w32:
                        ech(41)
                        _L34_rawp = 100
                    else:
                        _L34_rawp = 10
                elif op == 32:
                    if _L35_w32:
                        e_s4(95, 102, 51, 50)
                        ech(40)
                    ecopy_p(_L29_le, _L30_lp2, 11)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(_L31_re, _L32_rp2, 12)
                    if _L35_w32:
                        ech(41)
                        _L34_rawp = 100
                    else:
                        _L34_rawp = 11
                else:
                    if 1 if _L28_ubt == 9 or opt_float_eval_double else 0:
                        e_s6(95, 102, 100, 105, 118, 40)
                        ecopy(_L29_le)
                        ech(44)
                        ech(32)
                        ecopy(_L31_re)
                        ech(41)
                        _L34_rawp = 100
                    else:
                        e_s6(95, 102, 100, 105, 118, 51)
                        e_s4(50, 40, 0, 0)
                        ecopy(_L29_le)
                        ech(44)
                        ech(32)
                        ecopy(_L31_re)
                        ech(41)
                        _L34_rawp = 100
                eend()
                o_str(_str(b" = "))
                o_conv_to(_L33_raw, _L34_rawp, _L28_ubt, 0, 0, 0, 0, lbt)
            elif op == 30:
                if lpk != 0:
                    _L36_step = ptr_elem_bytes(lpk, ldim, lpta)
                    o_str(_str(b" += "))
                    o_mul_stride(_L14_rhs, _L16_rprec, _L36_step)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" + "))
                    if _L16_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" + "))
                    if _L16_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L22_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    o_str(_str(b" + "))
                    print_ebuf(_L14_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" += "))
                    print_ebuf(_L14_rhs)
            elif op == 31:
                if lpk != 0:
                    _L37_step = ptr_elem_bytes(lpk, ldim, lpta)
                    o_str(_str(b" -= "))
                    o_mul_stride(_L14_rhs, _L16_rprec, _L37_step)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" - "))
                    if _L16_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" - "))
                    if _L16_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L22_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    o_str(_str(b" - "))
                    print_ebuf(_L14_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" -= "))
                    print_ebuf(_L14_rhs)
            elif op == 32:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" * "))
                    if _L16_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" * "))
                    if _L16_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L22_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    o_str(_str(b" * "))
                    print_ebuf(_L14_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" *= "))
                    print_ebuf(_L14_rhs)
            elif op == 33:
                _L38_raw = epos
                e_s6(95, 99, 100, 105, 118, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(_L14_rhs)
                ech(41)
                eend()
                if _L22_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_ebuf(_L38_raw)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                elif 1 if lu or snr else 0:
                    o_str(_str(b" = "))
                    o_wrap_bt(_L38_raw, 100, lbt)
                else:
                    o_str(_str(b" = "))
                    print_ebuf(_L38_raw)
            elif op == 34:
                _L39_raw = epos
                e_s6(95, 99, 109, 111, 100, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(_L14_rhs)
                ech(41)
                eend()
                if 1 if lu or snr else 0:
                    o_str(_str(b" = "))
                    o_wrap_bt(_L39_raw, 100, lbt)
                else:
                    o_str(_str(b" = "))
                    print_ebuf(_L39_raw)
            elif op == 35:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shlu("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L14_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" << "))
                    if _L16_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif _L22_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shl32("))
                    else:
                        o_str(_str(b" = _shls("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L14_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" << "))
                    if _L16_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" <<= "))
                    print_ebuf(_L14_rhs)
            elif op == 36:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shru("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L14_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif _L22_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shr32("))
                    else:
                        o_str(_str(b" = _shrs("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L14_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" >> "))
                    if _L16_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" >>= "))
                    print_ebuf(_L14_rhs)
            elif op == 141:
                if snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" & "))
                    if _L16_rprec < 8:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" &= "))
                    print_ebuf(_L14_rhs)
            elif op == 142:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" | "))
                    if _L16_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" | "))
                    if _L16_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" |= "))
                    print_ebuf(_L14_rhs)
            else:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" ^ "))
                    if _L16_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" ^ "))
                    if _L16_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L14_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L14_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" ^= "))
                    print_ebuf(_L14_rhs)
            return
        if tok == 91:
            _L40_p = ft_pos
            n_br = 0
            while 1:
                _L41_depth = 1
                while 1 if _L40_p < n_ft and _L41_depth > 0 else 0:
                    if _Vi[ft_tok & 3][(ft_tok >> 2) + _L40_p] == 91:
                        _L41_depth += 1
                    elif _Vi[ft_tok & 3][(ft_tok >> 2) + _L40_p] == 93:
                        _L41_depth -= 1
                    _L40_p += 1
                n_br += 1
                if 1 if _L40_p < n_ft and _Vi[ft_tok & 3][(ft_tok >> 2) + _L40_p] == 91 else 0:
                    _L40_p += 1
                    continue
                break
            if 1 if _L40_p < n_ft and _Vi[ft_tok & 3][(ft_tok >> 2) + _L40_p] == 61 else 0:
                apk = is_sym_ptr(name)
                adim = get_sym_dim(name)
                apta = get_sym_pta(name)
                ach = 113 if apk else bt_rw_ch(0, get_sym_bt(name))
                cur = epos
                cur_var = 0
                cur_al = 0
                if is_loc_esc(name):
                    e_rd_esc(name, ach)
                else:
                    e_py_ident(name)
                    cur_var = 1
                    if 1 if get_sym_arr(name) > 0 or (1 if adim > 0 and (0 if apta else 1) else 0) else 0:
                        cur_al = 1
                eend()
                cur_prec = 100
                sub = 0
                _L42_sub_prec = 100
                bi = 0
                while bi < n_br:
                    expect(91)
                    idx = parse_expr()
                    idx = e_mat_cur(idx)
                    idx_p = expr_is_ptr
                    idx_dim = expr_dim
                    idx_pta = expr_pta
                    idx_prec = expr_prec
                    idx_var = expr_is_var
                    expect(93)
                    if 1 if (1 if bi == 0 and apk == 0 else 0) and idx_p != 0 else 0:
                        tmp_c = cur
                        tmp_p = cur_prec
                        cur = idx
                        cur_prec = idx_prec
                        cur_var = idx_var
                        cur_al = 0
                        idx = tmp_c
                        idx_prec = tmp_p
                        apk = idx_p
                        adim = idx_dim
                        apta = idx_pta
                    if bi < n_br - 1:
                        if 1 if adim > 0 and (1 if apta != 0 or _Vi[dim_next & 3][(dim_next >> 2) + adim] > 0 else 0) else 0:
                            _L43_step = ptr_elem_bytes(apk, adim, apta)
                            nxt = epos
                            e_addr_add(cur, cur_prec, idx, idx_prec, _L43_step)
                            eend()
                            cur = nxt
                            cur_prec = 10
                            cur_var = 0
                            adim = adim if apta else _Vi[dim_next & 3][(dim_next >> 2) + adim]
                            apta = 0
                        else:
                            _L44_step = ptr_elem_bytes(apk, 0, 0)
                            _L45_nxt = epos
                            e_rd_view(cur, cur_prec, cur_var, cur_al, idx, idx_prec, _L44_step, apk, 1)
                            eend()
                            cur = _L45_nxt
                            cur_prec = 100
                            cur_var = 0
                            cur_al = 0
                            apk = ptr_deref(apk)
                    else:
                        sub = idx
                        _L42_sub_prec = idx_prec
                    bi += 1
                expect(61)
                _L46_rhs = parse_assign()
                _L47_rbt = expr_bt
                _L48_rprec = expr_prec
                _L49_rhr = expr_has_rng
                _L50_rlo = expr_lo
                _L51_rhi = expr_hi
                _L52_rdir = expr_dirty
                _L53_dpk = ptr_deref(apk)
                _L54_step = ptr_elem_bytes(apk, adim, apta)
                o_wr_view_stmt(cur, cur_prec, cur_var, cur_al, sub, _L42_sub_prec, _L54_step, apk, _L53_dpk, _L46_rhs, _L48_rprec, _L47_rbt, _L52_rdir, _L49_rhr, _L50_rlo, _L51_rhi)
                return
        ft_restore(_L11_saved_ft)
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
        stride = stride * _Vi[dims & 3][(dims >> 2) + di]
        di += 1
    cur_len = _Vi[dims & 3][(dims >> 2) + lvl]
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
        elif 1 if (1 if (1 if (1 if tok == 2 and parr_pk == 0 else 0) and lvl + 1 < ndims else 0) and _Vi[dims & 3][(dims >> 2) + ndims - 1] > 0 else 0) and bt_bits(bt) == 8 else 0:
            row_n = _Vi[dims & 3][(dims >> 2) + ndims - 1]
            si = 0
            while 1 if si < str_len and si < row_n else 0:
                cv = _Vi[str_buf & 3][(str_buf >> 2) + si] & 255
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
    _sp0 = _SP[0]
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
            dims = _salloc(64)
            ndims = 0
            while tok == 91:
                next_tok()
                dv = 0
                if tok != 93:
                    dv = pc_bor()
                expect(93)
                if ndims < 16:
                    _Vi[0][(dims >> 2) + ((ndims := ndims + 1) - 1)] = dv
            if 1 if ndims > 0 and (0 if is_pta else 1) else 0:
                pk = ptr_add_star(pk, bt)
            add_td(name, bt, pk)
            if ndims > 0:
                _Vi[td_dim & 3][(td_dim >> 2) + n_td - 1] = dim_build(dims, 0, ndims)
                _Vi[td_pta & 3][(td_pta >> 2) + n_td - 1] = is_pta
            if tok == 44:
                next_tok()
                continue
            break
        expect(59)
    finally:
        _SP[0] = _sp0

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
    _sp0 = _SP[0]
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
            dims = _salloc(64)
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
                    _Vi[0][(dims >> 2) + ((ndims := ndims + 1) - 1)] = dv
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
                arr_n = _Vi[0][(dims >> 2) + 0]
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
            _Vi[loc_parr & 3][(loc_parr >> 2) + n_loc - 1] = 0
            _Vi[loc_dim & 3][(loc_dim >> 2) + n_loc - 1] = sym_dim
            _Vi[loc_pta & 3][(loc_pta >> 2) + n_loc - 1] = sym_pta
            emitted_any = 1
            elem_sz = 8 if elem_is_ptr else bt_size(bt)
            wr_ch = 113 if elem_is_ptr else bt_rw_ch(0, bt)
            if is_stat:
                py_off = make_static_ident(name)
                _Vi[loc_py & 3][(loc_py >> 2) + n_loc - 1] = py_off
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
                                _Vi[loc_arr & 3][(loc_arr >> 2) + n_loc - 1] = arr_n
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
                                cv = _Vi[str_buf & 3][(str_buf >> 2) + si] & 255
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
                                        ist = ist * _Vi[0][(dims >> 2) + di]
                                        di += 1
                                    _Vi[0][(dims >> 2) + 0] = _cdiv(iv_len + ist - 1, ist)
                                    if _Vi[0][(dims >> 2) + 0] <= 0:
                                        _Vi[0][(dims >> 2) + 0] = 1
                                    sym_dim = dim_build(dims, 0, ndims)
                                    arr_n = dim_total(sym_dim)
                                    _Vi[loc_dim & 3][(loc_dim >> 2) + n_loc - 1] = sym_dim
                                else:
                                    arr_n = iv_len if iv_len > 0 else 1
                                _Vi[loc_arr & 3][(loc_arr >> 2) + n_loc - 1] = arr_n
                            sl_str(_str(b" = _galloc("))
                            sl_int(arr_n * elem_sz)
                            sl_str(_str(b")\n"))
                            _L1_si = 0
                            while 1 if _L1_si < iv_len and _L1_si < arr_n else 0:
                                if _Vi[iv_buf & 3][(iv_buf >> 2) + _L1_si] >= 0:
                                    sl_str(_str(b"_w"))
                                    sl_ch(wr_ch)
                                    sl_ch(40)
                                    sl_pool(py_off)
                                    if _L1_si > 0:
                                        sl_str(_str(b" + "))
                                        sl_int(_L1_si * elem_sz)
                                    sl_str(_str(b", "))
                                    sl_ebuf(_Vi[iv_buf & 3][(iv_buf >> 2) + _L1_si])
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
                                if _Vi[ft_tok & 3][(ft_tok >> 2) + qi] == 3:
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
                            sl_str(_str(b" = 0.0\n"))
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
                            _Vi[loc_arr & 3][(loc_arr >> 2) + n_loc - 1] = arr_n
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
                            _L4_cv = _Vi[str_buf & 3][(str_buf >> 2) + _L3_si] & 255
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
                                    _L5_ist = _L5_ist * _Vi[0][(dims >> 2) + _L6_di]
                                    _L6_di += 1
                                _Vi[0][(dims >> 2) + 0] = _cdiv(iv_len + _L5_ist - 1, _L5_ist)
                                if _Vi[0][(dims >> 2) + 0] <= 0:
                                    _Vi[0][(dims >> 2) + 0] = 1
                                sym_dim = dim_build(dims, 0, ndims)
                                arr_n = dim_total(sym_dim)
                                _Vi[loc_dim & 3][(loc_dim >> 2) + n_loc - 1] = sym_dim
                            else:
                                arr_n = iv_len if iv_len > 0 else 1
                            _Vi[loc_arr & 3][(loc_arr >> 2) + n_loc - 1] = arr_n
                        o_str(_str(b" = _salloc("))
                        o_int(arr_n * elem_sz)
                        if 0 if opt_no_asan else 1:
                            o_str(_str(b", _stk)"))
                        else:
                            o_ch(41)
                        nl()
                        _L7_si = 0
                        while 1 if _L7_si < iv_len and _L7_si < arr_n else 0:
                            if _Vi[iv_buf & 3][(iv_buf >> 2) + _L7_si] >= 0:
                                emit_indent()
                                o_str(_str(b"_w"))
                                o_ch(wr_ch)
                                o_ch(40)
                                print_py_ident(name)
                                if _L7_si > 0:
                                    o_str(_str(b" + "))
                                    o_int(_L7_si * elem_sz)
                                o_str(_str(b", "))
                                print_ebuf(_Vi[iv_buf & 3][(iv_buf >> 2) + _L7_si])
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
                        o_str(_str(b", 1)"))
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
                        o_str(_str(b", 0, 1)"))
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
                            _Vi[loc_has_rng & 3][(loc_has_rng >> 2) + s_li] = 1
                            _Vi[loc_rlo & 3][(loc_rlo >> 2) + s_li] = _L19_ilo
                            _Vi[loc_rhi & 3][(loc_rhi >> 2) + s_li] = _L20_ihi
                        elif bt_has_safe_rng(bt):
                            _Vi[loc_has_rng & 3][(loc_has_rng >> 2) + s_li] = 1
                            _Vi[loc_rlo & 3][(loc_rlo >> 2) + s_li] = bt_rng_lo(bt)
                            _Vi[loc_rhi & 3][(loc_rhi >> 2) + s_li] = bt_rng_hi(bt)
                        else:
                            _Vi[loc_has_rng & 3][(loc_has_rng >> 2) + s_li] = 0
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
        _SP[0] = _sp0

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
        t = _Vi[ft_tok & 3][(ft_tok >> 2) + p]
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
            if _Vi[ft_tok & 3][(ft_tok >> 2) + p] == 123:
                depth += 1
            elif _Vi[ft_tok & 3][(ft_tok >> 2) + p] == 125:
                depth -= 1
            p += 1
        return p if depth == 0 else -1
    if 1 if (1 if (1 if (1 if first_tok == 12 or first_tok == 14 else 0) or first_tok == 15 else 0) or first_tok == 19 else 0) or first_tok == 144 else 0:
        return -1
    p = start_p
    pdepth = 0
    while p < n_ft:
        t = _Vi[ft_tok & 3][(ft_tok >> 2) + p]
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
        t = _Vi[ft_tok & 3][(ft_tok >> 2) + p]
        if t == 38:
            is_u = 0 if (1 if (1 if (1 if prev_t == 3 or prev_t == 1 else 0) or prev_t == 41 else 0) or prev_t == 93 else 0) else 1
            if 1 if (1 if is_u and p + 1 < p_end else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + p + 1] == 3 else 0:
                id_s = _Vi[ft_id & 3][(ft_id >> 2) + p + 1]
                if 1 if pool_eq(id_s, v1) or (1 if v2 >= 0 and pool_eq(id_s, v2) else 0) else 0:
                    return 1
                prev_t = 3
                p += 2
                continue
            prev_t = 38
            p += 1
            continue
        if t == 3:
            _L1_id_s = _Vi[ft_id & 3][(ft_id >> 2) + p]
            if 1 if pool_eq(_L1_id_s, v1) or (1 if v2 >= 0 and pool_eq(_L1_id_s, v2) else 0) else 0:
                if 1 if prev_t == 28 or prev_t == 29 else 0:
                    return 1
                if p + 1 < p_end:
                    nt = _Vi[ft_tok & 3][(ft_tok >> 2) + p + 1]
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
        t = _Vi[ft_tok & 3][(ft_tok >> 2) + p]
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
            if 1 if p + 1 < p_end and _Vi[ft_tok & 3][(ft_tok >> 2) + p + 1] == 40 else 0:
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
            if pool_eq(_Vi[ft_id & 3][(ft_id >> 2) + p], vname):
                if 1 if (1 if (1 if depth == 0 and uncond else 0) and p + 1 < p_end else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + p + 1] == 61 else 0:
                    r = p + 2
                    rhs_ok = 1
                    while 1 if r < p_end and _Vi[ft_tok & 3][(ft_tok >> 2) + r] != 59 else 0:
                        if 1 if _Vi[ft_tok & 3][(ft_tok >> 2) + r] == 3 and pool_eq(_Vi[ft_id & 3][(ft_id >> 2) + r], vname) else 0:
                            rhs_ok = 0
                            break
                        if 1 if _Vi[ft_tok & 3][(ft_tok >> 2) + r] == 123 or _Vi[ft_tok & 3][(ft_tok >> 2) + r] == 125 else 0:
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
            while _Vi[ebuf & 3][(ebuf >> 2) + cond_off + clen] != 0:
                clen += 1
        cond_save = _malloc((clen + 1) * 4)
        if has_cond:
            ci = 0
            while ci < clen:
                _Vi[cond_save & 3][(cond_save >> 2) + ci] = _Vi[ebuf & 3][(ebuf >> 2) + cond_off + ci]
                ci += 1
            _Vi[cond_save & 3][(cond_save >> 2) + clen] = 0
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
                    o_ch(_Vi[cond_save & 3][(cond_save >> 2) + k])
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
                    o_ch(_Vi[cond_save & 3][(cond_save >> 2) + _L3_k])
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
                    o_ch(_Vi[cond_save & 3][(cond_save >> 2) + _L5_k])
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
        _free(cond_save)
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
        cvals = _malloc(cval_cap * 4)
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
                _Vi[cvals & 3][(cvals >> 2) + ((ncvals := ncvals + 1) - 1)] = cv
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
        _Vi[sw_st & 3][(sw_st >> 2) + sw_sp] = sid
        _Vi[sw_has_c & 3][(sw_has_c >> 2) + sw_sp] = has_sw_cont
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
                g_vals = _malloc(g_cap * 4)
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
                        _Vi[g_vals & 3][(g_vals >> 2) + ((g_n := g_n + 1) - 1)] = _L12_cv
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
                            if _Vi[g_vals & 3][(g_vals >> 2) + gi] == _Vi[cvals & 3][(cvals >> 2) + oi]:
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
                                    if _Vi[g_vals & 3][(g_vals >> 2) + _L14_gi] == _Vi[cvals & 3][(cvals >> 2) + oi]:
                                        _L13_in_grp = 1
                                        break
                                    _L14_gi += 1
                                if 0 if _L13_in_grp else 1:
                                    o_int(_Vi[cvals & 3][(cvals >> 2) + oi])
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
                                    if _Vi[g_vals & 3][(g_vals >> 2) + _L16_gi] == _Vi[cvals & 3][(cvals >> 2) + oi]:
                                        _L15_in_grp = 1
                                        break
                                    _L16_gi += 1
                                if 0 if _L15_in_grp else 1:
                                    if 0 if first_o else 1:
                                        o_str(_str(b", "))
                                    o_int(_Vi[cvals & 3][(cvals >> 2) + oi])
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
                        o_int(_Vi[g_vals & 3][(g_vals >> 2) + 0])
                        o_ch(58)
                    else:
                        o_str(_str(b" in ("))
                        _L17_gi = 0
                        while _L17_gi < g_n:
                            if _L17_gi > 0:
                                o_str(_str(b", "))
                            o_int(_Vi[g_vals & 3][(g_vals >> 2) + _L17_gi])
                            _L17_gi += 1
                        o_str(_str(b"):"))
                nl()
                _free(g_vals)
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
                    o_int(_Vi[sw_st & 3][(sw_st >> 2) + sw_sp - 2])
                    o_str(_str(b" = True; break"))
                else:
                    o_str(_str(b"continue"))
                nl()
        expect(125)
        _free(cvals)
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
            o_int(_Vi[sw_st & 3][(sw_st >> 2) + sw_sp - 1])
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
            if pool_eq(_Vi[glb_name & 3][(glb_name >> 2) + i], _Vi[pnames & 3][(pnames >> 2) + j]):
                shadowed = 1
            j += 1
        if 1 if (1 if (0 if shadowed else 1) and _Vi[glb_written & 3][(glb_written >> 2) + i] else 0) and (0 if _Vi[glb_esc & 3][(glb_esc >> 2) + i] else 1) else 0:
            if 0 if any else 1:
                emit_indent()
                o_str(_str(b"global "))
                any = 1
            else:
                o_str(_str(b", "))
            print_py_ident(_Vi[glb_name & 3][(glb_name >> 2) + i])
        i += 1
    if any:
        nl()

def parse_program():
    global src_line, epos, tok, tok_num, tok_id, tok_is_uns, tok_num_str, n_loc, n_seen_loc, loc_uid, block_depth, sl_len, glb_name, glb_hnext, glb_ptr, glb_bt, glb_arr, glb_parr, glb_dim, glb_pta, glb_file, glb_line, glb_stat, glb_written, glb_esc, n_glb, glb_cap, n_td, iv_len, cur_fn_ret_seen, cur_fn_ret_ok, cur_fn_rlo, cur_fn_rhi, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_pdim, inl_ppta, inl_plen, inl_pcap, n_esc, n_nn_loc, fn_has_stack, fn_has_parr, ft_mode, ft_pos, main_nparams, err_count, indent, cur_fn_ret_bt, cur_fn_ret_ptr, cur_fn_idx
    _sp0 = _SP[0]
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
                pnames = _malloc(32 * 4)
                pptr = _malloc(32 * 4)
                pbt_arr = _malloc(32 * 4)
                pdim = _malloc(32 * 4)
                ppta = _malloc(32 * 4)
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
                        d_arr = _salloc(64)
                        nd = 0
                        while tok == 91:
                            next_tok()
                            dv = 0
                            if tok != 93:
                                dv = pc_bor()
                            expect(93)
                            if nd < 16:
                                _Vi[0][(d_arr >> 2) + ((nd := nd + 1) - 1)] = dv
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
                            _Vi[pnames & 3][(pnames >> 2) + nparams] = pid
                            _Vi[pptr & 3][(pptr >> 2) + nparams] = pp
                            _Vi[pbt_arr & 3][(pbt_arr >> 2) + nparams] = pbt
                            _Vi[pdim & 3][(pdim >> 2) + nparams] = d_id
                            _Vi[ppta & 3][(ppta >> 2) + nparams] = d_pta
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
                        kd_arr = _salloc(64)
                        knd = 0
                        while tok == 91:
                            next_tok()
                            _L1_dv = 0
                            if tok != 93:
                                _L1_dv = pc_bor()
                            expect(93)
                            if knd < 16:
                                _Vi[0][(kd_arr >> 2) + ((knd := knd + 1) - 1)] = _L1_dv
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
                            if _Vi[pnames & 3][(pnames >> 2) + pi] == knm:
                                _Vi[pptr & 3][(pptr >> 2) + pi] = kpp
                                _Vi[pbt_arr & 3][(pbt_arr >> 2) + pi] = kbt
                                _Vi[pdim & 3][(pdim >> 2) + pi] = kd_id
                                _Vi[ppta & 3][(ppta >> 2) + pi] = kd_pta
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
                    _free(pnames)
                    _free(pptr)
                    _free(pbt_arr)
                    _free(pdim)
                    _free(ppta)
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
                                _Vi[glb_name & 3][(glb_name >> 2) + n_glb] = m_name
                                gh = id_bucket(m_name)
                                _Vi[glb_hnext & 3][(glb_hnext >> 2) + n_glb] = _Vi[glb_hhead & 3][(glb_hhead >> 2) + gh]
                                _Vi[glb_hhead & 3][(glb_hhead >> 2) + gh] = n_glb
                                _Vi[glb_ptr & 3][(glb_ptr >> 2) + n_glb] = m_ptr
                                _Vi[glb_bt & 3][(glb_bt >> 2) + n_glb] = bt
                                _Vi[glb_arr & 3][(glb_arr >> 2) + n_glb] = m_arr
                                _Vi[glb_parr & 3][(glb_parr >> 2) + n_glb] = 0
                                _Vi[glb_dim & 3][(glb_dim >> 2) + n_glb] = 0
                                _Vi[glb_pta & 3][(glb_pta >> 2) + n_glb] = 0
                                _Vi[glb_file & 3][(glb_file >> 2) + n_glb] = cur_file
                                _Vi[glb_line & 3][(glb_line >> 2) + n_glb] = decl_line
                                _Vi[glb_stat & 3][(glb_stat >> 2) + n_glb] = is_stat
                                m_gesc = 1 if (1 if (1 if m_arr == 0 and bt != 7 else 0) and is_gesc_name(m_name) else 0) else 0
                                _Vi[glb_esc & 3][(glb_esc >> 2) + n_glb] = m_gesc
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
                    _Vi[fn_out_s & 3][(fn_out_s >> 2) + this_fi] = out_len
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
                        if _Vi[ft_tok & 3][(ft_tok >> 2) + ei] != 59:
                            is_emp = 0
                            break
                        ei += 1
                    _Vi[fn_is_empty & 3][(fn_is_empty >> 2) + this_fi] = is_emp
                    pti = 0
                    while pti < nparams:
                        if find_td(_Vi[pnames & 3][(pnames >> 2) + pti]) >= 0:
                            add_td(_Vi[pnames & 3][(pnames >> 2) + pti], -1, 0)
                        pti += 1
                    scan_fn_body()
                    n_td = saved_fn_td
                    scan_fn_nonneg_ssa(pnames, nparams)
                    if 1 if (1 if (1 if (1 if (1 if (1 if is_inl and (0 if fn_has_stack else 1) else 0) and n_ft >= 4 else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + 0] == 123 else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + 1] == 16 else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + n_ft - 2] == 59 else 0) and _Vi[ft_tok & 3][(ft_tok >> 2) + n_ft - 1] == 125 else 0:
                        ok_inl = 1
                        gi = 0
                        while gi < n_glb:
                            if _Vi[glb_written & 3][(glb_written >> 2) + gi]:
                                ok_inl = 0
                                break
                            gi += 1
                        ti = 2
                        while 1 if ok_inl and ti < n_ft - 2 else 0:
                            if 1 if (1 if _Vi[ft_tok & 3][(ft_tok >> 2) + ti] == 59 or _Vi[ft_tok & 3][(ft_tok >> 2) + ti] == 2 else 0) or _Vi[ft_tok & 3][(ft_tok >> 2) + ti] == 136 else 0:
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
                                _Vi[inl_tok & 3][(inl_tok >> 2) + inl_len] = _Vi[ft_tok & 3][(ft_tok >> 2) + ti]
                                _Vi[inl_num & 3][(inl_num >> 2) + inl_len] = _Vi[ft_num & 3][(ft_num >> 2) + ti]
                                _Vi[inl_id & 3][(inl_id >> 2) + inl_len] = _Vi[ft_id & 3][(ft_id >> 2) + ti]
                                _Vi[inl_uns & 3][(inl_uns >> 2) + inl_len] = _Vi[ft_uns & 3][(ft_uns >> 2) + ti]
                                _Vi[inl_nstr & 3][(inl_nstr >> 2) + inl_len] = _Vi[ft_nstr & 3][(ft_nstr >> 2) + ti]
                                _Vi[inl_line & 3][(inl_line >> 2) + inl_len] = _Vi[ft_line & 3][(ft_line >> 2) + ti]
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
                                _Vi[inl_pname & 3][(inl_pname >> 2) + inl_plen] = _Vi[pnames & 3][(pnames >> 2) + _L2_pi]
                                _Vi[inl_pptr & 3][(inl_pptr >> 2) + inl_plen] = _Vi[pptr & 3][(pptr >> 2) + _L2_pi]
                                _Vi[inl_pbt & 3][(inl_pbt >> 2) + inl_plen] = _Vi[pbt_arr & 3][(pbt_arr >> 2) + _L2_pi]
                                _Vi[inl_pdim & 3][(inl_pdim >> 2) + inl_plen] = _Vi[pdim & 3][(pdim >> 2) + _L2_pi]
                                _Vi[inl_ppta & 3][(inl_ppta >> 2) + inl_plen] = _Vi[ppta & 3][(ppta >> 2) + _L2_pi]
                                inl_plen += 1
                                _L2_pi += 1
                            _Vi[fn_is_inl & 3][(fn_is_inl >> 2) + this_fi] = 1
                            _Vi[fn_inl_pos & 3][(fn_inl_pos >> 2) + this_fi] = ip_start
                            _Vi[fn_inl_end & 3][(fn_inl_end >> 2) + this_fi] = inl_len - 1
                            _Vi[fn_inl_np & 3][(fn_inl_np >> 2) + this_fi] = nparams
                            _Vi[fn_inl_pbase & 3][(fn_inl_pbase >> 2) + this_fi] = pb_start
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
                    print_py_ident(_Vi[pnames & 3][(pnames >> 2) + i])
                    pesc = 1 if is_esc_name(_Vi[pnames & 3][(pnames >> 2) + i]) else 0
                    add_loc_ex(_Vi[pnames & 3][(pnames >> 2) + i], _Vi[pptr & 3][(pptr >> 2) + i], _Vi[pbt_arr & 3][(pbt_arr >> 2) + i], 0, pesc, 1)
                    _Vi[loc_dim & 3][(loc_dim >> 2) + n_loc - 1] = _Vi[pdim & 3][(pdim >> 2) + i]
                    _Vi[loc_pta & 3][(loc_pta >> 2) + n_loc - 1] = _Vi[ppta & 3][(ppta >> 2) + i]
                    i += 1
                o_str(_str(b"):"))
                nl()
                indent = 1
                emit_globals_decl(pnames, nparams)
                use_stk = 1 if (1 if has_stk and (0 if opt_no_asan else 1) else 0) else 0
                use_sp = 1 if (1 if has_stk and opt_no_asan else 0) else 0
                if use_stk:
                    emit_indent()
                    o_str(_str(b"_stk = []"))
                    nl()
                    emit_indent()
                    o_str(_str(b"try:"))
                    nl()
                    indent += 1
                elif use_sp:
                    emit_indent()
                    o_str(_str(b"_sp0 = _SP[0]"))
                    nl()
                    emit_indent()
                    o_str(_str(b"try:"))
                    nl()
                    indent += 1
                i = 0
                while i < nparams:
                    if 1 if (1 if _Vi[pptr & 3][(pptr >> 2) + i] == 0 and _Vi[pbt_arr & 3][(pbt_arr >> 2) + i] != 1 else 0) and _Vi[pbt_arr & 3][(pbt_arr >> 2) + i] != 7 else 0:
                        pb = _Vi[pbt_arr & 3][(pbt_arr >> 2) + i]
                        pn = bt_bits(pb)
                        emit_indent()
                        print_py_ident(_Vi[pnames & 3][(pnames >> 2) + i])
                        o_str(_str(b" = "))
                        if pb == 8:
                            o_str(_str(b"_float_t(") if opt_float_eval_double else _str(b"_f32("))
                            print_py_ident(_Vi[pnames & 3][(pnames >> 2) + i])
                            o_ch(41)
                        elif pb == 9:
                            o_str(_str(b"_float_t("))
                            print_py_ident(_Vi[pnames & 3][(pnames >> 2) + i])
                            o_ch(41)
                        elif bt_is_uns(pb):
                            print_py_ident(_Vi[pnames & 3][(pnames >> 2) + i])
                            o_str(_str(b" & "))
                            o_mask(pn)
                        elif pn == 8:
                            o_str(_str(b"_i8("))
                            print_py_ident(_Vi[pnames & 3][(pnames >> 2) + i])
                            o_ch(41)
                        else:
                            o_ch(40)
                            print_py_ident(_Vi[pnames & 3][(pnames >> 2) + i])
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
                        if is_esc_name(_Vi[pnames & 3][(pnames >> 2) + i]):
                            emit_indent()
                            print_py_ident(_Vi[pnames & 3][(pnames >> 2) + i])
                            o_str(_str(b" = _slot("))
                            if _Vi[pptr & 3][(pptr >> 2) + i] != 0:
                                o_str(_str(b"'q'"))
                            else:
                                print_fmt_tok(_Vi[pbt_arr & 3][(pbt_arr >> 2) + i])
                            o_str(_str(b", "))
                            print_py_ident(_Vi[pnames & 3][(pnames >> 2) + i])
                            if use_stk:
                                o_str(_str(b", _stk)"))
                                nl()
                            else:
                                o_str(_str(b", 1)"))
                                nl()
                        i += 1
                _free(pnames)
                _free(pptr)
                _free(pbt_arr)
                _free(pdim)
                _free(ppta)
                cur_fn_ret_seen = 0
                cur_fn_ret_ok = 1
                cur_fn_rlo = 0
                cur_fn_rhi = 0
                parse_block()
                n_td = saved_fn_td
                if 1 if (1 if is_ptr == 0 and cur_fn_ret_seen else 0) and cur_fn_ret_ok else 0:
                    _Vi[fn_has_rng & 3][(fn_has_rng >> 2) + this_fi] = 1
                    _Vi[fn_rlo & 3][(fn_rlo >> 2) + this_fi] = cur_fn_rlo
                    _Vi[fn_rhi & 3][(fn_rhi >> 2) + this_fi] = cur_fn_rhi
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
                elif use_sp:
                    indent -= 1
                    emit_indent()
                    o_str(_str(b"finally:"))
                    nl()
                    indent += 1
                    emit_indent()
                    o_str(_str(b"_SP[0] = _sp0"))
                    nl()
                    indent -= 1
                indent = 0
                nl()
                if sl_len > 0:
                    si = 0
                    while si < sl_len:
                        o_ch(_M[sl_buf + si])
                        si += 1
                    nl()
                    sl_len = 0
                if opt_compact:
                    _Vi[fn_out_e & 3][(fn_out_e >> 2) + this_fi] = out_len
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
                    gdims = _salloc(64)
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
                            _Vi[0][(gdims >> 2) + ((gndims := gndims + 1) - 1)] = _L3_dv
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
                        arr_n = _Vi[0][(gdims >> 2) + 0]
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
                                        ist = ist * _Vi[0][(gdims >> 2) + di]
                                        di += 1
                                    _Vi[0][(gdims >> 2) + 0] = _cdiv(iv_len + ist - 1, ist)
                                    if _Vi[0][(gdims >> 2) + 0] <= 0:
                                        _Vi[0][(gdims >> 2) + 0] = 1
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
                            err_str(_Vi[glb_file & 3][(glb_file >> 2) + gidx])
                            _fprintf(stderr, ":%d: note: previous definition is here\n", _Vi[glb_line & 3][(glb_line >> 2) + gidx])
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
                            _Vi[glb_name & 3][(glb_name >> 2) + n_glb] = name
                            _L4_gh = id_bucket(name)
                            _Vi[glb_hnext & 3][(glb_hnext >> 2) + n_glb] = _Vi[glb_hhead & 3][(glb_hhead >> 2) + _L4_gh]
                            _Vi[glb_hhead & 3][(glb_hhead >> 2) + _L4_gh] = n_glb
                            _Vi[glb_ptr & 3][(glb_ptr >> 2) + n_glb] = is_ptr
                            _Vi[glb_bt & 3][(glb_bt >> 2) + n_glb] = bt
                            _Vi[glb_arr & 3][(glb_arr >> 2) + n_glb] = arr_n
                            _Vi[glb_parr & 3][(glb_parr >> 2) + n_glb] = 0
                            _Vi[glb_dim & 3][(glb_dim >> 2) + n_glb] = sym_dim
                            _Vi[glb_pta & 3][(glb_pta >> 2) + n_glb] = sym_pta
                            _Vi[glb_file & 3][(glb_file >> 2) + n_glb] = cur_file
                            _Vi[glb_line & 3][(glb_line >> 2) + n_glb] = decl_line
                            _Vi[glb_stat & 3][(glb_stat >> 2) + n_glb] = is_stat
                            is_gesc = 1 if (1 if (1 if arr_n == 0 and bt != 7 else 0) and is_gesc_name(name) else 0) else 0
                            _Vi[glb_esc & 3][(glb_esc >> 2) + n_glb] = is_gesc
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
                                        cv = _Vi[str_buf & 3][(str_buf >> 2) + _L5_si] & 255
                                        if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and cv >= 128 else 0:
                                            cv = cv - 256
                                        o_int(cv)
                                        o_ch(41)
                                        nl()
                                        _L5_si += 1
                                elif g_has_iv:
                                    _L6_si = 0
                                    while 1 if _L6_si < iv_len and _L6_si < arr_n else 0:
                                        if _Vi[iv_buf & 3][(iv_buf >> 2) + _L6_si] >= 0:
                                            o_str(_str(b"_w"))
                                            o_ch(g_wch)
                                            o_ch(40)
                                            print_py_ident(name)
                                            if _L6_si > 0:
                                                o_str(_str(b" + "))
                                                o_int(_L6_si * g_esz)
                                            o_str(_str(b", "))
                                            print_ebuf(_Vi[iv_buf & 3][(iv_buf >> 2) + _L6_si])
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
                print_pool(_Vi[f32_lit_off & 3][(f32_lit_off >> 2) + fi_lit])
                o_ch(41)
                nl()
                fi_lit += 1
    finally:
        _SP[0] = _sp0

def prescan_is_fp_id(s_off, len):
    if 1 if (1 if (1 if (1 if (1 if len == 5 and _Vi[src & 3][(src >> 2) + s_off] == 102 else 0) and _Vi[src & 3][(src >> 2) + s_off + 1] == 108 else 0) and _Vi[src & 3][(src >> 2) + s_off + 2] == 111 else 0) and _Vi[src & 3][(src >> 2) + s_off + 3] == 97 else 0) and _Vi[src & 3][(src >> 2) + s_off + 4] == 116 else 0:
        return 2
    if 1 if (1 if (1 if (1 if (1 if (1 if len == 6 and _Vi[src & 3][(src >> 2) + s_off] == 100 else 0) and _Vi[src & 3][(src >> 2) + s_off + 1] == 111 else 0) and _Vi[src & 3][(src >> 2) + s_off + 2] == 117 else 0) and _Vi[src & 3][(src >> 2) + s_off + 3] == 98 else 0) and _Vi[src & 3][(src >> 2) + s_off + 4] == 108 else 0) and _Vi[src & 3][(src >> 2) + s_off + 5] == 101 else 0:
        return 1
    if len == 3:
        c0 = _Vi[src & 3][(src >> 2) + s_off]
        c1 = _Vi[src & 3][(src >> 2) + s_off + 1]
        c2 = _Vi[src & 3][(src >> 2) + s_off + 2]
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if c0 == 115 and c1 == 105 else 0) and c2 == 110 else 0) or (1 if (1 if c0 == 99 and c1 == 111 else 0) and c2 == 115 else 0) else 0) or (1 if (1 if c0 == 116 and c1 == 97 else 0) and c2 == 110 else 0) else 0) or (1 if (1 if c0 == 101 and c1 == 120 else 0) and c2 == 112 else 0) else 0) or (1 if (1 if c0 == 108 and c1 == 111 else 0) and c2 == 103 else 0) else 0) or (1 if (1 if c0 == 112 and c1 == 111 else 0) and c2 == 119 else 0) else 0:
            return 1
    elif len == 4:
        _L1_c0 = _Vi[src & 3][(src >> 2) + s_off]
        _L2_c1 = _Vi[src & 3][(src >> 2) + s_off + 1]
        _L3_c2 = _Vi[src & 3][(src >> 2) + s_off + 2]
        c3 = _Vi[src & 3][(src >> 2) + s_off + 3]
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _L1_c0 == 115 and _L2_c1 == 113 else 0) and _L3_c2 == 114 else 0) and c3 == 116 else 0) or (1 if (1 if (1 if _L1_c0 == 115 and _L2_c1 == 105 else 0) and _L3_c2 == 110 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 99 and _L2_c1 == 111 else 0) and _L3_c2 == 115 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 116 and _L2_c1 == 97 else 0) and _L3_c2 == 110 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 115 else 0) and _L3_c2 == 105 else 0) and c3 == 110 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 99 else 0) and _L3_c2 == 111 else 0) and c3 == 115 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 116 else 0) and _L3_c2 == 97 else 0) and c3 == 110 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 99 and _L2_c1 == 101 else 0) and _L3_c2 == 105 else 0) and c3 == 108 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 102 and _L2_c1 == 97 else 0) and _L3_c2 == 98 else 0) and c3 == 115 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 102 and _L2_c1 == 109 else 0) and _L3_c2 == 111 else 0) and c3 == 100 else 0) else 0:
            return 1
    elif len == 5:
        _L4_c0 = _Vi[src & 3][(src >> 2) + s_off]
        _L5_c1 = _Vi[src & 3][(src >> 2) + s_off + 1]
        _L6_c2 = _Vi[src & 3][(src >> 2) + s_off + 2]
        _L7_c3 = _Vi[src & 3][(src >> 2) + s_off + 3]
        c4 = _Vi[src & 3][(src >> 2) + s_off + 4]
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _L4_c0 == 97 and _L5_c1 == 116 else 0) and _L6_c2 == 97 else 0) and _L7_c3 == 110 else 0) and c4 == 50 else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 108 and _L5_c1 == 111 else 0) and _L6_c2 == 103 else 0) and _L7_c3 == 49 else 0) and c4 == 48 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 102 and _L5_c1 == 108 else 0) and _L6_c2 == 111 else 0) and _L7_c3 == 111 else 0) and c4 == 114 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 105 and _L5_c1 == 115 else 0) and _L6_c2 == 110 else 0) and _L7_c3 == 97 else 0) and c4 == 110 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 105 and _L5_c1 == 115 else 0) and _L6_c2 == 105 else 0) and _L7_c3 == 110 else 0) and c4 == 102 else 0) else 0:
            return 1
    return 0

def prescan_is_heap_id(st, ln):
    if 1 if (1 if (1 if (1 if ln == 4 and _Vi[src & 3][(src >> 2) + st] == 102 else 0) and _Vi[src & 3][(src >> 2) + st + 1] == 114 else 0) and _Vi[src & 3][(src >> 2) + st + 2] == 101 else 0) and _Vi[src & 3][(src >> 2) + st + 3] == 101 else 0:
        return 1
    if 1 if (1 if (1 if (1 if (1 if (1 if ln == 6 and _Vi[src & 3][(src >> 2) + st] == 109 else 0) and _Vi[src & 3][(src >> 2) + st + 1] == 97 else 0) and _Vi[src & 3][(src >> 2) + st + 2] == 108 else 0) and _Vi[src & 3][(src >> 2) + st + 3] == 108 else 0) and _Vi[src & 3][(src >> 2) + st + 4] == 111 else 0) and _Vi[src & 3][(src >> 2) + st + 5] == 99 else 0:
        return 1
    if 1 if (1 if (1 if (1 if (1 if (1 if ln == 6 and _Vi[src & 3][(src >> 2) + st] == 99 else 0) and _Vi[src & 3][(src >> 2) + st + 1] == 97 else 0) and _Vi[src & 3][(src >> 2) + st + 2] == 108 else 0) and _Vi[src & 3][(src >> 2) + st + 3] == 108 else 0) and _Vi[src & 3][(src >> 2) + st + 4] == 111 else 0) and _Vi[src & 3][(src >> 2) + st + 5] == 99 else 0:
        return 1
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if ln == 7 and _Vi[src & 3][(src >> 2) + st] == 114 else 0) and _Vi[src & 3][(src >> 2) + st + 1] == 101 else 0) and _Vi[src & 3][(src >> 2) + st + 2] == 97 else 0) and _Vi[src & 3][(src >> 2) + st + 3] == 108 else 0) and _Vi[src & 3][(src >> 2) + st + 4] == 108 else 0) and _Vi[src & 3][(src >> 2) + st + 5] == 111 else 0) and _Vi[src & 3][(src >> 2) + st + 6] == 99 else 0:
        return 1
    return 0

def prescan_float_usage():
    global has_float, has_fp, has_heap
    p = src_pos
    while p < src_len:
        c = _Vi[src & 3][(src >> 2) + p]
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + p + 1] == 47 else 0:
            while 1 if p < src_len and _Vi[src & 3][(src >> 2) + p] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _Vi[src & 3][(src >> 2) + p + 1] == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if _Vi[src & 3][(src >> 2) + p] == 42 and _Vi[src & 3][(src >> 2) + p + 1] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and _Vi[src & 3][(src >> 2) + p] != q else 0:
                if 1 if _Vi[src & 3][(src >> 2) + p] == 92 and p + 1 < src_len else 0:
                    p += 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            continue
        if _Vi[ch_cls & 3][(ch_cls >> 2) + (c & 255)] == 3:
            st = p
            while 1 if p < src_len and _Vi[ch_cls & 3][(ch_cls >> 2) + (_Vi[src & 3][(src >> 2) + p] & 255)] >= 2 else 0:
                p += 1
            r = prescan_is_fp_id(st, p - st)
            if r == 2:
                has_float = 1
                has_fp = 1
            elif r == 1:
                has_fp = 1
            if prescan_is_heap_id(st, p - st):
                has_heap = 1
            if 1 if (1 if (1 if (1 if (1 if (1 if (1 if p - st == 7 and _Vi[src & 3][(src >> 2) + st] == 105 else 0) and _Vi[src & 3][(src >> 2) + st + 1] == 110 else 0) and _Vi[src & 3][(src >> 2) + st + 2] == 99 else 0) and _Vi[src & 3][(src >> 2) + st + 3] == 108 else 0) and _Vi[src & 3][(src >> 2) + st + 4] == 117 else 0) and _Vi[src & 3][(src >> 2) + st + 5] == 100 else 0) and _Vi[src & 3][(src >> 2) + st + 6] == 101 else 0:
                _L1_q = p
                while 1 if _L1_q < src_len and (1 if _Vi[src & 3][(src >> 2) + _L1_q] == 32 or _Vi[src & 3][(src >> 2) + _L1_q] == 9 else 0) else 0:
                    _L1_q += 1
                if 1 if _L1_q < src_len and _Vi[src & 3][(src >> 2) + _L1_q] == 34 else 0:
                    has_heap = 1
            continue
        if 1 if _Vi[ch_cls & 3][(ch_cls >> 2) + (c & 255)] == 2 or (1 if (1 if c == 46 and p + 1 < src_len else 0) and _Vi[ch_cls & 3][(ch_cls >> 2) + (_Vi[src & 3][(src >> 2) + p + 1] & 255)] == 2 else 0) else 0:
            if 1 if (1 if c == 48 and p + 1 < src_len else 0) and (1 if _Vi[src & 3][(src >> 2) + p + 1] == 120 or _Vi[src & 3][(src >> 2) + p + 1] == 88 else 0) else 0:
                p += 2
                while 1 if p < src_len and is_hex(_Vi[src & 3][(src >> 2) + p]) else 0:
                    p += 1
                continue
            while 1 if p < src_len and _Vi[ch_cls & 3][(ch_cls >> 2) + (_Vi[src & 3][(src >> 2) + p] & 255)] == 2 else 0:
                p += 1
            fp = 0
            if 1 if p < src_len and _Vi[src & 3][(src >> 2) + p] == 46 else 0:
                fp = 1
                p += 1
                while 1 if p < src_len and _Vi[ch_cls & 3][(ch_cls >> 2) + (_Vi[src & 3][(src >> 2) + p] & 255)] == 2 else 0:
                    p += 1
            if 1 if p < src_len and (1 if _Vi[src & 3][(src >> 2) + p] == 101 or _Vi[src & 3][(src >> 2) + p] == 69 else 0) else 0:
                fp = 1
                p += 1
                if 1 if p < src_len and (1 if _Vi[src & 3][(src >> 2) + p] == 43 or _Vi[src & 3][(src >> 2) + p] == 45 else 0) else 0:
                    p += 1
                while 1 if p < src_len and _Vi[ch_cls & 3][(ch_cls >> 2) + (_Vi[src & 3][(src >> 2) + p] & 255)] == 2 else 0:
                    p += 1
            if fp:
                has_fp = 1
                if 1 if p < src_len and (1 if _Vi[src & 3][(src >> 2) + p] == 102 or _Vi[src & 3][(src >> 2) + p] == 70 else 0) else 0:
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
    _printf("_S_f = _struct.Struct('<f'); _pf = _S_f.pack_into; _uf = _S_f.unpack_from; _pkf = _S_f.pack; _upf = _S_f.unpack\n")
    _printf("_S_d = _struct.Struct('<d'); _pd = _S_d.pack_into; _ud = _S_d.unpack_from\n")
    _printf("_INF = _float_t('inf'); _NINF = _float_t('-inf'); _NAN = _float_t('nan')\n")
    _printf("_copysign = _math.copysign; _serr = _struct.error\n")
    if 1 if has_float and (0 if opt_float_eval_double else 1) else 0:
        _printf("def _f32(x, _pk=_pkf, _up=_upf, _O=_OverflowError, _E=_serr, _I=_INF, _N=_NINF):\n")
        _printf("    try: return _up(_pk(x))[0]\n")
        _printf("    except (_O, _E): return _I if x > 0 else _N\n")
        _printf("def _fdiv32(a, b, _pk=_pkf, _up=_upf, _Z=_ZeroDivisionError, _O=_OverflowError, _E=_serr, _I=_INF, _N=_NAN, _cs=_copysign):\n")
        _printf("    try: return _up(_pk(a / b))[0]\n")
        _printf("    except _Z:\n")
        _printf("        if a == 0.0 or a != a: return _N\n")
        _printf("        return _cs(_I, _cs(1.0, a) * _cs(1.0, b))\n")
        _printf("    except (_O, _E): return _cs(_I, _cs(1.0, a) * _cs(1.0, b))\n")
    else:
        _printf("_f32 = _float_t\n")
    if 0 if opt_no_asan else 1:
        _printf("def _rf(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVf[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 3):\n")
        _printf("                ix = o >> 2\n")
        _printf("                if ix < _len(mv): return mv[ix]\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n")
        _printf("                if _BKIND[bid] == 4: return _uf(b, o)[0]\n")
        _printf("                return _get_bv(bid, 'f', 4)[o >> 2]\n")
        _printf("    _mem_err(p, bid, o, 4, 0)\n")
        _printf("def _wf(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVf[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 3):\n")
        _printf("                ix = o >> 2\n")
        _printf("                if ix < _len(mv): mv[ix] = v; return mv[ix]\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n")
        _printf("                mv = _get_bv(bid, 'f', 4); ix = o >> 2; mv[ix] = v; return mv[ix]\n")
        _printf("    _mem_err(p, bid, o, 4, 1)\n")
        _printf("def _rF(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVd[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 7):\n")
        _printf("                ix = o >> 3\n")
        _printf("                if ix < _len(mv): return mv[ix]\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n")
        _printf("                if _BKIND[bid] == 4: return _ud(b, o)[0]\n")
        _printf("                return _get_bv(bid, 'd', 8)[o >> 3]\n")
        _printf("    _mem_err(p, bid, o, 8, 0)\n")
        _printf("def _wF(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVd[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 7):\n")
        _printf("                ix = o >> 3\n")
        _printf("                if ix < _len(mv): mv[ix] = v; return _float_t(v)\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n")
        _printf("                _get_bv(bid, 'd', 8)[o >> 3] = v; return _float_t(v)\n")
        _printf("    _mem_err(p, bid, o, 8, 1)\n")
    else:
        _printf("def _rf(p): return _Vf[p & 3][p >> 2]\n")
        _printf("def _wf(p, v): _Vf[p & 3][p >> 2] = v; return _Vf[p & 3][p >> 2]\n")
        _printf("def _rF(p): return _Vd[p & 7][p >> 3]\n")
        _printf("def _wF(p, v): _Vd[p & 7][p >> 3] = v; return _float_t(v)\n")
    _printf("def _mpre_f(r, w, a, d): return w(a, r(a) + d)\n")
    _printf("def _fdiv(a, b, _Z=_ZeroDivisionError, _I=_INF, _N=_NAN, _cs=_copysign):\n")
    _printf("    try: return a / b\n")
    _printf("    except _Z:\n")
    _printf("        if a == 0.0 or a != a: return _N\n")
    _printf("        return _cs(_I, _cs(1.0, a) * _cs(1.0, b))\n")
    if opt_use_libpy:
        _printf("from libpy import libm as _lm\n")
        _printf("_sqrt,_sin,_cos,_tan,_asin,_acos,_atan,_atan2 = _lm.sqrt,_lm.sin,_lm.cos,_lm.tan,_lm.asin,_lm.acos,_lm.atan,_lm.atan2\n")
        _printf("_sinh,_cosh,_tanh,_exp,_exp2,_log,_log10,_log2,_pow = _lm.sinh,_lm.cosh,_lm.tanh,_lm.exp,_lm.exp2,_lm.log,_lm.log10,_lm.log2,_lm.pow\n")
        _printf("_floor,_ceil,_trunc,_round,_fabs,_fmod,_cbrt,_hypot,_ldexp = _lm.floor,_lm.ceil,_lm.trunc,_lm.round,_lm.fabs,_lm.fmod,_lm.cbrt,_lm.hypot,_lm.ldexp\n")
        _printf("_fmin,_fmax,_isnan,_isinf,_isfinite,_signbit = _lm.fmin,_lm.fmax,_lm.isnan,_lm.isinf,_lm.isfinite,_lm.signbit\n")
    else:
        emit_libpy_libm()

def emit_crt_stdio_fmt():
    _printf("_CRT_FMT_CACHE_MAX = 512\n")
    _printf("_CRT_FMT_CACHE = {}\n")
    _printf("_CRT_S_F64_PACK = _struct.Struct('<d').pack\n")
    _printf("_CRT_S_U64_UNPACK = _struct.Struct('<Q').unpack\n")
    _printf("def _crt_on_error(msg):\n")
    _printf("    raise _RuntimeError(msg)\n")
    _printf("def _crt_hex_round_up(raw, prec, lead, frac):\n")
    _printf("    if prec >= _len(raw):\n")
    _printf("        return False\n")
    _printf("    digit = raw[prec]\n")
    _printf("    if digit < '8':\n")
    _printf("        return False\n")
    _printf("    if digit > '8' or _any((c != '0' for c in raw[prec + 1:])):\n")
    _printf("        return True\n")
    _printf("    if prec == 0:\n")
    _printf("        return lead & 1 == 1\n")
    _printf("    return _int(frac[-1], 16) & 1 == 1\n")
    _printf("def _crt_hex_float(x, prec, alt):\n")
    _printf("    bits = _CRT_S_U64_UNPACK(_CRT_S_F64_PACK(_float_t(x)))[0]\n")
    _printf("    bexp = bits >> 52 & 2047\n")
    _printf("    mant = bits & (1 << 52) - 1\n")
    _printf("    if bexp == 0 and mant == 0:\n")
    _printf("        exp = 0\n")
    _printf("        lead = 0\n")
    _printf("        raw = ''\n")
    _printf("    elif bexp == 0:\n")
    _printf("        exp = -1022\n")
    _printf("        lead = 0\n")
    _printf("        raw = f'{mant:013x}'\n")
    _printf("    else:\n")
    _printf("        exp = bexp - 1023\n")
    _printf("        lead = 1\n")
    _printf("        raw = f'{mant:013x}'\n")
    _printf("    if prec < 0:\n")
    _printf("        frac = raw.rstrip('0')\n")
    _printf("        if not frac:\n")
    _printf("            return f'0x{lead:x}.p{exp:+d}' if alt else f'0x{lead:x}p{exp:+d}'\n")
    _printf("        return f'0x{lead:x}.{frac}p{exp:+d}'\n")
    _printf("    if prec == 0:\n")
    _printf("        round_up = _crt_hex_round_up(raw, 0, lead, '')\n")
    _printf("        frac = ''\n")
    _printf("    elif _len(raw) <= prec:\n")
    _printf("        round_up = False\n")
    _printf("        frac = raw + '0' * (prec - _len(raw))\n")
    _printf("    else:\n")
    _printf("        frac = raw[:prec]\n")
    _printf("        round_up = _crt_hex_round_up(raw, prec, lead, frac)\n")
    _printf("    if round_up:\n")
    _printf("        if prec == 0:\n")
    _printf("            lead += 1\n")
    _printf("        else:\n")
    _printf("            n = _int(frac, 16) + 1\n")
    _printf("            if n >= 1 << 4 * prec:\n")
    _printf("                lead += 1\n")
    _printf("                frac = '0' * prec\n")
    _printf("            else:\n")
    _printf("                frac = f'{n:0{prec}x}'\n")
    _printf("    if prec == 0:\n")
    _printf("        return f'0x{lead:x}.p{exp:+d}' if alt else f'0x{lead:x}p{exp:+d}'\n")
    _printf("    return f'0x{lead:x}.{frac}p{exp:+d}'\n")
    _printf("def _crt_pad_raw(raw, flags, width):\n")
    _printf("    if width is None or _len(raw) >= width:\n")
    _printf("        return raw\n")
    _printf("    pad = b' ' * (width - _len(raw))\n")
    _printf("    return raw + pad if '-' in flags else pad + raw\n")
    _printf("def _crt_pad_num_parts(prefix, body, flags, width, allow_zero):\n")
    _printf("    raw = (prefix + body).encode('latin1')\n")
    _printf("    if width is None or _len(raw) >= width:\n")
    _printf("        return raw\n")
    _printf("    pad = width - _len(raw)\n")
    _printf("    if '-' in flags:\n")
    _printf("        return raw + b' ' * pad\n")
    _printf("    if allow_zero and '0' in flags:\n")
    _printf("        return (prefix + '0' * pad + body).encode('latin1')\n")
    _printf("    return b' ' * pad + raw\n")
    _printf("def _crt_parse_fmt(raw):\n")
    _printf("    if _isinstance(raw, _str_t):\n")
    _printf("        raw = raw.encode('latin1')\n")
    _printf("    parts = []\n")
    _printf("    lit = _bytearray()\n")
    _printf("    i = 0\n")
    _printf("    n = _len(raw)\n")
    _printf("    while i < n:\n")
    _printf("        ch = raw[i]\n")
    _printf("        if ch != 37:\n")
    _printf("            j = raw.find(37, i)\n")
    _printf("            if j < 0:\n")
    _printf("                lit.extend(raw[i:])\n")
    _printf("                break\n")
    _printf("            lit.extend(raw[i:j])\n")
    _printf("            i = j\n")
    _printf("            continue\n")
    _printf("        if i + 1 >= n:\n")
    _printf("            lit.append(37)\n")
    _printf("            break\n")
    _printf("        if raw[i + 1] == 37:\n")
    _printf("            lit.append(37)\n")
    _printf("            i += 2\n")
    _printf("            continue\n")
    _printf("        if lit:\n")
    _printf("            parts.append(_bytes(lit))\n")
    _printf("            lit.clear()\n")
    _printf("        j = i + 1\n")
    _printf("        flags = ''\n")
    _printf("        while j < n and raw[j] in b'-+ #0':\n")
    _printf("            c = _chr(raw[j])\n")
    _printf("            if c not in flags:\n")
    _printf("                flags += c\n")
    _printf("            j += 1\n")
    _printf("        width = None\n")
    _printf("        if j < n and raw[j] == 42:\n")
    _printf("            width = '*'\n")
    _printf("            j += 1\n")
    _printf("        else:\n")
    _printf("            ws = j\n")
    _printf("            while j < n and 48 <= raw[j] <= 57:\n")
    _printf("                j += 1\n")
    _printf("            if j > ws:\n")
    _printf("                width = _int(raw[ws:j])\n")
    _printf("        prec = None\n")
    _printf("        if j < n and raw[j] == 46:\n")
    _printf("            j += 1\n")
    _printf("            if j < n and raw[j] == 42:\n")
    _printf("                prec = '*'\n")
    _printf("                j += 1\n")
    _printf("            else:\n")
    _printf("                ps = j\n")
    _printf("                while j < n and 48 <= raw[j] <= 57:\n")
    _printf("                    j += 1\n")
    _printf("                prec = _int(raw[ps:j]) if j > ps else 0\n")
    _printf("        length = ''\n")
    _printf("        if j + 1 < n and raw[j:j + 2] in (b'hh', b'll'):\n")
    _printf("            length = raw[j:j + 2].decode('ascii')\n")
    _printf("            j += 2\n")
    _printf("        elif j < n and raw[j] in b'hlLzjt':\n")
    _printf("            length = _chr(raw[j])\n")
    _printf("            j += 1\n")
    _printf("        if j >= n:\n")
    _printf("            parts.append(('__trunc__', '', '', None, None))\n")
    _printf("            break\n")
    _printf("        spec = _chr(raw[j])\n")
    _printf("        parts.append((spec, length, flags, width, prec))\n")
    _printf("        i = j + 1\n")
    _printf("    if lit:\n")
    _printf("        parts.append(_bytes(lit))\n")
    _printf("    return _tuple(parts)\n")
    _printf("def _crt_format_parsed(parsed, args, read_cstr, mlong=64, on_error=None):\n")
    _printf("    if on_error is None:\n")
    _printf("        on_error = _crt_on_error\n")
    _printf("    out = _bytearray()\n")
    _printf("    ai = 0\n")
    _printf("    nargs = _len(args)\n")
    _printf("    for item in parsed:\n")
    _printf("        if _isinstance(item, _bytes):\n")
    _printf("            out.extend(item)\n")
    _printf("            continue\n")
    _printf("        spec, length, flags, width, prec = item\n")
    _printf("        if spec == '__trunc__':\n")
    _printf("            on_error('truncated format string')\n")
    _printf("            return _bytes(out)\n")
    _printf("        if width == '*':\n")
    _printf("            if ai >= nargs:\n")
    _printf("                on_error(f'missing printf width argument for %%{spec}')\n")
    _printf("                return _bytes(out)\n")
    _printf("            w = _int(args[ai])\n")
    _printf("            ai += 1\n")
    _printf("            if w < 0:\n")
    _printf("                if '-' not in flags:\n")
    _printf("                    flags = flags + '-'\n")
    _printf("                w = -w\n")
    _printf("            width = w\n")
    _printf("        if prec == '*':\n")
    _printf("            if ai >= nargs:\n")
    _printf("                on_error(f'missing printf precision argument for %%{spec}')\n")
    _printf("                return _bytes(out)\n")
    _printf("            pr = _int(args[ai])\n")
    _printf("            ai += 1\n")
    _printf("            prec = None if pr < 0 else pr\n")
    _printf("        if ai >= nargs:\n")
    _printf("            on_error(f'missing printf argument for %%{spec}')\n")
    _printf("            return _bytes(out)\n")
    _printf("        arg = args[ai]\n")
    _printf("        ai += 1\n")
    _printf("        if spec in ('d', 'i'):\n")
    _printf("            if length == 'hh':\n")
    _printf("                bits = 8\n")
    _printf("            elif length == 'h':\n")
    _printf("                bits = 16\n")
    _printf("            elif length in ('ll', 'j'):\n")
    _printf("                bits = 64\n")
    _printf("            elif length in ('l', 'z', 't'):\n")
    _printf("                bits = mlong\n")
    _printf("            else:\n")
    _printf("                bits = 32\n")
    _printf("            mask = (1 << bits) - 1\n")
    _printf("            v = _int(arg) & mask\n")
    _printf("            sign_bit = 1 << bits - 1\n")
    _printf("            if v >= sign_bit:\n")
    _printf("                v -= 1 << bits\n")
    _printf("            if v < 0:\n")
    _printf("                prefix = '-'\n")
    _printf("                av = -v\n")
    _printf("            elif '+' in flags:\n")
    _printf("                prefix = '+'\n")
    _printf("                av = v\n")
    _printf("            elif ' ' in flags:\n")
    _printf("                prefix = ' '\n")
    _printf("                av = v\n")
    _printf("            else:\n")
    _printf("                prefix = ''\n")
    _printf("                av = v\n")
    _printf("            if av == 0 and prec == 0:\n")
    _printf("                body = ''\n")
    _printf("            else:\n")
    _printf("                body = _str_t(av)\n")
    _printf("                if prec is not None and _len(body) < prec:\n")
    _printf("                    body = '0' * (prec - _len(body)) + body\n")
    _printf("            out.extend(_crt_pad_num_parts(prefix, body, flags, width, allow_zero=prec is None))\n")
    _printf("        elif spec in ('u', 'x', 'X', 'o'):\n")
    _printf("            if length == 'hh':\n")
    _printf("                bits = 8\n")
    _printf("            elif length == 'h':\n")
    _printf("                bits = 16\n")
    _printf("            elif length in ('ll', 'j'):\n")
    _printf("                bits = 64\n")
    _printf("            elif length in ('l', 'z', 't'):\n")
    _printf("                bits = mlong\n")
    _printf("            else:\n")
    _printf("                bits = 32\n")
    _printf("            v = _int(arg) & (1 << bits) - 1\n")
    _printf("            if v == 0 and prec == 0:\n")
    _printf("                body = '0' if spec == 'o' and '#' in flags else ''\n")
    _printf("                prefix = ''\n")
    _printf("            else:\n")
    _printf("                if spec == 'u':\n")
    _printf("                    body = _str_t(v)\n")
    _printf("                    prefix = ''\n")
    _printf("                elif spec == 'o':\n")
    _printf("                    body = _format(v, 'o')\n")
    _printf("                    prefix = ''\n")
    _printf("                    if prec is not None and _len(body) < prec:\n")
    _printf("                        body = '0' * (prec - _len(body)) + body\n")
    _printf("                    if '#' in flags and (not body or body[0] != '0'):\n")
    _printf("                        body = '0' + body\n")
    _printf("                else:\n")
    _printf("                    body = _format(v, 'x' if spec == 'x' else 'X')\n")
    _printf("                    if prec is not None and _len(body) < prec:\n")
    _printf("                        body = '0' * (prec - _len(body)) + body\n")
    _printf("                    prefix = ('0x' if spec == 'x' else '0X') if '#' in flags and v != 0 else ''\n")
    _printf("                if spec == 'u' and prec is not None and (_len(body) < prec):\n")
    _printf("                    body = '0' * (prec - _len(body)) + body\n")
    _printf("            out.extend(_crt_pad_num_parts(prefix, body, flags, width, allow_zero=prec is None))\n")
    _printf("        elif spec == 'c':\n")
    _printf("            out.extend(_crt_pad_raw(_bytes([_int(arg) & 255]), flags, width))\n")
    _printf("        elif spec == 's':\n")
    _printf("            if _isinstance(arg, _bytes):\n")
    _printf("                data = arg\n")
    _printf("            elif _isinstance(arg, _str_t):\n")
    _printf("                data = arg.encode('latin1')\n")
    _printf("            elif arg == 0 or arg is None:\n")
    _printf("                data = b'(null)' if prec is None or prec >= 6 else b''\n")
    _printf("            else:\n")
    _printf("                data = read_cstr(arg)\n")
    _printf("            if prec is not None:\n")
    _printf("                data = data[:prec]\n")
    _printf("            out.extend(_crt_pad_raw(data, flags, width))\n")
    _printf("        elif spec == 'p':\n")
    _printf("            iv = 0 if arg is None else _int(arg)\n")
    _printf("            if iv == 0:\n")
    _printf("                data = b'(nil)'\n")
    _printf("            else:\n")
    _printf("                data = f'0x{iv & 18446744073709551615:x}'.encode('ascii')\n")
    _printf("            out.extend(_crt_pad_raw(data, flags, width))\n")
    _printf("        elif spec in ('f', 'F', 'e', 'E', 'g', 'G', 'a', 'A'):\n")
    _printf("            x = _float_t(arg)\n")
    _printf("            upper = spec in ('F', 'E', 'G', 'A')\n")
    _printf("            is_special = False\n")
    _printf("            if x != x:\n")
    _printf("                body = 'NAN' if upper else 'nan'\n")
    _printf("                neg = False\n")
    _printf("                is_special = True\n")
    _printf("            elif _math.isinf(x):\n")
    _printf("                body = 'INF' if upper else 'inf'\n")
    _printf("                neg = x < 0\n")
    _printf("                is_special = True\n")
    _printf("            else:\n")
    _printf("                neg = x < 0 or (x == 0.0 and _math.copysign(1.0, x) < 0)\n")
    _printf("                ax = -x if neg else x\n")
    _printf("                if spec in ('a', 'A'):\n")
    _printf("                    body = _crt_hex_float(ax, -1 if prec is None else prec, '#' in flags)\n")
    _printf("                else:\n")
    _printf("                    p = 6 if prec is None else prec\n")
    _printf("                    alt = '#' if '#' in flags else ''\n")
    _printf("                    if spec in ('f', 'F'):\n")
    _printf("                        body = _format(ax, f'{alt}.{p}f')\n")
    _printf("                    elif spec in ('e', 'E'):\n")
    _printf("                        body = _format(ax, f'{alt}.{p}e')\n")
    _printf("                    else:\n")
    _printf("                        gp = 1 if p == 0 else p\n")
    _printf("                        body = _format(ax, f'{alt}.{gp}g')\n")
    _printf("                if upper:\n")
    _printf("                    body = body.upper()\n")
    _printf("            if neg:\n")
    _printf("                prefix = '-'\n")
    _printf("            elif '+' in flags:\n")
    _printf("                prefix = '+'\n")
    _printf("            elif ' ' in flags:\n")
    _printf("                prefix = ' '\n")
    _printf("            else:\n")
    _printf("                prefix = ''\n")
    _printf("            if spec in ('a', 'A') and (not is_special):\n")
    _printf("                prefix = prefix + body[:2]\n")
    _printf("                body = body[2:]\n")
    _printf("            out.extend(_crt_pad_num_parts(prefix, body, flags, width, allow_zero=not is_special))\n")
    _printf("        else:\n")
    _printf("            on_error(f'unsupported format %%{spec}')\n")
    _printf("            return _bytes(out)\n")
    _printf("    return _bytes(out)\n")
    _printf("def _crt_format_c(fmt, args, read_cstr, mlong=64, on_error=None):\n")
    _printf("    if _isinstance(fmt, _bytes):\n")
    _printf("        raw = fmt\n")
    _printf("    elif _isinstance(fmt, _str_t):\n")
    _printf("        raw = fmt.encode('latin1')\n")
    _printf("    else:\n")
    _printf("        raw = read_cstr(fmt)\n")
    _printf("    parsed = _CRT_FMT_CACHE.get(raw)\n")
    _printf("    if parsed is None:\n")
    _printf("        parsed = _crt_parse_fmt(raw)\n")
    _printf("        if _len(_CRT_FMT_CACHE) >= _CRT_FMT_CACHE_MAX:\n")
    _printf("            _CRT_FMT_CACHE.clear()\n")
    _printf("        _CRT_FMT_CACHE[raw] = parsed\n")
    _printf("    return _crt_format_parsed(parsed, args, read_cstr, mlong=mlong, on_error=on_error)\n")
    _printf("def _cstr_b(p):\n")
    _printf("    return p if _isinstance(p, _bytes) else _cstr(p).encode('latin1')\n")
    _printf("def _fmt_c(fmt, args):\n")
    _printf("    return _crt_format_c(fmt, args, _cstr_b)\n")

def emit_libpy_libm():
    _printf("_abs = abs\n_getattr = getattr\n")
    _printf("_LM_EDOM = 33\n")
    _printf("_LM_ERANGE = 34\n")
    _printf("_LM_INF = _math.inf\n")
    _printf("_LM_NAN = _math.nan\n")
    _printf("_lm_copysign = _math.copysign\n")
    _printf("_lm_isinf = _math.isinf\n")
    _printf("_lm_isnan = _math.isnan\n")
    _printf("def _lm_is_odd_int(y):\n")
    _printf("    if y != y or _lm_isinf(y) or y != _math.trunc(y):\n")
    _printf("        return False\n")
    _printf("    if _abs(y) >= 9007199254740992.0:\n")
    _printf("        return False\n")
    _printf("    return _int(_abs(y)) & 1 == 1\n")
    _printf("def _lm_set_err(on_errno, code):\n")
    _printf("    if on_errno is not None:\n")
    _printf("        on_errno(code)\n")
    _printf("def _sin(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    if _lm_isinf(xf):\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.sin(xf)\n")
    _printf("def _cos(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    if _lm_isinf(xf):\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.cos(xf)\n")
    _printf("def _tan(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    if _lm_isinf(xf):\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.tan(xf)\n")
    _printf("def _asin(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    if xf < -1.0 or xf > 1.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.asin(xf)\n")
    _printf("def _acos(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    if xf < -1.0 or xf > 1.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.acos(xf)\n")
    _printf("def _atan(x, on_errno=None):\n")
    _printf("    return _math.atan(_float_t(x))\n")
    _printf("def _atan2(y, x, on_errno=None):\n")
    _printf("    return _math.atan2(_float_t(y), _float_t(x))\n")
    _printf("def _sinh(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n")
    _printf("        return xf\n")
    _printf("    try:\n")
    _printf("        return _math.sinh(xf)\n")
    _printf("    except _OverflowError:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return _lm_copysign(_LM_INF, xf)\n")
    _printf("def _cosh(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    if _lm_isinf(xf):\n")
    _printf("        return _LM_INF\n")
    _printf("    try:\n")
    _printf("        return _math.cosh(xf)\n")
    _printf("    except _OverflowError:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return _LM_INF\n")
    _printf("def _tanh(x, on_errno=None):\n")
    _printf("    return _math.tanh(_float_t(x))\n")
    _printf("def _exp(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    try:\n")
    _printf("        return _math.exp(xf)\n")
    _printf("    except _OverflowError:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return _LM_INF\n")
    _printf("def _exp2(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    fn = _getattr(_math, 'exp2', None)\n")
    _printf("    try:\n")
    _printf("        return fn(xf) if fn is not None else _math.pow(2.0, xf)\n")
    _printf("    except _OverflowError:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return _LM_INF\n")
    _printf("def _expm1(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or xf == 0.0:\n")
    _printf("        return xf\n")
    _printf("    try:\n")
    _printf("        return _math.expm1(xf)\n")
    _printf("    except _OverflowError:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return _LM_INF\n")
    _printf("def _log(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    if xf == 0.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return -_LM_INF\n")
    _printf("    if xf < 0.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.log(xf)\n")
    _printf("def _log10(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    if xf == 0.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return -_LM_INF\n")
    _printf("    if xf < 0.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.log10(xf)\n")
    _printf("def _log2(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf:\n")
    _printf("        return xf\n")
    _printf("    if xf == 0.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return -_LM_INF\n")
    _printf("    if xf < 0.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.log2(xf)\n")
    _printf("def _log1p(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or xf == 0.0:\n")
    _printf("        return xf\n")
    _printf("    if xf == -1.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return -_LM_INF\n")
    _printf("    if xf < -1.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.log1p(xf)\n")
    _printf("def _pow(x, y, on_errno=None):\n")
    _printf("    af = _float_t(x)\n")
    _printf("    bf = _float_t(y)\n")
    _printf("    if bf == 0.0 or af == 1.0:\n")
    _printf("        return 1.0\n")
    _printf("    if af != af or bf != bf:\n")
    _printf("        return _LM_NAN\n")
    _printf("    if af == -1.0 and _lm_isinf(bf):\n")
    _printf("        return 1.0\n")
    _printf("    if af == 0.0 and bf < 0.0:\n")
    _printf("        if _lm_isinf(bf):\n")
    _printf("            return _LM_INF\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        if _lm_copysign(1.0, af) < 0.0 and _lm_is_odd_int(bf):\n")
    _printf("            return -_LM_INF\n")
    _printf("        return _LM_INF\n")
    _printf("    try:\n")
    _printf("        return _math.pow(af, bf)\n")
    _printf("    except _OverflowError:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        if af < 0.0 and _lm_is_odd_int(bf):\n")
    _printf("            return -_LM_INF\n")
    _printf("        return _LM_INF\n")
    _printf("    except _ValueError:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("def _sqrt(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or xf == 0.0:\n")
    _printf("        return xf\n")
    _printf("    if xf < 0.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.sqrt(xf)\n")
    _printf("def _cbrt(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n")
    _printf("        return xf\n")
    _printf("    fn = _getattr(_math, 'cbrt', None)\n")
    _printf("    if fn is not None:\n")
    _printf("        return fn(xf)\n")
    _printf("    return _lm_copysign(_abs(xf) ** (1.0 / 3.0), xf)\n")
    _printf("def _hypot(x, y, on_errno=None):\n")
    _printf("    af = _float_t(x)\n")
    _printf("    bf = _float_t(y)\n")
    _printf("    if _lm_isinf(af) or _lm_isinf(bf):\n")
    _printf("        return _LM_INF\n")
    _printf("    if af != af or bf != bf:\n")
    _printf("        return _LM_NAN\n")
    _printf("    try:\n")
    _printf("        r = _math.hypot(af, bf)\n")
    _printf("    except _OverflowError:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return _LM_INF\n")
    _printf("    if _lm_isinf(r):\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("    return r\n")
    _printf("def _fabs(x, on_errno=None):\n")
    _printf("    return _math.fabs(_float_t(x))\n")
    _printf("def _copysign(x, y, on_errno=None):\n")
    _printf("    return _lm_copysign(_float_t(x), _float_t(y))\n")
    _printf("def _floor(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n")
    _printf("        return xf\n")
    _printf("    return _float_t(_math.floor(xf))\n")
    _printf("def _ceil(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n")
    _printf("        return xf\n")
    _printf("    r = _float_t(_math.ceil(xf))\n")
    _printf("    if r == 0.0 and xf < 0.0:\n")
    _printf("        return -0.0\n")
    _printf("    return r\n")
    _printf("def _trunc(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0 or (_abs(xf) >= 4503599627370496.0):\n")
    _printf("        return xf\n")
    _printf("    r = _float_t(_math.trunc(xf))\n")
    _printf("    if r == 0.0 and xf < 0.0:\n")
    _printf("        return -0.0\n")
    _printf("    return r\n")
    _printf("def _round(x, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0 or (_abs(xf) >= 4503599627370496.0):\n")
    _printf("        return xf\n")
    _printf("    if xf >= 0.0:\n")
    _printf("        return _float_t(_math.floor(xf + 0.5))\n")
    _printf("    r = _float_t(_math.ceil(xf - 0.5))\n")
    _printf("    return -0.0 if r == 0.0 else r\n")
    _printf("def _fmod(x, y, on_errno=None):\n")
    _printf("    af = _float_t(x)\n")
    _printf("    bf = _float_t(y)\n")
    _printf("    if af != af or bf != bf:\n")
    _printf("        return _LM_NAN\n")
    _printf("    if _lm_isinf(af) or bf == 0.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    if af == 0.0:\n")
    _printf("        return af\n")
    _printf("    return _math.fmod(af, bf)\n")
    _printf("def _remainder(x, y, on_errno=None):\n")
    _printf("    af = _float_t(x)\n")
    _printf("    bf = _float_t(y)\n")
    _printf("    if af != af or bf != bf:\n")
    _printf("        return _LM_NAN\n")
    _printf("    if _lm_isinf(af) or bf == 0.0:\n")
    _printf("        _lm_set_err(on_errno, _LM_EDOM)\n")
    _printf("        return _LM_NAN\n")
    _printf("    return _math.remainder(af, bf)\n")
    _printf("def _ldexp(x, exp_i, on_errno=None):\n")
    _printf("    xf = _float_t(x)\n")
    _printf("    if xf != xf or _lm_isinf(xf) or xf == 0.0:\n")
    _printf("        return xf\n")
    _printf("    try:\n")
    _printf("        return _math.ldexp(xf, _int(exp_i))\n")
    _printf("    except _OverflowError:\n")
    _printf("        _lm_set_err(on_errno, _LM_ERANGE)\n")
    _printf("        return _lm_copysign(_LM_INF, xf)\n")
    _printf("def _fmin(x, y, on_errno=None):\n")
    _printf("    a = _float_t(x)\n")
    _printf("    b = _float_t(y)\n")
    _printf("    if a != a:\n")
    _printf("        return b\n")
    _printf("    if b != b:\n")
    _printf("        return a\n")
    _printf("    if a == 0.0 and b == 0.0:\n")
    _printf("        return a if _lm_copysign(1.0, a) < 0.0 else b\n")
    _printf("    return a if a < b else b\n")
    _printf("def _fmax(x, y, on_errno=None):\n")
    _printf("    a = _float_t(x)\n")
    _printf("    b = _float_t(y)\n")
    _printf("    if a != a:\n")
    _printf("        return b\n")
    _printf("    if b != b:\n")
    _printf("        return a\n")
    _printf("    if a == 0.0 and b == 0.0:\n")
    _printf("        return a if _lm_copysign(1.0, a) > 0.0 else b\n")
    _printf("    return a if a > b else b\n")
    _printf("def _isnan(x):\n")
    _printf("    return 1 if _lm_isnan(_float_t(x)) else 0\n")
    _printf("def _isinf(x):\n")
    _printf("    return 1 if _lm_isinf(_float_t(x)) else 0\n")
    _printf("def _isfinite(x):\n")
    _printf("    return 1 if _math.isfinite(_float_t(x)) else 0\n")
    _printf("def _signbit(x):\n")
    _printf("    return 1 if _lm_copysign(1.0, _float_t(x)) < 0.0 else 0\n")

def emit_runtime():
    _printf("#!/usr/bin/env python3\n")
    _printf("import bisect as _bisect, math as _math, os as _os, struct as _struct, sys as _sys\n")
    _printf("_len,_int,_float_t,_str_t,_bytes,_bytearray,_memoryview,_any,_tuple = len,int,float,str,bytes,bytearray,memoryview,any,tuple\n")
    _printf("_isinstance,_hasattr,_getattr,_id,_list,_sum,_min = isinstance,hasattr,getattr,id,list,sum,min\n")
    _printf("_chr,_ord,_format,_open,_reversed,_frozenset,_enumerate = chr,ord,format,open,reversed,frozenset,enumerate\n")
    _printf("_BaseException,_SystemExit,_KeyboardInterrupt = BaseException,SystemExit,KeyboardInterrupt\n")
    _printf("_IndexError,_OverflowError,_RuntimeError,_OSError,_TypeError = IndexError,OverflowError,RuntimeError,OSError,TypeError\n")
    _printf("_ZeroDivisionError,_ValueError,_BrokenPipeError,_RecursionError,_Exception = ZeroDivisionError,ValueError,BrokenPipeError,RecursionError,Exception\n")
    rlim = opt_stack_mb * 4096
    if rlim < 20000:
        rlim = 20000
    if rlim > 100000:
        rlim = 100000
    _printf("_sys.setrecursionlimit(%d)\n", rlim)
    _printf("_I32 = 'i'\n")
    _printf("_U32 = 'I'\n")
    _printf("_FMTSZ = {'b': 1, 'B': 1, 'h': 2, 'H': 2, 'i': 4, 'I': 4, 'q': 8, 'Q': 8}\n")
    _printf("_S_b = _struct.Struct('<b'); _pb = _S_b.pack_into; _ub = _S_b.unpack_from\n")
    _printf("_S_h = _struct.Struct('<h'); _ph = _S_h.pack_into; _uh = _S_h.unpack_from\n")
    _printf("_S_H = _struct.Struct('<H'); _pH = _S_H.pack_into; _uH = _S_H.unpack_from\n")
    _printf("_S_i = _struct.Struct('<i'); _pi = _S_i.pack_into; _ui = _S_i.unpack_from\n")
    _printf("_S_I = _struct.Struct('<I'); _pI = _S_I.pack_into; _uI = _S_I.unpack_from\n")
    _printf("_S_q = _struct.Struct('<q'); _pq = _S_q.pack_into; _uq = _S_q.unpack_from\n")
    _printf("_S_Q = _struct.Struct('<Q'); _pQ = _S_Q.pack_into; _uQ = _S_Q.unpack_from\n")
    _printf("stdout = 1\n")
    _printf("stderr = 2\n\n")
    _printf("_IN = b''\n")
    _printf("_INLEN = 0\n")
    _printf("_IPOS = 0\n")
    _printf("_OUT = _bytearray()\n")
    _printf("_LINEBUF = -1\n")
    _printf("try:\n")
    _printf("    _OUTBS = _os.fstat(_sys.stdout.fileno()).st_blksize or 8192\n")
    _printf("except _Exception:\n")
    _printf("    _OUTBS = 8192\n")
    _printf("_FILES = [None]\n\n")
    _printf("_ASAN = %d\n", 0 if opt_no_asan else 1)
    _printf("_STRS = {}\n")
    _printf("def _mem_avail():\n")
    _printf("    p = _os.environ.get('OTCC_MEMINFO', '/proc/meminfo')\n")
    _printf("    if not p: return -1\n")
    _printf("    try:\n")
    _printf("        with _open(p, 'r') as f:\n")
    _printf("            for line in f:\n")
    _printf("                if line.startswith('MemAvailable:'):\n")
    _printf("                    return _int(line.split()[1]) * 1024\n")
    _printf("    except (_OSError, _ValueError, _IndexError):\n")
    _printf("        pass\n")
    _printf("    return -1\n\n")
    if 0 if opt_no_asan else 1:
        _printf("_HEAP_MAX = %d * 1048576\n", opt_heap_mb)
        _printf("_HEAP_USED = [0]\n")
        _printf("_MEM_RES = %d\n", opt_mem_reserve_mb * 1048576 if opt_mem_reserve_mb >= 0 else -1)
        _printf("_MEM_SINCE = [0]\n")
        _printf("_MEM_AV = [-2]\n")
        _printf("_MEM_AV0 = [-2]\n")
        _printf("_STK_SZ = %d * 1048576\n", opt_stack_mb)
        _printf("_STK_USED = [0]\n")
        _printf("_BLK = [None]\n")
        _printf("_BKIND = [0]\n")
        _printf("_BINFO = [None]\n")
        _printf("_BREL = [None]\n")
        _printf("_BVb = [None]; _BVh = [None]; _BVH = [None]; _BVi = [None]; _BVI = [None]; _BVq = [None]; _BVQ = [None]; _BVf = [None]; _BVd = [None]\n")
        _printf("_BVMAP = {'b': _BVb, 'h': _BVh, 'H': _BVH, 'i': _BVi, 'I': _BVI, 'q': _BVq, 'Q': _BVQ, 'f': _BVf, 'd': _BVd}\n")
        _printf("_LIVE = {}\n\n")
        _printf("def _get_bv(bid, f, sz):\n")
        _printf("    b = _BLK[bid]\n")
        _printf("    base = _memoryview(b)\n")
        _printf("    sl = base[:(_len(b) // sz) * sz]\n")
        _printf("    cv = sl.cast(f)\n")
        _printf("    rel = _BREL[bid]\n")
        _printf("    if rel is None: _BREL[bid] = [base, sl, cv]\n")
        _printf("    else: rel.extend((base, sl, cv))\n")
        _printf("    _BVMAP[f][bid] = cv\n")
        _printf("    return cv\n\n")
        _printf("def _rel_blk(bid):\n")
        _printf("    rel = _BREL[bid]\n")
        _printf("    if rel is not None:\n")
        _printf("        for mv in _reversed(rel): mv.release()\n")
        _printf("        _BREL[bid] = None\n")
        _printf("        _BVb[bid] = _BVh[bid] = _BVH[bid] = _BVi[bid] = _BVI[bid] = _BVq[bid] = _BVQ[bid] = _BVf[bid] = _BVd[bid] = None\n\n")
        _printf("def _asan_mem_chk(sz, kind):\n")
        _printf("    global _MEM_RES\n")
        _printf("    if kind == 1 and _HEAP_MAX and _HEAP_USED[0] + sz > _HEAP_MAX:\n")
        _printf("        av = _HEAP_MAX - _HEAP_USED[0]\n")
        _printf("        raise _RuntimeError(f'out of memory: {(av if av > 0 else 0) // 1048576} MiB available, request {sz}')\n")
        _printf("    if kind not in (1, 2) or sz <= 0:\n")
        _printf("        return\n")
        _printf("    _MEM_SINCE[0] += sz\n")
        _printf("    if _MEM_AV[0] == -1:\n")
        _printf("        return\n")
        _printf("    if _MEM_AV[0] == -2 or _MEM_SINCE[0] >= 262144 or sz >= 262144 or (_MEM_RES >= 0 and _MEM_AV[0] - _MEM_SINCE[0] < _MEM_RES):\n")
        _printf("        av = _mem_avail()\n")
        _printf("        if av < 0:\n")
        _printf("            _MEM_AV[0] = -1\n")
        _printf("            return\n")
        _printf("        if _MEM_AV0[0] == -2:\n")
        _printf("            _MEM_AV0[0] = av\n")
        _printf("        if _MEM_RES < 0:\n")
        _printf("            r = av // 10\n")
        _printf("            _MEM_RES = r if r > 33554432 else 33554432\n")
        _printf("        eff = av - (_HEAP_USED[0] + _STK_USED[0]) if ('OTCC_MEMINFO' in _os.environ and av == _MEM_AV0[0]) else av\n")
        _printf("        _MEM_AV[0] = eff\n")
        _printf("        _MEM_SINCE[0] = 0\n")
        _printf("        if eff - sz < _MEM_RES:\n")
        _printf("            if kind == 2:\n")
        _printf("                raise _RuntimeError('stack overflow')\n")
        _printf("            raise _RuntimeError(f'out of memory: {(eff if eff > 0 else 0) // 1048576} MiB available, request {sz}')\n\n")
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
        _printf("def _rb(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o < _len(b):\n")
        _printf("            v = b[o]; return v - 256 if v > 127 else v\n")
        _printf("    _mem_err(p, bid, o, 1, 0)\n")
        _printf("def _wb(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o < _len(b): b[o] = v & 255; return v\n")
        _printf("    _mem_err(p, bid, o, 1, 1)\n")
        _printf("def _rB(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o < _len(b): return b[o]\n")
        _printf("    _mem_err(p, bid, o, 1, 0)\n")
        _printf("def _wB(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o < _len(b): b[o] = v & 255; return v\n")
        _printf("    _mem_err(p, bid, o, 1, 1)\n")
        _printf("def _rh(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVh[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 1):\n")
        _printf("                ix = o >> 1\n")
        _printf("                if ix < _len(mv): return mv[ix]\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and 0 <= o and o + 2 <= _len(b) and not (o & 1):\n")
        _printf("                if _BKIND[bid] == 4: return _uh(b, o)[0]\n")
        _printf("                return _get_bv(bid, 'h', 2)[o >> 1]\n")
        _printf("    _mem_err(p, bid, o, 2, 0)\n")
        _printf("def _wh(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVh[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 1):\n")
        _printf("                ix = o >> 1\n")
        _printf("                if ix < _len(mv): mv[ix] = v; return v\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 2 <= _len(b) and not (o & 1):\n")
        _printf("                _get_bv(bid, 'h', 2)[o >> 1] = v; return v\n")
        _printf("    _mem_err(p, bid, o, 2, 1)\n")
        _printf("def _rH(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVH[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 1):\n")
        _printf("                ix = o >> 1\n")
        _printf("                if ix < _len(mv): return mv[ix]\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and 0 <= o and o + 2 <= _len(b) and not (o & 1):\n")
        _printf("                if _BKIND[bid] == 4: return _uH(b, o)[0]\n")
        _printf("                return _get_bv(bid, 'H', 2)[o >> 1]\n")
        _printf("    _mem_err(p, bid, o, 2, 0)\n")
        _printf("def _wH(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVH[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 1):\n")
        _printf("                ix = o >> 1\n")
        _printf("                if ix < _len(mv): mv[ix] = v; return v\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 2 <= _len(b) and not (o & 1):\n")
        _printf("                _get_bv(bid, 'H', 2)[o >> 1] = v; return v\n")
        _printf("    _mem_err(p, bid, o, 2, 1)\n")
        _printf("def _ri(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVi[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 3):\n")
        _printf("                ix = o >> 2\n")
        _printf("                if ix < _len(mv): return mv[ix]\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n")
        _printf("                if _BKIND[bid] == 4: return _ui(b, o)[0]\n")
        _printf("                return _get_bv(bid, 'i', 4)[o >> 2]\n")
        _printf("    _mem_err(p, bid, o, 4, 0)\n")
        _printf("def _wi(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVi[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 3):\n")
        _printf("                ix = o >> 2\n")
        _printf("                if ix < _len(mv): mv[ix] = v; return v\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n")
        _printf("                _get_bv(bid, 'i', 4)[o >> 2] = v; return v\n")
        _printf("    _mem_err(p, bid, o, 4, 1)\n")
        _printf("def _rI(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVI[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 3):\n")
        _printf("                ix = o >> 2\n")
        _printf("                if ix < _len(mv): return mv[ix]\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n")
        _printf("                if _BKIND[bid] == 4: return _uI(b, o)[0]\n")
        _printf("                return _get_bv(bid, 'I', 4)[o >> 2]\n")
        _printf("    _mem_err(p, bid, o, 4, 0)\n")
        _printf("def _wI(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVI[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 3):\n")
        _printf("                ix = o >> 2\n")
        _printf("                if ix < _len(mv): mv[ix] = v; return v\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n")
        _printf("                _get_bv(bid, 'I', 4)[o >> 2] = v; return v\n")
        _printf("    _mem_err(p, bid, o, 4, 1)\n")
        _printf("def _rq(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVq[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 7):\n")
        _printf("                ix = o >> 3\n")
        _printf("                if ix < _len(mv): return mv[ix]\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n")
        _printf("                if _BKIND[bid] == 4: return _uq(b, o)[0]\n")
        _printf("                return _get_bv(bid, 'q', 8)[o >> 3]\n")
        _printf("    _mem_err(p, bid, o, 8, 0)\n")
        _printf("def _wq(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVQ[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 7):\n")
        _printf("                ix = o >> 3\n")
        _printf("                if ix < _len(mv): mv[ix] = v & 18446744073709551615; return v\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n")
        _printf("                _get_bv(bid, 'Q', 8)[o >> 3] = v & 18446744073709551615; return v\n")
        _printf("    _mem_err(p, bid, o, 8, 1)\n")
        _printf("def _rQ(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVQ[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 7):\n")
        _printf("                ix = o >> 3\n")
        _printf("                if ix < _len(mv): return mv[ix]\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n")
        _printf("                if _BKIND[bid] == 4: return _uQ(b, o)[0]\n")
        _printf("                return _get_bv(bid, 'Q', 8)[o >> 3]\n")
        _printf("    _mem_err(p, bid, o, 8, 0)\n")
        _printf("def _wQ(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        mv = _BVQ[bid]\n")
        _printf("        if mv is not None:\n")
        _printf("            if 0 <= o and not (o & 7):\n")
        _printf("                ix = o >> 3\n")
        _printf("                if ix < _len(mv): mv[ix] = v & 18446744073709551615; return v\n")
        _printf("        else:\n")
        _printf("            b = _BLK[bid]\n")
        _printf("            if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n")
        _printf("                _get_bv(bid, 'Q', 8)[o >> 3] = v & 18446744073709551615; return v\n")
        _printf("    _mem_err(p, bid, o, 8, 1)\n\n")
        _printf("def _alloc(n, kind, ln=0):\n")
        _printf("    sz = n if n > 0 else 0\n")
        _printf("    _asan_mem_chk(sz, kind)\n")
        _printf("    buf = _bytearray(sz)\n")
        _printf("    bid = _len(_BLK)\n")
        _printf("    _BLK.append(buf)\n")
        _printf("    _BKIND.append(kind)\n")
        _printf("    _BINFO.append((sz, ln))\n")
        _printf("    _BREL.append(None); _BVb.append(None); _BVh.append(None); _BVH.append(None); _BVi.append(None); _BVI.append(None); _BVq.append(None); _BVQ.append(None); _BVf.append(None); _BVd.append(None)\n")
        _printf("    if kind == 1:\n")
        _printf("        _LIVE[bid] = (sz, ln)\n")
        _printf("        _HEAP_USED[0] += sz\n")
        _printf("    return (bid << 32) | 2147483648\n\n")
        _printf("def _galloc(n):\n")
        _printf("    return _alloc(n, 3, 0)\n\n")
        _printf("def _salloc(n, stk=None):\n")
        _printf("    sz = ((n + 15) & ~15) if n > 0 else 16\n")
        _printf("    if _STK_USED[0] + sz > _STK_SZ:\n")
        _printf("        raise _RuntimeError('stack overflow')\n")
        _printf("    p = _alloc(n, 2, 0)\n")
        _printf("    _STK_USED[0] += sz\n")
        _printf("    if stk is not None: stk.append((p >> 32, sz))\n")
        _printf("    return p\n\n")
        _printf("def _sfree(stk):\n")
        _printf("    for bid, sz in stk:\n")
        _printf("        _STK_USED[0] -= sz\n")
        _printf("        _rel_blk(bid)\n")
        _printf("        _BKIND[bid] = -2\n")
        _printf("        _BLK[bid] = None\n\n")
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
        _printf("    _HEAP_USED[0] -= _BINFO[bid][0]\n")
        _printf("    _rel_blk(bid)\n")
        _printf("    _BKIND[bid] = -1\n")
        _printf("    _BLK[bid] = None\n\n")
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
        _printf("def _bchk(p, n, is_wr):\n")
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or (is_wr and _BKIND[bid] == 4) or off < 0 or off + n > _len(_BLK[bid]):\n")
        _printf("        _mem_err(p, bid, off, n, is_wr)\n")
        _printf("    return _BLK[bid], off\n\n")
        _printf("def _str(b):\n")
        _printf("    p = _STRS.get(b)\n")
        _printf("    if p is not None:\n")
        _printf("        return p\n")
        _printf("    buf = b + b'\\x00'\n")
        _printf("    bid = _len(_BLK)\n")
        _printf("    _BLK.append(buf)\n")
        _printf("    _BKIND.append(4)\n")
        _printf("    _BINFO.append((_len(buf), 0))\n")
        _printf("    _BREL.append(None); _BVb.append(None); _BVh.append(None); _BVH.append(None); _BVi.append(None); _BVI.append(None); _BVq.append(None); _BVQ.append(None); _BVf.append(None); _BVd.append(None)\n")
        _printf("    p = (bid << 32) | 2147483648\n")
        _printf("    _STRS[b] = p\n")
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
    else:
        _printf("_HEAP_MAX = %d * 1048576\n", opt_heap_mb)
        _printf("_STK_SZ = %d * 1048576\n", opt_stack_mb)
        _printf("_STK_END = 4096 + _STK_SZ\n")
        _printf("_MEM_MAX = (_STK_END + _HEAP_MAX) if _HEAP_MAX else 0\n")
        _printf("_MEM_RES = %d\n", opt_mem_reserve_mb * 1048576 if opt_mem_reserve_mb >= 0 else -1)
        _printf("_MEM_NO = [0]\n")
        _printf("_MEM_AV0 = [-2]\n")
        _printf("_M = _bytearray(65536)\n")
        _printf("_Z256 = _bytes(262144)\n")
        _printf("_VBASE = [None]; _VSL = []; _VCS = []\n")
        _printf("_Vb = []; _VB = []; _Vh = []; _VH = []; _Vi = []; _VI = []; _Vq = []; _VQ = []; _Vf = []; _Vd = []\n")
        _printf("_SP = [4096]\n")
        _printf("_BRK = _STK_END\n")
        if has_heap:
            _printf("_FB = {}\n")
            _printf("_BM = 0\n")
            _printf("_FS = {}\n")
            _printf("_FE = {}\n")
        _printf("\n")
        _printf("def _rel_views():\n")
        _printf("    for mv in _VCS: mv.release()\n")
        _printf("    _VCS.clear()\n")
        _printf("    for mv in _VSL: mv.release()\n")
        _printf("    _VSL.clear()\n")
        _printf("    if _VBASE[0] is not None:\n")
        _printf("        _VBASE[0].release()\n")
        _printf("        _VBASE[0] = None\n\n")
        _printf("def _build_views():\n")
        _printf("    base = _memoryview(_M)\n")
        _printf("    _VBASE[0] = base\n")
        _printf("    n = _len(_M)\n")
        _printf("    for lst, f, sz in ((_Vb,'b',1),(_VB,'B',1),(_Vh,'h',2),(_VH,'H',2),(_Vi,'i',4),(_VI,'I',4),(_Vq,'q',8),(_VQ,'Q',8),(_Vf,'f',4),(_Vd,'d',8)):\n")
        _printf("        lst.clear()\n")
        _printf("        k = 0\n")
        _printf("        while k < sz:\n")
        _printf("            end = k + ((n - k) // sz) * sz\n")
        _printf("            sl = base[k:end]\n")
        _printf("            _VSL.append(sl)\n")
        _printf("            cv = sl.cast(f)\n")
        _printf("            _VCS.append(cv)\n")
        _printf("            lst.append(cv)\n")
        _printf("            k += 1\n\n")
        _printf("_build_views()\n\n")
        _printf("def _grow(need):\n")
        _printf("    global _MEM_RES\n")
        _printf("    if _MEM_MAX and need > _MEM_MAX:\n")
        _printf("        return 0\n")
        _printf("    cur = _len(_M)\n")
        _printf("    if need <= cur:\n")
        _printf("        return 1\n")
        _printf("    g = cur + (cur >> 1)\n")
        _printf("    nl = need if need > g else g\n")
        _printf("    nl = (nl + 65535) & ~65535\n")
        _printf("    if _MEM_MAX and nl > _MEM_MAX:\n")
        _printf("        nl = _MEM_MAX\n")
        _printf("    if not _MEM_NO[0]:\n")
        _printf("        av = _mem_avail()\n")
        _printf("        if av < 0:\n")
        _printf("            _MEM_NO[0] = 1\n")
        _printf("        else:\n")
        _printf("            if _MEM_AV0[0] == -2:\n")
        _printf("                _MEM_AV0[0] = av\n")
        _printf("            if _MEM_RES < 0:\n")
        _printf("                r = av // 10\n")
        _printf("                _MEM_RES = r if r > 33554432 else 33554432\n")
        _printf("            eff = av - (cur - 65536) if ('OTCC_MEMINFO' in _os.environ and av == _MEM_AV0[0]) else av\n")
        _printf("            if eff - (nl - cur) < _MEM_RES:\n")
        _printf("                if eff - (need - cur) < _MEM_RES:\n")
        _printf("                    return 0\n")
        _printf("                nl = need\n")
        _printf("    _rel_views()\n")
        _printf("    rem = nl - cur\n")
        _printf("    while rem >= 262144:\n")
        _printf("        _M.extend(_Z256)\n")
        _printf("        rem -= 262144\n")
        _printf("    if rem:\n")
        _printf("        _M.extend(_bytes(rem))\n")
        _printf("    _build_views()\n")
        _printf("    return 1\n\n")
        _printf("def _rb(p): return _Vb[0][p]\n")
        _printf("def _wb(p, v): _M[p] = v & 255; return v\n")
        _printf("def _rB(p): return _M[p]\n")
        _printf("def _wB(p, v): _M[p] = v & 255; return v\n")
        _printf("def _rh(p): return _Vh[p & 1][p >> 1]\n")
        _printf("def _wh(p, v): _VH[p & 1][p >> 1] = v & 65535; return v\n")
        _printf("def _rH(p): return _VH[p & 1][p >> 1]\n")
        _printf("def _wH(p, v): _VH[p & 1][p >> 1] = v & 65535; return v\n")
        _printf("def _ri(p): return _Vi[p & 3][p >> 2]\n")
        _printf("def _wi(p, v): _VI[p & 3][p >> 2] = v & 4294967295; return v\n")
        _printf("def _rI(p): return _VI[p & 3][p >> 2]\n")
        _printf("def _wI(p, v): _VI[p & 3][p >> 2] = v & 4294967295; return v\n")
        _printf("def _rq(p): return _Vq[p & 7][p >> 3]\n")
        _printf("def _wq(p, v): _VQ[p & 7][p >> 3] = v & 18446744073709551615; return v\n")
        _printf("def _rQ(p): return _VQ[p & 7][p >> 3]\n")
        _printf("def _wQ(p, v): _VQ[p & 7][p >> 3] = v & 18446744073709551615; return v\n\n")
        if has_heap:
            _printf("def _fbin(sz):\n")
            _printf("    if sz < 256: return (sz >> 4) - 2\n")
            _printf("    fl = sz.bit_length() - 1\n")
            _printf("    return 14 + ((fl - 8) << 3) + ((sz >> (fl - 3)) & 7)\n\n")
            _printf("def _fadd(blk, tot):\n")
            _printf("    global _BM\n")
            _printf("    _FS[blk] = tot\n")
            _printf("    _FE[blk + tot] = blk\n")
            _printf("    i = _fbin(tot)\n")
            _printf("    b = _FB.get(i)\n")
            _printf("    if b is None: _FB[i] = {blk: 1}\n")
            _printf("    else: b[blk] = 1\n")
            _printf("    _BM |= 1 << i\n\n")
            _printf("def _fdel(blk, tot):\n")
            _printf("    global _BM\n")
            _printf("    del _FS[blk]\n")
            _printf("    del _FE[blk + tot]\n")
            _printf("    i = _fbin(tot)\n")
            _printf("    b = _FB[i]\n")
            _printf("    del b[blk]\n")
            _printf("    if not b: _BM &= ~(1 << i)\n\n")
            _printf("def _alloc(n):\n")
            _printf("    global _BRK, _BM\n")
            _printf("    tot = ((n + 15) & ~15) + 16 if n > 0 else 32\n")
            _printf("    if tot < 256:\n")
            _printf("        si = (tot >> 4) - 2\n")
            _printf("    else:\n")
            _printf("        fl = tot.bit_length() - 1\n")
            _printf("        si = _fbin(tot + (1 << (fl - 3)) - 1)\n")
            _printf("    m = _BM >> si\n")
            _printf("    if m:\n")
            _printf("        bi = si + (m & -m).bit_length() - 1\n")
            _printf("        b = _FB[bi]\n")
            _printf("        blk = b.popitem()[0]\n")
            _printf("        if not b: _BM &= ~(1 << bi)\n")
            _printf("        ftot = _FS.pop(blk)\n")
            _printf("        del _FE[blk + ftot]\n")
            _printf("        rem = ftot - tot\n")
            _printf("        if rem >= 32:\n")
            _printf("            _fadd(blk + tot, rem)\n")
            _printf("            ftot = tot\n")
            _printf("        _pq(_M, blk, ftot)\n")
            _printf("        return blk + 16\n")
            _printf("    need = _BRK + tot\n")
            _printf("    if not _grow(need):\n")
            _printf("        return 0\n")
            _printf("    blk = _BRK\n")
            _printf("    _pq(_M, blk, tot)\n")
            _printf("    _BRK = need\n")
            _printf("    return blk + 16\n\n")
        _printf("def _galloc(n):\n")
        _printf("    global _BRK\n")
        _printf("    tot = ((n + 15) & ~15) + 16 if n > 0 else 32\n")
        _printf("    need = _BRK + tot\n")
        _printf("    if not _grow(need): return 0\n")
        _printf("    blk = _BRK\n")
        _printf("    _pq(_M, blk, tot)\n")
        _printf("    _BRK = need\n")
        _printf("    return blk + 16\n\n")
        _printf("def _salloc(n, _x=None):\n")
        _printf("    p = _SP[0]\n")
        _printf("    np = p + (((n + 15) & ~15) if n > 0 else 16)\n")
        _printf("    if np > _STK_END: raise _RuntimeError('stack overflow')\n")
        _printf("    if np > _len(_M) and not _grow(np): raise _RuntimeError('stack overflow')\n")
        _printf("    _SP[0] = np\n")
        _printf("    if n > 0: _M[p:p + n] = _bytes(n)\n")
        _printf("    return p\n\n")
        if has_heap:
            _printf("def _malloc(n, _ln=0): return _alloc(n)\n")
            _printf("def _calloc(n, sz, _ln=0):\n")
            _printf("    tot = n * sz\n")
            _printf("    p = _alloc(tot)\n")
            _printf("    if p and tot > 0: _M[p:p + tot] = _bytes(tot)\n")
            _printf("    return p\n\n")
            _printf("def _free(p, _ln=0):\n")
            _printf("    global _BRK\n")
            _printf("    if p == 0: return\n")
            _printf("    blk = p - 16\n")
            _printf("    tot = _uq(_M, blk)[0]\n")
            _printf("    pb = _FE.get(blk)\n")
            _printf("    if pb is not None:\n")
            _printf("        pt = _FS[pb]\n")
            _printf("        _fdel(pb, pt)\n")
            _printf("        blk = pb\n")
            _printf("        tot += pt\n")
            _printf("    nb = blk + tot\n")
            _printf("    nt = _FS.get(nb)\n")
            _printf("    if nt is not None:\n")
            _printf("        _fdel(nb, nt)\n")
            _printf("        tot += nt\n")
            _printf("    if blk + tot == _BRK:\n")
            _printf("        _BRK = blk\n")
            _printf("    else:\n")
            _printf("        _fadd(blk, tot)\n\n")
            _printf("def _realloc(p, n, _ln=0):\n")
            _printf("    global _BRK\n")
            _printf("    if p == 0: return _alloc(n)\n")
            _printf("    if n <= 0: _free(p); return 0\n")
            _printf("    blk = p - 16\n")
            _printf("    otot = _uq(_M, blk)[0]\n")
            _printf("    ntot = ((n + 15) & ~15) + 16\n")
            _printf("    if ntot <= otot:\n")
            _printf("        rem = otot - ntot\n")
            _printf("        if rem >= 32:\n")
            _printf("            _pq(_M, blk, ntot)\n")
            _printf("            _pq(_M, blk + ntot, rem)\n")
            _printf("            _free(blk + ntot + 16)\n")
            _printf("        return p\n")
            _printf("    end = blk + otot\n")
            _printf("    nt = _FS.get(end)\n")
            _printf("    if nt is not None and otot + nt >= ntot:\n")
            _printf("        _fdel(end, nt)\n")
            _printf("        ctot = otot + nt\n")
            _printf("        rem = ctot - ntot\n")
            _printf("        if rem >= 32:\n")
            _printf("            _fadd(blk + ntot, rem)\n")
            _printf("            ctot = ntot\n")
            _printf("        _pq(_M, blk, ctot)\n")
            _printf("        return p\n")
            _printf("    if end == _BRK:\n")
            _printf("        nd = blk + ntot\n")
            _printf("        if _grow(nd):\n")
            _printf("            _BRK = nd\n")
            _printf("            _pq(_M, blk, ntot)\n")
            _printf("            return p\n")
            _printf("    np = _alloc(n)\n")
            _printf("    if np == 0: return 0\n")
            _printf("    _M[np:np + otot - 16] = _M[p:p + otot - 16]\n")
            _printf("    _free(p)\n")
            _printf("    return np\n\n")
        _printf("def _str(b):\n")
        _printf("    p = _STRS.get(b)\n")
        _printf("    if p is not None: return p\n")
        _printf("    buf = b + b'\\x00'\n")
        _printf("    n = _len(buf)\n")
        _printf("    p = _galloc(n)\n")
        _printf("    _M[p:p + n] = buf\n")
        _printf("    _STRS[b] = p\n")
        _printf("    return p\n\n")
        _printf("def _init_argv():\n")
        _printf("    n = _len(_sys.argv)\n")
        _printf("    ap = _galloc((n + 1) * 8)\n")
        _printf("    for i, a in _enumerate(_sys.argv):\n")
        _printf("        bs = _os.fsencode(a) + b'\\x00'\n")
        _printf("        sp = _galloc(_len(bs))\n")
        _printf("        _M[sp:sp + _len(bs)] = bs\n")
        _printf("        _wq(ap + i * 8, sp)\n")
        _printf("    return n, ap\n")
    _printf("def _slot(fmt, v=0, _s=None):\n")
    if 0 if opt_no_asan else 1:
        _printf("    p = _salloc(_FMTSZ[fmt], _s) if _s is not None else _galloc(_FMTSZ[fmt])\n")
    else:
        _printf("    p = _salloc(_FMTSZ[fmt]) if _s is not None else _galloc(_FMTSZ[fmt])\n")
    _printf("    if v:\n")
    _printf("        if fmt == 'b': _wb(p, v)\n")
    _printf("        elif fmt == 'B': _wB(p, v)\n")
    _printf("        elif fmt == 'h': _wh(p, v)\n")
    _printf("        elif fmt == 'H': _wH(p, v)\n")
    _printf("        elif fmt == 'i': _wi(p, v)\n")
    _printf("        elif fmt == 'I': _wI(p, v)\n")
    _printf("        elif fmt == 'q': _wq(p, v)\n")
    _printf("        elif fmt == 'Q': _wQ(p, v)\n")
    _printf("        elif fmt == 'f': _wf(p, v)\n")
    _printf("        elif fmt == 'd': _wF(p, v)\n")
    _printf("    return p\n\n")
    _printf("_ARGC = 0\n_ARGV = 0\n\n")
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
    if 0 if opt_no_asan else 1:
        _printf("def _memcpy(dst, src, n):\n")
        _printf("    if n > 0:\n")
        _printf("        db, do = _bchk(dst, n, 1)\n")
        _printf("        sb, so = _bchk(src, n, 0)\n")
        _printf("        db[do:do + n] = sb[so:so + n]\n")
        _printf("    return dst\n\n")
        _printf("def _memmove(dst, src, n):\n")
        _printf("    if n > 0:\n")
        _printf("        db, do = _bchk(dst, n, 1)\n")
        _printf("        sb, so = _bchk(src, n, 0)\n")
        _printf("        db[do:do + n] = _bytes(sb[so:so + n])\n")
        _printf("    return dst\n\n")
        _printf("def _memset(dst, c, n):\n")
        _printf("    if n > 0:\n")
        _printf("        db, do = _bchk(dst, n, 1)\n")
        _printf("        db[do:do + n] = _bytes([c & 255]) * n\n")
        _printf("    return dst\n\n")
    else:
        _printf("def _memcpy(dst, src, n):\n")
        _printf("    if n > 0: _M[dst:dst + n] = _M[src:src + n]\n")
        _printf("    return dst\n\n")
        _printf("def _memmove(dst, src, n):\n")
        _printf("    if n > 0: _M[dst:dst + n] = _bytes(_M[src:src + n])\n")
        _printf("    return dst\n\n")
        _printf("def _memset(dst, c, n):\n")
        _printf("    if n > 0: _M[dst:dst + n] = _bytes([c & 255]) * n\n")
        _printf("    return dst\n\n")
    _printf("def _getchar():\n")
    _printf("    global _IN, _INLEN, _IPOS\n")
    _printf("    if _IPOS >= _INLEN:\n")
    _printf("        if _OUT:\n")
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
    if 0 if opt_no_asan else 1:
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):\n")
        _printf("        _mem_err(p, bid, off, 1, 0)\n")
        _printf("    buf = _BLK[bid]\n")
        _printf("    z = buf.find(0, off)\n")
        _printf("    if z < 0:\n")
        _printf("        _mem_err(p, bid, _len(buf), 1, 0)\n")
        _printf("    return _bytes(buf[off:z]).decode('latin1')\n\n")
    else:
        _printf("    z = _M.find(0, p)\n")
        _printf("    if z < 0: z = _len(_M)\n")
        _printf("    return _bytes(_M[p:z]).decode('latin1')\n\n")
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
    if 0 if opt_no_asan else 1:
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):\n")
        _printf("        _mem_err(p, bid, off, 1, 0)\n")
        _printf("    buf = _BLK[bid]\n")
        _printf("    z = buf.find(0, off)\n")
        _printf("    if z < 0: z = _len(buf)\n")
        _printf("    raw = _bytes(buf[off:z])\n")
    else:
        _printf("    z = _M.find(0, p)\n")
        _printf("    if z < 0: z = _len(_M)\n")
        _printf("    raw = _bytes(_M[p:z])\n")
    _printf("    try:\n")
    _printf("        f = _open(raw, 'rb')\n")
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
    _printf("_RUN_FD1 = -1\n")
    _printf("_RUN_TMP = ''\n\n")
    _printf("def ___out_to(p):\n")
    _printf("    _flush_out()\n")
    if 0 if opt_no_asan else 1:
        _printf("    bid = p >> 32; off = (p & 4294967295) - 2147483648\n")
        _printf("    if bid <= 0 or bid >= _len(_BLK) or _BLK[bid] is None or off < 0 or off >= _len(_BLK[bid]):\n")
        _printf("        _mem_err(p, bid, off, 1, 0)\n")
        _printf("    buf = _BLK[bid]\n")
        _printf("    z = buf.find(0, off)\n")
        _printf("    if z < 0: z = _len(buf)\n")
        _printf("    raw = _bytes(buf[off:z])\n")
    else:
        _printf("    z = _M.find(0, p)\n")
        _printf("    if z < 0: z = _len(_M)\n")
        _printf("    raw = _bytes(_M[p:z])\n")
    _printf("    try:\n")
    _printf("        fd = _os.open(raw, _os.O_WRONLY | _os.O_CREAT | _os.O_TRUNC, 438)\n")
    _printf("        _os.dup2(fd, 1)\n")
    _printf("        _os.close(fd)\n")
    _printf("        return 1\n")
    _printf("    except _OSError:\n")
    _printf("        return 0\n\n")
    _printf("def ___run_bg():\n")
    _printf("    global _RUN_FD1, _RUN_TMP\n")
    _printf("    _flush_out()\n")
    _printf("    try:\n")
    _printf("        _RUN_FD1 = _os.dup(1)\n")
    _printf("        _RUN_TMP = '/tmp/otcc_run_' + _str_t(_os.getpid()) + '.py'\n")
    _printf("        fd = _os.open(_RUN_TMP, _os.O_WRONLY | _os.O_CREAT | _os.O_TRUNC, 384)\n")
    _printf("        _os.dup2(fd, 1)\n")
    _printf("        _os.close(fd)\n")
    _printf("        return 1\n")
    _printf("    except _OSError:\n")
    _printf("        return 0\n\n")
    _printf("def ___run_go(argc, argv, first_arg, do_exec):\n")
    _printf("    global _RUN_FD1, _RUN_TMP\n")
    _printf("    _flush_out()\n")
    _printf("    if _RUN_FD1 >= 0:\n")
    _printf("        _os.dup2(_RUN_FD1, 1)\n")
    _printf("        _os.close(_RUN_FD1)\n")
    _printf("        _RUN_FD1 = -1\n")
    _printf("    if not do_exec:\n")
    _printf("        try: _os.unlink(_RUN_TMP)\n")
    _printf("        except _OSError: pass\n")
    _printf("        return 1\n")
    _printf("    import subprocess as _sp\n")
    _printf("    prog_args = _sys.argv[first_arg:] if first_arg >= 0 else []\n")
    _printf("    try:\n")
    _printf("        r = _sp.run([_sys.executable, _RUN_TMP] + prog_args)\n")
    _printf("        rc = r.returncode\n")
    _printf("    finally:\n")
    _printf("        try: _os.unlink(_RUN_TMP)\n")
    _printf("        except _OSError: pass\n")
    _printf("    return rc\n\n")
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
    _printf("    if (_LINEBUF == 1 and b == 10) or _len(_OUT) >= _OUTBS:\n")
    _printf("        _flush_out()\n")
    _printf("    return b\n\n")
    if opt_use_libpy:
        _printf("from libpy.stdio import format_c as _crt_format_c\n")
        _printf("def _cstr_b(p): return p if _isinstance(p, _bytes) else _cstr(p).encode('latin1')\n")
        _printf("def _fmt_c(fmt, args): return _crt_format_c(fmt, args, _cstr_b)\n")
    else:
        emit_crt_stdio_fmt()
    _printf("def _printf(fmt, *args):\n")
    _printf("    data = _fmt_c(fmt, args)\n")
    _printf("    _OUT.extend(data)\n")
    _printf("    if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= _OUTBS:\n")
    _printf("        _flush_out()\n")
    _printf("    return _len(data)\n\n")
    _printf("def _fprintf(stream, fmt, *args):\n")
    _printf("    data = _fmt_c(fmt, args)\n")
    _printf("    if stream == 2:\n")
    _printf("        _flush_out()\n")
    _printf("        _sys.stderr.buffer.write(data)\n")
    _printf("        _sys.stderr.buffer.flush()\n")
    _printf("    else:\n")
    _printf("        _OUT.extend(data)\n")
    _printf("        if (_LINEBUF == 1 and 10 in data) or _len(_OUT) >= _OUTBS:\n")
    _printf("            _flush_out()\n")
    _printf("    return _len(data)\n\n")
    _printf("def _scanf(fmt, *args):\n")
    _printf("    global _IPOS\n")
    _printf("    if not _isinstance(fmt, _str_t):\n")
    _printf("        fmt = _cstr(fmt)\n")
    _printf("    ai = 0\n")
    _printf("    cnt = 0\n")
    _printf("    i = 0\n")
    _printf("    n = _len(fmt)\n")
    _printf("    while i < n:\n")
    _printf("        fc = fmt[i]\n")
    _printf("        if fc in ' \\t\\n\\r\\f\\v':\n")
    _printf("            while i < n and fmt[i] in ' \\t\\n\\r\\f\\v':\n")
    _printf("                i += 1\n")
    _printf("            while True:\n")
    _printf("                ch = _getchar()\n")
    _printf("                if ch < 0:\n")
    _printf("                    break\n")
    _printf("                if ch not in (32, 9, 10, 13, 12, 11):\n")
    _printf("                    _IPOS -= 1\n")
    _printf("                    break\n")
    _printf("            continue\n")
    _printf("        if fc != '%%':\n")
    _printf("            ch = _getchar()\n")
    _printf("            if ch < 0:\n")
    _printf("                return cnt if cnt > 0 else -1\n")
    _printf("            if ch != _ord(fc):\n")
    _printf("                _IPOS -= 1\n")
    _printf("                return cnt\n")
    _printf("            i += 1\n")
    _printf("            continue\n")
    _printf("        i += 1\n")
    _printf("        if i >= n:\n")
    _printf("            break\n")
    _printf("        if fmt[i] == '%%':\n")
    _printf("            ch = _getchar()\n")
    _printf("            if ch < 0:\n")
    _printf("                return cnt if cnt > 0 else -1\n")
    _printf("            if ch != 37:\n")
    _printf("                _IPOS -= 1\n")
    _printf("                return cnt\n")
    _printf("            i += 1\n")
    _printf("            continue\n")
    _printf("        sup = False\n")
    _printf("        if i < n and fmt[i] == '*':\n")
    _printf("            sup = True\n")
    _printf("            i += 1\n")
    _printf("        ws = i\n")
    _printf("        while i < n and '0' <= fmt[i] <= '9':\n")
    _printf("            i += 1\n")
    _printf("        mw = _int(fmt[ws:i]) if i > ws else 0\n")
    _printf("        ls = i\n")
    _printf("        while i < n and fmt[i] in 'hlLzjt':\n")
    _printf("            i += 1\n")
    _printf("        lm = fmt[ls:i]\n")
    _printf("        if i >= n:\n")
    _printf("            break\n")
    _printf("        c = fmt[i]\n")
    _printf("        i += 1\n")
    _printf("        if c == 'c':\n")
    _printf("            k = mw if mw > 0 else 1\n")
    _printf("            p = 0 if sup else args[ai]\n")
    _printf("            if not sup:\n")
    _printf("                ai += 1\n")
    _printf("            got = 0\n")
    _printf("            while got < k:\n")
    _printf("                ch = _getchar()\n")
    _printf("                if ch < 0:\n")
    _printf("                    return cnt if cnt > 0 else -1\n")
    _printf("                if not sup:\n")
    _printf("                    _wB(p + got, ch)\n")
    _printf("                got += 1\n")
    _printf("            if not sup:\n")
    _printf("                cnt += 1\n")
    _printf("            continue\n")
    _printf("        while True:\n")
    _printf("            ch = _getchar()\n")
    _printf("            if ch < 0:\n")
    _printf("                return cnt if cnt > 0 else -1\n")
    _printf("            if ch not in (32, 9, 10, 13, 12, 11):\n")
    _printf("                _IPOS -= 1\n")
    _printf("                break\n")
    _printf("        if c == 's':\n")
    _printf("            p = 0 if sup else args[ai]\n")
    _printf("            if not sup:\n")
    _printf("                ai += 1\n")
    _printf("            got = 0\n")
    _printf("            while mw == 0 or got < mw:\n")
    _printf("                ch = _getchar()\n")
    _printf("                if ch < 0:\n")
    _printf("                    break\n")
    _printf("                if ch in (32, 9, 10, 13, 12, 11):\n")
    _printf("                    _IPOS -= 1\n")
    _printf("                    break\n")
    _printf("                if not sup:\n")
    _printf("                    _wB(p + got, ch)\n")
    _printf("                got += 1\n")
    _printf("            if got == 0:\n")
    _printf("                return cnt\n")
    _printf("            if not sup:\n")
    _printf("                _wB(p + got, 0)\n")
    _printf("                cnt += 1\n")
    _printf("            continue\n")
    _printf("        if c in 'diuxXo':\n")
    _printf("            rem = mw if mw > 0 else 1000000\n")
    _printf("            sg = 1\n")
    _printf("            ch = _getchar()\n")
    _printf("            if ch < 0:\n")
    _printf("                return cnt if cnt > 0 else -1\n")
    _printf("            if ch == 45 and rem > 0:\n")
    _printf("                sg = -1; rem -= 1; ch = _getchar() if rem > 0 else -1\n")
    _printf("            elif ch == 43 and rem > 0:\n")
    _printf("                rem -= 1; ch = _getchar() if rem > 0 else -1\n")
    _printf("            base = 10\n")
    _printf("            if c in 'xX':\n")
    _printf("                base = 16\n")
    _printf("            elif c == 'o':\n")
    _printf("                base = 8\n")
    _printf("            elif c == 'i':\n")
    _printf("                base = 0\n")
    _printf("            val = 0\n")
    _printf("            nd = 0\n")
    _printf("            if ch == 48 and (base == 0 or base == 16):\n")
    _printf("                nd = 1; rem -= 1\n")
    _printf("                ch2 = _getchar() if rem > 0 else -1\n")
    _printf("                if ch2 in (120, 88):\n")
    _printf("                    base = 16; rem -= 1; ch = _getchar() if rem > 0 else -1\n")
    _printf("                else:\n")
    _printf("                    if base == 0:\n")
    _printf("                        base = 8\n")
    _printf("                    ch = ch2\n")
    _printf("            elif base == 0:\n")
    _printf("                base = 10\n")
    _printf("            while ch >= 0 and rem > 0:\n")
    _printf("                if 48 <= ch <= 57:\n")
    _printf("                    d = ch - 48\n")
    _printf("                elif 97 <= ch <= 102:\n")
    _printf("                    d = ch - 87\n")
    _printf("                elif 65 <= ch <= 70:\n")
    _printf("                    d = ch - 55\n")
    _printf("                else:\n")
    _printf("                    d = 99\n")
    _printf("                if d >= base:\n")
    _printf("                    _IPOS -= 1\n")
    _printf("                    break\n")
    _printf("                val = val * base + d\n")
    _printf("                nd += 1; rem -= 1\n")
    _printf("                ch = _getchar() if rem > 0 else -1\n")
    _printf("            if nd == 0:\n")
    _printf("                return cnt\n")
    _printf("            v = sg * val\n")
    _printf("            if not sup:\n")
    _printf("                p = args[ai]; ai += 1\n")
    _printf("                if lm == 'hh':\n")
    _printf("                    if c in 'uxXo': _wB(p, v & 255)\n")
    _printf("                    else: _wb(p, ((v & 255) ^ 128) - 128)\n")
    _printf("                elif lm == 'h':\n")
    _printf("                    if c in 'uxXo': _wH(p, v & 65535)\n")
    _printf("                    else: _wh(p, ((v & 65535) ^ 32768) - 32768)\n")
    _printf("                elif lm == 'l' or lm == 'll' or lm == 'j' or lm == 'z' or lm == 't':\n")
    _printf("                    if c in 'uxXo': _wQ(p, v & 18446744073709551615)\n")
    _printf("                    else: _wq(p, ((v & 18446744073709551615) ^ 9223372036854775808) - 9223372036854775808)\n")
    _printf("                else:\n")
    _printf("                    if c in 'uxXo': _wI(p, v & 4294967295)\n")
    _printf("                    else: _wi(p, ((v & 4294967295) ^ 2147483648) - 2147483648)\n")
    _printf("                cnt += 1\n")
    _printf("            continue\n")
    _printf("        return cnt\n")
    _printf("    return cnt\n\n")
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
    _printf("        if nparams == 2:\n")
    _printf("            _ac, _av = _init_argv()\n")
    _printf("            rc = fn(_ac, _av)\n")
    _printf("        else:\n")
    _printf("            rc = fn()\n")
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
    _printf("        elif _isinstance(e, _RecursionError):\n")
    _printf("            msg = 'stack overflow'\n")
    _printf("        else:\n")
    _printf("            msg = _str_t(e)\n")
    _printf("        if msg.startswith('out of memory:'):\n")
    _printf("            _sys.stderr.write(f'{msg} at {cfile}:{cline}\\n')\n")
    _printf("        else:\n")
    _printf("            _sys.stderr.write(f'{cfile}:{cline}: in {cfunc}(): runtime error: {msg}\\n')\n")
    _printf("        _sys.exit(1)\n")
    _printf("    _flush_out()\n")
    _printf("    if _isinstance(rc, _int) and rc != 0:\n")
    _printf("        _sys.exit(rc)\n")
    if 0 if opt_no_asan else 1:
        _printf("    _check_leaks(fn.__globals__.get('_CFILE', '<unknown>'))\n\n")
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_memoryview','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_HEAP_USED','_MEM_RES','_MEM_SINCE','_MEM_AV','_MEM_AV0','_mem_avail','_asan_mem_chk','_STK_SZ','_STK_USED','_BLK','_STRS','_BKIND','_BINFO','_BREL','_BVb','_BVh','_BVH','_BVi','_BVI','_BVq','_BVQ','_BVf','_BVd','_BVMAP','_get_bv','_rel_blk','_LIVE','_mem_err','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_sfree','_slot','_str','_malloc','_calloc','_realloc','_free','_check_leaks','_pchk2','_plt','_ple','_pgt','_pge','_pdiff_t','_bchk','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']\n\n")
    elif has_heap:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_memoryview','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_VBASE','_VSL','_VCS','_Vb','_VB','_Vh','_VH','_Vi','_VI','_Vq','_VQ','_Vf','_Vd','_rel_views','_build_views','_SP','_BRK','_FB','_BM','_FS','_FE','_STRS','_fbin','_fadd','_fdel','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_memoryview','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_VBASE','_VSL','_VCS','_Vb','_VB','_Vh','_VH','_Vi','_VI','_Vq','_VQ','_Vf','_Vd','_rel_views','_build_views','_SP','_BRK','_STRS','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_galloc','_salloc','_slot','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']\n\n")

def build_dead_to():
    global dead_to, dead_ready
    if dead_ready:
        _free(dead_to)
    dead_to = _malloc((out_len + 1) * 4 & 0xffffffffffffffff)
    p = 0
    while p <= out_len:
        _Vi[dead_to & 3][(dead_to >> 2) + p] = -1
        p += 1
    i = n_fn - 1
    while i >= 0:
        if 1 if _Vi[fn_out_s & 3][(fn_out_s >> 2) + i] >= 0 and (0 if _Vi[fn_live & 3][(fn_live >> 2) + i] else 1) else 0:
            p = _Vi[fn_out_s & 3][(fn_out_s >> 2) + i]
            while 1 if p < _Vi[fn_out_e & 3][(fn_out_e >> 2) + i] and p < out_len else 0:
                _Vi[dead_to & 3][(dead_to >> 2) + p] = _Vi[fn_out_e & 3][(fn_out_e >> 2) + i]
                p += 1
        i -= 1
    dead_ready = 1

def is_pos_dead(pos):
    if 0 if dead_ready else 1:
        build_dead_to()
    if 1 if pos < 0 or pos > out_len else 0:
        return -1
    return _Vi[dead_to & 3][(dead_to >> 2) + pos]

def obuf_has_live(sym):
    slen = 0
    while _Vb[0][sym + slen] != 0:
        slen += 1
    p = 0
    while p < out_len:
        skip = is_pos_dead(p)
        if skip >= 0:
            p = skip
            continue
        if p + slen <= out_len:
            ok = 1
            if 1 if p > 0 and (1 if is_alpha(_M[out_buf + (p - 1)]) or is_digit(_M[out_buf + (p - 1)]) else 0) else 0:
                ok = 0
            if 1 if (1 if ok and p + slen < out_len else 0) and (1 if is_alpha(_M[out_buf + (p + slen)]) or is_digit(_M[out_buf + (p + slen)]) else 0) else 0:
                ok = 0
            if ok:
                k = 0
                while k < slen:
                    if _M[out_buf + (p + k)] & 255 != _Vb[0][sym + k] & 255:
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
        _putchar(_M[out_buf + p] & 255)
        p += 1

def compute_fn_live():
    global dead_ready
    i = 0
    while i < n_fn:
        _Vi[fn_live & 3][(fn_live >> 2) + i] = 0
        i += 1
    i = 0
    while i < n_fn:
        if out_mode == 1:
            if 1 if _Vi[fn_def & 3][(fn_def >> 2) + i] == 1 and (0 if _Vi[fn_stat & 3][(fn_stat >> 2) + i] else 1) else 0:
                _Vi[fn_live & 3][(fn_live >> 2) + i] = 1
        else:
            if 1 if _Vi[fn_def & 3][(fn_def >> 2) + i] == 1 and pool_eq_lit(_Vi[fn_name & 3][(fn_name >> 2) + i], 109, 97, 105, 110, 0, 0, 0, 0) else 0:
                _Vi[fn_live & 3][(fn_live >> 2) + i] = 1
        i += 1
    changed = 1
    while changed:
        changed = 0
        e = 0
        while e < n_cg:
            a = _Vi[cg_from & 3][(cg_from >> 2) + e]
            b = _Vi[cg_to & 3][(cg_to >> 2) + e]
            if 1 if _Vi[fn_live & 3][(fn_live >> 2) + a] and (0 if _Vi[fn_live & 3][(fn_live >> 2) + b] else 1) else 0:
                _Vi[fn_live & 3][(fn_live >> 2) + b] = 1
                changed = 1
            e += 1
    if dead_ready:
        _free(dead_to)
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
    u_scanf = obuf_has_live(_str(b"_scanf"))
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
    if u_scanf:
        u_getchar = 1
        u_cstr = 1
        u_mem = 1
    if u_atoi:
        u_cstr = 1
    if 1 if (1 if u_putchar or u_exit else 0) or opt_linebuf else 0:
        u_out = 1
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if u_str or u_rb else 0) or u_wb else 0) or u_rB else 0) or u_wB else 0) or u_rh else 0) or u_wh else 0) or u_rH else 0) or u_wH else 0) or u_ri else 0) or u_wi else 0) or u_rI else 0) or u_wI else 0) or u_rq else 0) or u_wq else 0) or u_rQ else 0) or u_wQ else 0) or u_galloc else 0) or u_salloc else 0) or u_slot else 0) or u_malloc else 0) or u_calloc else 0) or u_realloc else 0) or u_memcpy else 0) or u_memmove else 0) or u_memset else 0) or u_cstr else 0) or u_fopen else 0) or u_argv else 0) or has_fp else 0) or obuf_has_live(_str(b"_M")) else 0) or obuf_has_live(_str(b"_Vb")) else 0) or obuf_has_live(_str(b"_Vh")) else 0) or obuf_has_live(_str(b"_VH")) else 0) or obuf_has_live(_str(b"_Vi")) else 0) or obuf_has_live(_str(b"_VI")) else 0) or obuf_has_live(_str(b"_Vq")) else 0) or obuf_has_live(_str(b"_VQ")) else 0) or obuf_has_live(_str(b"_Vf")) else 0) or obuf_has_live(_str(b"_Vd")) else 0:
        u_mem = 1
    _printf("#!/usr/bin/env python3\n")
    if u_mem:
        if u_fmt_c:
            _printf("import math as _math,os as _os,struct as _struct,sys as _sys\n")
        else:
            _printf("import os as _os,struct as _struct,sys as _sys\n")
    else:
        if 1 if u_out or u_argv else 0:
            _printf("import os as _os,sys as _sys\n")
        else:
            _printf("import sys as _sys\n")
    _printf("_len,_int,_float_t,_str_t,_bytes,_bytearray,_memoryview,_any,_tuple,_isinstance,_hasattr,_chr,_ord,_format,_open,_frozenset,_min,_enumerate,_RuntimeError,_OSError,_ValueError,_IndexError,_BrokenPipeError,_KeyboardInterrupt,_TypeError,_Exception=len,int,float,str,bytes,bytearray,memoryview,any,tuple,isinstance,hasattr,chr,ord,format,open,frozenset,min,enumerate,RuntimeError,OSError,ValueError,IndexError,BrokenPipeError,KeyboardInterrupt,TypeError,Exception\n")
    rlim = opt_stack_mb * 4096
    if rlim < 20000:
        rlim = 20000
    if rlim > 100000:
        rlim = 100000
    _printf("_sys.setrecursionlimit(%d)\n", rlim)
    if u_mem:
        _printf("_I32='i';_U32='I';_FMTSZ={'b':1,'B':1,'h':2,'H':2,'i':4,'I':4,'q':8,'Q':8}\n")
        _printf("_pb=_struct.Struct('<b').pack_into;_ub=_struct.Struct('<b').unpack_from;_ph=_struct.Struct('<h').pack_into;_uh=_struct.Struct('<h').unpack_from;_pH=_struct.Struct('<H').pack_into;_uH=_struct.Struct('<H').unpack_from;_pi=_struct.Struct('<i').pack_into;_ui=_struct.Struct('<i').unpack_from;_pI=_struct.Struct('<I').pack_into;_uI=_struct.Struct('<I').unpack_from;_pq=_struct.Struct('<q').pack_into;_uq=_struct.Struct('<q').unpack_from;_pQ=_struct.Struct('<Q').pack_into;_uQ=_struct.Struct('<Q').unpack_from\n")
        u_heap = 1 if (1 if (1 if u_malloc or u_calloc else 0) or u_free else 0) or u_realloc else 0
        _printf("_HEAP_MAX=%d*1048576;_STK_SZ=%d*1048576;_STK_END=4096+_STK_SZ;_MEM_MAX=(_STK_END+_HEAP_MAX) if _HEAP_MAX else 0;_MEM_RES=%d;_MEM_NO=[0];_MEM_AV0=[-2];_M=_bytearray(65536);_Z256=_bytes(262144);_VBASE=[None];_VSL=[];_VCS=[];_Vb=[];_VB=[];_Vh=[];_VH=[];_Vi=[];_VI=[];_Vq=[];_VQ=[];_Vf=[];_Vd=[];_SP=[4096];_BRK=_STK_END;_STRS={}\n", opt_heap_mb, opt_stack_mb, opt_mem_reserve_mb * 1048576 if opt_mem_reserve_mb >= 0 else -1)
        _printf("def _rel_views():\n for mv in _VCS:mv.release()\n _VCS.clear()\n for mv in _VSL:mv.release()\n _VSL.clear()\n if _VBASE[0] is not None:_VBASE[0].release();_VBASE[0]=None\n")
        _printf("def _build_views():\n base=_memoryview(_M);_VBASE[0]=base;n=_len(_M)\n for lst,f,sz in ((_Vb,'b',1),(_VB,'B',1),(_Vh,'h',2),(_VH,'H',2),(_Vi,'i',4),(_VI,'I',4),(_Vq,'q',8),(_VQ,'Q',8),(_Vf,'f',4),(_Vd,'d',8)):\n  lst.clear();k=0\n  while k<sz:end=k+((n-k)//sz)*sz;sl=base[k:end];_VSL.append(sl);cv=sl.cast(f);_VCS.append(cv);lst.append(cv);k+=1\n_build_views()\n")
        _printf("def _mem_avail():\n p=_os.environ.get('OTCC_MEMINFO','/proc/meminfo')\n if not p:return -1\n try:\n  with _open(p,'r') as f:\n   for l in f:\n    if l.startswith('MemAvailable:'):return _int(l.split()[1])*1024\n except (_OSError,_ValueError,_IndexError):pass\n return -1\n")
        _printf("def _grow(nd):\n global _MEM_RES\n if _MEM_MAX and nd>_MEM_MAX:return 0\n c=_len(_M)\n if nd<=c:return 1\n g=c+(c>>1);nl=(nd if nd>g else g);nl=(nl+65535)&~65535\n if _MEM_MAX and nl>_MEM_MAX:nl=_MEM_MAX\n if not _MEM_NO[0]:\n  av=_mem_avail()\n  if av<0:_MEM_NO[0]=1\n  else:\n   if _MEM_AV0[0]==-2:_MEM_AV0[0]=av\n   if _MEM_RES<0:r=av//10;_MEM_RES=r if r>33554432 else 33554432\n   ef=av-(c-65536) if ('OTCC_MEMINFO' in _os.environ and av==_MEM_AV0[0]) else av\n   if ef-(nl-c)<_MEM_RES:\n    if ef-(nd-c)<_MEM_RES:return 0\n    nl=nd\n _rel_views();r=nl-c\n while r>=262144:_M.extend(_Z256);r-=262144\n if r:_M.extend(_bytes(r))\n _build_views();return 1\n")
        if u_heap:
            _printf("_FB={};_BM=0;_FS={};_FE={}\n")
            _printf("def _fbin(sz):\n if sz<256:return(sz>>4)-2\n fl=sz.bit_length()-1;return 14+((fl-8)<<3)+((sz>>(fl-3))&7)\n")
            _printf("def _fadd(blk,tot):\n global _BM\n _FS[blk]=tot;_FE[blk+tot]=blk;i=_fbin(tot);b=_FB.get(i)\n if b is None:_FB[i]={blk:1}\n else:b[blk]=1\n _BM|=1<<i\n")
            _printf("def _fdel(blk,tot):\n global _BM\n del _FS[blk];del _FE[blk+tot];i=_fbin(tot);b=_FB[i];del b[blk]\n if not b:_BM&=~(1<<i)\n")
            _printf("def _alloc(n):\n global _BRK,_BM\n tot=((n+15)&~15)+16 if n>0 else 32\n si=(tot>>4)-2 if tot<256 else _fbin(tot+(1<<(tot.bit_length()-4))-1)\n m=_BM>>si\n if m:\n  bi=si+(m&-m).bit_length()-1;b=_FB[bi];blk=b.popitem()[0]\n  if not b:_BM&=~(1<<bi)\n  ftot=_FS.pop(blk);del _FE[blk+ftot];rem=ftot-tot\n  if rem>=32:_fadd(blk+tot,rem);ftot=tot\n  _pq(_M,blk,ftot);return blk+16\n nd=_BRK+tot\n if not _grow(nd):return 0\n blk=_BRK;_pq(_M,blk,tot);_BRK=nd;return blk+16\n")
        _printf("def _galloc(n):\n global _BRK\n tot=((n+15)&~15)+16 if n>0 else 32;nd=_BRK+tot\n if not _grow(nd):return 0\n blk=_BRK;_pq(_M,blk,tot);_BRK=nd;return blk+16\n")
        if 1 if u_salloc or u_slot else 0:
            _printf("def _salloc(n,_x=None):\n p=_SP[0];np=p+(((n+15)&~15) if n>0 else 16)\n if np>_STK_END:raise _Exception('stack overflow')\n if np>_len(_M) and not _grow(np):raise _Exception('stack overflow')\n _SP[0]=np\n if n>0:_M[p:p+n]=_bytes(n)\n return p\n")
        _printf("def _rb(p):return _Vb[0][p]\n")
        _printf("def _wb(p,v):_M[p]=v&255;return v\n")
        _printf("def _rB(p):return _M[p]\n")
        _printf("def _wB(p,v):_M[p]=v&255;return v\n")
        _printf("def _rh(p):return _Vh[p&1][p>>1]\n")
        _printf("def _wh(p,v):_VH[p&1][p>>1]=v&65535;return v\n")
        _printf("def _rH(p):return _VH[p&1][p>>1]\n")
        _printf("def _wH(p,v):_VH[p&1][p>>1]=v&65535;return v\n")
        _printf("def _ri(p):return _Vi[p&3][p>>2]\n")
        _printf("def _wi(p,v):_VI[p&3][p>>2]=v&4294967295;return v\n")
        _printf("def _rI(p):return _VI[p&3][p>>2]\n")
        _printf("def _wI(p,v):_VI[p&3][p>>2]=v&4294967295;return v\n")
        _printf("def _rq(p):return _Vq[p&7][p>>3]\n")
        _printf("def _wq(p,v):_VQ[p&7][p>>3]=v&18446744073709551615;return v\n")
        _printf("def _rQ(p):return _VQ[p&7][p>>3]\n")
        _printf("def _wQ(p,v):_VQ[p&7][p>>3]=v&18446744073709551615;return v\n")
    if u_stdout:
        _printf("stdout=1\n")
    if u_stderr:
        _printf("stderr=2\n")
    if u_getchar:
        _printf("_IN=b''\n_INLEN=0\n_IPOS=0\n")
    if u_out:
        _printf("_OUT=_bytearray()\n_LINEBUF=-1\ntry:_OUTBS=_os.fstat(_sys.stdout.fileno()).st_blksize or 8192\nexcept _Exception:_OUTBS=8192\n")
    if 1 if (1 if u_fopen or u_fgetc else 0) or u_fclose else 0:
        _printf("_FILES=[None]\n")
    if u_argv:
        _printf("def _init_argv():\n n=_len(_sys.argv);ap=_galloc((n+1)*8)\n for i,a in _enumerate(_sys.argv):bs=_os.fsencode(a)+b'\\x00';sp=_galloc(_len(bs));_M[sp:sp+_len(bs)]=bs;_wq(ap+i*8,sp)\n return n,ap\n_ARGC,_ARGV=_init_argv()\n")
    if u_str:
        _printf("def _str(b):\n p=_STRS.get(b)\n if p is not None:return p\n buf=b+b'\\x00';n=_len(buf);p=_galloc(n);_M[p:p+n]=buf;_STRS[b]=p;return p\n")
    if u_slot:
        _printf("def _slot(f,v=0,_s=None):\n p=_salloc(_FMTSZ[f]) if _s is not None else _galloc(_FMTSZ[f])\n if v:\n  if f=='b':_wb(p,v)\n  elif f=='B':_wB(p,v)\n  elif f=='h':_wh(p,v)\n  elif f=='H':_wH(p,v)\n  elif f=='i':_wi(p,v)\n  elif f=='I':_wI(p,v)\n  elif f=='q':_wq(p,v)\n  elif f=='Q':_wQ(p,v)\n  elif f=='f':_wf(p,v)\n  elif f=='d':_wF(p,v)\n return p\n")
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
        _printf("def _calloc(n,s,_ln=0):\n t=n*s;p=_alloc(t)\n if p and t>0:_M[p:p+t]=_bytes(t)\n return p\n")
    if 1 if u_free or u_realloc else 0:
        _printf("def _free(p,_ln=0):\n global _BRK\n if p==0:return\n blk=p-16;tot=_uq(_M,blk)[0];pb=_FE.get(blk)\n if pb is not None:pt=_FS[pb];_fdel(pb,pt);blk=pb;tot+=pt\n nb=blk+tot;nt=_FS.get(nb)\n if nt is not None:_fdel(nb,nt);tot+=nt\n if blk+tot==_BRK:_BRK=blk\n else:_fadd(blk,tot)\n")
    if u_realloc:
        _printf("def _realloc(p,n,_ln=0):\n global _BRK\n if p==0:return _alloc(n)\n if n<=0:_free(p);return 0\n blk=p-16;otot=_uq(_M,blk)[0];ntot=((n+15)&~15)+16\n if ntot<=otot:\n  rem=otot-ntot\n  if rem>=32:_pq(_M,blk,ntot);_pq(_M,blk+ntot,rem);_free(blk+ntot+16)\n  return p\n end=blk+otot;nt=_FS.get(end)\n if nt is not None and otot+nt>=ntot:\n  _fdel(end,nt);ctot=otot+nt;rem=ctot-ntot\n  if rem>=32:_fadd(blk+ntot,rem);ctot=ntot\n  _pq(_M,blk,ctot);return p\n if end==_BRK:\n  nd=blk+ntot\n  if _grow(nd):_BRK=nd;_pq(_M,blk,ntot);return p\n np=_alloc(n)\n if np==0:return 0\n _M[np:np+otot-16]=_M[p:p+otot-16];_free(p);return np\n")
    if u_memcpy:
        _printf("def _memcpy(d,s,n):\n if n>0:_M[d:d+n]=_M[s:s+n]\n return d\n")
    if u_memmove:
        _printf("def _memmove(d,s,n):\n if n>0:_M[d:d+n]=_bytes(_M[s:s+n])\n return d\n")
    if u_memset:
        _printf("def _memset(d,c,n):\n if n>0:_M[d:d+n]=_bytes([c&255])*n\n return d\n")
    if u_out:
        _printf("def _flush_out():\n if _OUT:\n  try:_sys.stdout.buffer.write(_OUT);_sys.stdout.buffer.flush()\n  except _BrokenPipeError:\n   del _OUT[:]\n   try:fd=_sys.stdout.fileno();dn=_os.open(_os.devnull,_os.O_WRONLY);_os.dup2(dn,fd);_os.close(dn)\n   except _Exception:pass\n   _sys.exit(141)\n  del _OUT[:]\n")
    if u_getchar:
        _printf("def _getchar():\n global _IN,_INLEN,_IPOS\n if _IPOS>=_INLEN:\n")
        if u_out:
            _printf("  if _OUT:_flush_out()\n")
        _printf("  b=_sys.stdin.buffer;_IN=b.read1(65536) if _hasattr(b,'read1') else b.read(65536);_INLEN=_len(_IN);_IPOS=0\n  if _INLEN==0:return -1\n c=_IN[_IPOS];_IPOS+=1;return c\n")
    if u_cstr:
        _printf("def _cstr(p):\n if _isinstance(p,_str_t):return p\n z=_M.find(0,p)\n return _bytes(_M[p:z if z>=0 else _len(_M)]).decode('latin1')\n")
    if u_atoi:
        _printf("def _atoi(p):\n s=_cstr(p);i=0;n=_len(s)\n while i<n and s[i] in ' \\t\\n\\r':i+=1\n sg=1\n if i<n and s[i]=='-':sg=-1;i+=1\n elif i<n and s[i]=='+':i+=1\n v=0\n while i<n and '0'<=s[i]<='9':v=v*10+_ord(s[i])-48;i+=1\n return sg*v\n")
    if u_fopen:
        _printf("def ___fopen_r(p):\n z=_M.find(0,p)\n try:f=_open(_bytes(_M[p:z if z>=0 else _len(_M)]),'rb');i=_len(_FILES);_FILES.append(f);return i\n except _OSError:return 0\n")
    if u_fgetc:
        _printf("def ___fgetc(f):b=_FILES[f].read(1);return b[0] if b else -1\n")
    if u_fclose:
        _printf("def ___fclose(f):_FILES[f].close();_FILES[f]=None\n")
    if u_putchar:
        _printf("def _putchar(c):\n b=c&255;_OUT.append(b)\n if(_LINEBUF==1 and b==10)or _len(_OUT)>=_OUTBS:_flush_out()\n return b\n")
    if u_fmt_c:
        if opt_use_libpy:
            _printf("from libpy.stdio import format_c as _crt_format_c\n")
            _printf("def _cstr_b(p): return p if _isinstance(p,_bytes) else _cstr(p).encode('latin1')\n")
            _printf("def _fmt_c(f,a): return _crt_format_c(f,a,_cstr_b)\n")
        else:
            emit_crt_stdio_fmt()
    if u_printf:
        _printf("def _printf(f,*a):\n d=_fmt_c(f,a);_OUT.extend(d)\n if(_LINEBUF==1 and 10 in d)or _len(_OUT)>=_OUTBS:_flush_out()\n return _len(d)\n")
    if u_fprintf:
        _printf("def _fprintf(s,f,*a):\n d=_fmt_c(f,a)\n if s==2:_flush_out();_sys.stderr.buffer.write(d);_sys.stderr.buffer.flush()\n else:\n  _OUT.extend(d)\n  if(_LINEBUF==1 and 10 in d)or _len(_OUT)>=_OUTBS:_flush_out()\n return _len(d)\n")
    if u_scanf:
        _printf("def _scanf(f,*a):\n global _IPOS\n if not _isinstance(f,_str_t):f=_cstr(f)\n ai=0;cnt=0;i=0;n=_len(f)\n while i<n:\n  fc=f[i]\n  if fc in ' \\t\\n\\r\\f\\v':\n   while i<n and f[i] in ' \\t\\n\\r\\f\\v':i+=1\n   while 1:\n    ch=_getchar()\n    if ch<0:break\n    if ch not in (32,9,10,13,12,11):_IPOS-=1;break\n   continue\n  if fc!='%%':\n   ch=_getchar()\n   if ch<0:return cnt if cnt>0 else -1\n   if ch!=_ord(fc):_IPOS-=1;return cnt\n   i+=1;continue\n  i+=1\n  if i>=n:break\n  if f[i]=='%%':\n   ch=_getchar()\n   if ch<0:return cnt if cnt>0 else -1\n   if ch!=37:_IPOS-=1;return cnt\n   i+=1;continue\n  sup=0\n  if i<n and f[i]=='*':sup=1;i+=1\n  ws=i\n  while i<n and '0'<=f[i]<='9':i+=1\n  mw=_int(f[ws:i]) if i>ws else 0\n  ls=i\n  while i<n and f[i] in 'hlLzjt':i+=1\n  lm=f[ls:i]\n  if i>=n:break\n  c=f[i];i+=1\n  if c=='c':\n   k=mw if mw>0 else 1;p=0 if sup else a[ai]\n   if not sup:ai+=1\n   g=0\n   while g<k:\n    ch=_getchar()\n    if ch<0:return cnt if cnt>0 else -1\n    if not sup:_wB(p+g,ch)\n    g+=1\n   if not sup:cnt+=1\n   continue\n  while 1:\n   ch=_getchar()\n   if ch<0:return cnt if cnt>0 else -1\n   if ch not in (32,9,10,13,12,11):_IPOS-=1;break\n  if c=='s':\n   p=0 if sup else a[ai]\n   if not sup:ai+=1\n   g=0\n   while mw==0 or g<mw:\n    ch=_getchar()\n    if ch<0:break\n    if ch in (32,9,10,13,12,11):_IPOS-=1;break\n    if not sup:_wB(p+g,ch)\n    g+=1\n   if g==0:return cnt\n   if not sup:_wB(p+g,0);cnt+=1\n   continue\n  if c in 'diuxXo':\n   rem=mw if mw>0 else 1000000;sg=1;ch=_getchar()\n   if ch<0:return cnt if cnt>0 else -1\n   if ch==45 and rem>0:sg=-1;rem-=1;ch=_getchar() if rem>0 else -1\n   elif ch==43 and rem>0:rem-=1;ch=_getchar() if rem>0 else -1\n   base=16 if c in 'xX' else (8 if c=='o' else (0 if c=='i' else 10));val=0;nd=0\n   if ch==48 and (base==0 or base==16):\n    nd=1;rem-=1;ch2=_getchar() if rem>0 else -1\n    if ch2 in (120,88):base=16;rem-=1;ch=_getchar() if rem>0 else -1\n    else:\n     if base==0:base=8\n     ch=ch2\n   elif base==0:base=10\n   while ch>=0 and rem>0:\n    d=ch-48 if 48<=ch<=57 else (ch-87 if 97<=ch<=102 else (ch-55 if 65<=ch<=70 else 99))\n    if d>=base:_IPOS-=1;break\n    val=val*base+d;nd+=1;rem-=1;ch=_getchar() if rem>0 else -1\n   if nd==0:return cnt\n   v=sg*val\n   if not sup:\n    p=a[ai];ai+=1\n    if lm=='hh':_wB(p,v&255) if c in 'uxXo' else _wb(p,((v&255)^128)-128)\n    elif lm=='h':_wH(p,v&65535) if c in 'uxXo' else _wh(p,((v&65535)^32768)-32768)\n    elif lm=='l' or lm=='ll' or lm=='j' or lm=='z' or lm=='t':_wQ(p,v&18446744073709551615) if c in 'uxXo' else _wq(p,((v&18446744073709551615)^9223372036854775808)-9223372036854775808)\n    else:_wI(p,v&4294967295) if c in 'uxXo' else _wi(p,((v&4294967295)^2147483648)-2147483648)\n    cnt+=1\n   continue\n  return cnt\n return cnt\n")
    if u_exit:
        _printf("def _exit(c):_flush_out();_sys.exit(_int(c))\n")
    if has_fp:
        emit_float_runtime()
    return u_out

def print_otcc_help():
    _printf("usage: otcc_py [options] [file.c | -] [-o out.py] [-- program args]\n\n")
    _printf("Input / output:\n")
    _printf("  file.c | -                Input C source file (default or '-': stdin)\n")
    _printf("  -o FILE                   Write generated Python to FILE (default: stdout)\n")
    _printf("  --run                     Compile and run immediately (pass args after '--')\n")
    _printf("  -E                        Preprocess only (not supported in single-pass otcc_py)\n")
    _printf("  --src NAME                Source filename for diagnostics when reading stdin\n\n")
    _printf("Safety / sanitizer modes (default: fast mode, memory checks OFF):\n")
    _printf("  -fsanitize=address        Enable ASan/LSan memory checks (alias: --asan)\n")
    _printf("  --asan                    Alias for -fsanitize=address\n")
    _printf("  --no-asan                 Disable memory checks (default, compatibility)\n")
    _printf("  -ftrapv                   Trap signed integer overflow and invalid shifts (alias: --trap)\n")
    _printf("  --trap                    Alias for -ftrapv\n\n")
    _printf("Optimization (default: -O0):\n")
    _printf("  -O0, -O, -O1, -O2         Optimization level (accepted; single-pass codegen)\n")
    _printf("  --no-inline               Disable static-inline expansion\n\n")
    _printf("Target & memory options:\n")
    _printf("  --float-eval=float|double Floating-point evaluation precision (default: float)\n")
    _printf("  -mlong=64                 Size of C 'long' in bits (64 only in otcc_py)\n")
    _printf("  --heap=MiB                Fixed heap cap in MiB (default: dynamic with OOM guard)\n")
    _printf("  --stack=MiB               Stack size in MiB (default: 8)\n")
    _printf("  --mem-reserve=MiB         RAM reserve in MiB before OOM (default: auto)\n\n")
    _printf("Preprocessor & diagnostics:\n")
    _printf("  -D NAME[=VAL]             Define preprocessor macro (attached or separated)\n")
    _printf("  -U NAME                   Undefine preprocessor macro\n")
    _printf("  -I DIR                    Add include search directory\n")
    _printf("  --pedantic                Strict dialect checks\n")
    _printf("  -Werror, --Werror         Treat warnings as errors\n")
    _printf("  -Wall                     Accepted for compatibility\n\n")
    _printf("Output style & modules:\n")
    _printf("  --strip                   Omit _LMAP line-number table\n")
    _printf("  --indent=N                Indentation width in spaces (default: 4)\n")
    _printf("  --compact                 Compact minified output\n")
    _printf("  --line-buffered           Flush stdout on every newline\n")
    _printf("  --standalone              Standalone executable Python (default)\n")
    _printf("  -c                        Compile module without main (alias: --mod NAME)\n")
    _printf("  --mod NAME                Compile named module without main\n")
    _printf("  --emit-rt                 Emit shared otcc_rt.py runtime\n")
    _printf("  --use-rt                  Import shared otcc_rt.py runtime\n")
    _printf("  --use-libpy               Dynamically import shared LibPy runtime\n\n")
    _printf("Info:\n")
    _printf("  -h, --help                Show this help and exit\n")
    _printf("  --version                 Show version and ABI triplet (any-cpython-any-f64)\n")

def main(argc, argv):
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_parr, loc_dim, loc_pta, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, stat_loc_uid, last_decl_stat, block_depth, sl_buf, sl_len, sl_cap, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_len, id_tok, id_mac, ch_cls, scan_hhead, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_parr, glb_dim, glb_pta, glb_file, glb_line, glb_stat, glb_written, glb_esc, gesc_name, n_gesc, gesc_cap, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, td_name, td_bt, td_ptr, td_dim, td_pta, n_td, td_cap, last_td_ptr, last_td_dim, last_td_pta, dim_len, dim_stride, dim_next, n_dim, dim_cap, iv_buf, iv_len, iv_cap, stmt_elided, fn_cap, opt_no_inline, opt_float_eval_double, has_float, has_fp, has_heap, inc_stdint, inc_inttypes, f32_lit_off, n_f32_lit, f32_lit_cap, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_pdim, inl_ppta, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_dim, sub_pta, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, sw_st, sw_has_c, sw_sp, sw_inner_loop, sw_uid, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, opt_use_libpy, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_heap_mb, opt_stack_mb, opt_mem_reserve_mb, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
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
    opt_no_asan = 1
    opt_heap_mb = 0
    opt_stack_mb = 8
    opt_mem_reserve_mb = -1
    opt_indent = 4
    opt_compact = 0
    opt_float_eval_double = 0
    has_float = 0
    inc_stdint = 0
    inc_inttypes = 0
    has_fp = 0
    has_heap = 0
    cur_fn_idx = -1
    out_len = 0
    n_cg = 0
    if 1 if (1 if (1 if argc >= 2 and _Vb[0][_Vq[argv & 7][(argv >> 3) + 1] + 0] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + 1] + 1] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + 1] + 2] == 101 else 0:
        ei = 2
        has_heap = 1
        while ei < argc:
            if 1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 1] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 2] == 110 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 1] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 2] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 3] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 4] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 5] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 6] == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 1] == 102 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 2] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 3] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 4] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 5] == 105 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 6] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 7] == 105 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 8] == 122 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 9] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 10] == 61 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 11] == 97 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 1] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 2] == 104 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 3] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 4] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 5] == 112 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 6] == 61 else 0:
                hv = 0
                hk = 7
                while 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + hk] >= 48 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + hk] <= 57 else 0:
                    hv = hv * 10 + (_Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + hk] - 48)
                    hk += 1
                if 1 if hv >= 1 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + hk] == 0 else 0:
                    opt_heap_mb = hv
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 1] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 2] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 3] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 4] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 5] == 99 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 6] == 107 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 7] == 61 else 0:
                sv = 0
                sk = 8
                while 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + sk] >= 48 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + sk] <= 57 else 0:
                    sv = sv * 10 + (_Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + sk] - 48)
                    sk += 1
                if 1 if sv >= 1 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + sk] == 0 else 0:
                    opt_stack_mb = sv
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 1] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 2] == 109 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 3] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 4] == 109 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 5] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 6] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 7] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 8] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 9] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 10] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 11] == 118 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 12] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + 13] == 61 else 0:
                rv = 0
                rk = 14
                if 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + rk] >= 48 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + rk] <= 57 else 0:
                    while 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + rk] >= 48 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + rk] <= 57 else 0:
                        rv = rv * 10 + (_Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + rk] - 48)
                        rk += 1
                    if _Vb[0][_Vq[argv & 7][(argv >> 3) + ei] + rk] == 0:
                        opt_mem_reserve_mb = rv
            ei += 1
        emit_runtime()
        return 0
    src_cap = 262144
    src = _malloc(src_cap * 4)
    pool_cap = 262144
    pool = _malloc(pool_cap * 4)
    ebuf_cap = 262144
    ebuf = _malloc(ebuf_cap * 4)
    str_cap = 16384
    str_buf = _malloc(str_cap * 4)
    loc_cap = 512
    loc_name = _malloc(loc_cap * 4)
    loc_ptr = _malloc(loc_cap * 4)
    loc_bt = _malloc(loc_cap * 4)
    loc_arr = _malloc(loc_cap * 4)
    loc_parr = _malloc(loc_cap * 4)
    loc_dim = _malloc(loc_cap * 4)
    loc_pta = _malloc(loc_cap * 4)
    loc_esc = _malloc(loc_cap * 4)
    loc_py = _malloc(loc_cap * 4)
    loc_has_rng = _malloc(loc_cap * 4)
    loc_rlo = _malloc(loc_cap * 4)
    loc_rhi = _malloc(loc_cap * 4)
    ssa_loc_cap = 128
    ssa_loc_name = _malloc(ssa_loc_cap * 4)
    n_ssa_loc = 0
    seen_loc_cap = 128
    seen_loc = _malloc(seen_loc_cap * 4)
    n_seen_loc = 0
    loc_uid = 0
    stat_loc_uid = 0
    last_decl_stat = 0
    block_depth = 0
    sl_cap = 1024
    sl_len = 0
    sl_buf = _malloc(sl_cap)
    glb_cap = 512
    glb_name = _malloc(glb_cap * 4)
    glb_hnext = _malloc(glb_cap * 4)
    glb_hhead = _malloc(4096 * 4)
    fn_hhead = _malloc(4096 * 4)
    id_hhead = _malloc(4096 * 4)
    hi = 0
    while hi < 4096:
        _Vi[glb_hhead & 3][(glb_hhead >> 2) + hi] = -1
        _Vi[fn_hhead & 3][(fn_hhead >> 2) + hi] = -1
        _Vi[id_hhead & 3][(id_hhead >> 2) + hi] = -1
        hi += 1
    id_cap = 1024
    n_id = 0
    id_hnext = _malloc(id_cap * 4)
    id_off = _malloc(id_cap * 4)
    id_len = _malloc(id_cap * 4)
    id_tok = _malloc(id_cap * 4)
    id_mac = _malloc(id_cap * 4)
    ca_cap = 512
    ca_sp = 0
    ca_e = _malloc(ca_cap * 4)
    ca_prec = _malloc(ca_cap * 4)
    ca_bt = _malloc(ca_cap * 4)
    ca_ptr = _malloc(ca_cap * 4)
    ca_c = _malloc(ca_cap * 4)
    ca_cv = _malloc(ca_cap * 4)
    ca_hr = _malloc(ca_cap * 4)
    ca_rlo = _malloc(ca_cap * 4)
    ca_rhi = _malloc(ca_cap * 4)
    ca_nn = _malloc(ca_cap * 4)
    ca_var = _malloc(ca_cap * 4)
    scan_hhead = _malloc(256 * 4)
    _L1_hi = 0
    while _L1_hi < 256:
        _Vi[scan_hhead & 3][(scan_hhead >> 2) + _L1_hi] = -1
        _L1_hi += 1
    ch_cls = _malloc(256 * 4)
    ci = 0
    while ci < 256:
        if 1 if (1 if (1 if ci == 32 or ci == 9 else 0) or ci == 10 else 0) or ci == 13 else 0:
            _Vi[ch_cls & 3][(ch_cls >> 2) + ci] = 1
        elif 1 if ci >= 48 and ci <= 57 else 0:
            _Vi[ch_cls & 3][(ch_cls >> 2) + ci] = 2
        elif 1 if (1 if (1 if ci >= 97 and ci <= 122 else 0) or (1 if ci >= 65 and ci <= 90 else 0) else 0) or ci == 95 else 0:
            _Vi[ch_cls & 3][(ch_cls >> 2) + ci] = 3
        else:
            _Vi[ch_cls & 3][(ch_cls >> 2) + ci] = 0
        ci += 1
    glb_ptr = _malloc(glb_cap * 4)
    glb_bt = _malloc(glb_cap * 4)
    glb_arr = _malloc(glb_cap * 4)
    glb_parr = _malloc(glb_cap * 4)
    glb_dim = _malloc(glb_cap * 4)
    glb_pta = _malloc(glb_cap * 4)
    glb_file = _malloc(glb_cap * 4)
    glb_line = _malloc(glb_cap * 4)
    glb_stat = _malloc(glb_cap * 4)
    glb_written = _malloc(glb_cap * 4)
    glb_esc = _malloc(glb_cap * 4)
    gesc_cap = 64
    n_gesc = 0
    gesc_name = _malloc(gesc_cap * 4)
    fn_cap = 512
    fn_name = _malloc(fn_cap * 4)
    fn_hnext = _malloc(fn_cap * 4)
    fn_ret = _malloc(fn_cap * 4)
    fn_ret_bt = _malloc(fn_cap * 4)
    fn_def = _malloc(fn_cap * 4)
    fn_file = _malloc(fn_cap * 4)
    fn_line = _malloc(fn_cap * 4)
    fn_stat = _malloc(fn_cap * 4)
    fn_called = _malloc(fn_cap * 4)
    fn_cfile = _malloc(fn_cap * 4)
    fn_cline = _malloc(fn_cap * 4)
    fn_is_inl = _malloc(fn_cap * 4)
    fn_inl_pos = _malloc(fn_cap * 4)
    fn_inl_end = _malloc(fn_cap * 4)
    fn_inl_np = _malloc(fn_cap * 4)
    fn_inl_pbase = _malloc(fn_cap * 4)
    fn_inl_busy = _malloc(fn_cap * 4)
    fn_has_rng = _malloc(fn_cap * 4)
    fn_rlo = _malloc(fn_cap * 4)
    fn_rhi = _malloc(fn_cap * 4)
    fn_is_empty = _malloc(fn_cap * 4)
    f32_lit_cap = 64
    n_f32_lit = 0
    f32_lit_off = _malloc(f32_lit_cap * 4)
    td_cap = 128
    n_td = 0
    td_name = _malloc(td_cap * 4)
    td_bt = _malloc(td_cap * 4)
    td_ptr = _malloc(td_cap * 4)
    td_dim = _malloc(td_cap * 4)
    td_pta = _malloc(td_cap * 4)
    last_td_ptr = 0
    last_td_dim = 0
    last_td_pta = 0
    dim_cap = 256
    dim_len = _malloc(dim_cap * 4)
    dim_stride = _malloc(dim_cap * 4)
    dim_next = _malloc(dim_cap * 4)
    _Vi[dim_len & 3][(dim_len >> 2) + 0] = 0
    _Vi[dim_stride & 3][(dim_stride >> 2) + 0] = 1
    _Vi[dim_next & 3][(dim_next >> 2) + 0] = 0
    n_dim = 1
    iv_cap = 256
    iv_len = 0
    iv_buf = _malloc(iv_cap * 4)
    stmt_elided = 0
    esc_cap = 128
    opt_no_inline = 0
    inl_cap = 1024
    inl_tok = _malloc(inl_cap * 4)
    inl_num = _malloc(inl_cap * 4)
    inl_id = _malloc(inl_cap * 4)
    inl_uns = _malloc(inl_cap * 4)
    inl_nstr = _malloc(inl_cap * 4)
    inl_line = _malloc(inl_cap * 4)
    inl_len = 0
    inl_pcap = 128
    inl_pname = _malloc(inl_pcap * 4)
    inl_pptr = _malloc(inl_pcap * 4)
    inl_pbt = _malloc(inl_pcap * 4)
    inl_pdim = _malloc(inl_pcap * 4)
    inl_ppta = _malloc(inl_pcap * 4)
    inl_plen = 0
    inl_sp = 0
    inl_pos_st = _malloc(16 * 4)
    inl_end_st = _malloc(16 * 4)
    inl_sbase_st = _malloc(16 * 4)
    inl_np_st = _malloc(16 * 4)
    inl_uid = 0
    sub_cap = 128
    sub_name = _malloc(sub_cap * 4)
    sub_ebuf = _malloc(sub_cap * 4)
    sub_first = _malloc(sub_cap * 4)
    sub_prec = _malloc(sub_cap * 4)
    sub_bt = _malloc(sub_cap * 4)
    sub_ptr = _malloc(sub_cap * 4)
    sub_dim = _malloc(sub_cap * 4)
    sub_pta = _malloc(sub_cap * 4)
    sub_nn = _malloc(sub_cap * 4)
    sub_c = _malloc(sub_cap * 4)
    sub_cv = _malloc(sub_cap * 4)
    sub_hr = _malloc(sub_cap * 4)
    sub_rlo = _malloc(sub_cap * 4)
    sub_rhi = _malloc(sub_cap * 4)
    sub_len = 0
    esc_name = _malloc(esc_cap * 4)
    n_esc = 0
    nn_loc_cap = 128
    nn_loc_name = _malloc(nn_loc_cap * 4)
    n_nn_loc = 0
    mac_cap = 512
    mac_name = _malloc(mac_cap * 4)
    mac_body = _malloc(mac_cap * 4)
    mac_blen = _malloc(mac_cap * 4)
    mac_def = _malloc(mac_cap * 4)
    mac_busy = _malloc(mac_cap * 4)
    n_mac = 0
    pp_active = _malloc(64 * 4)
    pp_taken = _malloc(64 * 4)
    pp_sp = 0
    cur_in_pool = 0
    cur_mac = -1
    in_is_pool = _malloc(32 * 4)
    in_pos = _malloc(32 * 4)
    in_end = _malloc(32 * 4)
    in_mac = _malloc(32 * 4)
    in_sp = 0
    ft_mode = 0
    ft_cap = 65536
    ft_tok = _malloc(ft_cap * 4)
    ft_num = _malloc(ft_cap * 4)
    ft_id = _malloc(ft_cap * 4)
    ft_uns = _malloc(ft_cap * 4)
    ft_nstr = _malloc(ft_cap * 4)
    ft_line = _malloc(ft_cap * 4)
    ft_scap = 131072
    ft_sbuf = _malloc(ft_scap * 4)
    n_ft = 0
    ft_pos = 0
    ft_slen = 0
    if_exp_buf = 0
    if_exp_len = 0
    if_exp_cap = 0
    ext_cap = 256
    ext_name = _malloc(ext_cap * 4)
    ext_mod = _malloc(ext_cap * 4)
    ext_ptr = _malloc(ext_cap * 4)
    ext_bt = _malloc(ext_cap * 4)
    n_ext = 0
    imp_mod = _malloc(64 * 4)
    n_imp = 0
    lmap_cap = 32768
    lmap_py = _malloc(lmap_cap * 4)
    lmap_c = _malloc(lmap_cap * 4)
    n_lmap = 0
    inc_dirs = _malloc(64 * 4)
    n_inc = 0
    eu_calls = _malloc(128 * 4)
    eu_mod = _malloc(128 * 4)
    eu_read = _malloc(128 * 4)
    sw_st = _malloc(64 * 4)
    sw_has_c = _malloc(64 * 4)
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
    n_files = 0
    arg_mod_idx = -1
    arg_out_idx = -1
    arg_out_off = 0
    opt_run = 0
    run_argv_idx = -1
    ai = 1
    while ai < argc:
        if 1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 1] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 0 else 0:
            run_argv_idx = ai + 1
            break
        if 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 1] == 45 else 0:
            if 1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 104 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 108 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 112 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 0 else 0:
                print_otcc_help()
                return 0
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 118 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 105 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 111 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 8] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 9] == 0 else 0:
                _printf("otcc_py 9.10 (ABI: any-cpython-any-f64)\n")
                return 0
            elif 1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 114 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 117 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 0 else 0:
                opt_run = 1
            elif 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 109 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 111 else 0:
                out_mode = 1
                if ai + 1 < argc:
                    ai += 1
                    arg_mod_idx = ai
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 109 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 109 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 8] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 9] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 10] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 11] == 118 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 12] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 13] == 61 else 0:
                _L2_rv = 0
                _L3_rk = 14
                if 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L3_rk] < 48 or _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L3_rk] > 57 else 0:
                    _fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", _Vq[argv & 7][(argv >> 3) + ai])
                    return 2
                while 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L3_rk] >= 48 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L3_rk] <= 57 else 0:
                    _L2_rv = _L2_rv * 10 + (_Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L3_rk] - 48)
                    _L3_rk += 1
                if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L3_rk] != 0:
                    _fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", _Vq[argv & 7][(argv >> 3) + ai])
                    return 2
                opt_mem_reserve_mb = _L2_rv
            elif 1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 117 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 108 else 0:
                opt_use_libpy = 1
            elif _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 117:
                out_mode = 2
            elif 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 115 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 114 else 0:
                if ai + 1 < argc:
                    ai += 1
                    arg_src_idx = ai
            elif 1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 115 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 114 else 0:
                opt_strip = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 115 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 100 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 8] == 108 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 9] == 111 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 10] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 11] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 12] == 0 else 0:
                pass
            elif 1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 116 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 112 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 0 else 0:
                opt_trap = 1
            elif _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 87:
                opt_werror = 1
            elif _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 112:
                opt_pedantic = 1
            elif _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 108:
                opt_linebuf = 1
            elif 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 99 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 111 else 0:
                opt_compact = 1
            elif 1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 97 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 110 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 111 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 97 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 110 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 111 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 105 else 0:
                opt_no_inline = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 102 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 108 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 111 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 45 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 8] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 9] == 118 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 10] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 11] == 108 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 12] == 61 else 0:
                if 1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 13] == 100 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 14] == 111 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 15] == 117 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 16] == 98 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 17] == 108 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 18] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 19] == 0 else 0:
                    opt_float_eval_double = 1
                elif 1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 13] == 102 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 14] == 108 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 15] == 111 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 16] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 17] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 18] == 0 else 0:
                    opt_float_eval_double = 0
                else:
                    _fprintf(stderr, "error: invalid --float-eval value '%s' (expected float or double)\n", _Vq[argv & 7][(argv >> 3) + ai])
                    return 2
            elif 1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 104 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 112 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 61 else 0:
                _L4_hv = 0
                _L5_hk = 7
                if 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L5_hk] < 48 or _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L5_hk] > 57 else 0:
                    _fprintf(stderr, "error: invalid --heap value '%s'\n", _Vq[argv & 7][(argv >> 3) + ai])
                    return 2
                while 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L5_hk] >= 48 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L5_hk] <= 57 else 0:
                    _L4_hv = _L4_hv * 10 + (_Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L5_hk] - 48)
                    _L5_hk += 1
                if 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L5_hk] != 0 or _L4_hv < 1 else 0:
                    _fprintf(stderr, "error: --heap must be >= 1\n")
                    return 2
                opt_heap_mb = _L4_hv
            elif 1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 115 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 99 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 107 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 61 else 0:
                _L6_sv = 0
                _L7_sk = 8
                if 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L7_sk] < 48 or _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L7_sk] > 57 else 0:
                    _fprintf(stderr, "error: invalid --stack value '%s'\n", _Vq[argv & 7][(argv >> 3) + ai])
                    return 2
                while 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L7_sk] >= 48 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L7_sk] <= 57 else 0:
                    _L6_sv = _L6_sv * 10 + (_Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L7_sk] - 48)
                    _L7_sk += 1
                if 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + _L7_sk] != 0 or _L6_sv < 1 else 0:
                    _fprintf(stderr, "error: --stack must be >= 1\n")
                    return 2
                opt_stack_mb = _L6_sv
            elif 1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 105 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 100 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 8] == 61 else 0:
                iv = 0
                k = 9
                if 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + k] < 48 or _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + k] > 57 else 0:
                    _fprintf(stderr, "error: invalid --indent value '%s'\n", _Vq[argv & 7][(argv >> 3) + ai])
                    return 2
                while 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + k] >= 48 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + k] <= 57 else 0:
                    iv = iv * 10 + (_Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + k] - 48)
                    k += 1
                if 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + k] != 0 or iv < 1 else 0:
                    _fprintf(stderr, "error: --indent must be >= 1\n")
                    return 2
                opt_indent = iv
            else:
                _fprintf(stderr, "otcc_py: error: unknown option '%s' (try --help)\n", _Vq[argv & 7][(argv >> 3) + ai])
                return 2
        elif 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 1] == 0 else 0:
            n_files += 1
            if n_files > 1:
                _fprintf(stderr, "otcc_py: error: multiple input files are not yet supported\n")
                return 1
            arg_file_idx = -1
        elif 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 0] == 45 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 1] != 0 else 0:
            opt = _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 1]
            if 1 if opt == 104 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 0 else 0:
                print_otcc_help()
                return 0
            elif 1 if opt == 99 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 0 else 0:
                out_mode = 1
            elif 1 if opt == 69 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 0 else 0:
                _fprintf(stderr, "otcc_py: error: -E (preprocess-only) is not supported in single-pass otcc_py\n")
                return 1
            elif opt == 111:
                if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 0:
                    if ai + 1 >= argc:
                        _fprintf(stderr, "otcc_py: error: missing argument after '-o' (try --help)\n")
                        return 2
                    ai += 1
                    arg_out_idx = ai
                    arg_out_off = 0
                else:
                    arg_out_idx = ai
                    arg_out_off = 2
            elif 1 if opt == 79 and (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 0 or (1 if (1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 48 or _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 49 else 0) or _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 50 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 0 else 0) else 0) else 0:
                pass
            elif 1 if (1 if (1 if (1 if opt == 87 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 108 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 108 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 0 else 0:
                pass
            elif 1 if (1 if (1 if (1 if (1 if (1 if opt == 87 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 111 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 0 else 0:
                opt_werror = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if opt == 102 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 112 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 118 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 0 else 0:
                opt_trap = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if opt == 102 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 105 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 116 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 105 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 8] == 122 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 9] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 10] == 61 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 11] == 97 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 12] == 100 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 13] == 100 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 14] == 114 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 15] == 101 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 16] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 17] == 115 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 18] == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if (1 if (1 if opt == 109 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 108 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 3] == 111 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 4] == 110 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 5] == 103 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 6] == 61 else 0:
                if 1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 54 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 8] == 52 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 9] == 0 else 0:
                    pass
                elif 1 if (1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 7] == 51 and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 8] == 50 else 0) and _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 9] == 0 else 0:
                    _fprintf(stderr, "otcc_py: error: -mlong=32 is not supported in otcc_py (LP64 only)\n")
                    return 1
                else:
                    _fprintf(stderr, "otcc_py: error: invalid -mlong value '%s' (expected 32 or 64)\n", _Vq[argv & 7][(argv >> 3) + ai])
                    return 2
            elif 1 if (1 if opt == 68 or opt == 85 else 0) or opt == 73 else 0:
                arg_i = ai
                off = 2
                if _Vb[0][_Vq[argv & 7][(argv >> 3) + ai] + 2] == 0:
                    if ai + 1 >= argc:
                        _fprintf(stderr, "error: missing argument after '-%c'\n", opt)
                        return 2
                    ai += 1
                    arg_i = ai
                    off = 0
                if opt == 73:
                    if n_inc >= 64:
                        _fprintf(stderr, "error: too many -I include directories (limit 64)\n")
                        return 1
                    ds = pool_len
                    while _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + off] != 0:
                        pool_push(_Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + ((off := off + 1) - 1)] & 255)
                    pool_push(0)
                    _Vi[inc_dirs & 3][(inc_dirs >> 2) + ((n_inc := n_inc + 1) - 1)] = ds
                elif opt == 85:
                    ns = pool_len
                    while _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + off] != 0:
                        pool_push(_Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + ((off := off + 1) - 1)])
                    pool_push(0)
                    undef_mac(ns)
                else:
                    _L8_ns = pool_len
                    nlen = 0
                    bad_name = 0
                    while 1 if _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + off] != 0 and _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + off] != 61 else 0:
                        ch = _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + off] & 255
                        if 1 if nlen == 0 and (0 if is_alpha(ch) else 1) else 0:
                            bad_name = 1
                        if 1 if (1 if nlen > 0 and (0 if is_alpha(ch) else 1) else 0) and (0 if is_digit(ch) else 1) else 0:
                            bad_name = 1
                        pool_push(ch)
                        nlen += 1
                        off += 1
                    pool_push(0)
                    if 1 if nlen == 0 or bad_name else 0:
                        _fprintf(stderr, "error: invalid -D macro name '%s'\n", _Vq[argv & 7][(argv >> 3) + arg_i])
                        return 1
                    bs = pool_len
                    bl = 0
                    if _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + off] == 61:
                        off += 1
                        while _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + off] != 0:
                            pool_push(_Vb[0][_Vq[argv & 7][(argv >> 3) + arg_i] + off] & 255)
                            bl += 1
                            off += 1
                    else:
                        pool_push(49)
                        bl = 1
                    pool_push(0)
                    def_mac_text(_L8_ns, bs, bl)
            else:
                _fprintf(stderr, "otcc_py: error: unknown option '%s' (try --help)\n", _Vq[argv & 7][(argv >> 3) + ai])
                return 2
        else:
            n_files += 1
            if n_files > 1:
                _fprintf(stderr, "otcc_py: error: multiple input files are not yet supported\n")
                return 1
            arg_file_idx = ai
        ai += 1
    if arg_mod_idx >= 0:
        self_mod = pool_len
        _L9_k = 0
        while _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_mod_idx] + _L9_k] != 0:
            pool_push(_Vb[0][_Vq[argv & 7][(argv >> 3) + arg_mod_idx] + ((_L9_k := _L9_k + 1) - 1)])
        pool_push(0)
    elif 1 if out_mode == 1 and arg_file_idx >= 0 else 0:
        self_mod = pool_len
        _L10_k = 0
        last_sl = -1
        last_dot = -1
        while _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_file_idx] + _L10_k] != 0:
            if _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_file_idx] + _L10_k] == 47:
                last_sl = _L10_k
            _L10_k += 1
        start = last_sl + 1
        j = start
        while j < _L10_k:
            if _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_file_idx] + j] == 46:
                last_dot = j
            j += 1
        end = last_dot if last_dot > start else _L10_k
        j = start
        while j < end:
            pool_push(_Vb[0][_Vq[argv & 7][(argv >> 3) + arg_file_idx] + ((j := j + 1) - 1)])
        pool_push(0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        _L11_k = 0
        while _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_src_idx] + _L11_k] != 0:
            pool_push(_Vb[0][_Vq[argv & 7][(argv >> 3) + arg_src_idx] + ((_L11_k := _L11_k + 1) - 1)])
        pool_push(0)
    elif arg_file_idx >= 0:
        _L12_k = 0
        while _Vb[0][_Vq[argv & 7][(argv >> 3) + arg_file_idx] + _L12_k] != 0:
            pool_push(_Vb[0][_Vq[argv & 7][(argv >> 3) + arg_file_idx] + ((_L12_k := _L12_k + 1) - 1)])
        pool_push(0)
    elif self_mod >= 0:
        _L13_k = self_mod
        while _Vi[pool & 3][(pool >> 2) + _L13_k] != 0:
            pool_push(_Vi[pool & 3][(pool >> 2) + ((_L13_k := _L13_k + 1) - 1)])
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
        fp = ___fopen_r(_Vq[argv & 7][(argv >> 3) + arg_file_idx])
        if fp == 0:
            _fprintf(stderr, "error: cannot open input file\n")
            return 1
        while 1:
            _L14_ch = ___fgetc(fp)
            if _L14_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            _Vi[src & 3][(src >> 2) + ((src_len := src_len + 1) - 1)] = _L14_ch
        ___fclose(fp)
    else:
        while 1:
            _L15_ch = _getchar()
            if _L15_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            _Vi[src & 3][(src >> 2) + ((src_len := src_len + 1) - 1)] = _L15_ch
    src_pos = 0
    src_line = 1
    if 1 if (1 if (1 if src_len >= 3 and _Vi[src & 3][(src >> 2) + 0] == 239 else 0) and _Vi[src & 3][(src >> 2) + 1] == 187 else 0) and _Vi[src & 3][(src >> 2) + 2] == 191 else 0:
        src_pos = 3
    if opt_run:
        if 0 if ___run_bg() else 1:
            _fprintf(stderr, "otcc_py: error: cannot create temporary file for --run\n")
            return 1
    elif arg_out_idx >= 0:
        if 0 if ___out_to(_Vq[argv & 7][(argv >> 3) + arg_out_idx] + arg_out_off) else 1:
            _fprintf(stderr, "otcc_py: error: cannot open output file '%s'\n", _Vq[argv & 7][(argv >> 3) + arg_out_idx] + arg_out_off)
            return 1
    if opt_compact:
        opt_strip = 1
        opt_no_asan = 1
        opt_trap = 0
        opt_no_asan = 1
        opt_indent = 1
        out_cap = 1048576
        out_buf = _malloc(out_cap)
        fn_out_s = _malloc(fn_cap * 4)
        fn_out_e = _malloc(fn_cap * 4)
        fn_live = _malloc(fn_cap * 4)
        cg_cap = 8192
        cg_from = _malloc(cg_cap * 4)
        cg_to = _malloc(cg_cap * 4)
        _L16_ci = 0
        while _L16_ci < fn_cap:
            _Vi[fn_out_s & 3][(fn_out_s >> 2) + _L16_ci] = -1
            _Vi[fn_out_e & 3][(fn_out_e >> 2) + _L16_ci] = -1
            _Vi[fn_live & 3][(fn_live >> 2) + _L16_ci] = 0
            _L16_ci += 1
    else:
        prescan_float_usage()
        if out_mode == 0:
            emit_runtime()
        else:
            _printf("#!/usr/bin/env python3\n")
            _printf("import sys as _sys\n")
            _printf("from otcc_rt import *\n")
            _printf("if _ASAN != %d:\n", 0 if opt_no_asan else 1)
            _printf("    raise _RuntimeError('otcc_rt.py ASan mode mismatch; rebuild otcc_rt.py with matching --asan')\n\n")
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
        if 1 if _Vi[fn_def & 3][(fn_def >> 2) + fi] == 0 and _Vi[fn_called & 3][(fn_called >> 2) + fi] else 0:
            err_str(_Vi[fn_cfile & 3][(fn_cfile >> 2) + fi])
            _fprintf(stderr, ":%d: error: undefined reference to '", _Vi[fn_cline & 3][(fn_cline >> 2) + fi])
            err_str(_Vi[fn_name & 3][(fn_name >> 2) + fi])
            _fprintf(stderr, "'\n")
            err_count += 1
        fi += 1
    if 1 if (1 if out_mode == 0 or out_mode == 2 else 0) and err_count == 0 else 0:
        has_main = 0
        fi = 0
        while fi < n_fn:
            if 1 if _Vi[fn_def & 3][(fn_def >> 2) + fi] == 1 and pool_eq_lit(_Vi[fn_name & 3][(fn_name >> 2) + fi], 109, 97, 105, 110, 0, 0, 0, 0) else 0:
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
                    if 1 if _Vi[fn_def & 3][(fn_def >> 2) + fi] == 1 and (0 if _Vi[fn_stat & 3][(fn_stat >> 2) + fi] else 1) else 0:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_Vi[fn_name & 3][(fn_name >> 2) + fi])
                        _putchar(39)
                        first_ex = 0
                    fi += 1
                gi = 0
                while gi < n_glb:
                    if 0 if _Vi[glb_stat & 3][(glb_stat >> 2) + gi] else 1:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_Vi[glb_name & 3][(glb_name >> 2) + gi])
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
                    _printf("(%d,%d)", _Vi[lmap_py & 3][(lmap_py >> 2) + li], _Vi[lmap_c & 3][(lmap_c >> 2) + li])
                    li += 1
                _printf("]\n")
            if out_mode == 1:
                _printf("_EXPORTS = _frozenset([")
                _L17_first_ex = 1
                fi = 0
                while fi < n_fn:
                    if 1 if _Vi[fn_def & 3][(fn_def >> 2) + fi] == 1 and (0 if _Vi[fn_stat & 3][(fn_stat >> 2) + fi] else 1) else 0:
                        if 0 if _L17_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_Vi[fn_name & 3][(fn_name >> 2) + fi])
                        _putchar(39)
                        _L17_first_ex = 0
                    fi += 1
                _L18_gi = 0
                while _L18_gi < n_glb:
                    if 0 if _Vi[glb_stat & 3][(glb_stat >> 2) + _L18_gi] else 1:
                        if 0 if _L17_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_Vi[glb_name & 3][(glb_name >> 2) + _L18_gi])
                        _putchar(39)
                        _L17_first_ex = 0
                    _L18_gi += 1
                _printf("])\n")
            if out_mode != 1:
                _printf("if __name__ == '__main__':\n")
                if opt_linebuf:
                    _printf("    _linebuf_on()\n")
                _printf("    _run_main(main, %d)\n", main_nparams)
    if dead_ready:
        _free(dead_to)
        dead_ready = 0
    if opt_compact:
        _free(out_buf)
        _free(fn_out_s)
        _free(fn_out_e)
        _free(fn_live)
        _free(cg_from)
        _free(cg_to)
    _free(src)
    _free(pool)
    _free(ebuf)
    _free(str_buf)
    _free(loc_name)
    _free(loc_ptr)
    _free(loc_bt)
    _free(loc_arr)
    _free(loc_parr)
    _free(loc_dim)
    _free(loc_pta)
    _free(loc_esc)
    _free(loc_py)
    _free(loc_has_rng)
    _free(loc_rlo)
    _free(loc_rhi)
    _free(ssa_loc_name)
    _free(seen_loc)
    _free(glb_name)
    _free(glb_hnext)
    _free(glb_hhead)
    _free(fn_hhead)
    _free(id_hhead)
    _free(id_hnext)
    _free(id_off)
    _free(id_len)
    _free(id_tok)
    _free(id_mac)
    _free(ch_cls)
    _free(scan_hhead)
    _free(ca_e)
    _free(ca_prec)
    _free(ca_bt)
    _free(ca_ptr)
    _free(ca_c)
    _free(ca_cv)
    _free(ca_hr)
    _free(ca_rlo)
    _free(ca_rhi)
    _free(ca_nn)
    _free(ca_var)
    _free(sl_buf)
    _free(glb_ptr)
    _free(glb_bt)
    _free(glb_arr)
    _free(glb_parr)
    _free(glb_dim)
    _free(glb_pta)
    _free(glb_file)
    _free(glb_line)
    _free(glb_stat)
    _free(glb_written)
    _free(glb_esc)
    _free(gesc_name)
    _free(sw_st)
    _free(sw_has_c)
    _free(fn_name)
    _free(fn_hnext)
    _free(fn_ret)
    _free(fn_ret_bt)
    _free(fn_def)
    _free(fn_file)
    _free(fn_line)
    _free(fn_stat)
    _free(fn_called)
    _free(fn_cfile)
    _free(fn_cline)
    _free(fn_is_inl)
    _free(fn_inl_pos)
    _free(fn_inl_end)
    _free(fn_inl_np)
    _free(fn_inl_pbase)
    _free(fn_inl_busy)
    _free(fn_has_rng)
    _free(fn_rlo)
    _free(fn_rhi)
    _free(fn_is_empty)
    _free(f32_lit_off)
    _free(td_name)
    _free(td_bt)
    _free(td_ptr)
    _free(td_dim)
    _free(td_pta)
    _free(dim_len)
    _free(dim_stride)
    _free(dim_next)
    _free(iv_buf)
    _free(inl_tok)
    _free(inl_num)
    _free(inl_id)
    _free(inl_uns)
    _free(inl_nstr)
    _free(inl_line)
    _free(inl_pname)
    _free(inl_pptr)
    _free(inl_pbt)
    _free(inl_pdim)
    _free(inl_ppta)
    _free(inl_pos_st)
    _free(inl_end_st)
    _free(inl_sbase_st)
    _free(inl_np_st)
    _free(sub_name)
    _free(sub_ebuf)
    _free(sub_first)
    _free(sub_prec)
    _free(sub_bt)
    _free(sub_ptr)
    _free(sub_dim)
    _free(sub_pta)
    _free(sub_nn)
    _free(sub_c)
    _free(sub_cv)
    _free(sub_hr)
    _free(sub_rlo)
    _free(sub_rhi)
    _free(esc_name)
    _free(nn_loc_name)
    _free(mac_name)
    _free(mac_body)
    _free(mac_blen)
    _free(mac_def)
    _free(mac_busy)
    _free(pp_active)
    _free(pp_taken)
    _free(in_is_pool)
    _free(in_pos)
    _free(in_end)
    _free(in_mac)
    _free(ft_tok)
    _free(ft_num)
    _free(ft_id)
    _free(ft_uns)
    _free(ft_nstr)
    _free(ft_line)
    _free(ft_sbuf)
    _free(ext_name)
    _free(ext_mod)
    _free(ext_ptr)
    _free(ext_bt)
    _free(imp_mod)
    _free(lmap_py)
    _free(lmap_c)
    _free(inc_dirs)
    _free(eu_calls)
    _free(eu_mod)
    _free(eu_read)
    if opt_run:
        return ___run_go(argc, argv, run_argv_idx, 1 if err_count == 0 else 0)
    if err_count > 0:
        return 1
    return 0

_LMAP = [(309,430),(310,431),(311,432),(312,433),(313,435),(314,436),(316,437),(317,438),(319,441),(320,442),(321,443),(322,444),(323,446),(324,447),(326,448),(327,449),(329,452),(331,453),(332,454),(333,455),(334,457),(336,460),(338,461),(339,462),(340,463),(341,465),(343,468),(345,469),(346,470),(347,471),(348,473),(350,477),(351,478),(353,479),(354,480),(355,481),(357,482),(359,483),(360,485),(362,488),(363,489),(365,492),(366,493),(368,494),(370,495),(372,496),(374,497),(376,498),(378,499),(380,500),(382,501),(384,502),(386,503),(388,504),(390,505),(392,506),(394,507),(396,508),(398,509),(400,510),(402,513),(403,514),(404,515),(405,516),(407,517),(409,518),(411,519),(412,521),(413,522),(415,523),(417,524),(418,526),(419,527),(421,528),(423,529),(425,530),(427,531),(428,533),(429,534),(431,535),(433,536),(435,537),(436,539),(437,540),(439,541),(441,542),(443,543),(445,544),(447,545),(448,547),(452,548),(456,549),(457,550),(459,551),(461,552),(462,554),(466,555),(470,556),(474,557),(478,558),(482,559),(486,560),(488,563),(490,564),(491,565),(492,566),(493,567),(494,568),(495,569),(496,571),(497,573),(498,574),(499,575),(500,576),(501,577),(502,578),(503,579),(504,581),(505,582),(506,583),(507,584),(508,585),(509,586),(510,587),(511,588),(513,591),(515,592),(516,593),(517,594),(518,595),(519,596),(520,598),(521,599),(522,600),(523,601),(525,602),(526,604),(527,605),(528,606),(529,607),(530,608),(531,609),(532,610),(533,612),(534,613),(535,614),(536,615),(537,616),(538,617),(539,618),(540,619),(542,622),(544,623),(545,624),(546,625),(547,627),(548,628),(550,631),(551,632),(553,635),(555,636),(556,637),(557,638),(560,639),(561,640),(563,644),(565,645),(566,646),(567,647),(570,648),(571,649),(573,653),(574,654),(575,655),(576,656),(577,657),(582,658),(587,659),(588,661),(589,663),(591,664),(593,667),(594,668),(595,669),(598,672),(599,673),(600,674),(602,675),(604,676),(607,679),(608,680),(609,681),(611,682),(613,683),(615,684),(617,685),(620,688),(622,689),(623,690),(624,691),(625,692),(626,694),(627,695),(629,697),(631,701),(632,702),(633,703),(634,704),(635,705),(637,709),(638,710),(639,711),(640,712),(643,713),(644,715),(646,716),(648,719),(649,720),(650,721),(651,722),(652,723),(654,727),(655,728),(656,729),(657,730),(658,731),(660,735),(661,736),(662,739),(664,740),(666,741),(668,742),(670,743),(672,744),(674,745),(676,746),(678,747),(680,748),(682,749),(684,750),(686,751),(688,752),(690,753),(692,754),(694,755),(696,756),(698,757),(700,758),(702,759),(704,766),(705,767),(706,768),(707,769),(709,770),(710,772),(712,775),(714,776),(715,777),(718,779),(719,780),(721,784),(723,785),(724,786),(725,787),(726,788),(727,789),(728,791),(729,792),(730,793),(732,797),(733,798),(734,799),(735,800),(736,801),(738,805),(739,806),(740,807),(742,810),(744,811),(745,812),(746,813),(747,814),(749,816),(751,820),(753,821),(754,822),(755,823),(757,826),(758,827),(759,828),(760,829),(762,830),(763,832),(765,835),(767,836),(769,837),(770,838),(771,839),(772,840),(773,841),(774,843),(775,844),(777,848),(779,849),(781,850),(782,851),(783,852),(784,853),(785,854),(786,856),(787,857),(789,861),(790,862),(792,863),(794,864),(796,865),(800,866),(802,867),(804,868),(806,869),(808,870),(810,871),(812,872),(814,873),(816,874),(818,875),(820,876),(822,877),(824,878),(826,879),(828,880),(830,881),(832,882),(834,883),(836,884),(838,885),(840,886),(842,887),(844,888),(846,889),(848,890),(850,891),(853,892),(855,895),(857,896),(859,897),(860,898),(861,899),(862,900),(863,901),(864,902),(865,904),(866,905),(867,906),(868,907),(869,908),(871,911),(873,912),(874,913),(875,914),(877,915),(878,917),(879,918),(880,919),(881,920),(882,922),(883,923),(884,924),(885,925),(886,926),(888,929),(889,930),(890,931),(891,932),(892,933),(893,934),(894,935),(895,937),(897,940),(898,941),(899,942),(900,943),(901,944),(902,945),(903,946),(904,947),(906,948),(907,950),(908,951),(909,952),(910,953),(911,954),(912,957),(913,958),(914,960),(915,961),(916,962),(917,963),(918,965),(919,966),(920,968),(921,969),(922,970),(923,971),(924,972),(925,975),(927,978),(928,979),(929,980),(930,981),(931,982),(932,983),(933,985),(935,986),(936,987),(937,989),(938,990),(939,991),(940,992),(941,993),(942,996),(944,997),(946,1000),(947,1001),(948,1002),(949,1003),(950,1004),(951,1005),(953,1009),(954,1010),(955,1011),(956,1012),(957,1013),(959,1015),(961,1019),(962,1020),(963,1021),(964,1022),(965,1023),(967,1024),(968,1026),(970,1029),(971,1030),(972,1031),(973,1032),(974,1033),(975,1034),(978,1035),(981,1036),(984,1037),(987,1038),(990,1039),(991,1040),(992,1041),(993,1042),(995,1043),(996,1044),(998,1046),(999,1048),(1000,1050),(1002,1053),(1003,1054),(1004,1055),(1005,1056),(1007,1060),(1008,1061),(1010,1062),(1012,1063),(1014,1064),(1016,1067),(1017,1068),(1019,1069),(1021,1072),(1022,1073),(1024,1074),(1026,1075),(1028,1076),(1030,1079),(1031,1080),(1033,1081),(1035,1082),(1037,1085),(1038,1086),(1040,1089),(1042,1090),(1043,1091),(1044,1092),(1046,1093),(1048,1094),(1050,1095),(1052,1096),(1054,1097),(1056,1098),(1058,1099),(1059,1100),(1060,1101),(1061,1102),(1062,1103),(1063,1104),(1064,1105),(1065,1107),(1066,1109),(1067,1110),(1068,1111),(1069,1112),(1070,1113),(1071,1115),(1072,1117),(1074,1121),(1075,1122),(1076,1123),(1077,1124),(1079,1125),(1080,1127),(1082,1130),(1083,1131),(1084,1132),(1086,1133),(1088,1136),(1090,1137),(1091,1138),(1092,1139),(1093,1140),(1094,1141),(1095,1142),(1096,1144),(1097,1145),(1098,1146),(1099,1147),(1100,1148),(1101,1149),(1102,1150),(1103,1152),(1104,1153),(1105,1154),(1106,1155),(1107,1156),(1108,1157),(1109,1158),(1110,1159),(1112,1162),(1113,1163),(1114,1164),(1115,1165),(1118,1166),(1119,1167),(1120,1168),(1121,1169),(1124,1170),(1125,1171),(1127,1174),(1128,1175),(1129,1176),(1132,1179),(1134,1180),(1137,1183),(1139,1184),(1141,1185),(1142,1186),(1143,1187),(1145,1191),(1147,1192),(1148,1193),(1149,1194),(1150,1195),(1151,1197),(1152,1198),(1154,1201),(1156,1202),(1158,1203),(1159,1204),(1160,1205),(1161,1206),(1162,1207),(1164,1211),(1166,1212),(1167,1213),(1168,1214),(1169,1215),(1170,1216),(1171,1218),(1172,1219),(1173,1220),(1174,1221),(1175,1223),(1176,1224),(1177,1225),(1178,1226),(1179,1228),(1180,1229),(1181,1230),(1182,1231),(1184,1232),(1185,1234),(1186,1235),(1188,1237),(1189,1238),(1190,1239),(1191,1241),(1192,1243),(1194,1247),(1195,1248),(1197,1249),(1198,1250),(1200,1251),(1202,1252),(1204,1257),(1206,1258),(1207,1259),(1209,1260),(1210,1261),(1211,1262),(1212,1264),(1213,1265),(1214,1266),(1215,1267),(1216,1268),(1218,1269),(1219,1270),(1220,1271),(1221,1272),(1222,1274),(1223,1275),(1224,1277),(1225,1278),(1226,1279),(1227,1280),(1228,1281),(1229,1283),(1230,1284),(1231,1285),(1232,1286),(1233,1287),(1234,1288),(1235,1290),(1237,1292),(1238,1293),(1239,1295),(1240,1296),(1241,1297),(1242,1299),(1243,1300),(1245,1301),(1246,1302),(1247,1304),(1248,1305),(1249,1306),(1250,1307),(1251,1308),(1252,1309),(1253,1310),(1254,1311),(1255,1312),(1256,1313),(1257,1315),(1258,1316),(1259,1317),(1260,1318),(1261,1320),(1263,1321),(1264,1322),(1265,1323),(1266,1324),(1267,1325),(1268,1326),(1269,1328),(1270,1329),(1271,1330),(1272,1332),(1275,1334),(1276,1335),(1277,1336),(1278,1337),(1279,1340),(1280,1341),(1281,1342),(1282,1343),(1285,1344),(1286,1345),(1287,1347),(1288,1348),(1289,1349),(1290,1351),(1291,1352),(1292,1353),(1293,1355),(1294,1356),(1295,1358),(1296,1359),(1297,1360),(1298,1361),(1299,1362),(1300,1363),(1301,1364),(1302,1365),(1303,1366),(1304,1367),(1305,1368),(1306,1370),(1307,1371),(1308,1372),(1309,1374),(1310,1375),(1311,1376),(1312,1377),(1313,1378),(1314,1379),(1315,1380),(1316,1381),(1317,1383),(1318,1385),(1319,1386),(1320,1388),(1321,1389),(1322,1390),(1323,1392),(1324,1393),(1326,1396),(1328,1397),(1329,1398),(1331,1399),(1332,1400),(1333,1401),(1334,1403),(1335,1404),(1336,1405),(1337,1406),(1338,1407),(1340,1408),(1341,1410),(1344,1411),(1347,1412),(1352,1413),(1354,1416),(1356,1417),(1357,1418),(1358,1419),(1359,1420),(1360,1421),(1362,1422),(1363,1423),(1364,1424),(1365,1425),(1366,1426),(1367,1427),(1369,1428),(1370,1429),(1371,1430),(1374,1431),(1376,1433),(1377,1434),(1378,1435),(1379,1436),(1380,1438),(1381,1439),(1382,1440),(1383,1441),(1384,1442),(1386,1444),(1387,1447),(1389,1449),(1390,1452),(1391,1453),(1393,1456),(1395,1457),(1396,1458),(1397,1459),(1398,1460),(1399,1461),(1401,1462),(1402,1463),(1403,1464),(1404,1465),(1405,1466),(1406,1467),(1408,1468),(1409,1469),(1410,1470),(1412,1472),(1413,1474),(1415,1476),(1416,1479),(1417,1480),(1419,1483),(1421,1484),(1422,1485),(1423,1486),(1424,1487),(1425,1488),(1427,1489),(1428,1490),(1429,1491),(1430,1492),(1431,1493),(1432,1494),(1434,1495),(1437,1496),(1438,1497),(1439,1498),(1440,1499),(1441,1500),(1443,1501),(1446,1502),(1448,1504),(1449,1507),(1450,1508),(1452,1511),(1454,1512),(1455,1513),(1456,1514),(1457,1515),(1458,1516),(1460,1517),(1461,1518),(1462,1519),(1463,1520),(1466,1521),(1469,1522),(1472,1523),(1476,1524),(1477,1525),(1478,1526),(1479,1527),(1480,1528),(1482,1529),(1484,1530),(1487,1531),(1489,1533),(1491,1534),(1493,1535),(1496,1536),(1497,1538),(1498,1540),(1499,1541),(1501,1544),(1503,1545),(1504,1546),(1505,1547),(1506,1548),(1507,1549),(1509,1550),(1510,1551),(1511,1552),(1512,1553),(1513,1554),(1514,1555),(1515,1556),(1516,1557),(1517,1558),(1518,1559),(1519,1560),(1520,1561),(1522,1563),(1523,1566),(1524,1567),(1526,1570),(1528,1571),(1529,1572),(1530,1573),(1531,1574),(1532,1575),(1534,1576),(1535,1577),(1536,1578),(1537,1579),(1538,1580),(1539,1581),(1540,1582),(1542,1584),(1543,1587),(1544,1588),(1546,1591),(1548,1592),(1549,1593),(1550,1594),(1551,1595),(1552,1596),(1554,1597),(1555,1598),(1556,1599),(1557,1600),(1558,1601),(1560,1603),(1561,1606),(1562,1607),(1564,1610),(1566,1611),(1567,1612),(1568,1613),(1569,1614),(1570,1615),(1572,1616),(1573,1617),(1574,1618),(1575,1619),(1576,1620),(1577,1621),(1578,1622),(1580,1624),(1581,1627),(1582,1628),(1584,1631),(1586,1632),(1587,1633),(1588,1634),(1589,1635),(1590,1636),(1592,1637),(1593,1638),(1594,1639),(1595,1640),(1596,1641),(1597,1642),(1599,1643),(1600,1644),(1601,1645),(1602,1646),(1604,1648),(1605,1651),(1606,1652),(1608,1655),(1610,1656),(1611,1657),(1612,1658),(1613,1659),(1614,1660),(1616,1661),(1617,1662),(1618,1663),(1619,1664),(1620,1665),(1621,1666),(1623,1667),(1624,1668),(1625,1669),(1626,1670),(1628,1672),(1629,1675),(1630,1676),(1632,1679),(1634,1680),(1635,1681),(1636,1682),(1638,1683),(1639,1684),(1640,1685),(1641,1686),(1642,1687),(1644,1688),(1645,1689),(1646,1690),(1647,1691),(1649,1692),(1650,1693),(1651,1694),(1652,1695),(1653,1697),(1654,1698),(1656,1699),(1657,1700),(1658,1701),(1659,1702),(1660,1703),(1661,1705),(1662,1706),(1664,1709),(1666,1710),(1667,1711),(1668,1712),(1669,1714),(1671,1717),(1673,1718),(1674,1719),(1675,1720),(1676,1721),(1677,1722),(1678,1723),(1679,1724),(1680,1725),(1681,1726),(1682,1727),(1683,1728),(1684,1729),(1685,1730),(1686,1731),(1687,1732),(1688,1733),(1689,1734),(1690,1737),(1691,1739),(1692,1740),(1693,1741),(1694,1742),(1695,1743),(1696,1744),(1698,1745),(1699,1746),(1700,1748),(1701,1749),(1702,1750),(1703,1751),(1704,1752),(1707,1753),(1708,1754),(1709,1755),(1711,1756),(1712,1757),(1713,1759),(1714,1760),(1715,1761),(1716,1762),(1717,1763),(1718,1764),(1720,1765),(1721,1766),(1722,1769),(1723,1770),(1724,1771),(1726,1772),(1727,1773),(1728,1775),(1729,1777),(1730,1778),(1731,1779),(1732,1780),(1733,1781),(1735,1782),(1736,1783),(1737,1784),(1739,1786),(1740,1787),(1743,1789),(1744,1791),(1745,1792),(1747,1796),(1749,1797),(1750,1798),(1751,1799),(1752,1800),(1753,1801),(1754,1802),(1755,1803),(1756,1804),(1757,1805),(1758,1806),(1761,1808),(1762,1809),(1765,1811),(1766,1812),(1767,1813),(1768,1814),(1770,1815),(1771,1817),(1772,1818),(1773,1819),(1776,1820),(1778,1822),(1779,1823),(1780,1825),(1781,1827),(1782,1828),(1783,1829),(1786,1830),(1788,1831),(1789,1832),(1790,1833),(1793,1834),(1794,1835),(1795,1836),(1798,1837),(1799,1838),(1800,1839),(1801,1842),(1802,1844),(1805,1845),(1806,1846),(1807,1848),(1808,1849),(1809,1850),(1810,1851),(1811,1852),(1812,1854),(1816,1855),(1820,1856),(1821,1857),(1822,1858),(1823,1859),(1824,1860),(1825,1861),(1826,1862),(1827,1863),(1828,1864),(1829,1865),(1830,1869),(1834,1870),(1835,1871),(1836,1872),(1837,1873),(1839,1878),(1840,1879),(1841,1880),(1842,1881),(1844,1882),(1845,1884),(1847,1887),(1848,1888),(1849,1889),(1850,1890),(1853,1891),(1854,1892),(1856,1895),(1858,1896),(1860,1897),(1861,1898),(1863,1899),(1865,1900),(1867,1901),(1869,1902),(1871,1903),(1873,1904),(1875,1905),(1877,1906),(1879,1907),(1881,1908),(1883,1909),(1885,1910),(1886,1911),(1887,1912),(1888,1913),(1889,1915),(1890,1916),(1891,1917),(1892,1918),(1893,1919),(1894,1920),(1895,1921),(1896,1922),(1897,1923),(1898,1924),(1899,1925),(1900,1926),(1901,1928),(1902,1929),(1903,1930),(1904,1931),(1905,1932),(1906,1933),(1907,1934),(1908,1935),(1909,1936),(1910,1937),(1911,1938),(1912,1939),(1913,1941),(1914,1942),(1915,1943),(1916,1944),(1917,1945),(1918,1946),(1919,1947),(1920,1948),(1921,1949),(1922,1950),(1923,1951),(1924,1952),(1925,1954),(1926,1955),(1927,1956),(1928,1957),(1929,1958),(1930,1959),(1931,1960),(1933,1963),(1934,1964),(1935,1965),(1939,1966),(1940,1967),(1943,1968),(1944,1969),(1945,1970),(1946,1971),(1947,1972),(1950,1973),(1951,1974),(1952,1975),(1953,1976),(1954,1977),(1956,1980),(1958,1981),(1959,1982),(1961,1983),(1962,1984),(1963,1985),(1964,1986),(1965,1987),(1966,1988),(1967,1989),(1968,1990),(1969,1991),(1970,1992),(1971,1993),(1972,1994),(1973,1995),(1974,1996),(1975,1997),(1976,1998),(1977,1999),(1978,2000),(1979,2001),(1980,2002),(1982,2006),(1984,2007),(1985,2008),(1986,2009),(1987,2010),(1988,2011),(1989,2012),(1990,2013),(1991,2014),(1992,2015),(1993,2016),(1994,2017),(1995,2018),(1996,2020),(1997,2021),(1998,2022),(1999,2023),(2000,2024),(2001,2025),(2002,2026),(2003,2027),(2004,2028),(2005,2029),(2006,2030),(2007,2032),(2008,2033),(2009,2034),(2010,2035),(2011,2036),(2012,2037),(2014,2038),(2015,2039),(2016,2040),(2017,2041),(2018,2042),(2019,2044),(2020,2045),(2021,2046),(2022,2047),(2023,2048),(2024,2049),(2025,2050),(2026,2051),(2027,2052),(2028,2053),(2031,2055),(2032,2058),(2033,2059),(2034,2060),(2035,2061),(2036,2062),(2037,2064),(2038,2065),(2040,2066),(2041,2067),(2042,2068),(2043,2069),(2044,2070),(2045,2071),(2046,2072),(2048,2074),(2049,2075),(2050,2076),(2051,2077),(2052,2078),(2053,2079),(2054,2080),(2056,2082),(2057,2083),(2058,2084),(2059,2085),(2060,2086),(2061,2087),(2062,2088),(2063,2089),(2066,2091),(2067,2092),(2070,2094),(2071,2095),(2072,2096),(2073,2097),(2075,2098),(2076,2100),(2080,2101),(2082,2102),(2083,2104),(2084,2105),(2085,2106),(2087,2107),(2088,2108),(2089,2109),(2090,2110),(2091,2111),(2092,2112),(2093,2113),(2094,2116),(2095,2118),(2096,2119),(2097,2121),(2099,2122),(2100,2123),(2101,2124),(2103,2128),(2104,2129),(2105,2130),(2106,2131),(2107,2132),(2108,2134),(2109,2135),(2110,2136),(2111,2137),(2112,2138),(2113,2139),(2114,2140),(2115,2141),(2116,2142),(2117,2143),(2118,2144),(2119,2146),(2120,2147),(2121,2148),(2123,2149),(2124,2152),(2125,2153),(2126,2154),(2127,2155),(2129,2156),(2130,2158),(2131,2159),(2132,2160),(2133,2161),(2134,2162),(2135,2164),(2136,2166),(2137,2167),(2138,2168),(2139,2169),(2140,2170),(2141,2172),(2142,2175),(2143,2176),(2144,2177),(2145,2178),(2146,2179),(2147,2180),(2149,2181),(2150,2183),(2151,2184),(2152,2185),(2153,2186),(2156,2187),(2157,2188),(2159,2189),(2160,2190),(2161,2192),(2162,2193),(2163,2195),(2164,2196),(2165,2197),(2166,2198),(2167,2199),(2169,2200),(2171,2201),(2172,2202),(2174,2203),(2175,2204),(2176,2205),(2177,2207),(2178,2208),(2179,2209),(2180,2210),(2181,2211),(2182,2212),(2183,2213),(2184,2214),(2185,2216),(2186,2217),(2187,2218),(2188,2219),(2189,2220),(2190,2221),(2192,2222),(2193,2223),(2194,2224),(2195,2226),(2196,2227),(2197,2229),(2198,2230),(2202,2231),(2205,2232),(2207,2233),(2209,2234),(2213,2235),(2215,2236),(2216,2237),(2217,2238),(2218,2239),(2222,2240),(2225,2241),(2227,2242),(2229,2243),(2230,2244),(2231,2245),(2232,2246),(2233,2247),(2234,2248),(2235,2249),(2236,2250),(2237,2252),(2238,2253),(2240,2254),(2241,2255),(2242,2256),(2243,2257),(2244,2258),(2245,2260),(2246,2264),(2248,2267),(2249,2268),(2251,2269),(2253,2270),(2255,2271),(2257,2272),(2259,2275),(2260,2276),(2262,2277),(2264,2278),(2266,2279),(2268,2280),(2270,2283),(2272,2284),(2273,2285),(2278,2286),(2279,2288),(2280,2289),(2281,2290),(2282,2291),(2283,2292),(2284,2293),(2285,2294),(2286,2295),(2287,2297),(2288,2298),(2291,2299),(2292,2300),(2293,2301),(2294,2302),(2296,2304),(2297,2305),(2298,2306),(2299,2307),(2301,2311),(2303,2312),(2304,2313),(2305,2314),(2306,2315),(2307,2316),(2308,2317),(2310,2320),(2312,2321),(2313,2322),(2316,2323),(2322,2326),(2323,2327),(2325,2328),(2327,2331),(2328,2332),(2330,2333),(2332,2336),(2333,2337),(2335,2338),(2337,2341),(2338,2342),(2339,2343),(2340,2344),(2342,2346),(2344,2350),(2345,2351),(2347,2354),(2349,2355),(2350,2356),(2351,2357),(2352,2358),(2353,2359),(2355,2361),(2356,2363),(2357,2365),(2358,2366),(2359,2367),(2360,2368),(2361,2369),(2362,2370),(2363,2371),(2364,2372),(2365,2373),(2366,2374),(2367,2375),(2368,2377),(2370,2379),(2371,2381),(2372,2383),(2373,2384),(2374,2385),(2375,2386),(2376,2387),(2378,2388),(2380,2389),(2381,2391),(2382,2392),(2383,2393),(2384,2394),(2385,2395),(2386,2396),(2387,2397),(2388,2398),(2389,2399),(2390,2401),(2391,2402),(2392,2404),(2393,2405),(2394,2406),(2395,2408),(2396,2409),(2397,2410),(2398,2412),(2399,2413),(2401,2414),(2402,2416),(2403,2417),(2404,2418),(2405,2419),(2407,2420),(2408,2422),(2410,2423),(2411,2425),(2412,2428),(2413,2431),(2414,2432),(2415,2433),(2416,2434),(2417,2435),(2418,2436),(2419,2437),(2420,2438),(2421,2439),(2423,2440),(2425,2442),(2426,2443),(2427,2444),(2428,2445),(2429,2447),(2430,2448),(2431,2449),(2432,2450),(2433,2451),(2434,2452),(2435,2455),(2436,2456),(2437,2457),(2438,2458),(2439,2459),(2440,2460),(2441,2462),(2442,2463),(2443,2464),(2444,2467),(2445,2468),(2446,2469),(2447,2470),(2448,2471),(2451,2472),(2453,2474),(2454,2475),(2455,2476),(2456,2477),(2457,2478),(2458,2480),(2459,2481),(2460,2482),(2461,2483),(2462,2484),(2463,2485),(2464,2486),(2465,2487),(2466,2488),(2467,2489),(2468,2490),(2469,2491),(2470,2492),(2471,2493),(2474,2494),(2475,2495),(2477,2496),(2478,2497),(2479,2498),(2480,2500),(2481,2501),(2482,2502),(2483,2503),(2484,2504),(2485,2505),(2486,2506),(2487,2507),(2488,2508),(2491,2509),(2492,2510),(2494,2511),(2495,2512),(2496,2513),(2498,2516),(2499,2517),(2500,2518),(2502,2519),(2503,2520),(2504,2521),(2507,2522),(2508,2523),(2509,2524),(2510,2525),(2511,2526),(2513,2527),(2514,2528),(2515,2529),(2516,2532),(2518,2533),(2519,2534),(2520,2535),(2521,2536),(2522,2537),(2523,2538),(2524,2539),(2527,2540),(2530,2541),(2531,2542),(2534,2543),(2535,2545),(2536,2546),(2537,2547),(2538,2548),(2539,2550),(2540,2551),(2541,2552),(2542,2553),(2543,2554),(2544,2555),(2546,2557),(2547,2558),(2550,2559),(2554,2560),(2557,2561),(2559,2563),(2561,2565),(2562,2566),(2563,2567),(2564,2568),(2565,2569),(2568,2570),(2569,2571),(2570,2572),(2571,2573),(2572,2574),(2574,2575),(2576,2576),(2579,2577),(2581,2579),(2583,2580),(2586,2581),(2587,2584),(2588,2585),(2589,2589),(2590,2590),(2591,2591),(2592,2592),(2593,2593),(2594,2594),(2596,2596),(2597,2597),(2598,2599),(2600,2600),(2602,2601),(2603,2602),(2604,2603),(2605,2604),(2606,2605),(2607,2609),(2608,2610),(2609,2611),(2610,2612),(2611,2613),(2612,2614),(2613,2615),(2614,2616),(2615,2617),(2616,2618),(2618,2619),(2619,2621),(2620,2622),(2621,2623),(2623,2624),(2624,2626),(2625,2627),(2627,2629),(2628,2630),(2630,2631),(2631,2633),(2632,2635),(2634,2636),(2635,2637),(2636,2638),(2637,2639),(2639,2640),(2641,2641),(2642,2643),(2643,2644),(2644,2645),(2645,2646),(2646,2647),(2647,2648),(2648,2649),(2649,2650),(2650,2652),(2651,2653),(2653,2654),(2654,2656),(2655,2657),(2656,2658),(2657,2659),(2659,2660),(2660,2662),(2662,2663),(2663,2665),(2664,2667),(2665,2668),(2666,2669),(2667,2671),(2668,2672),(2669,2673),(2670,2674),(2671,2675),(2672,2676),(2673,2677),(2675,2678),(2676,2679),(2677,2680),(2678,2682),(2679,2683),(2680,2684),(2681,2685),(2682,2686),(2683,2687),(2684,2688),(2685,2689),(2686,2690),(2687,2691),(2688,2692),(2690,2693),(2693,2695),(2694,2697),(2695,2699),(2696,2700),(2697,2701),(2698,2702),(2699,2703),(2700,2704),(2701,2705),(2702,2706),(2703,2707),(2704,2708),(2705,2709),(2706,2710),(2707,2711),(2709,2712),(2710,2713),(2711,2715),(2712,2717),(2713,2719),(2714,2720),(2715,2724),(2716,2725),(2717,2726),(2718,2727),(2719,2728),(2720,2729),(2722,2730),(2725,2731),(2726,2732),(2727,2733),(2728,2735),(2729,2736),(2730,2737),(2731,2738),(2732,2739),(2733,2740),(2734,2741),(2735,2742),(2736,2743),(2737,2744),(2740,2745),(2743,2747),(2745,2748),(2746,2749),(2747,2750),(2748,2753),(2751,2754),(2752,2755),(2753,2756),(2754,2759),(2755,2760),(2756,2761),(2757,2762),(2758,2763),(2759,2764),(2760,2765),(2761,2766),(2762,2768),(2763,2769),(2764,2770),(2765,2771),(2766,2772),(2767,2773),(2768,2774),(2769,2775),(2770,2776),(2771,2777),(2772,2778),(2773,2781),(2774,2782),(2775,2783),(2776,2787),(2777,2788),(2779,2789),(2783,2790),(2787,2791),(2791,2792),(2795,2793),(2799,2794),(2803,2795),(2804,2796),(2806,2797),(2810,2798),(2814,2799),(2818,2800),(2822,2801),(2826,2802),(2830,2803),(2834,2804),(2838,2805),(2842,2806),(2846,2807),(2850,2808),(2854,2809),(2858,2810),(2862,2812),(2863,2813),(2864,2814),(2866,2818),(2867,2819),(2868,2820),(2869,2821),(2870,2822),(2871,2823),(2872,2824),(2873,2825),(2874,2826),(2875,2828),(2877,2834),(2878,2835),(2879,2836),(2880,2837),(2882,2838),(2883,2840),(2885,2843),(2887,2844),(2888,2845),(2889,2846),(2890,2847),(2891,2848),(2892,2849),(2893,2850),(2894,2852),(2895,2853),(2896,2854),(2897,2855),(2898,2856),(2899,2857),(2901,2860),(2903,2861),(2904,2862),(2905,2863),(2906,2864),(2907,2865),(2908,2867),(2909,2868),(2910,2869),(2911,2870),(2912,2871),(2914,2874),(2915,2875),(2917,2876),(2919,2879),(2920,2880),(2921,2881),(2922,2882),(2923,2883),(2924,2884),(2925,2886),(2927,2889),(2928,2890),(2930,2891),(2932,2892),(2934,2895),(2935,2896),(2936,2897),(2938,2899),(2939,2900),(2940,2901),(2942,2905),(2943,2906),(2944,2907),(2949,2908),(2951,2910),(2956,2911),(2957,2912),(2958,2913),(2960,2917),(2962,2918),(2963,2919),(2964,2920),(2965,2922),(2967,2925),(2968,2926),(2970,2927),(2972,2928),(2974,2929),(2976,2930),(2978,2933),(2979,2934),(2981,2935),(2983,2936),(2985,2939),(2986,2940),(2988,2943),(2989,2944),(2991,2947),(2992,2948),(2994,2949),(2996,2950),(2998,2953),(2999,2954),(3001,2955),(3003,2956),(3005,2957),(3007,2958),(3009,2959),(3011,2960),(3013,2963),(3014,2964),(3016,2965),(3018,2966),(3019,2967),(3021,2968),(3023,2969),(3025,2970),(3027,2971),(3029,2974),(3030,2975),(3032,2978),(3033,2979),(3035,2982),(3036,2983),(3038,2986),(3039,2987),(3041,2990),(3042,2991),(3044,2994),(3045,2995),(3046,2996),(3047,2997),(3048,2998),(3049,3000),(3051,3003),(3052,3004),(3054,3005),(3055,3006),(3057,3007),(3059,3008),(3061,3009),(3063,3010),(3065,3011),(3067,3012),(3069,3013),(3070,3014),(3071,3015),(3072,3016),(3074,3017),(3076,3018),(3078,3019),(3079,3021),(3081,3024),(3082,3025),(3083,3026),(3084,3027),(3085,3029),(3086,3030),(3087,3031),(3089,3034),(3090,3035),(3091,3036),(3092,3037),(3093,3039),(3098,3040),(3099,3041),(3100,3042),(3102,3045),(3103,3046),(3105,3047),(3107,3048),(3109,3049),(3111,3052),(3112,3053),(3114,3054),(3116,3055),(3118,3056),(3120,3059),(3121,3060),(3123,3061),(3126,3062),(3128,3065),(3129,3066),(3131,3067),(3134,3068),(3136,3071),(3137,3072),(3138,3073),(3144,3074),(3145,3076),(3146,3077),(3151,3078),(3152,3080),(3153,3081),(3157,3082),(3158,3084),(3161,3085),(3165,3088),(3166,3089),(3167,3090),(3168,3091),(3169,3092),(3174,3093),(3175,3095),(3176,3096),(3180,3097),(3181,3100),(3185,3101),(3186,3102),(3188,3105),(3189,3106),(3190,3107),(3191,3108),(3195,3109),(3196,3110),(3197,3111),(3198,3113),(3199,3114),(3202,3115),(3203,3116),(3204,3117),(3205,3119),(3206,3120),(3208,3121),(3209,3122),(3210,3123),(3211,3125),(3212,3126),(3213,3127),(3214,3128),(3215,3129),(3217,3130),(3218,3131),(3222,3133),(3226,3134),(3228,3136),(3229,3137),(3230,3139),(3231,3140),(3233,3141),(3235,3142),(3239,3143),(3240,3145),(3241,3146),(3246,3147),(3248,3148),(3249,3149),(3253,3151),(3257,3152),(3259,3154),(3260,3155),(3261,3157),(3265,3158),(3266,3159),(3268,3162),(3269,3163),(3270,3164),(3274,3165),(3275,3166),(3277,3167),(3278,3168),(3280,3171),(3282,3172),(3283,3173),(3284,3174),(3286,3175),(3287,3177),(3288,3178),(3289,3179),(3290,3181),(3291,3182),(3292,3183),(3294,3186),(3296,3187),(3297,3188),(3298,3189),(3301,3190),(3302,3191),(3303,3192),(3305,3193),(3307,3196),(3308,3197),(3309,3198),(3310,3199),(3311,3201),(3312,3202),(3313,3203),(3317,3205),(3322,3209),(3323,3210),(3325,3213),(3326,3214),(3328,3218),(3329,3219),(3331,3220),(3333,3221),(3335,3225),(3336,3226),(3338,3227),(3340,3228),(3341,3229),(3342,3230),(3344,3231),(3345,3232),(3346,3233),(3347,3234),(3348,3235),(3349,3236),(3350,3237),(3352,3238),(3354,3239),(3355,3241),(3356,3242),(3357,3243),(3358,3244),(3359,3245),(3360,3246),(3361,3247),(3363,3248),(3365,3250),(3367,3253),(3368,3254),(3370,3255),(3372,3256),(3373,3257),(3374,3258),(3375,3259),(3376,3260),(3377,3261),(3379,3262),(3380,3264),(3382,3265),(3384,3266),(3386,3270),(3387,3271),(3389,3274),(3390,3275),(3392,3276),(3394,3279),(3395,3280),(3397,3281),(3398,3282),(3400,3283),(3402,3286),(3403,3287),(3404,3288),(3405,3289),(3407,3290),(3409,3291),(3410,3293),(3412,3294),(3414,3297),(3415,3298),(3417,3299),(3418,3300),(3419,3301),(3421,3302),(3423,3303),(3424,3305),(3426,3306),(3427,3307),(3429,3310),(3430,3311),(3432,3312),(3434,3313),(3436,3316),(3437,3317),(3439,3318),(3441,3319),(3443,3322),(3444,3323),(3446,3324),(3448,3325),(3450,3328),(3451,3329),(3453,3330),(3455,3333),(3456,3334),(3457,3335),(3459,3336),(3461,3337),(3463,3340),(3465,3341),(3466,3342),(3467,3343),(3468,3344),(3470,3346),(3471,3347),(3472,3348),(3474,3352),(3475,3353),(3476,3354),(3477,3355),(3478,3356),(3479,3357),(3480,3358),(3481,3359),(3482,3361),(3484,3365),(3485,3366),(3486,3367),(3487,3368),(3488,3369),(3489,3370),(3490,3371),(3491,3372),(3492,3374),(3494,3378),(3495,3379),(3500,3380),(3503,3381),(3505,3382),(3506,3383),(3507,3384),(3509,3386),(3510,3387),(3511,3388),(3513,3392),(3514,3393),(3517,3394),(3520,3395),(3521,3396),(3522,3397),(3523,3398),(3525,3400),(3526,3401),(3527,3402),(3529,3406),(3530,3407),(3535,3408),(3538,3409),(3540,3410),(3541,3411),(3542,3412),(3544,3414),(3545,3415),(3546,3416),(3548,3420),(3549,3421),(3552,3422),(3555,3423),(3556,3424),(3557,3425),(3558,3426),(3560,3428),(3561,3429),(3562,3430),(3564,3435),(3566,3436),(3567,3437),(3568,3438),(3569,3439),(3573,3440),(3574,3441),(3575,3442),(3581,3443),(3583,3445),(3584,3446),(3585,3447),(3586,3448),(3588,3451),(3589,3452),(3593,3453),(3594,3454),(3595,3455),(3598,3456),(3599,3457),(3600,3458),(3605,3459),(3609,3460),(3611,3462),(3612,3463),(3613,3464),(3614,3465),(3615,3466),(3616,3467),(3617,3468),(3618,3469),(3619,3470),(3621,3475),(3622,3476),(3623,3477),(3624,3478),(3625,3479),(3628,3480),(3629,3481),(3635,3483),(3640,3484),(3641,3485),(3644,3488),(3645,3489),(3648,3490),(3649,3491),(3652,3492),(3653,3493),(3661,3495),(3662,3496),(3667,3497),(3668,3498),(3670,3499),(3672,3500),(3675,3506),(3677,3507),(3678,3508),(3679,3509),(3680,3511),(3681,3512),(3682,3513),(3683,3514),(3685,3517),(3687,3518),(3689,3519),(3690,3520),(3691,3521),(3692,3522),(3694,3523),(3696,3524),(3698,3528),(3700,3529),(3701,3530),(3702,3531),(3703,3533),(3704,3534),(3707,3535),(3710,3536),(3711,3537),(3713,3538),(3714,3539),(3717,3540),(3718,3541),(3720,3542),(3723,3543),(3724,3544),(3725,3546),(3726,3547),(3728,3548),(3731,3549),(3732,3550),(3733,3552),(3734,3553),(3735,3554),(3738,3555),(3739,3556),(3741,3557),(3744,3558),(3745,3559),(3746,3561),(3747,3562),(3752,3563),(3755,3564),(3756,3565),(3757,3566),(3762,3568),(3763,3570),(3764,3571),(3765,3572),(3766,3574),(3767,3575),(3769,3576),(3770,3577),(3771,3578),(3772,3579),(3773,3580),(3774,3582),(3775,3583),(3776,3584),(3777,3585),(3782,3586),(3783,3588),(3784,3589),(3785,3590),(3786,3591),(3787,3592),(3788,3594),(3789,3595),(3791,3598),(3792,3599),(3793,3600),(3796,3601),(3797,3602),(3798,3604),(3799,3605),(3800,3606),(3801,3607),(3802,3609),(3803,3610),(3805,3611),(3806,3612),(3807,3613),(3808,3615),(3809,3616),(3810,3617),(3815,3618),(3816,3620),(3817,3621),(3819,3623),(3821,3627),(3822,3628),(3823,3629),(3824,3630),(3828,3631),(3829,3632),(3830,3633),(3834,3634),(3835,3635),(3836,3636),(3837,3638),(3838,3639),(3841,3640),(3842,3641),(3843,3642),(3844,3643),(3848,3644),(3849,3645),(3850,3647),(3851,3648),(3852,3649),(3853,3650),(3854,3651),(3855,3652),(3856,3653),(3858,3654),(3859,3655),(3864,3656),(3865,3657),(3867,3658),(3868,3659),(3869,3660),(3874,3661),(3875,3662),(3878,3663),(3883,3664),(3885,3666),(3887,3667),(3889,3669),(3890,3670),(3892,3671),(3896,3672),(3897,3673),(3899,3674),(3900,3676),(3901,3677),(3907,3678),(3908,3679),(3912,3681),(3917,3682),(3922,3683),(3923,3685),(3924,3686),(3926,3687),(3930,3688),(3931,3689),(3933,3690),(3934,3692),(3938,3693),(3939,3694),(3940,3695),(3944,3696),(3945,3697),(3947,3701),(3949,3702),(3950,3703),(3951,3704),(3952,3705),(3953,3706),(3954,3707),(3955,3708),(3956,3709),(3957,3711),(3958,3712),(3959,3713),(3960,3714),(3963,3715),(3964,3716),(3969,3717),(3974,3718),(3977,3719),(3979,3720),(3981,3721),(3982,3722),(3985,3723),(3988,3724),(3990,3725),(3995,3726),(3996,3727),(3997,3729),(3998,3730),(4000,3731),(4001,3732),(4002,3733),(4003,3734),(4007,3735),(4009,3736),(4010,3737),(4015,3738),(4020,3739),(4023,3740),(4025,3741),(4026,3742),(4027,3743),(4028,3744),(4031,3745),(4033,3746),(4036,3747),(4041,3748),(4042,3749),(4043,3751),(4044,3752),(4045,3753),(4046,3754),(4047,3755),(4050,3756),(4051,3757),(4053,3758),(4058,3759),(4063,3760),(4066,3761),(4071,3762),(4075,3763),(4076,3764),(4079,3765),(4080,3766),(4082,3767),(4087,3768),(4092,3769),(4095,3770),(4100,3771),(4104,3772),(4105,3773),(4108,3774),(4109,3775),(4111,3776),(4116,3777),(4121,3778),(4124,3779),(4129,3780),(4132,3781),(4137,3783),(4140,3784),(4141,3785),(4146,3786),(4151,3787),(4154,3788),(4159,3789),(4160,3791),(4161,3792),(4162,3793),(4164,3794),(4165,3795),(4166,3796),(4167,3797),(4168,3798),(4169,3799),(4171,3800),(4172,3801),(4173,3802),(4175,3807),(4177,3808),(4178,3809),(4179,3810),(4180,3811),(4181,3812),(4182,3813),(4183,3814),(4184,3815),(4185,3816),(4186,3817),(4187,3818),(4188,3819),(4189,3821),(4190,3822),(4191,3823),(4192,3824),(4193,3825),(4196,3826),(4197,3828),(4198,3829),(4204,3830),(4205,3832),(4206,3833),(4207,3834),(4208,3835),(4209,3836),(4212,3837),(4213,3838),(4214,3839),(4215,3840),(4216,3841),(4217,3842),(4223,3844),(4232,3845),(4234,3846),(4235,3847),(4238,3848),(4241,3849),(4243,3850),(4248,3851),(4249,3852),(4250,3855),(4251,3856),(4253,3857),(4254,3858),(4255,3859),(4256,3860),(4257,3862),(4258,3863),(4260,3864),(4262,3865),(4263,3866),(4264,3867),(4265,3868),(4277,3869),(4289,3870),(4301,3871),(4302,3872),(4303,3873),(4311,3875),(4319,3878),(4320,3879),(4321,3880),(4322,3881),(4323,3882),(4329,3884),(4338,3885),(4340,3886),(4341,3887),(4344,3888),(4346,3889),(4349,3890),(4354,3891),(4355,3892),(4356,3895),(4357,3896),(4358,3897),(4359,3898),(4360,3899),(4364,3900),(4365,3901),(4368,3902),(4372,3903),(4375,3905),(4379,3907),(4380,3908),(4381,3909),(4385,3910),(4386,3911),(4389,3912),(4393,3913),(4396,3915),(4400,3917),(4401,3918),(4402,3919),(4406,3920),(4407,3921),(4410,3922),(4414,3923),(4417,3925),(4421,3927),(4422,3928),(4428,3929),(4434,3930),(4440,3931),(4441,3932),(4442,3933),(4448,3934),(4449,3935),(4450,3936),(4451,3937),(4460,3938),(4461,3939),(4462,3940),(4466,3941),(4467,3942),(4471,3943),(4475,3944),(4478,3946),(4482,3948),(4483,3949),(4484,3950),(4493,3951),(4494,3952),(4495,3953),(4499,3954),(4500,3955),(4504,3956),(4508,3957),(4511,3959),(4515,3961),(4516,3962),(4520,3963),(4521,3964),(4526,3966),(4530,3968),(4531,3970),(4532,3971),(4533,3972),(4535,3973),(4536,3974),(4538,3977),(4539,3978),(4540,3979),(4541,3980),(4542,3981),(4543,3984),(4544,3985),(4545,3986),(4551,3988),(4560,3989),(4561,3990),(4562,3992),(4563,3993),(4564,3994),(4566,3995),(4567,3996),(4568,3997),(4569,3998),(4570,3999),(4571,4000),(4573,4001),(4574,4002),(4575,4003),(4577,4006),(4579,4007),(4580,4008),(4581,4009),(4582,4010),(4583,4011),(4584,4012),(4585,4013),(4586,4014),(4587,4015),(4588,4016),(4589,4017),(4590,4018),(4591,4019),(4592,4020),(4593,4021),(4594,4022),(4595,4023),(4596,4024),(4597,4025),(4598,4026),(4599,4027),(4600,4029),(4603,4030),(4605,4031),(4607,4032),(4609,4033),(4612,4034),(4615,4035),(4618,4036),(4623,4037),(4627,4038),(4630,4039),(4631,4040),(4632,4041),(4633,4042),(4634,4043),(4635,4044),(4636,4045),(4637,4046),(4638,4048),(4639,4050),(4641,4051),(4642,4052),(4643,4053),(4644,4054),(4645,4056),(4646,4057),(4647,4058),(4648,4059),(4649,4060),(4650,4061),(4651,4062),(4652,4063),(4653,4064),(4654,4065),(4655,4066),(4656,4067),(4657,4068),(4658,4069),(4659,4070),(4660,4071),(4661,4073),(4662,4075),(4664,4076),(4666,4077),(4668,4078),(4670,4079),(4672,4080),(4674,4081),(4676,4084),(4677,4085),(4682,4088),(4683,4089),(4688,4090),(4693,4091),(4694,4092),(4695,4093),(4699,4094),(4703,4095),(4709,4096),(4713,4099),(4714,4100),(4717,4101),(4720,4102),(4721,4103),(4722,4104),(4724,4105),(4726,4106),(4729,4107),(4731,4111),(4732,4112),(4733,4113),(4734,4114),(4736,4115),(4737,4117),(4739,4120),(4740,4121),(4741,4122),(4742,4123),(4744,4124),(4745,4126),(4747,4129),(4748,4130),(4749,4131),(4750,4132),(4752,4133),(4753,4135),(4755,4138),(4757,4139),(4759,4140),(4760,4141),(4761,4142),(4762,4144),(4764,4147),(4768,4148),(4769,4149),(4770,4150),(4771,4151),(4772,4152),(4773,4153),(4774,4154),(4775,4155),(4778,4156),(4781,4157),(4782,4158),(4783,4159),(4784,4160),(4785,4161),(4786,4162),(4787,4164),(4788,4165),(4792,4168),(4796,4169),(4797,4170),(4798,4171),(4799,4172),(4800,4173),(4801,4174),(4802,4175),(4803,4176),(4806,4177),(4809,4178),(4810,4179),(4811,4180),(4812,4181),(4813,4182),(4814,4183),(4815,4185),(4816,4186),(4820,4189),(4822,4190),(4823,4191),(4824,4192),(4825,4194),(4827,4197),(4828,4198),(4829,4199),(4833,4202),(4836,4203),(4839,4204),(4842,4205),(4844,4206),(4847,4207),(4853,4210),(4854,4211),(4855,4212),(4859,4215),(4860,4216),(4861,4217),(4865,4220),(4866,4221),(4869,4222),(4872,4223),(4873,4224),(4874,4225),(4876,4226),(4878,4227),(4881,4228),(4883,4231),(4885,4232),(4886,4233),(4887,4234),(4888,4235),(4890,4236),(4892,4237),(4894,4238),(4896,4239),(4898,4241),(4899,4242),(4900,4243),(4901,4244),(4902,4245),(4903,4246),(4904,4247),(4905,4248),(4906,4249),(4907,4250),(4908,4251),(4909,4252),(4910,4253),(4911,4254),(4912,4255),(4913,4257),(4914,4258),(4915,4259),(4916,4260),(4917,4261),(4918,4262),(4919,4263),(4920,4264),(4921,4265),(4922,4266),(4923,4267),(4924,4268),(4925,4269),(4927,4271),(4928,4272),(4929,4273),(4930,4275),(4931,4276),(4934,4279),(4935,4280),(4937,4283),(4938,4284),(4939,4285),(4940,4286),(4942,4287),(4943,4289),(4945,4292),(4946,4293),(4947,4294),(4948,4295),(4950,4296),(4951,4298),(4953,4301),(4955,4302),(4956,4303),(4957,4304),(4958,4305),(4959,4306),(4960,4307),(4961,4308),(4963,4309),(4964,4311),(4965,4312),(4966,4313),(4968,4314),(4970,4315),(4971,4317),(4972,4318),(4973,4319),(4974,4320),(4975,4321),(4978,4322),(4979,4324),(4981,4325),(4982,4326),(4983,4328),(4984,4329),(4985,4330),(4986,4331),(4987,4332),(4988,4333),(4990,4334),(4991,4335),(4992,4336),(4993,4337),(4994,4338),(4995,4339),(4996,4340),(4997,4341),(4998,4342),(4999,4343),(5000,4345),(5001,4346),(5002,4347),(5004,4348),(5005,4349),(5006,4350),(5007,4351),(5008,4352),(5009,4353),(5010,4354),(5011,4356),(5013,4359),(5014,4361),(5015,4362),(5016,4363),(5017,4366),(5021,4367),(5022,4368),(5023,4369),(5024,4371),(5026,4372),(5028,4376),(5029,4377),(5030,4378),(5031,4379),(5033,4381),(5034,4382),(5036,4383),(5038,4386),(5039,4387),(5040,4388),(5041,4389),(5042,4390),(5044,4392),(5045,4393),(5047,4394),(5048,4395),(5050,4396),(5052,4399),(5053,4400),(5054,4401),(5056,4402),(5057,4403),(5059,4404),(5061,4407),(5063,4408),(5064,4409),(5065,4410),(5066,4411),(5067,4412),(5068,4413),(5069,4414),(5070,4415),(5071,4416),(5072,4417),(5073,4418),(5074,4419),(5075,4421),(5076,4422),(5077,4423),(5078,4424),(5079,4425),(5080,4426),(5081,4428),(5082,4429),(5083,4430),(5084,4431),(5085,4432),(5086,4433),(5087,4434),(5089,4437),(5090,4438),(5091,4439),(5092,4440),(5093,4442),(5094,4443),(5096,4444),(5097,4445),(5098,4446),(5100,4448),(5101,4450),(5103,4453),(5105,4454),(5106,4455),(5107,4456),(5108,4457),(5109,4458),(5112,4459),(5113,4460),(5114,4461),(5115,4462),(5116,4463),(5117,4464),(5118,4465),(5119,4466),(5120,4467),(5121,4468),(5122,4469),(5123,4470),(5124,4471),(5125,4472),(5126,4473),(5127,4474),(5128,4475),(5129,4476),(5130,4477),(5131,4479),(5132,4480),(5133,4481),(5134,4482),(5135,4483),(5136,4485),(5137,4486),(5139,4487),(5140,4488),(5141,4489),(5142,4491),(5143,4492),(5145,4493),(5146,4494),(5147,4495),(5148,4497),(5149,4498),(5151,4499),(5152,4500),(5153,4501),(5154,4503),(5155,4504),(5156,4505),(5157,4506),(5158,4508),(5159,4509),(5160,4510),(5161,4512),(5162,4513),(5163,4514),(5164,4516),(5165,4517),(5167,4518),(5170,4519),(5171,4520),(5172,4521),(5173,4522),(5175,4523),(5176,4524),(5178,4525),(5180,4526),(5181,4529),(5182,4531),(5183,4532),(5184,4533),(5185,4534),(5186,4535),(5187,4536),(5188,4537),(5189,4538),(5190,4539),(5191,4541),(5192,4542),(5193,4545),(5194,4546),(5195,4547),(5196,4549),(5197,4550),(5198,4551),(5199,4553),(5200,4554),(5201,4555),(5202,4556),(5203,4557),(5204,4558),(5205,4559),(5206,4560),(5207,4562),(5208,4563),(5209,4564),(5210,4565),(5211,4566),(5212,4568),(5214,4571),(5215,4572),(5216,4573),(5217,4574),(5218,4575),(5219,4576),(5222,4577),(5223,4579),(5224,4580),(5225,4581),(5226,4582),(5227,4583),(5229,4585),(5231,4589),(5232,4590),(5233,4591),(5234,4593),(5235,4594),(5236,4596),(5238,4599),(5239,4600),(5240,4601),(5241,4602),(5243,4603),(5244,4605),(5246,4609),(5247,4610),(5248,4611),(5251,4612),(5253,4613),(5254,4614),(5255,4615),(5257,4616),(5259,4618),(5261,4619),(5263,4623),(5264,4624),(5266,4625),(5267,4626),(5268,4627),(5269,4630),(5271,4633),(5272,4634),(5273,4635),(5274,4636),(5276,4637),(5277,4639),(5279,4645),(5281,4646),(5282,4647),(5283,4648),(5284,4649),(5285,4650),(5286,4651),(5287,4652),(5288,4653),(5289,4654),(5290,4655),(5291,4656),(5292,4657),(5293,4658),(5294,4659),(5295,4660),(5296,4662),(5297,4663),(5298,4664),(5299,4665),(5300,4666),(5301,4667),(5302,4668),(5303,4669),(5304,4670),(5305,4671),(5306,4672),(5307,4673),(5308,4674),(5309,4675),(5310,4676),(5311,4677),(5312,4678),(5313,4680),(5314,4681),(5315,4682),(5316,4683),(5317,4684),(5318,4686),(5319,4687),(5320,4688),(5321,4689),(5322,4690),(5323,4692),(5324,4693),(5325,4694),(5326,4695),(5327,4696),(5328,4697),(5329,4698),(5330,4699),(5331,4700),(5332,4701),(5334,4702),(5336,4704),(5337,4705),(5339,4707),(5340,4708),(5341,4709),(5342,4710),(5344,4711),(5345,4712),(5347,4713),(5349,4714),(5350,4717),(5351,4719),(5352,4720),(5353,4721),(5354,4722),(5355,4723),(5356,4724),(5358,4725),(5359,4727),(5360,4728),(5361,4729),(5362,4730),(5367,4732),(5368,4735),(5369,4736),(5370,4737),(5371,4738),(5373,4739),(5374,4740),(5375,4741),(5376,4742),(5377,4743),(5378,4744),(5379,4745),(5380,4746),(5381,4747),(5382,4748),(5383,4749),(5384,4750),(5385,4751),(5386,4753),(5387,4754),(5388,4755),(5390,4756),(5392,4757),(5398,4758),(5399,4759),(5402,4761),(5405,4764),(5407,4766),(5409,4767),(5410,4768),(5412,4769),(5414,4770),(5416,4771),(5419,4772),(5422,4773),(5424,4777),(5425,4778),(5426,4779),(5427,4780),(5428,4781),(5429,4782),(5430,4783),(5431,4784),(5432,4785),(5433,4786),(5434,4787),(5435,4788),(5436,4789),(5437,4790),(5438,4792),(5439,4793),(5440,4794),(5442,4795),(5444,4796),(5450,4797),(5451,4798),(5453,4800),(5454,4802),(5455,4803),(5458,4804),(5459,4805),(5460,4806),(5461,4807),(5462,4809),(5463,4810),(5464,4811),(5465,4812),(5466,4814),(5467,4815),(5468,4816),(5469,4817),(5470,4818),(5471,4819),(5472,4820),(5473,4821),(5474,4822),(5475,4823),(5479,4824),(5480,4825),(5481,4826),(5483,4828),(5485,4829),(5487,4833),(5488,4834),(5489,4835),(5490,4837),(5491,4838),(5492,4841),(5493,4842),(5494,4843),(5495,4844),(5496,4845),(5497,4846),(5498,4848),(5499,4850),(5500,4851),(5501,4852),(5502,4853),(5503,4855),(5504,4857),(5505,4859),(5506,4860),(5509,4861),(5513,4862),(5520,4865),(5521,4866),(5522,4867),(5523,4868),(5524,4869),(5526,4870),(5527,4872),(5529,4875),(5531,4876),(5532,4877),(5533,4878),(5534,4879),(5535,4880),(5536,4881),(5537,4882),(5538,4883),(5539,4884),(5540,4885),(5541,4886),(5542,4887),(5543,4888),(5545,4890),(5546,4891),(5547,4892),(5548,4893),(5549,4895),(5550,4896),(5551,4898),(5552,4900),(5553,4901),(5554,4902),(5555,4903),(5556,4904),(5557,4905),(5558,4906),(5559,4907),(5560,4908),(5561,4909),(5562,4910),(5563,4911),(5564,4912),(5565,4913),(5566,4914),(5567,4915),(5568,4916),(5569,4917),(5570,4918),(5571,4919),(5572,4920),(5573,4921),(5574,4922),(5575,4923),(5576,4924),(5577,4925),(5578,4926),(5579,4927),(5580,4928),(5581,4929),(5586,4932),(5587,4933),(5590,4934),(5591,4935),(5592,4936),(5593,4937),(5594,4938),(5595,4939),(5596,4940),(5597,4941),(5598,4942),(5599,4943),(5600,4944),(5601,4945),(5602,4946),(5603,4947),(5604,4948),(5605,4949),(5606,4950),(5607,4951),(5608,4952),(5609,4953),(5610,4954),(5612,4957),(5613,4958),(5615,4959),(5617,4960),(5619,4961),(5621,4962),(5623,4963),(5625,4964),(5627,4965),(5628,4966),(5630,4967),(5632,4970),(5633,4971),(5634,4972),(5636,4973),(5638,4976),(5639,4977),(5640,4978),(5641,4979),(5642,4980),(5644,4982),(5645,4983),(5647,4984),(5648,4985),(5650,4986),(5652,4989),(5653,4990),(5654,4991),(5655,4992),(5656,4993),(5658,4995),(5659,4996),(5661,4997),(5663,5000),(5664,5001),(5665,5002),(5666,5003),(5667,5004),(5669,5006),(5670,5007),(5672,5008),(5674,5011),(5675,5012),(5676,5013),(5677,5014),(5678,5015),(5680,5017),(5681,5018),(5683,5019),(5685,5022),(5686,5023),(5687,5024),(5688,5025),(5690,5026),(5692,5027),(5694,5028),(5695,5030),(5696,5031),(5698,5032),(5700,5033),(5702,5034),(5703,5036),(5704,5037),(5706,5038),(5708,5039),(5709,5041),(5710,5042),(5712,5043),(5714,5044),(5716,5045),(5718,5046),(5719,5048),(5720,5049),(5722,5050),(5723,5052),(5724,5053),(5726,5054),(5728,5055),(5729,5057),(5730,5058),(5732,5059),(5733,5061),(5734,5062),(5736,5063),(5738,5064),(5740,5065),(5741,5067),(5742,5068),(5744,5069),(5746,5070),(5747,5072),(5749,5075),(5750,5076),(5752,5077),(5754,5078),(5756,5079),(5758,5080),(5760,5081),(5762,5082),(5764,5083),(5766,5084),(5768,5085),(5770,5086),(5772,5087),(5774,5088),(5776,5089),(5778,5090),(5780,5091),(5782,5092),(5784,5093),(5786,5094),(5788,5095),(5790,5096),(5792,5097),(5794,5098),(5796,5105),(5798,5106),(5799,5107),(5800,5108),(5801,5109),(5802,5110),(5803,5111),(5804,5112),(5805,5113),(5807,5115),(5808,5117),(5809,5118),(5810,5119),(5813,5120),(5814,5121),(5815,5122),(5816,5123),(5817,5124),(5819,5125),(5822,5126),(5824,5127),(5825,5128),(5826,5130),(5827,5131),(5828,5132),(5831,5133),(5832,5134),(5833,5135),(5834,5136),(5836,5137),(5837,5138),(5838,5139),(5839,5140),(5840,5141),(5841,5142),(5842,5143),(5845,5144),(5849,5145),(5850,5146),(5851,5147),(5852,5148),(5853,5149),(5854,5150),(5855,5151),(5857,5152),(5858,5153),(5859,5154),(5862,5155),(5864,5156),(5866,5157),(5867,5158),(5870,5159),(5872,5160),(5874,5162),(5875,5163),(5876,5164),(5877,5165),(5878,5166),(5879,5167),(5880,5168),(5881,5169),(5882,5170),(5883,5171),(5884,5172),(5885,5173),(5892,5174),(5893,5176),(5894,5177),(5895,5178),(5896,5179),(5897,5181),(5898,5182),(5899,5183),(5900,5184),(5901,5185),(5902,5186),(5903,5187),(5904,5188),(5905,5189),(5908,5190),(5909,5191),(5910,5192),(5915,5193),(5920,5195),(5921,5196),(5924,5197),(5925,5198),(5926,5199),(5931,5200),(5934,5201),(5935,5204),(5936,5205),(5938,5206),(5939,5207),(5940,5208),(5941,5209),(5942,5210),(5943,5211),(5944,5212),(5946,5213),(5949,5214),(5950,5215),(5951,5217),(5952,5218),(5953,5219),(5954,5220),(5955,5221),(5956,5222),(5957,5223),(5958,5224),(5959,5225),(5960,5226),(5963,5227),(5964,5228),(5965,5229),(5966,5230),(5967,5231),(5968,5232),(5969,5233),(5970,5234),(5971,5235),(5972,5236),(5973,5237),(5974,5238),(5975,5239),(5976,5240),(5977,5241),(5978,5242),(5979,5243),(5980,5244),(5985,5245),(5988,5246),(5989,5247),(5990,5249),(5991,5250),(5993,5251),(5994,5252),(5997,5253),(6000,5254),(6001,5255),(6002,5256),(6003,5257),(6004,5258),(6005,5260),(6006,5261),(6007,5262),(6008,5263),(6009,5264),(6010,5265),(6011,5266),(6012,5267),(6013,5268),(6014,5269),(6015,5270),(6016,5271),(6017,5272),(6018,5273),(6019,5276),(6020,5277),(6021,5279),(6022,5280),(6023,5281),(6025,5282),(6026,5283),(6028,5284),(6031,5285),(6033,5286),(6034,5287),(6035,5288),(6036,5289),(6037,5290),(6038,5291),(6039,5292),(6040,5293),(6041,5294),(6042,5295),(6043,5296),(6045,5297),(6046,5298),(6047,5299),(6050,5300),(6052,5301),(6054,5302),(6055,5303),(6058,5304),(6060,5305),(6062,5307),(6063,5308),(6064,5309),(6065,5310),(6066,5311),(6067,5312),(6068,5313),(6069,5314),(6070,5315),(6071,5316),(6072,5317),(6073,5318),(6082,5319),(6083,5321),(6084,5322),(6085,5323),(6086,5324),(6087,5326),(6088,5327),(6089,5328),(6090,5329),(6091,5330),(6092,5331),(6093,5332),(6094,5333),(6095,5334),(6100,5335),(6101,5336),(6102,5337),(6107,5338),(6112,5340),(6113,5341),(6116,5342),(6117,5343),(6118,5344),(6123,5345),(6126,5346),(6127,5349),(6128,5350),(6130,5351),(6131,5352),(6133,5353),(6136,5354),(6138,5355),(6139,5356),(6140,5357),(6141,5358),(6142,5359),(6143,5361),(6144,5362),(6145,5363),(6146,5366),(6147,5367),(6148,5368),(6150,5369),(6152,5370),(6154,5371),(6156,5372),(6157,5373),(6158,5374),(6159,5375),(6160,5376),(6161,5377),(6164,5378),(6165,5379),(6166,5380),(6169,5382),(6172,5383),(6175,5386),(6176,5387),(6177,5388),(6179,5389),(6182,5390),(6183,5391),(6184,5392),(6185,5393),(6186,5394),(6187,5395),(6190,5397),(6191,5398),(6194,5399),(6197,5400),(6198,5401),(6199,5403),(6202,5404),(6204,5405),(6206,5406),(6208,5407),(6209,5408),(6210,5409),(6211,5410),(6212,5414),(6213,5415),(6214,5416),(6215,5417),(6216,5418),(6217,5419),(6218,5420),(6219,5421),(6220,5422),(6221,5423),(6222,5424),(6223,5425),(6224,5426),(6225,5427),(6226,5428),(6227,5429),(6228,5430),(6229,5431),(6230,5433),(6231,5434),(6232,5435),(6233,5436),(6234,5437),(6235,5438),(6236,5439),(6237,5440),(6238,5441),(6239,5442),(6240,5443),(6241,5444),(6242,5445),(6243,5446),(6245,5447),(6247,5448),(6250,5449),(6252,5450),(6253,5451),(6254,5452),(6257,5453),(6258,5456),(6259,5457),(6260,5458),(6261,5459),(6262,5461),(6263,5462),(6264,5463),(6265,5464),(6266,5465),(6267,5466),(6268,5467),(6269,5468),(6270,5469),(6271,5470),(6272,5471),(6273,5472),(6274,5473),(6275,5474),(6276,5475),(6279,5476),(6280,5479),(6281,5480),(6282,5481),(6283,5482),(6284,5483),(6285,5484),(6286,5485),(6287,5487),(6288,5488),(6289,5489),(6290,5490),(6291,5491),(6292,5493),(6293,5494),(6294,5495),(6295,5497),(6296,5498),(6297,5499),(6298,5500),(6299,5501),(6300,5503),(6302,5505),(6303,5506),(6304,5507),(6305,5508),(6306,5509),(6307,5510),(6308,5511),(6309,5512),(6310,5513),(6311,5514),(6312,5515),(6313,5516),(6314,5517),(6316,5518),(6320,5519),(6323,5520),(6324,5521),(6325,5522),(6326,5523),(6327,5524),(6328,5527),(6329,5528),(6330,5529),(6331,5530),(6332,5531),(6333,5532),(6334,5533),(6335,5534),(6336,5535),(6337,5536),(6338,5537),(6339,5538),(6340,5539),(6341,5540),(6342,5541),(6343,5542),(6344,5543),(6345,5544),(6346,5545),(6347,5546),(6349,5547),(6350,5549),(6351,5550),(6352,5551),(6353,5552),(6354,5553),(6355,5554),(6356,5555),(6357,5556),(6358,5557),(6359,5559),(6360,5560),(6361,5561),(6362,5562),(6363,5563),(6364,5564),(6366,5565),(6368,5566),(6369,5568),(6370,5569),(6372,5570),(6374,5571),(6376,5573),(6377,5574),(6378,5575),(6379,5576),(6380,5577),(6381,5578),(6382,5579),(6383,5580),(6384,5581),(6385,5582),(6386,5583),(6387,5584),(6388,5585),(6389,5586),(6390,5587),(6391,5588),(6392,5590),(6393,5591),(6394,5592),(6395,5593),(6396,5594),(6397,5595),(6398,5596),(6399,5597),(6400,5598),(6401,5599),(6402,5600),(6403,5601),(6404,5602),(6405,5603),(6410,5604),(6411,5605),(6412,5606),(6413,5607),(6414,5608),(6415,5609),(6417,5611),(6418,5612),(6419,5613),(6420,5614),(6421,5615),(6422,5616),(6423,5617),(6424,5618),(6425,5619),(6426,5620),(6427,5621),(6428,5623),(6429,5624),(6430,5625),(6431,5626),(6432,5627),(6433,5628),(6434,5629),(6437,5630),(6438,5631),(6442,5633),(6445,5635),(6446,5636),(6447,5640),(6450,5641),(6453,5642),(6454,5643),(6455,5644),(6456,5645),(6457,5646),(6458,5647),(6459,5648),(6460,5649),(6461,5650),(6462,5651),(6463,5652),(6464,5653),(6465,5654),(6466,5655),(6469,5656),(6470,5657),(6471,5658),(6472,5659),(6473,5660),(6476,5661),(6479,5663),(6480,5664),(6481,5665),(6482,5666),(6483,5667),(6484,5668),(6485,5669),(6486,5670),(6487,5671),(6492,5672),(6493,5675),(6494,5676),(6495,5677),(6496,5678),(6497,5679),(6498,5680),(6499,5681),(6500,5682),(6505,5683),(6506,5685),(6507,5686),(6508,5687),(6509,5688),(6510,5690),(6512,5691),(6513,5692),(6514,5693),(6516,5694),(6517,5695),(6518,5696),(6519,5697),(6520,5698),(6522,5699),(6524,5700),(6525,5701),(6526,5702),(6527,5703),(6528,5704),(6529,5707),(6530,5708),(6531,5709),(6532,5710),(6533,5711),(6534,5712),(6535,5713),(6536,5714),(6539,5715),(6541,5716),(6543,5718),(6545,5719),(6546,5720),(6547,5721),(6548,5722),(6549,5723),(6550,5724),(6551,5725),(6552,5726),(6555,5728),(6556,5730),(6557,5731),(6558,5732),(6559,5733),(6562,5734),(6563,5735),(6565,5736),(6568,5738),(6569,5740),(6570,5742),(6571,5743),(6574,5744),(6575,5746),(6576,5748),(6577,5749),(6578,5750),(6579,5751),(6581,5752),(6582,5753),(6583,5754),(6584,5755),(6586,5756),(6587,5757),(6588,5758),(6591,5759),(6592,5760),(6594,5762),(6597,5764),(6598,5765),(6599,5766),(6600,5767),(6601,5771),(6602,5772),(6603,5773),(6604,5774),(6605,5775),(6606,5776),(6607,5777),(6608,5778),(6609,5779),(6610,5780),(6611,5781),(6612,5782),(6613,5783),(6614,5784),(6616,5785),(6617,5786),(6618,5787),(6619,5788),(6620,5789),(6623,5790),(6624,5791),(6627,5792),(6628,5793),(6631,5794),(6635,5795),(6639,5797),(6640,5798),(6641,5799),(6642,5800),(6643,5801),(6648,5802),(6650,5803),(6651,5804),(6653,5805),(6654,5806),(6657,5807),(6658,5808),(6659,5809),(6660,5810),(6661,5811),(6662,5812),(6667,5813),(6669,5814),(6670,5815),(6672,5816),(6675,5817),(6676,5818),(6679,5819),(6680,5820),(6681,5821),(6683,5822),(6684,5823),(6685,5824),(6687,5825),(6688,5826),(6689,5827),(6691,5828),(6694,5829),(6695,5830),(6697,5831),(6698,5832),(6701,5833),(6702,5834),(6704,5835),(6705,5836),(6707,5837),(6708,5838),(6709,5839),(6713,5840),(6714,5841),(6715,5842),(6718,5843),(6719,5844),(6723,5845),(6725,5846),(6728,5847),(6730,5849),(6732,5850),(6733,5851),(6734,5852),(6735,5853),(6738,5854),(6739,5855),(6742,5856),(6743,5858),(6744,5859),(6745,5860),(6749,5862),(6750,5863),(6751,5864),(6752,5865),(6753,5866),(6754,5867),(6756,5868),(6757,5869),(6758,5870),(6761,5871),(6763,5872),(6765,5873),(6766,5874),(6769,5875),(6771,5876),(6773,5878),(6774,5879),(6775,5880),(6776,5881),(6777,5882),(6778,5883),(6779,5884),(6780,5885),(6781,5886),(6782,5887),(6783,5888),(6784,5889),(6789,5890),(6790,5892),(6791,5893),(6792,5894),(6793,5895),(6794,5897),(6795,5898),(6796,5899),(6797,5900),(6798,5901),(6799,5902),(6800,5903),(6801,5904),(6802,5905),(6803,5906),(6804,5907),(6805,5908),(6810,5909),(6815,5911),(6816,5912),(6819,5913),(6820,5914),(6821,5915),(6826,5916),(6829,5917),(6830,5920),(6831,5921),(6833,5922),(6834,5923),(6835,5924),(6836,5925),(6837,5926),(6838,5927),(6840,5928),(6843,5929),(6844,5930),(6845,5934),(6846,5935),(6847,5936),(6848,5937),(6849,5938),(6850,5939),(6851,5940),(6852,5941),(6853,5942),(6854,5943),(6855,5944),(6856,5945),(6857,5946),(6858,5947),(6859,5948),(6860,5949),(6861,5950),(6862,5951),(6866,5952),(6867,5953),(6868,5955),(6869,5958),(6870,5959),(6871,5960),(6872,5961),(6873,5962),(6874,5963),(6875,5964),(6877,5966),(6878,5967),(6879,5968),(6881,5970),(6882,5971),(6883,5973),(6884,5974),(6885,5975),(6886,5976),(6887,5977),(6888,5978),(6889,5979),(6890,5980),(6892,5981),(6893,5982),(6894,5983),(6895,5984),(6896,5985),(6897,5986),(6898,5987),(6899,5988),(6900,5989),(6901,5990),(6902,5991),(6903,5992),(6905,5993),(6907,5994),(6909,5995),(6910,5996),(6912,5998),(6913,5999),(6914,6000),(6915,6001),(6916,6002),(6917,6003),(6921,6004),(6922,6005),(6923,6006),(6924,6009),(6925,6010),(6926,6011),(6927,6012),(6928,6014),(6929,6015),(6930,6016),(6931,6017),(6932,6018),(6936,6019),(6937,6020),(6938,6021),(6939,6022),(6941,6023),(6943,6025),(6944,6026),(6945,6027),(6947,6030),(6948,6031),(6949,6032),(6951,6033),(6952,6034),(6953,6035),(6954,6036),(6955,6037),(6956,6038),(6958,6039),(6961,6040),(6962,6041),(6963,6043),(6964,6044),(6965,6045),(6967,6046),(6968,6047),(6969,6048),(6970,6049),(6971,6050),(6972,6051),(6974,6052),(6977,6053),(6978,6054),(6979,6056),(6980,6057),(6982,6058),(6983,6059),(6984,6060),(6985,6061),(6986,6062),(6987,6063),(6989,6064),(6990,6065),(6991,6066),(6992,6070),(6993,6071),(6994,6072),(6995,6073),(6996,6074),(6997,6075),(6998,6076),(6999,6077),(7000,6078),(7002,6079),(7003,6080),(7004,6081),(7005,6082),(7006,6083),(7007,6084),(7008,6085),(7011,6086),(7013,6087),(7014,6088),(7015,6089),(7016,6090),(7017,6091),(7018,6093),(7019,6095),(7020,6100),(7021,6101),(7022,6102),(7023,6103),(7024,6104),(7025,6105),(7026,6106),(7027,6107),(7029,6109),(7030,6111),(7031,6112),(7032,6113),(7033,6114),(7034,6115),(7035,6116),(7037,6117),(7038,6118),(7040,6119),(7043,6120),(7044,6121),(7045,6122),(7046,6123),(7048,6124),(7049,6125),(7050,6126),(7053,6127),(7054,6128),(7056,6130),(7059,6132),(7060,6133),(7061,6134),(7062,6137),(7063,6138),(7064,6139),(7065,6140),(7066,6141),(7067,6142),(7069,6145),(7073,6146),(7074,6147),(7075,6148),(7076,6149),(7077,6150),(7078,6151),(7081,6152),(7085,6153),(7086,6154),(7087,6155),(7088,6156),(7090,6157),(7091,6158),(7096,6159),(7097,6160),(7098,6161),(7104,6162),(7105,6164),(7106,6165),(7107,6166),(7108,6167),(7110,6168),(7111,6170),(7112,6171),(7114,6172),(7116,6173),(7119,6174),(7121,6176),(7124,6177),(7131,6178),(7132,6179),(7133,6180),(7134,6181),(7135,6182),(7136,6183),(7138,6186),(7139,6187),(7140,6188),(7141,6189),(7142,6190),(7143,6191),(7144,6193),(7145,6194),(7146,6195),(7147,6196),(7148,6197),(7150,6198),(7151,6199),(7153,6200),(7156,6201),(7158,6202),(7159,6203),(7160,6204),(7161,6205),(7162,6206),(7163,6208),(7164,6209),(7165,6210),(7166,6211),(7167,6212),(7168,6213),(7169,6214),(7170,6215),(7171,6216),(7176,6217),(7177,6218),(7178,6219),(7184,6220),(7185,6221),(7187,6222),(7188,6223),(7189,6224),(7190,6225),(7192,6226),(7193,6227),(7195,6229),(7197,6231),(7198,6232),(7199,6233),(7200,6234),(7201,6235),(7202,6236),(7203,6237),(7205,6238),(7208,6239),(7209,6240),(7210,6241),(7211,6242),(7212,6243),(7213,6244),(7215,6245),(7216,6246),(7219,6247),(7222,6248),(7223,6249),(7224,6250),(7225,6251),(7226,6252),(7227,6254),(7228,6255),(7229,6256),(7232,6257),(7234,6259),(7235,6260),(7236,6261),(7237,6262),(7239,6263),(7240,6264),(7241,6265),(7243,6266),(7246,6267),(7247,6268),(7248,6269),(7249,6270),(7250,6271),(7251,6273),(7252,6274),(7253,6275),(7255,6276),(7256,6277),(7257,6278),(7258,6279),(7259,6280),(7264,6281),(7265,6284),(7266,6285),(7267,6286),(7269,6287),(7271,6289),(7272,6290),(7273,6291),(7274,6292),(7276,6294),(7277,6296),(7278,6297),(7279,6298),(7281,6299),(7282,6300),(7283,6301),(7285,6302),(7286,6303),(7290,6305),(7291,6307),(7292,6308),(7293,6309),(7294,6310),(7295,6311),(7297,6313),(7298,6314),(7304,6315),(7307,6316),(7310,6317),(7311,6318),(7312,6321),(7313,6322),(7315,6324),(7316,6325),(7317,6326),(7318,6329),(7319,6330),(7320,6331),(7321,6332),(7322,6333),(7323,6334),(7324,6335),(7325,6336),(7327,6337),(7328,6338),(7329,6339),(7330,6340),(7331,6341),(7332,6342),(7333,6343),(7335,6345),(7336,6347),(7337,6348),(7338,6349),(7339,6350),(7340,6351),(7341,6352),(7342,6353),(7343,6354),(7344,6355),(7345,6356),(7346,6357),(7347,6358),(7348,6359),(7349,6360),(7351,6361),(7352,6362),(7354,6364),(7355,6365),(7356,6366),(7357,6367),(7358,6368),(7359,6369),(7360,6370),(7361,6371),(7363,6372),(7364,6373),(7367,6376),(7368,6377),(7369,6378),(7370,6379),(7371,6380),(7373,6381),(7374,6382),(7377,6383),(7378,6387),(7379,6388),(7380,6389),(7381,6390),(7385,6391),(7388,6392),(7389,6393),(7390,6394),(7391,6395),(7392,6396),(7393,6398),(7394,6399),(7395,6400),(7396,6401),(7397,6402),(7398,6403),(7399,6404),(7400,6405),(7401,6406),(7402,6407),(7403,6408),(7404,6409),(7405,6410),(7406,6411),(7407,6412),(7408,6413),(7409,6417),(7410,6418),(7411,6419),(7412,6420),(7413,6421),(7414,6422),(7415,6423),(7416,6424),(7417,6425),(7418,6426),(7419,6427),(7423,6428),(7426,6430),(7427,6431),(7429,6433),(7433,6434),(7436,6435),(7437,6436),(7438,6437),(7439,6438),(7440,6439),(7441,6441),(7442,6442),(7443,6443),(7444,6444),(7445,6445),(7449,6446),(7452,6447),(7453,6449),(7454,6450),(7455,6451),(7456,6453),(7457,6454),(7458,6455),(7459,6456),(7460,6457),(7461,6458),(7462,6459),(7463,6460),(7465,6461),(7468,6462),(7469,6463),(7470,6464),(7471,6466),(7473,6467),(7474,6468),(7476,6469),(7479,6470),(7480,6471),(7487,6472),(7494,6473),(7495,6474),(7497,6475),(7502,6476),(7506,6478),(7507,6479),(7508,6480),(7509,6481),(7511,6482),(7516,6483),(7519,6485),(7520,6486),(7521,6487),(7523,6488),(7524,6489),(7525,6490),(7526,6491),(7527,6492),(7528,6493),(7529,6494),(7530,6496),(7531,6497),(7532,6498),(7533,6499),(7534,6500),(7535,6501),(7536,6503),(7537,6504),(7538,6505),(7539,6506),(7540,6507),(7541,6508),(7542,6509),(7543,6510),(7544,6511),(7545,6512),(7546,6513),(7547,6514),(7548,6515),(7550,6516),(7551,6517),(7552,6518),(7553,6519),(7554,6520),(7555,6521),(7558,6522),(7560,6523),(7561,6524),(7562,6526),(7563,6527),(7564,6528),(7565,6529),(7566,6530),(7567,6531),(7568,6532),(7569,6533),(7570,6534),(7571,6535),(7572,6536),(7573,6537),(7574,6538),(7575,6539),(7577,6540),(7578,6541),(7579,6542),(7580,6543),(7581,6544),(7582,6545),(7583,6546),(7586,6547),(7587,6548),(7588,6550),(7589,6551),(7590,6552),(7591,6553),(7592,6554),(7593,6555),(7594,6556),(7595,6557),(7596,6558),(7597,6559),(7598,6560),(7599,6561),(7600,6562),(7601,6563),(7602,6564),(7603,6565),(7604,6566),(7605,6567),(7606,6568),(7607,6569),(7609,6570),(7612,6571),(7613,6572),(7614,6574),(7615,6575),(7616,6576),(7617,6577),(7618,6578),(7619,6579),(7620,6580),(7622,6581),(7623,6582),(7624,6583),(7625,6584),(7626,6585),(7627,6586),(7629,6587),(7632,6588),(7633,6589),(7634,6591),(7635,6592),(7636,6593),(7638,6594),(7639,6595),(7640,6596),(7641,6597),(7642,6598),(7643,6599),(7645,6600),(7646,6601),(7647,6602),(7648,6604),(7649,6605),(7650,6606),(7651,6608),(7652,6609),(7653,6610),(7654,6611),(7655,6612),(7656,6614),(7657,6615),(7658,6616),(7659,6617),(7660,6618),(7661,6619),(7662,6620),(7663,6621),(7664,6624),(7665,6625),(7666,6626),(7667,6627),(7668,6628),(7669,6629),(7670,6630),(7671,6631),(7672,6632),(7673,6633),(7676,6634),(7677,6637),(7680,6639),(7681,6640),(7682,6641),(7683,6643),(7684,6644),(7685,6645),(7686,6646),(7687,6647),(7688,6648),(7689,6649),(7690,6650),(7691,6651),(7693,6653),(7694,6655),(7695,6656),(7696,6657),(7697,6658),(7698,6659),(7699,6660),(7700,6661),(7701,6662),(7702,6663),(7703,6664),(7704,6665),(7705,6666),(7706,6667),(7707,6668),(7709,6669),(7710,6670),(7711,6671),(7712,6673),(7713,6674),(7714,6675),(7715,6676),(7716,6677),(7717,6678),(7718,6679),(7719,6680),(7721,6681),(7722,6682),(7724,6683),(7725,6685),(7726,6688),(7727,6689),(7728,6690),(7729,6691),(7730,6692),(7731,6693),(7732,6694),(7733,6695),(7734,6696),(7737,6697),(7738,6698),(7739,6699),(7740,6700),(7741,6701),(7742,6702),(7743,6703),(7744,6704),(7747,6705),(7748,6706),(7749,6707),(7750,6708),(7751,6709),(7752,6710),(7753,6711),(7754,6712),(7756,6713),(7759,6714),(7760,6715),(7762,6716),(7763,6717),(7764,6718),(7765,6719),(7766,6720),(7767,6721),(7770,6722),(7771,6723),(7774,6724),(7775,6725),(7776,6726),(7778,6727),(7779,6728),(7780,6729),(7781,6730),(7782,6731),(7783,6732),(7787,6733),(7788,6734),(7789,6735),(7792,6736),(7793,6737),(7797,6738),(7800,6740),(7801,6741),(7802,6742),(7803,6743),(7804,6744),(7807,6745),(7808,6746),(7809,6748),(7810,6749),(7811,6750),(7813,6751),(7814,6752),(7815,6753),(7816,6754),(7817,6755),(7818,6756),(7820,6757),(7826,6758),(7827,6759),(7828,6761),(7832,6765),(7834,6766),(7835,6767),(7837,6768),(7838,6769),(7839,6770),(7840,6771),(7841,6773),(7842,6775),(7843,6776),(7844,6777),(7845,6778),(7846,6780),(7847,6781),(7849,6784),(7851,6785),(7852,6786),(7853,6787),(7855,6788),(7856,6789),(7857,6790),(7858,6791),(7859,6792),(7861,6793),(7864,6794),(7866,6795),(7867,6796),(7869,6797),(7870,6798),(7871,6799),(7872,6800),(7873,6801),(7874,6802),(7875,6803),(7877,6804),(7880,6805),(7882,6806),(7883,6807),(7884,6808),(7886,6809),(7888,6810),(7889,6811),(7890,6812),(7891,6813),(7893,6814),(7896,6815),(7899,6817),(7902,6818),(7904,6821),(7905,6822),(7906,6823),(7911,6824),(7913,6826),(7915,6827),(7920,6828),(7921,6831),(7922,6832),(7926,6833),(7934,6834),(7935,6835),(7936,6837),(7937,6838),(7938,6841),(7939,6842),(7941,6843),(7942,6844),(7946,6845),(7952,6847),(7953,6848),(7957,6849),(7964,6852),(7965,6853),(7969,6854),(7975,6856),(7976,6857),(7980,6858),(7986,6863),(7989,6864),(7990,6865),(7991,6866),(7993,6867),(7995,6868),(8002,6869),(8009,6870),(8011,6872),(8012,6873),(8013,6874),(8016,6875),(8017,6876),(8021,6879),(8022,6880),(8023,6881),(8024,6882),(8025,6883),(8026,6884),(8029,6888),(8030,6889),(8032,6890),(8033,6891),(8034,6892),(8037,6893),(8038,6894),(8039,6895),(8042,6897),(8045,6899),(8046,6900),(8050,6901),(8051,6902),(8054,6903),(8058,6904),(8061,6906),(8064,6907),(8065,6909),(8066,6910),(8067,6911),(8071,6912),(8072,6914),(8073,6915),(8076,6916),(8077,6917),(8079,6918),(8082,6919),(8083,6920),(8084,6921),(8085,6922),(8089,6923),(8090,6925),(8092,6927),(8093,6928),(8096,6929),(8097,6930),(8099,6931),(8102,6932),(8103,6933),(8104,6934),(8105,6936),(8106,6937),(8107,6938),(8108,6939),(8109,6940),(8110,6941),(8113,6942),(8115,6943),(8116,6944),(8118,6945),(8119,6947),(8120,6948),(8122,6949),(8123,6950),(8124,6951),(8125,6952),(8126,6953),(8128,6954),(8131,6955),(8133,6956),(8135,6959),(8137,6960),(8138,6961),(8139,6962),(8141,6963),(8142,6964),(8143,6965),(8144,6966),(8145,6967),(8147,6968),(8150,6969),(8152,6970),(8153,6971),(8154,6972),(8155,6973),(8156,6974),(8157,6975),(8159,6976),(8160,6977),(8161,6978),(8162,6979),(8165,6980),(8167,6981),(8168,6982),(8172,6983),(8173,6984),(8174,6985),(8175,6986),(8176,6987),(8177,6988),(8180,6989),(8182,6991),(8183,6992),(8184,6994),(8185,6995),(8186,6996),(8187,6997),(8188,6998),(8189,7000),(8190,7001),(8191,7002),(8192,7003),(8193,7004),(8195,7005),(8200,7006),(8201,7007),(8205,7008),(8206,7009),(8207,7010),(8208,7011),(8209,7012),(8210,7013),(8211,7014),(8212,7015),(8213,7016),(8214,7017),(8215,7018),(8217,7020),(8219,7022),(8220,7023),(8221,7024),(8222,7025),(8223,7026),(8225,7027),(8230,7028),(8231,7029),(8232,7030),(8233,7031),(8234,7032),(8235,7033),(8236,7034),(8244,7035),(8245,7036),(8246,7037),(8249,7038),(8251,7040),(8252,7041),(8255,7042),(8259,7043),(8260,7045),(8261,7046),(8262,7047),(8265,7048),(8266,7049),(8267,7050),(8268,7051),(8270,7052),(8276,7054),(8277,7055),(8278,7056),(8280,7057),(8282,7058),(8283,7059),(8284,7060),(8286,7061),(8291,7062),(8294,7064),(8299,7065),(8300,7067),(8301,7068),(8307,7069),(8315,7070),(8316,7071),(8317,7073),(8318,7074),(8319,7075),(8321,7076),(8322,7077),(8326,7078),(8332,7080),(8333,7081),(8337,7082),(8343,7084),(8346,7085),(8347,7086),(8348,7087),(8351,7088),(8352,7089),(8355,7092),(8356,7093),(8358,7094),(8359,7095),(8364,7096),(8365,7097),(8366,7098),(8369,7100),(8372,7102),(8373,7103),(8377,7104),(8378,7105),(8383,7106),(8387,7107),(8390,7109),(8395,7110),(8396,7112),(8397,7113),(8398,7114),(8401,7115),(8402,7116),(8403,7117),(8406,7118),(8408,7119),(8409,7120),(8411,7121),(8412,7124),(8413,7125),(8415,7126),(8416,7127),(8417,7128),(8418,7129),(8419,7130),(8421,7131),(8424,7132),(8426,7133),(8428,7136),(8430,7137),(8431,7138),(8432,7139),(8434,7140),(8435,7141),(8436,7142),(8437,7143),(8438,7144),(8440,7145),(8443,7146),(8445,7147),(8446,7148),(8448,7149),(8449,7150),(8450,7151),(8451,7153),(8452,7154),(8453,7155),(8455,7156),(8456,7157),(8457,7158),(8458,7160),(8459,7161),(8460,7162),(8464,7163),(8470,7165),(8473,7166),(8474,7167),(8475,7168),(8476,7169),(8480,7172),(8483,7175),(8484,7176),(8486,7177),(8487,7178),(8488,7179),(8489,7180),(8492,7181),(8493,7182),(8500,7184),(8503,7185),(8504,7186),(8513,7189),(8516,7190),(8517,7191),(8525,7193),(8526,7194),(8531,7196),(8532,7197),(8535,7198),(8536,7199),(8537,7200),(8538,7201),(8539,7202),(8543,7203),(8546,7204),(8547,7205),(8550,7208),(8551,7209),(8552,7210),(8553,7211),(8554,7212),(8555,7213),(8558,7214),(8560,7215),(8561,7216),(8563,7217),(8564,7219),(8565,7220),(8567,7221),(8568,7222),(8569,7223),(8570,7224),(8571,7225),(8573,7226),(8576,7227),(8578,7228),(8580,7231),(8582,7232),(8583,7233),(8584,7234),(8586,7235),(8587,7236),(8588,7237),(8589,7238),(8590,7239),(8592,7240),(8595,7241),(8597,7242),(8598,7243),(8600,7244),(8601,7245),(8602,7246),(8603,7247),(8604,7248),(8605,7249),(8606,7250),(8607,7251),(8608,7253),(8613,7254),(8617,7255),(8618,7256),(8619,7257),(8621,7258),(8623,7259),(8626,7260),(8627,7261),(8632,7262),(8633,7263),(8638,7264),(8646,7265),(8647,7267),(8648,7268),(8649,7269),(8651,7270),(8653,7271),(8654,7272),(8655,7273),(8656,7274),(8658,7275),(8660,7276),(8663,7277),(8664,7278),(8665,7279),(8666,7280),(8668,7281),(8669,7282),(8674,7283),(8682,7284),(8683,7286),(8684,7287),(8685,7288),(8686,7289),(8687,7290),(8688,7291),(8689,7292),(8690,7293),(8691,7296),(8692,7297),(8693,7298),(8694,7299),(8695,7300),(8697,7302),(8698,7304),(8700,7305),(8702,7306),(8705,7307),(8706,7308),(8707,7309),(8708,7310),(8709,7311),(8711,7313),(8712,7315),(8713,7316),(8714,7317),(8715,7318),(8716,7319),(8717,7320),(8718,7321),(8721,7322),(8726,7324),(8727,7325),(8729,7326),(8730,7327),(8731,7328),(8732,7329),(8733,7330),(8735,7331),(8738,7332),(8740,7333),(8743,7334),(8745,7337),(8747,7338),(8748,7339),(8749,7340),(8751,7341),(8752,7342),(8753,7343),(8754,7344),(8755,7345),(8757,7346),(8760,7347),(8762,7348),(8763,7349),(8765,7350),(8766,7351),(8767,7352),(8768,7353),(8769,7354),(8770,7355),(8771,7356),(8772,7357),(8777,7358),(8781,7359),(8782,7360),(8783,7361),(8785,7362),(8787,7363),(8788,7364),(8789,7365),(8790,7366),(8793,7367),(8794,7368),(8795,7369),(8796,7370),(8798,7371),(8799,7372),(8804,7373),(8812,7374),(8813,7376),(8814,7377),(8815,7378),(8816,7379),(8817,7380),(8818,7381),(8819,7382),(8820,7383),(8821,7386),(8822,7387),(8823,7388),(8824,7389),(8825,7390),(8827,7392),(8828,7394),(8831,7395),(8832,7396),(8833,7397),(8834,7398),(8835,7399),(8837,7401),(8838,7403),(8839,7404),(8840,7405),(8841,7406),(8842,7407),(8843,7408),(8844,7409),(8847,7410),(8852,7412),(8853,7413),(8855,7414),(8856,7415),(8857,7416),(8858,7417),(8859,7418),(8861,7419),(8864,7420),(8866,7421),(8869,7422),(8871,7425),(8873,7426),(8874,7427),(8875,7428),(8877,7429),(8878,7430),(8879,7431),(8880,7432),(8881,7433),(8883,7434),(8886,7435),(8888,7436),(8889,7437),(8891,7438),(8892,7439),(8893,7440),(8894,7441),(8895,7442),(8896,7443),(8898,7444),(8901,7445),(8903,7446),(8904,7447),(8905,7449),(8906,7450),(8907,7451),(8910,7452),(8911,7453),(8915,7455),(8916,7456),(8920,7458),(8921,7459),(8924,7460),(8925,7461),(8926,7462),(8929,7463),(8930,7464),(8931,7465),(8934,7466),(8936,7467),(8937,7468),(8942,7469),(8943,7470),(8949,7472),(8950,7473),(8951,7474),(8952,7475),(8953,7476),(8956,7477),(8957,7478),(8960,7479),(8961,7480),(8964,7481),(8965,7482),(8968,7486),(8969,7487),(8970,7488),(8971,7489),(8972,7490),(8973,7491),(8976,7492),(8978,7493),(8979,7494),(8981,7495),(8982,7497),(8983,7498),(8985,7499),(8986,7500),(8987,7501),(8988,7502),(8989,7503),(8991,7504),(8994,7505),(8996,7506),(8998,7509),(9000,7510),(9001,7511),(9002,7512),(9004,7513),(9005,7514),(9006,7515),(9007,7516),(9008,7517),(9010,7518),(9013,7519),(9015,7520),(9016,7521),(9018,7522),(9019,7523),(9020,7524),(9021,7525),(9022,7526),(9023,7527),(9026,7528),(9028,7529),(9029,7530),(9030,7531),(9033,7532),(9034,7533),(9038,7535),(9039,7536),(9043,7538),(9044,7539),(9047,7540),(9048,7541),(9049,7542),(9052,7543),(9053,7544),(9054,7545),(9055,7546),(9056,7547),(9059,7548),(9060,7549),(9061,7550),(9062,7551),(9065,7552),(9066,7553),(9069,7556),(9070,7557),(9071,7558),(9072,7559),(9073,7560),(9074,7561),(9077,7562),(9079,7563),(9080,7564),(9082,7565),(9083,7567),(9084,7568),(9086,7569),(9087,7570),(9088,7571),(9089,7572),(9090,7573),(9092,7574),(9095,7575),(9097,7576),(9099,7579),(9101,7580),(9102,7581),(9103,7582),(9105,7583),(9106,7584),(9107,7585),(9108,7586),(9109,7587),(9111,7588),(9114,7589),(9116,7590),(9117,7591),(9119,7592),(9120,7593),(9121,7594),(9122,7595),(9123,7596),(9124,7597),(9127,7598),(9129,7599),(9130,7600),(9131,7601),(9134,7602),(9135,7603),(9139,7605),(9140,7606),(9144,7608),(9145,7609),(9148,7610),(9149,7611),(9150,7612),(9153,7613),(9154,7614),(9155,7615),(9156,7616),(9157,7617),(9160,7618),(9161,7619),(9162,7620),(9163,7621),(9166,7622),(9167,7623),(9170,7626),(9171,7627),(9172,7628),(9173,7629),(9174,7630),(9175,7631),(9178,7632),(9180,7633),(9181,7634),(9183,7635),(9184,7637),(9185,7638),(9187,7639),(9188,7640),(9189,7641),(9190,7642),(9191,7643),(9193,7644),(9196,7645),(9198,7646),(9200,7649),(9202,7650),(9203,7651),(9204,7652),(9206,7653),(9207,7654),(9208,7655),(9209,7656),(9210,7657),(9212,7658),(9215,7659),(9217,7660),(9218,7661),(9220,7662),(9225,7663),(9226,7664),(9227,7665),(9228,7666),(9229,7667),(9230,7668),(9231,7669),(9232,7670),(9233,7671),(9234,7672),(9235,7673),(9236,7674),(9237,7675),(9238,7676),(9239,7677),(9240,7678),(9241,7679),(9242,7680),(9243,7681),(9246,7682),(9251,7683),(9252,7685),(9253,7686),(9255,7687),(9256,7688),(9257,7689),(9258,7690),(9259,7691),(9261,7692),(9264,7693),(9266,7694),(9268,7697),(9270,7698),(9271,7699),(9272,7700),(9274,7701),(9275,7702),(9276,7703),(9277,7704),(9278,7705),(9280,7706),(9283,7707),(9285,7708),(9286,7709),(9288,7710),(9293,7711),(9294,7712),(9295,7713),(9296,7714),(9297,7715),(9298,7716),(9299,7717),(9300,7718),(9301,7719),(9302,7720),(9303,7721),(9304,7722),(9305,7723),(9306,7724),(9307,7725),(9308,7726),(9309,7727),(9310,7728),(9311,7729),(9314,7730),(9319,7731),(9320,7733),(9321,7734),(9323,7735),(9324,7736),(9325,7737),(9326,7738),(9327,7739),(9329,7740),(9332,7741),(9334,7742),(9336,7745),(9338,7746),(9339,7747),(9340,7748),(9342,7749),(9343,7750),(9344,7751),(9345,7752),(9346,7753),(9348,7754),(9351,7755),(9353,7756),(9354,7757),(9359,7758),(9360,7759),(9361,7760),(9362,7761),(9363,7762),(9364,7763),(9366,7764),(9367,7765),(9368,7766),(9369,7767),(9372,7768),(9373,7769),(9374,7770),(9375,7771),(9376,7772),(9377,7773),(9379,7774),(9380,7775),(9381,7776),(9382,7777),(9385,7778),(9386,7779),(9389,7781),(9390,7782),(9391,7783),(9392,7784),(9394,7785),(9396,7787),(9397,7788),(9400,7789),(9401,7790),(9402,7791),(9403,7792),(9404,7793),(9407,7794),(9408,7795),(9409,7796),(9410,7797),(9412,7798),(9413,7799),(9414,7800),(9415,7801),(9417,7802),(9418,7803),(9419,7804),(9420,7805),(9421,7806),(9422,7807),(9424,7809),(9427,7811),(9428,7812),(9429,7813),(9430,7814),(9431,7816),(9432,7817),(9434,7818),(9435,7819),(9436,7820),(9437,7821),(9438,7822),(9440,7823),(9443,7824),(9445,7825),(9447,7828),(9449,7829),(9450,7830),(9451,7831),(9452,7832),(9453,7833),(9454,7834),(9455,7835),(9456,7836),(9457,7837),(9458,7838),(9459,7839),(9460,7840),(9462,7841),(9465,7842),(9466,7843),(9467,7844),(9469,7845),(9470,7847),(9471,7848),(9472,7849),(9473,7850),(9474,7851),(9475,7852),(9476,7853),(9477,7854),(9479,7855),(9482,7856),(9486,7857),(9490,7858),(9491,7860),(9492,7861),(9494,7862),(9495,7863),(9496,7864),(9497,7865),(9498,7866),(9499,7867),(9502,7868),(9503,7869),(9504,7870),(9505,7872),(9506,7873),(9507,7875),(9508,7876),(9509,7877),(9510,7878),(9511,7879),(9514,7880),(9515,7881),(9516,7882),(9517,7883),(9518,7884),(9519,7885),(9520,7886),(9521,7887),(9522,7888),(9524,7889),(9526,7890),(9527,7892),(9528,7893),(9529,7894),(9530,7895),(9531,7896),(9532,7897),(9533,7898),(9534,7899),(9535,7900),(9536,7901),(9537,7902),(9539,7903),(9542,7904),(9543,7905),(9544,7906),(9546,7907),(9553,7908),(9554,7910),(9555,7911),(9556,7912),(9557,7913),(9558,7914),(9559,7915),(9560,7916),(9561,7917),(9562,7918),(9563,7919),(9564,7920),(9565,7921),(9567,7922),(9570,7923),(9574,7924),(9578,7925),(9579,7927),(9580,7928),(9582,7929),(9583,7930),(9584,7931),(9585,7932),(9586,7933),(9587,7934),(9590,7935),(9591,7936),(9592,7937),(9593,7940),(9594,7941),(9595,7943),(9596,7944),(9597,7945),(9598,7946),(9599,7947),(9600,7948),(9601,7949),(9602,7950),(9604,7951),(9606,7952),(9607,7954),(9608,7955),(9609,7956),(9610,7957),(9611,7958),(9612,7959),(9613,7960),(9615,7961),(9617,7962),(9618,7964),(9619,7966),(9620,7967),(9621,7968),(9622,7969),(9623,7970),(9627,7971),(9628,7972),(9633,7973),(9635,7974),(9636,7975),(9637,7976),(9638,7977),(9639,7978),(9640,7979),(9643,7980),(9644,7981),(9645,7982),(9646,7983),(9648,7984),(9653,7985),(9655,7987),(9656,7988),(9657,7989),(9658,7990),(9659,7991),(9660,7992),(9661,7993),(9663,7994),(9666,7996),(9667,7997),(9668,7998),(9669,7999),(9670,8000),(9671,8001),(9672,8002),(9673,8003),(9675,8004),(9677,8007),(9679,8009),(9680,8011),(9681,8012),(9682,8013),(9683,8014),(9685,8015),(9688,8016),(9689,8017),(9690,8018),(9692,8019),(9699,8020),(9700,8022),(9701,8023),(9702,8024),(9703,8025),(9704,8026),(9705,8027),(9706,8028),(9707,8029),(9708,8030),(9709,8031),(9710,8032),(9711,8033),(9713,8034),(9716,8035),(9720,8036),(9724,8037),(9725,8039),(9726,8040),(9728,8041),(9729,8042),(9730,8043),(9731,8044),(9732,8045),(9733,8046),(9736,8047),(9737,8048),(9738,8049),(9739,8052),(9740,8053),(9741,8055),(9742,8056),(9743,8057),(9744,8058),(9745,8061),(9746,8062),(9747,8063),(9748,8064),(9749,8065),(9750,8066),(9751,8067),(9752,8068),(9753,8069),(9754,8071),(9756,8072),(9757,8073),(9758,8074),(9761,8075),(9762,8076),(9766,8077),(9767,8078),(9768,8079),(9769,8080),(9770,8081),(9771,8082),(9772,8083),(9773,8084),(9774,8085),(9775,8086),(9776,8087),(9777,8088),(9778,8089),(9779,8090),(9781,8092),(9783,8095),(9784,8096),(9787,8097),(9788,8098),(9789,8099),(9790,8100),(9791,8101),(9793,8102),(9795,8103),(9797,8104),(9798,8105),(9810,8106),(9822,8107),(9835,8109),(9836,8110),(9844,8112),(9852,8115),(9853,8116),(9854,8117),(9855,8118),(9856,8119),(9857,8120),(9860,8121),(9861,8122),(9862,8123),(9863,8124),(9864,8125),(9866,8126),(9869,8127),(9870,8128),(9871,8129),(9872,8130),(9873,8131),(9874,8132),(9875,8133),(9879,8134),(9880,8135),(9884,8136),(9888,8137),(9889,8138),(9890,8139),(9894,8140),(9895,8141),(9899,8142),(9903,8143),(9905,8145),(9909,8146),(9910,8147),(9911,8148),(9918,8150),(9919,8151),(9921,8152),(9924,8153),(9925,8154),(9926,8156),(9930,8157),(9931,8159),(9932,8160),(9933,8161),(9934,8162),(9935,8163),(9937,8165),(9938,8167),(9939,8168),(9940,8169),(9941,8170),(9944,8171),(9945,8172),(9953,8173),(9954,8174),(9955,8175),(9959,8177),(9961,8180),(9963,8181),(9968,8182),(9973,8183),(9978,8184),(9986,8185),(9994,8186),(9999,8187),(10004,8188),(10009,8189),(10015,8190),(10019,8191),(10020,8192),(10021,8193),(10022,8194),(10023,8195),(10025,8197),(10026,8201),(10027,8202),(10028,8203),(10032,8204),(10033,8205),(10035,8206),(10036,8207),(10038,8209),(10039,8210),(10040,8211),(10041,8212),(10042,8213),(10043,8215),(10044,8216),(10045,8217),(10047,8218),(10048,8219),(10049,8220),(10050,8221),(10051,8222),(10054,8223),(10060,8224),(10061,8225),(10062,8229),(10063,8230),(10064,8231),(10065,8232),(10066,8233),(10067,8234),(10068,8235),(10069,8236),(10071,8237),(10073,8238),(10074,8240),(10075,8241),(10078,8242),(10079,8244),(10080,8245),(10081,8246),(10082,8247),(10083,8248),(10084,8249),(10085,8250),(10088,8251),(10089,8252),(10090,8253),(10093,8254),(10095,8255),(10096,8256),(10097,8257),(10098,8258),(10099,8259),(10100,8260),(10103,8261),(10104,8262),(10105,8263),(10106,8264),(10108,8265),(10111,8266),(10113,8267),(10116,8269),(10117,8270),(10118,8271),(10119,8272),(10120,8273),(10121,8274),(10122,8275),(10125,8276),(10126,8277),(10128,8279),(10129,8280),(10130,8281),(10131,8282),(10132,8283),(10133,8284),(10134,8285),(10135,8286),(10138,8287),(10140,8290),(10142,8292),(10143,8294),(10144,8295),(10145,8296),(10146,8297),(10148,8298),(10151,8299),(10152,8300),(10153,8301),(10155,8302),(10162,8303),(10163,8305),(10164,8306),(10165,8307),(10166,8308),(10167,8309),(10168,8310),(10169,8311),(10170,8312),(10171,8313),(10172,8314),(10173,8315),(10174,8316),(10176,8317),(10179,8318),(10183,8319),(10187,8320),(10188,8322),(10189,8323),(10191,8324),(10192,8325),(10193,8326),(10194,8327),(10195,8328),(10196,8329),(10199,8330),(10200,8331),(10201,8332),(10202,8337),(10203,8339),(10205,8342),(10207,8343),(10208,8344),(10210,8345),(10211,8346),(10212,8347),(10213,8348),(10214,8349),(10215,8350),(10216,8351),(10217,8352),(10218,8353),(10219,8354),(10220,8355),(10223,8356),(10224,8358),(10225,8359),(10226,8360),(10227,8361),(10228,8362),(10231,8363),(10232,8364),(10233,8366),(10234,8367),(10235,8368),(10236,8369),(10237,8370),(10238,8371),(10240,8372),(10241,8373),(10243,8377),(10245,8378),(10246,8379),(10247,8380),(10248,8381),(10249,8382),(10250,8383),(10251,8384),(10252,8385),(10253,8386),(10254,8387),(10255,8388),(10256,8389),(10258,8390),(10261,8391),(10262,8392),(10263,8393),(10264,8394),(10265,8396),(10266,8397),(10267,8399),(10268,8400),(10269,8401),(10270,8402),(10271,8403),(10274,8404),(10275,8405),(10276,8406),(10277,8407),(10278,8408),(10279,8409),(10280,8410),(10281,8411),(10283,8412),(10285,8413),(10286,8415),(10287,8416),(10288,8417),(10289,8418),(10290,8419),(10291,8420),(10292,8421),(10293,8422),(10294,8423),(10295,8424),(10297,8425),(10300,8426),(10301,8427),(10302,8428),(10303,8429),(10304,8430),(10308,8431),(10309,8432),(10310,8433),(10314,8434),(10315,8435),(10316,8436),(10317,8439),(10318,8440),(10319,8442),(10320,8443),(10321,8444),(10322,8445),(10323,8448),(10324,8449),(10325,8450),(10328,8452),(10329,8453),(10331,8455),(10332,8456),(10333,8457),(10334,8458),(10335,8459),(10337,8460),(10339,8461),(10340,8463),(10341,8464),(10342,8465),(10343,8466),(10344,8467),(10345,8468),(10346,8469),(10347,8470),(10348,8471),(10349,8472),(10350,8473),(10351,8474),(10352,8475),(10355,8476),(10358,8477),(10359,8479),(10360,8480),(10362,8481),(10363,8482),(10364,8483),(10365,8485),(10368,8486),(10369,8489),(10370,8490),(10372,8491),(10373,8497),(10374,8498),(10375,8499),(10376,8500),(10377,8501),(10378,8502),(10379,8503),(10380,8504),(10381,8505),(10382,8506),(10383,8507),(10384,8508),(10385,8509),(10386,8510),(10387,8511),(10391,8512),(10393,8513),(10394,8514),(10395,8515),(10398,8516),(10402,8517),(10403,8518),(10404,8519),(10409,8520),(10413,8521),(10414,8522),(10415,8523),(10420,8524),(10424,8525),(10425,8526),(10429,8527),(10434,8528),(10438,8529),(10441,8530),(10443,8532),(10448,8533),(10452,8535),(10453,8536),(10454,8538),(10455,8539),(10456,8540),(10457,8541),(10461,8542),(10462,8543),(10463,8544),(10464,8545),(10465,8546),(10468,8547),(10469,8548),(10470,8549),(10471,8550),(10472,8551),(10474,8552),(10475,8553),(10478,8554),(10479,8555),(10481,8556),(10482,8557),(10485,8558),(10486,8559),(10487,8560),(10490,8561),(10491,8562),(10494,8563),(10496,8565),(10499,8566),(10500,8568),(10501,8573),(10502,8574),(10503,8575),(10504,8576),(10505,8577),(10506,8578),(10507,8579),(10508,8580),(10509,8581),(10510,8583),(10512,8584),(10515,8585),(10516,8586),(10520,8587),(10521,8588),(10522,8589),(10523,8590),(10524,8591),(10525,8592),(10526,8593),(10527,8594),(10528,8595),(10529,8596),(10530,8597),(10531,8598),(10535,8599),(10537,8600),(10538,8601),(10541,8602),(10544,8604),(10545,8605),(10551,8606),(10552,8607),(10553,8608),(10554,8609),(10556,8610),(10558,8611),(10560,8612),(10561,8613),(10573,8614),(10585,8615),(10598,8617),(10599,8618),(10607,8620),(10615,8623),(10616,8624),(10617,8625),(10618,8626),(10619,8627),(10622,8628),(10623,8629),(10624,8630),(10626,8631),(10628,8632),(10633,8633),(10635,8635),(10637,8636),(10642,8637),(10647,8638),(10652,8639),(10660,8640),(10668,8641),(10673,8642),(10678,8643),(10683,8644),(10689,8645),(10693,8646),(10694,8647),(10695,8648),(10699,8649),(10704,8650),(10705,8651),(10711,8652),(10715,8653),(10718,8654),(10722,8655),(10723,8656),(10727,8657),(10733,8658),(10734,8659),(10736,8661),(10737,8665),(10738,8666),(10739,8668),(10740,8669),(10741,8670),(10742,8671),(10743,8672),(10744,8673),(10745,8674),(10746,8675),(10747,8676),(10748,8677),(10749,8678),(10750,8679),(10751,8680),(10752,8681),(10753,8682),(10755,8684),(10757,8688),(10758,8689),(10760,8692),(10761,8693),(10762,8694),(10763,8695),(10764,8696),(10765,8697),(10767,8698),(10769,8699),(10771,8700),(10772,8701),(10784,8702),(10796,8703),(10809,8705),(10810,8706),(10818,8708),(10826,8711),(10827,8712),(10828,8713),(10829,8715),(10830,8716),(10834,8717),(10846,8718),(10862,8719),(10875,8720),(10877,8722),(10878,8723),(10882,8724),(10894,8725),(10910,8726),(10923,8727),(10925,8729),(10926,8730),(10938,8731),(10954,8732),(10967,8733),(10969,8735),(10970,8736),(10978,8737),(10979,8738),(10983,8739),(10988,8740),(10989,8741),(10992,8743),(10994,8746),(10995,8747),(11003,8748),(11007,8749),(11009,8751),(11010,8752),(11018,8753),(11030,8754),(11042,8755),(11059,8756),(11061,8758),(11062,8759),(11070,8760),(11082,8761),(11099,8762),(11101,8764),(11102,8765),(11119,8766),(11121,8768),(11122,8769),(11134,8770),(11151,8771),(11154,8774),(11166,8775),(11183,8776),(11185,8778),(11186,8782),(11187,8783),(11188,8784),(11189,8785),(11190,8786),(11191,8787),(11192,8788),(11194,8789),(11196,8790),(11197,8792),(11198,8793),(11201,8794),(11202,8796),(11203,8797),(11204,8798),(11205,8799),(11206,8800),(11207,8801),(11208,8802),(11209,8803),(11210,8804),(11213,8806),(11214,8807),(11215,8808),(11217,8810),(11218,8811),(11219,8812),(11221,8813),(11222,8814),(11223,8815),(11224,8816),(11225,8817),(11226,8818),(11229,8819),(11230,8820),(11231,8821),(11232,8822),(11233,8823),(11235,8824),(11239,8825),(11241,8826),(11244,8828),(11245,8829),(11246,8830),(11247,8831),(11248,8832),(11249,8833),(11250,8834),(11253,8835),(11254,8836),(11256,8838),(11257,8839),(11258,8840),(11259,8841),(11260,8842),(11264,8843),(11266,8846),(11268,8848),(11269,8850),(11270,8851),(11271,8852),(11273,8853),(11276,8854),(11277,8855),(11278,8856),(11279,8857),(11280,8858),(11281,8863),(11282,8866),(11283,8867),(11284,8868),(11286,8871),(11288,8872),(11289,8873),(11290,8874),(11291,8875),(11292,8876),(11293,8877),(11294,8878),(11295,8879),(11296,8880),(11298,8882),(11299,8883),(11300,8885),(11301,8886),(11302,8887),(11303,8888),(11304,8889),(11305,8890),(11306,8892),(11307,8894),(11308,8895),(11309,8896),(11310,8897),(11311,8898),(11313,8900),(11315,8908),(11316,8909),(11317,8910),(11318,8911),(11319,8912),(11320,8913),(11321,8915),(11323,8916),(11324,8917),(11325,8918),(11327,8921),(11328,8922),(11331,8923),(11334,8924),(11337,8925),(11340,8926),(11342,8929),(11343,8930),(11344,8931),(11345,8932),(11347,8933),(11348,8934),(11350,8935),(11352,8937),(11354,8940),(11355,8941),(11356,8942),(11357,8943),(11359,8944),(11360,8945),(11361,8947),(11363,8950),(11364,8951),(11365,8952),(11366,8953),(11368,8954),(11369,8955),(11370,8957),(11372,8960),(11373,8961),(11374,8962),(11375,8963),(11377,8964),(11378,8965),(11380,8966),(11383,8967),(11384,8969),(11386,8973),(11387,8974),(11388,8975),(11389,8976),(11392,8977),(11393,8978),(11394,8979),(11395,8980),(11396,8981),(11397,8982),(11398,8983),(11399,8984),(11401,8986),(11402,8987),(11403,8988),(11404,8989),(11407,8990),(11408,8991),(11409,8993),(11410,8995),(11411,8996),(11412,8997),(11413,8998),(11414,8999),(11415,9000),(11417,9001),(11420,9002),(11421,9003),(11422,9005),(11425,9006),(11427,9008),(11428,9009),(11431,9010),(11432,9011),(11433,9013),(11438,9014),(11439,9016),(11440,9017),(11441,9018),(11444,9022),(11447,9023),(11448,9024),(11449,9025),(11450,9026),(11451,9027),(11452,9028),(11453,9029),(11458,9030),(11459,9031),(11460,9032),(11461,9033),(11467,9034),(11469,9035),(11470,9036),(11471,9037),(11473,9039),(11475,9040),(11476,9041),(11477,9043),(11478,9044),(11479,9045),(11480,9046),(11481,9047),(11482,9048),(11484,9049),(11485,9050),(11487,9052),(11489,9053),(11490,9054),(11491,9055),(11492,9056),(11493,9058),(11496,9059),(11497,9061),(11501,9064),(11502,9065),(11503,9066),(11504,9067),(11505,9068),(11507,9069),(11509,9070),(11511,9074),(11515,9075),(11516,9076),(11517,9077),(11518,9078),(11519,9079),(11520,9080),(11521,9081),(11522,9082),(11523,9083),(11524,9084),(11525,9085),(11530,9086),(11531,9087),(11532,9088),(11533,9089),(11539,9090),(11541,9091),(11542,9092),(11543,9093),(11545,9095),(11547,9096),(11548,9097),(11549,9099),(11550,9100),(11551,9101),(11552,9102),(11553,9103),(11556,9104),(11557,9106),(11558,9107),(11559,9108),(11560,9109),(11561,9110),(11562,9111),(11563,9112),(11567,9113),(11568,9114),(11569,9115),(11571,9117),(11572,9118),(11573,9119),(11574,9120),(11575,9121),(11576,9122),(11577,9123),(11578,9124),(11579,9125),(11580,9126),(11581,9127),(11582,9128),(11584,9129),(11585,9130),(11586,9131),(11588,9132),(11589,9133),(11590,9134),(11591,9135),(11592,9137),(11593,9138),(11594,9139),(11596,9141),(11597,9142),(11598,9143),(11599,9144),(11600,9145),(11601,9146),(11602,9147),(11603,9148),(11604,9149),(11605,9150),(11606,9151),(11607,9152),(11608,9153),(11609,9154),(11610,9155),(11611,9156),(11612,9157),(11613,9158),(11614,9159),(11615,9160),(11616,9161),(11617,9162),(11618,9163),(11619,9164),(11621,9165),(11623,9166),(11626,9167),(11627,9168),(11628,9169),(11632,9170),(11635,9171),(11636,9172),(11637,9173),(11639,9174),(11641,9175),(11642,9177),(11643,9178),(11644,9179),(11645,9180),(11646,9181),(11647,9182),(11648,9183),(11650,9184),(11653,9185),(11654,9186),(11656,9187),(11657,9188),(11658,9189),(11660,9191),(11661,9193),(11662,9195),(11665,9196),(11666,9197),(11667,9198),(11668,9199),(11672,9200),(11675,9201),(11678,9203),(11680,9207),(11682,9208),(11686,9211),(11687,9212),(11688,9213),(11689,9214),(11690,9215),(11691,9216),(11692,9217),(11693,9218),(11695,9219),(11698,9220),(11699,9221),(11700,9222),(11701,9223),(11702,9224),(11703,9225),(11706,9226),(11707,9229),(11708,9230),(11709,9231),(11710,9232),(11711,9233),(11712,9234),(11713,9236),(11714,9237),(11716,9239),(11717,9242),(11718,9243),(11719,9244),(11723,9245),(11724,9246),(11727,9247),(11728,9248),(11729,9249),(11730,9250),(11734,9252),(11736,9253),(11739,9254),(11740,9257),(11741,9258),(11744,9259),(11745,9261),(11746,9262),(11747,9263),(11748,9264),(11749,9265),(11750,9266),(11751,9267),(11752,9268),(11753,9269),(11755,9270),(11757,9271),(11759,9272),(11762,9273),(11763,9274),(11764,9275),(11765,9276),(11766,9277),(11771,9278),(11774,9279),(11775,9280),(11776,9281),(11778,9282),(11781,9283),(11782,9285),(11783,9286),(11784,9287),(11785,9288),(11786,9289),(11787,9290),(11788,9291),(11790,9292),(11793,9293),(11794,9294),(11796,9295),(11797,9296),(11798,9297),(11800,9299),(11801,9301),(11802,9303),(11804,9304),(11807,9305),(11808,9306),(11809,9307),(11810,9308),(11811,9309),(11812,9310),(11817,9311),(11820,9312),(11824,9314),(11826,9318),(11828,9319),(11830,9320),(11833,9321),(11834,9322),(11835,9324),(11836,9325),(11837,9326),(11838,9327),(11839,9328),(11841,9329),(11844,9330),(11845,9331),(11846,9332),(11850,9333),(11851,9334),(11854,9335),(11856,9336),(11859,9337),(11860,9338),(11862,9340),(11863,9341),(11867,9342),(11870,9343),(11871,9344),(11872,9346),(11873,9347),(11874,9348),(11875,9349),(11876,9350),(11878,9351),(11881,9352),(11882,9353),(11883,9354),(11884,9355),(11885,9356),(11886,9357),(11887,9358),(11888,9359),(11889,9360),(11892,9361),(11893,9362),(11897,9364),(11899,9368),(11900,9369),(11901,9370),(11902,9371),(11904,9374),(11907,9375),(11910,9376),(11911,9377),(11912,9379),(11913,9380),(11916,9381),(11917,9383),(11919,9384),(11923,9387),(11925,9388),(11926,9389),(11927,9390),(11928,9391),(11929,9392),(11930,9393),(11931,9394),(11934,9395),(11935,9396),(11938,9397),(11941,9398),(11942,9399),(11944,9401),(11945,9402),(11946,9403),(11947,9404),(11948,9406),(11949,9407),(11950,9408),(11951,9409),(11953,9412),(11954,9413),(11956,9414),(11958,9415),(11959,9416),(11960,9417),(11961,9418),(11962,9419),(11964,9420),(11966,9421),(11968,9422),(11969,9424),(11971,9427),(11972,9428),(11973,9429),(11974,9430),(11975,9431),(11976,9432),(11978,9433),(11980,9434),(11981,9436),(11982,9438),(11984,9439),(11985,9440),(11986,9441),(11987,9442),(11988,9443),(11990,9444),(11992,9445),(11994,9446),(11996,9447),(11997,9449),(11999,9452),(12000,9453),(12001,9454),(12002,9455),(12003,9456),(12004,9457),(12005,9458),(12006,9459),(12007,9460),(12008,9461),(12010,9462),(12011,9463),(12012,9464),(12013,9466),(12014,9467),(12015,9468),(12016,9470),(12017,9471),(12018,9472),(12019,9473),(12021,9474),(12022,9475),(12023,9476),(12025,9479),(12026,9480),(12027,9481),(12028,9483),(12029,9484),(12030,9486),(12032,9489),(12033,9490),(12034,9491),(12035,9492),(12036,9493),(12037,9494),(12038,9495),(12039,9496),(12045,9497),(12051,9498),(12055,9499),(12056,9500),(12057,9501),(12058,9502),(12059,9503),(12060,9505),(12061,9506),(12062,9507),(12063,9509),(12064,9510),(12065,9511),(12066,9512),(12067,9513),(12068,9515),(12069,9516),(12070,9517),(12071,9518),(12072,9519),(12073,9520),(12074,9521),(12077,9522),(12080,9523),(12081,9525),(12083,9527),(12084,9529),(12087,9531),(12088,9533),(12090,9536),(12091,9537),(12093,9538),(12094,9539),(12095,9540),(12096,9541),(12098,9542),(12100,9543),(12102,9547),(12103,9548),(12104,9549),(12105,9550),(12106,9551),(12107,9552),(12109,9553),(12111,9554),(12112,9556),(12113,9558),(12116,9559),(12117,9560),(12120,9561),(12123,9562),(12124,9564),(12125,9565),(12128,9566),(12129,9568),(12130,9569),(12132,9570),(12135,9571),(12137,9572),(12138,9574),(12140,9575),(12143,9578),(12145,9579),(12146,9580),(12147,9581),(12148,9582),(12149,9583),(12150,9584),(12153,9586),(12154,9587),(12155,9588),(12156,9589),(12157,9590),(12159,9591),(12161,9596),(12163,9597),(12164,9598),(12165,9599),(12168,9600),(12171,9601),(12172,9603),(12173,9604),(12174,9605),(12175,9606),(12176,9607),(12177,9608),(12178,9609),(12179,9610),(12180,9611),(12181,9612),(12182,9613),(12184,9614),(12185,9615),(12186,9616),(12187,9617),(12188,9618),(12189,9619),(12190,9620),(12191,9621),(12192,9622),(12193,9623),(12194,9624),(12195,9625),(12196,9626),(12197,9627),(12198,9628),(12199,9629),(12200,9630),(12201,9631),(12202,9632),(12204,9633),(12205,9634),(12206,9635),(12207,9636),(12209,9638),(12210,9639),(12212,9640),(12213,9641),(12214,9642),(12215,9643),(12216,9646),(12217,9649),(12218,9650),(12219,9651),(12220,9652),(12221,9653),(12222,9654),(12223,9655),(12224,9656),(12225,9657),(12226,9658),(12227,9659),(12229,9660),(12230,9661),(12231,9662),(12233,9663),(12234,9664),(12235,9665),(12236,9666),(12237,9667),(12238,9668),(12239,9669),(12240,9670),(12241,9671),(12242,9674),(12243,9675),(12244,9676),(12245,9677),(12246,9678),(12247,9679),(12248,9682),(12249,9683),(12250,9684),(12251,9685),(12252,9686),(12255,9687),(12256,9688),(12257,9689),(12258,9690),(12259,9691),(12262,9693),(12264,9695),(12266,9696),(12267,9697),(12271,9698),(12274,9699),(12275,9700),(12278,9701),(12283,9702),(12284,9704),(12288,9705),(12292,9706),(12296,9707),(12299,9708),(12300,9709),(12303,9710),(12308,9711),(12309,9713),(12313,9714),(12314,9715),(12315,9716),(12316,9717),(12320,9718),(12321,9719),(12322,9720),(12324,9721),(12325,9722),(12326,9723),(12330,9724),(12331,9725),(12332,9726),(12336,9727),(12340,9728),(12345,9729),(12347,9730),(12348,9732),(12352,9733),(12353,9734),(12354,9735),(12356,9736),(12358,9737),(12359,9738),(12361,9739),(12363,9742),(12364,9743),(12366,9744),(12367,9745),(12368,9746),(12369,9747),(12370,9748),(12371,9749),(12372,9750),(12375,9751),(12377,9753),(12380,9754),(12381,9755),(12382,9756),(12385,9757),(12386,9759),(12388,9760),(12389,9761),(12391,9762),(12392,9763),(12393,9764),(12394,9765),(12395,9766),(12396,9767),(12397,9768),(12398,9769),(12399,9770),(12400,9771),(12401,9772),(12402,9774),(12403,9776),(12404,9777),(12405,9778),(12406,9779),(12407,9780),(12408,9781),(12410,9783),(12411,9786),(12412,9787),(12413,9788),(12414,9789),(12415,9790),(12416,9791),(12417,9792),(12418,9793),(12419,9795),(12420,9798),(12421,9799),(12422,9800),(12424,9802),(12425,9803),(12426,9804),(12427,9805),(12430,9806),(12431,9808),(12432,9811),(12433,9812),(12434,9813),(12435,9814),(12436,9815),(12437,9816),(12439,9817),(12441,9818),(12442,9820),(12443,9822),(12444,9823),(12445,9824),(12446,9825),(12447,9826),(12448,9827),(12452,9828),(12453,9829),(12455,9830),(12456,9831),(12457,9832),(12461,9833),(12462,9834),(12463,9835),(12467,9836),(12468,9837),(12469,9838),(12471,9839),(12472,9841),(12473,9842),(12474,9843),(12475,9844),(12476,9845),(12477,9846),(12478,9847),(12479,9848),(12480,9849),(12481,9850),(12482,9851),(12483,9852),(12484,9853),(12487,9854),(12489,9856),(12490,9857),(12492,9858),(12493,9859),(12494,9860),(12495,9861),(12496,9862),(12497,9863),(12498,9864),(12499,9865),(12500,9866),(12501,9867),(12502,9868),(12503,9869),(12504,9870),(12505,9871),(12508,9872),(12511,9874),(12513,9876),(12514,9877),(12516,9878),(12517,9879),(12518,9880),(12519,9881),(12520,9882),(12521,9883),(12522,9884),(12523,9886),(12524,9887),(12525,9888),(12526,9889),(12527,9890),(12528,9891),(12529,9892),(12531,9894),(12532,9895),(12533,9896),(12534,9897),(12535,9898),(12536,9899),(12539,9900),(12542,9902),(12544,9904),(12545,9905),(12547,9906),(12548,9907),(12549,9908),(12550,9909),(12551,9910),(12552,9911),(12553,9912),(12554,9913),(12555,9915),(12556,9916),(12557,9917),(12558,9918),(12559,9921),(12560,9922),(12561,9923),(12562,9924),(12563,9925),(12564,9926),(12565,9927),(12568,9929),(12569,9930),(12571,9931),(12574,9932),(12575,9933),(12576,9934),(12577,9935),(12578,9936),(12579,9938),(12582,9939),(12583,9940),(12586,9941),(12587,9942),(12590,9944),(12591,9945),(12596,9946),(12601,9948),(12603,9951),(12604,9952),(12605,9953),(12606,9955),(12607,9957),(12608,9958),(12609,9961),(12610,9962),(12611,9963),(12612,9964),(12613,9965),(12614,9966),(12615,9967),(12616,9968),(12617,9969),(12618,9970),(12619,9971),(12620,9972),(12621,9973),(12622,9974),(12623,9975),(12624,9976),(12625,9977),(12629,9978),(12630,9979),(12633,9980),(12634,9981),(12636,9982),(12637,9983),(12638,9984),(12639,9985),(12643,9986),(12644,9987),(12646,9988),(12647,9989),(12648,9990),(12649,9991),(12650,9992),(12651,9993),(12652,9994),(12653,9995),(12654,9996),(12655,9997),(12656,10000),(12657,10001),(12658,10002),(12659,10003),(12660,10006),(12661,10007),(12662,10008),(12663,10009),(12664,10010),(12665,10011),(12666,10012),(12667,10013),(12668,10014),(12669,10015),(12670,10016),(12671,10017),(12674,10018),(12676,10019),(12677,10020),(12678,10021),(12679,10022),(12680,10025),(12681,10026),(12682,10027),(12683,10028),(12684,10029),(12685,10030),(12686,10031),(12687,10032),(12688,10033),(12689,10034),(12690,10035),(12691,10036),(12694,10037),(12695,10038),(12696,10040),(12697,10041),(12698,10042),(12699,10043),(12700,10045),(12701,10046),(12702,10047),(12703,10048),(12704,10050),(12705,10051),(12706,10052),(12707,10053),(12708,10054),(12709,10055),(12710,10056),(12711,10057),(12712,10058),(12715,10059),(12717,10060),(12718,10062),(12719,10063),(12720,10065),(12721,10067),(12722,10068),(12723,10069),(12724,10070),(12725,10071),(12726,10072),(12729,10073),(12730,10074),(12731,10075),(12732,10076),(12733,10078),(12734,10080),(12735,10081),(12736,10083),(12740,10084),(12745,10085),(12747,10086),(12748,10088),(12749,10090),(12750,10091),(12751,10092),(12752,10093),(12753,10094),(12754,10095),(12758,10096),(12759,10097),(12760,10098),(12761,10101),(12762,10102),(12765,10103),(12768,10104),(12771,10106),(12772,10109),(12773,10110),(12774,10111),(12778,10112),(12779,10113),(12780,10114),(12784,10116),(12785,10117),(12787,10118),(12788,10119),(12789,10120),(12790,10121),(12791,10122),(12792,10123),(12793,10124),(12794,10125),(12795,10126),(12796,10127),(12797,10128),(12798,10129),(12799,10130),(12800,10131),(12803,10132),(12805,10134),(12806,10135),(12807,10136),(12808,10139),(12809,10140),(12810,10141),(12811,10143),(12812,10144),(12813,10145),(12814,10146),(12815,10147),(12816,10148),(12821,10149),(12823,10150),(12824,10152),(12825,10153),(12827,10155),(12828,10156),(12832,10157),(12834,10158),(12835,10159),(12836,10160),(12837,10161),(12838,10162),(12839,10163),(12840,10164),(12845,10165),(12848,10166),(12849,10168),(12851,10170),(12852,10171),(12853,10172),(12854,10173),(12855,10174),(12856,10175),(12857,10176),(12862,10177),(12863,10178),(12865,10179),(12866,10180),(12867,10182),(12868,10184),(12870,10188),(12871,10189),(12875,10190),(12877,10191),(12878,10192),(12882,10194),(12883,10195),(12884,10196),(12885,10197),(12887,10198),(12888,10199),(12889,10201),(12890,10204),(12891,10205),(12892,10206),(12893,10207),(12894,10208),(12898,10209),(12899,10210),(12902,10211),(12903,10212),(12906,10213),(12909,10214),(12910,10216),(12911,10217),(12912,10219),(12913,10220),(12915,10221),(12916,10222),(12917,10223),(12918,10224),(12921,10225),(12922,10226),(12926,10228),(12927,10230),(12928,10233),(12929,10234),(12930,10235),(12931,10236),(12932,10237),(12933,10238),(12934,10239),(12935,10240),(12936,10243),(12937,10244),(12938,10245),(12939,10246),(12940,10247),(12941,10248),(12943,10249),(12944,10252),(12945,10253),(12946,10254),(12947,10255),(12948,10256),(12949,10257),(12950,10258),(12955,10260),(12957,10262),(12958,10265),(12959,10266),(12961,10270),(12962,10271),(12963,10272),(12964,10273),(12965,10274),(12966,10275),(12967,10276),(12968,10277),(12970,10278),(12971,10280),(12972,10281),(12973,10282),(12974,10283),(12975,10284),(12977,10286),(12978,10288),(12979,10290),(12980,10292),(12983,10295),(12987,10296),(12988,10297),(12991,10298),(12992,10299),(12993,10300),(12994,10302),(12995,10303),(12996,10304),(12997,10305),(12998,10306),(13000,10307),(13002,10308),(13004,10309),(13005,10311),(13006,10312),(13007,10313),(13008,10314),(13009,10315),(13010,10316),(13011,10317),(13012,10319),(13013,10320),(13015,10322),(13016,10323),(13017,10324),(13018,10325),(13019,10326),(13020,10328),(13021,10329),(13022,10330),(13023,10331),(13028,10332),(13029,10333),(13030,10334),(13031,10335),(13037,10336),(13039,10337),(13040,10338),(13041,10339),(13043,10341),(13045,10342),(13046,10343),(13047,10346),(13048,10347),(13049,10348),(13050,10349),(13051,10350),(13052,10351),(13053,10352),(13054,10353),(13055,10354),(13056,10355),(13057,10356),(13058,10357),(13059,10358),(13060,10359),(13061,10360),(13062,10361),(13063,10362),(13064,10363),(13065,10364),(13066,10366),(13071,10367),(13072,10368),(13073,10369),(13074,10370),(13080,10371),(13083,10372),(13084,10373),(13085,10374),(13086,10375),(13087,10377),(13088,10378),(13089,10379),(13090,10380),(13091,10381),(13092,10382),(13094,10383),(13095,10384),(13097,10386),(13099,10387),(13100,10388),(13101,10389),(13102,10390),(13103,10391),(13104,10392),(13105,10393),(13106,10394),(13107,10395),(13108,10397),(13109,10398),(13110,10399),(13111,10400),(13112,10401),(13113,10403),(13114,10404),(13115,10405),(13116,10406),(13117,10407),(13118,10408),(13119,10410),(13122,10411),(13123,10414),(13124,10417),(13125,10418),(13126,10419),(13127,10420),(13128,10421),(13129,10422),(13130,10423),(13131,10424),(13132,10425),(13137,10426),(13138,10427),(13139,10428),(13140,10429),(13146,10430),(13148,10431),(13149,10432),(13150,10433),(13152,10435),(13154,10436),(13155,10437),(13156,10439),(13157,10440),(13158,10441),(13159,10442),(13160,10443),(13161,10444),(13163,10445),(13164,10446),(13166,10448),(13168,10449),(13169,10450),(13170,10451),(13171,10452),(13172,10453),(13173,10454),(13174,10455),(13175,10456),(13176,10458),(13177,10459),(13178,10460),(13179,10461),(13180,10462),(13181,10463),(13182,10464),(13183,10465),(13184,10466),(13185,10468),(13186,10470),(13189,10471),(13190,10473),(13191,10477),(13192,10478),(13193,10479),(13194,10480),(13195,10481),(13196,10482),(13197,10483),(13198,10484),(13199,10485),(13200,10486),(13201,10487),(13202,10488),(13203,10489),(13204,10490),(13207,10491),(13209,10493),(13210,10495),(13211,10496),(13212,10497),(13213,10498),(13214,10499),(13215,10500),(13217,10501),(13218,10502),(13219,10503),(13224,10504),(13226,10505),(13227,10506),(13228,10507),(13229,10508),(13230,10509),(13231,10510),(13232,10511),(13233,10512),(13234,10513),(13237,10514),(13240,10515),(13245,10517),(13247,10520),(13250,10521),(13251,10522),(13252,10523),(13255,10524),(13256,10525),(13257,10526),(13259,10527),(13260,10529),(13262,10530),(13263,10531),(13264,10532),(13265,10533),(13266,10534),(13267,10535),(13268,10536),(13269,10537),(13270,10538),(13271,10539),(13272,10540),(13273,10541),(13274,10542),(13275,10543),(13276,10544),(13277,10545),(13278,10547),(13279,10548),(13282,10549),(13286,10550),(13288,10551),(13291,10552),(13292,10553),(13293,10554),(13294,10555),(13295,10556),(13296,10557),(13297,10558),(13301,10559),(13302,10560),(13310,10562),(13312,10566),(13315,10567),(13316,10569),(13317,10570),(13318,10573),(13319,10574),(13320,10575),(13321,10576),(13322,10577),(13324,10578),(13326,10579),(13327,10580),(13328,10581),(13329,10582),(13330,10583),(13331,10584),(13332,10585),(13335,10586),(13338,10587),(13339,10588),(13340,10589),(13341,10590),(13344,10591),(13347,10593),(13348,10594),(13349,10595),(13350,10596),(13353,10597),(13354,10599),(13355,10601),(13356,10602),(13357,10603),(13359,10604),(13360,10606),(13361,10607),(13362,10608),(13363,10610),(13364,10611),(13365,10612),(13366,10613),(13371,10614),(13372,10615),(13373,10616),(13375,10617),(13376,10619),(13377,10620),(13378,10621),(13379,10622),(13380,10623),(13381,10624),(13382,10625),(13383,10626),(13384,10627),(13385,10628),(13386,10629),(13387,10630),(13388,10632),(13389,10633),(13390,10634),(13391,10635),(13392,10636),(13393,10637),(13394,10638),(13395,10639),(13396,10641),(13397,10642),(13398,10643),(13399,10644),(13400,10645),(13401,10646),(13402,10647),(13403,10648),(13404,10649),(13405,10650),(13406,10652),(13407,10653),(13408,10654),(13409,10655),(13410,10656),(13411,10657),(13412,10658),(13413,10660),(13414,10661),(13415,10662),(13416,10663),(13417,10664),(13418,10667),(13419,10668),(13420,10669),(13421,10670),(13423,10672),(13427,10674),(13428,10675),(13429,10676),(13430,10677),(13431,10678),(13432,10679),(13433,10680),(13434,10681),(13436,10682),(13437,10683),(13438,10684),(13439,10685),(13440,10686),(13441,10687),(13442,10689),(13444,10690),(13445,10691),(13446,10692),(13447,10693),(13448,10694),(13449,10695),(13452,10696),(13455,10697),(13456,10698),(13457,10699),(13460,10700),(13463,10701),(13464,10703),(13465,10704),(13466,10705),(13467,10706),(13468,10707),(13469,10708),(13470,10709),(13471,10710),(13472,10711),(13473,10712),(13474,10713),(13475,10714),(13476,10715),(13477,10716),(13478,10717),(13479,10718),(13480,10719),(13481,10720),(13482,10721),(13483,10722),(13484,10723),(13485,10724),(13486,10725),(13487,10726),(13489,10728),(13490,10729),(13491,10730),(13492,10731),(13493,10732),(13494,10733),(13495,10734),(13496,10735),(13497,10737),(13498,10739),(13499,10741),(13500,10742),(13501,10743),(13502,10744),(13503,10745),(13504,10746),(13505,10747),(13506,10748),(13510,10749),(13511,10750),(13512,10751),(13516,10752),(13518,10754),(13519,10757),(13520,10758),(13521,10759),(13522,10760),(13523,10761),(13524,10762),(13528,10763),(13529,10764),(13530,10765),(13531,10766),(13532,10767),(13533,10768),(13534,10770),(13535,10771),(13536,10772),(13539,10773),(13542,10775),(13543,10776),(13544,10777),(13545,10778),(13547,10779),(13548,10780),(13551,10781),(13552,10782),(13553,10783),(13554,10784),(13555,10785),(13557,10786),(13558,10787),(13561,10788),(13562,10790),(13563,10791),(13564,10792),(13565,10793),(13566,10794),(13569,10795),(13570,10796),(13571,10798),(13573,10799),(13575,10802),(13576,10803),(13577,10804),(13578,10805),(13579,10806),(13580,10807),(13581,10808),(13586,10809),(13587,10810),(13588,10811),(13594,10812),(13596,10813),(13597,10814),(13598,10815),(13600,10817),(13602,10818),(13603,10819),(13604,10822),(13605,10823),(13606,10824),(13607,10825),(13608,10826),(13609,10827),(13610,10828),(13611,10829),(13614,10830),(13617,10831),(13622,10833),(13623,10835),(13626,10836),(13627,10838),(13628,10839),(13629,10840),(13630,10841),(13631,10842),(13632,10843),(13633,10844),(13637,10845),(13638,10846),(13639,10847),(13641,10849),(13642,10850),(13643,10851),(13644,10852),(13645,10853),(13646,10854),(13647,10855),(13648,10856),(13649,10857),(13650,10858),(13651,10859),(13652,10860),(13654,10861),(13655,10862),(13656,10863),(13658,10864),(13659,10865),(13660,10866),(13661,10867),(13662,10869),(13663,10870),(13664,10871),(13666,10873),(13667,10874),(13668,10875),(13671,10876),(13675,10877),(13677,10878),(13678,10879),(13679,10880),(13680,10881),(13681,10882),(13682,10883),(13683,10884),(13684,10885),(13685,10886),(13686,10887),(13687,10888),(13689,10889),(13692,10890),(13693,10891),(13695,10892),(13696,10893),(13698,10895),(13699,10898),(13700,10899),(13701,10900),(13702,10901),(13704,10902),(13706,10904),(13707,10905),(13708,10906),(13709,10907),(13712,10908),(13713,10911),(13715,10912),(13716,10913),(13717,10914),(13718,10915),(13719,10916),(13720,10917),(13721,10918),(13722,10919),(13723,10920),(13726,10921),(13727,10922),(13728,10923),(13729,10924),(13730,10925),(13731,10926),(13732,10927),(13733,10928),(13734,10929),(13735,10930),(13736,10931),(13737,10932),(13739,10934),(13740,10935),(13741,10936),(13742,10937),(13743,10938),(13744,10939),(13745,10940),(13746,10941),(13747,10942),(13748,10943),(13749,10944),(13750,10945),(13751,10946),(13752,10947),(13753,10948),(13754,10950),(13755,10951),(13758,10952),(13759,10953),(13760,10954),(13761,10955),(13762,10956),(13763,10957),(13764,10958),(13765,10959),(13766,10960),(13767,10961),(13768,10962),(13769,10963),(13770,10964),(13771,10965),(13772,10966),(13773,10967),(13774,10968),(13778,10969),(13779,10970),(13780,10971),(13781,10972),(13785,10973),(13788,10974),(13789,10975),(13790,10976),(13792,10977),(13795,10978),(13796,10980),(13797,10981),(13798,10982),(13799,10983),(13800,10984),(13804,10985),(13807,10986),(13811,10988),(13812,10991),(13813,10992),(13814,10993),(13818,10994),(13819,10995),(13820,10996),(13821,10997),(13822,10998),(13824,11000),(13825,11001),(13826,11003),(13829,11005),(13830,11006),(13831,11007),(13833,11008),(13836,11009),(13837,11010),(13838,11011),(13840,11013),(13841,11014),(13842,11016),(13843,11020),(13846,11021),(13847,11023),(13848,11026),(13849,11027),(13850,11028),(13851,11029),(13854,11030),(13855,11031),(13857,11032),(13861,11038),(13862,11039),(13864,11040),(13866,11041),(13867,11042),(13870,11043),(13871,11045),(13872,11046),(13873,11047),(13877,11048),(13878,11057),(13879,11058),(13880,11059),(13885,11060),(13886,11064),(13887,11066),(13889,11069),(13890,11070),(13892,11071),(13894,11072),(13896,11073),(13898,11074),(13900,11077),(13902,11078),(13903,11079),(13904,11080),(13905,11081),(13906,11082),(13908,11083),(13909,11085),(13910,11086),(13911,11087),(13913,11088),(13915,11089),(13916,11091),(13917,11092),(13919,11093),(13920,11094),(13923,11095),(13924,11097),(13926,11098),(13927,11100),(13928,11101),(13929,11102),(13931,11103),(13932,11104),(13935,11105),(13937,11106),(13939,11107),(13940,11108),(13941,11109),(13943,11110),(13945,11112),(13946,11114),(13947,11115),(13948,11116),(13949,11117),(13951,11118),(13952,11120),(13954,11121),(13955,11122),(13956,11123),(13958,11124),(13960,11126),(13961,11127),(13963,11128),(13965,11129),(13967,11131),(13968,11132),(13969,11133),(13972,11135),(13973,11137),(13975,11143),(13976,11144),(13978,11145),(13979,11146),(13980,11147),(13981,11148),(13982,11149),(13983,11150),(13984,11151),(13985,11152),(13986,11153),(13987,11154),(13988,11155),(13989,11156),(13990,11157),(13991,11158),(13992,11159),(13993,11160),(13994,11161),(13995,11162),(13997,11164),(13998,11166),(13999,11167),(14000,11168),(14001,11169),(14002,11170),(14003,11171),(14004,11172),(14005,11173),(14006,11174),(14007,11175),(14008,11176),(14009,11177),(14010,11178),(14011,11179),(14012,11180),(14013,11181),(14014,11182),(14015,11183),(14016,11184),(14017,11185),(14018,11186),(14019,11187),(14020,11188),(14021,11189),(14022,11190),(14023,11191),(14024,11192),(14025,11193),(14026,11194),(14027,11195),(14028,11196),(14029,11197),(14030,11198),(14031,11199),(14032,11200),(14033,11201),(14034,11202),(14035,11203),(14036,11204),(14037,11205),(14038,11206),(14039,11207),(14040,11208),(14041,11209),(14042,11210),(14043,11211),(14044,11212),(14045,11213),(14046,11214),(14047,11215),(14048,11216),(14049,11217),(14050,11218),(14051,11219),(14052,11220),(14054,11222),(14055,11223),(14056,11224),(14057,11225),(14058,11227),(14059,11228),(14060,11229),(14061,11230),(14062,11231),(14063,11232),(14064,11233),(14065,11234),(14066,11235),(14067,11236),(14068,11237),(14069,11238),(14071,11240),(14073,11246),(14074,11247),(14075,11248),(14076,11249),(14077,11250),(14078,11251),(14079,11252),(14080,11253),(14081,11254),(14082,11255),(14083,11256),(14084,11257),(14085,11258),(14086,11259),(14087,11260),(14088,11261),(14089,11262),(14090,11263),(14091,11264),(14092,11265),(14093,11266),(14094,11267),(14095,11268),(14096,11269),(14097,11270),(14098,11271),(14099,11272),(14100,11273),(14101,11274),(14102,11275),(14103,11276),(14104,11277),(14105,11278),(14106,11279),(14107,11280),(14108,11281),(14109,11282),(14110,11283),(14111,11284),(14112,11285),(14113,11286),(14114,11287),(14115,11288),(14116,11289),(14117,11290),(14118,11291),(14119,11292),(14120,11293),(14121,11294),(14122,11295),(14123,11296),(14124,11297),(14125,11298),(14126,11299),(14127,11300),(14128,11301),(14129,11302),(14130,11303),(14131,11304),(14132,11305),(14133,11306),(14134,11307),(14135,11308),(14136,11309),(14137,11310),(14138,11311),(14139,11312),(14140,11313),(14141,11314),(14142,11315),(14143,11316),(14144,11317),(14145,11318),(14146,11319),(14147,11320),(14148,11321),(14149,11322),(14150,11323),(14151,11324),(14152,11325),(14153,11326),(14154,11327),(14155,11328),(14156,11329),(14157,11330),(14158,11331),(14159,11332),(14160,11333),(14161,11334),(14162,11335),(14163,11336),(14164,11337),(14165,11338),(14166,11339),(14167,11340),(14168,11341),(14169,11342),(14170,11343),(14171,11344),(14172,11345),(14173,11346),(14174,11347),(14175,11348),(14176,11349),(14177,11350),(14178,11351),(14179,11352),(14180,11353),(14181,11354),(14182,11355),(14183,11356),(14184,11357),(14185,11358),(14186,11359),(14187,11360),(14188,11361),(14189,11362),(14190,11363),(14191,11364),(14192,11365),(14193,11366),(14194,11367),(14195,11368),(14196,11369),(14197,11370),(14198,11371),(14199,11372),(14200,11373),(14201,11374),(14202,11375),(14203,11376),(14204,11377),(14205,11378),(14206,11379),(14207,11380),(14208,11381),(14209,11382),(14210,11383),(14211,11384),(14212,11385),(14213,11386),(14214,11387),(14215,11388),(14216,11389),(14217,11390),(14218,11391),(14219,11392),(14220,11393),(14221,11394),(14222,11395),(14223,11396),(14224,11397),(14225,11398),(14226,11399),(14227,11400),(14228,11401),(14229,11402),(14230,11403),(14231,11404),(14232,11405),(14233,11406),(14234,11407),(14235,11408),(14236,11409),(14237,11410),(14238,11411),(14239,11412),(14240,11413),(14241,11414),(14242,11415),(14243,11416),(14244,11417),(14245,11418),(14246,11419),(14247,11420),(14248,11421),(14249,11422),(14250,11423),(14251,11424),(14252,11425),(14253,11426),(14254,11427),(14255,11428),(14256,11429),(14257,11430),(14258,11431),(14259,11432),(14260,11433),(14261,11434),(14262,11435),(14263,11436),(14264,11437),(14265,11438),(14266,11439),(14267,11440),(14268,11441),(14269,11442),(14270,11443),(14271,11444),(14272,11445),(14273,11446),(14274,11447),(14275,11448),(14276,11449),(14277,11450),(14278,11451),(14279,11452),(14280,11453),(14281,11454),(14282,11455),(14283,11456),(14284,11457),(14285,11458),(14286,11459),(14287,11460),(14288,11461),(14289,11462),(14290,11463),(14291,11464),(14292,11465),(14293,11466),(14294,11467),(14295,11468),(14296,11469),(14297,11470),(14298,11471),(14299,11472),(14300,11473),(14301,11474),(14302,11475),(14303,11476),(14304,11477),(14305,11478),(14306,11479),(14307,11480),(14308,11481),(14309,11482),(14310,11483),(14311,11484),(14312,11485),(14313,11486),(14314,11487),(14315,11488),(14316,11489),(14317,11490),(14318,11491),(14319,11492),(14320,11493),(14321,11494),(14322,11495),(14323,11496),(14324,11497),(14325,11498),(14326,11499),(14327,11500),(14328,11501),(14329,11502),(14330,11503),(14331,11504),(14332,11505),(14333,11506),(14334,11507),(14335,11508),(14336,11509),(14337,11510),(14338,11511),(14339,11512),(14340,11513),(14341,11514),(14342,11515),(14343,11516),(14344,11517),(14345,11518),(14346,11519),(14347,11520),(14348,11521),(14349,11522),(14350,11523),(14351,11524),(14352,11525),(14353,11526),(14354,11527),(14355,11528),(14356,11529),(14357,11530),(14358,11531),(14359,11532),(14360,11533),(14361,11534),(14362,11535),(14363,11536),(14364,11537),(14365,11538),(14366,11539),(14367,11540),(14368,11541),(14369,11542),(14370,11543),(14371,11544),(14372,11545),(14373,11546),(14374,11547),(14375,11548),(14376,11549),(14377,11550),(14378,11551),(14379,11552),(14380,11553),(14381,11554),(14382,11555),(14383,11556),(14384,11557),(14385,11558),(14386,11559),(14387,11560),(14388,11561),(14389,11562),(14390,11563),(14391,11564),(14392,11565),(14393,11566),(14394,11567),(14395,11568),(14396,11569),(14397,11570),(14398,11571),(14399,11572),(14400,11573),(14401,11574),(14402,11575),(14403,11576),(14404,11577),(14405,11578),(14406,11579),(14407,11580),(14408,11581),(14409,11582),(14411,11585),(14412,11586),(14413,11587),(14414,11588),(14415,11589),(14416,11590),(14417,11591),(14418,11592),(14419,11593),(14420,11594),(14421,11595),(14422,11596),(14423,11597),(14424,11598),(14425,11599),(14426,11600),(14427,11601),(14428,11602),(14429,11603),(14430,11604),(14431,11605),(14432,11606),(14433,11607),(14434,11608),(14435,11609),(14436,11610),(14437,11611),(14438,11612),(14439,11613),(14440,11614),(14441,11615),(14442,11616),(14443,11617),(14444,11618),(14445,11619),(14446,11620),(14447,11621),(14448,11622),(14449,11623),(14450,11624),(14451,11625),(14452,11626),(14453,11627),(14454,11628),(14455,11629),(14456,11630),(14457,11631),(14458,11632),(14459,11633),(14460,11634),(14461,11635),(14462,11636),(14463,11637),(14464,11638),(14465,11639),(14466,11640),(14467,11641),(14468,11642),(14469,11643),(14470,11644),(14471,11645),(14472,11646),(14473,11647),(14474,11648),(14475,11649),(14476,11650),(14477,11651),(14478,11652),(14479,11653),(14480,11654),(14481,11655),(14482,11656),(14483,11657),(14484,11658),(14485,11659),(14486,11660),(14487,11661),(14488,11662),(14489,11663),(14490,11664),(14491,11665),(14492,11666),(14493,11667),(14494,11668),(14495,11669),(14496,11670),(14497,11671),(14498,11672),(14499,11673),(14500,11674),(14501,11675),(14502,11676),(14503,11677),(14504,11678),(14505,11679),(14506,11680),(14507,11681),(14508,11682),(14509,11683),(14510,11684),(14511,11685),(14512,11686),(14513,11687),(14514,11688),(14515,11689),(14516,11690),(14517,11691),(14518,11692),(14519,11693),(14520,11694),(14521,11695),(14522,11696),(14523,11697),(14524,11698),(14525,11699),(14526,11700),(14527,11701),(14528,11702),(14529,11703),(14530,11704),(14531,11705),(14532,11706),(14533,11707),(14534,11708),(14535,11709),(14536,11710),(14537,11711),(14538,11712),(14539,11713),(14540,11714),(14541,11715),(14542,11716),(14543,11717),(14544,11718),(14545,11719),(14546,11720),(14547,11721),(14548,11722),(14549,11723),(14550,11724),(14551,11725),(14552,11726),(14553,11727),(14554,11728),(14555,11729),(14556,11730),(14557,11731),(14558,11732),(14559,11733),(14560,11734),(14561,11735),(14562,11736),(14563,11737),(14564,11738),(14565,11739),(14566,11740),(14567,11741),(14568,11742),(14569,11743),(14570,11744),(14571,11745),(14572,11746),(14573,11747),(14574,11748),(14575,11749),(14576,11750),(14577,11751),(14578,11752),(14579,11753),(14580,11754),(14581,11755),(14582,11756),(14583,11757),(14584,11758),(14585,11759),(14586,11760),(14587,11761),(14588,11762),(14589,11763),(14590,11764),(14591,11765),(14592,11766),(14593,11767),(14594,11768),(14595,11769),(14596,11770),(14597,11771),(14598,11772),(14599,11773),(14600,11774),(14601,11775),(14602,11776),(14603,11777),(14604,11778),(14605,11779),(14606,11780),(14607,11781),(14608,11782),(14609,11783),(14610,11784),(14611,11785),(14612,11786),(14613,11787),(14614,11788),(14615,11789),(14616,11790),(14617,11791),(14618,11792),(14619,11793),(14620,11794),(14621,11795),(14622,11796),(14623,11797),(14624,11798),(14625,11799),(14626,11800),(14627,11801),(14628,11802),(14629,11803),(14630,11804),(14631,11805),(14632,11806),(14633,11807),(14634,11808),(14635,11809),(14636,11810),(14637,11811),(14638,11812),(14639,11813),(14640,11814),(14641,11815),(14642,11816),(14643,11817),(14644,11818),(14645,11819),(14646,11820),(14647,11821),(14648,11822),(14649,11823),(14650,11824),(14651,11825),(14652,11826),(14653,11827),(14654,11828),(14655,11829),(14656,11830),(14657,11831),(14658,11832),(14659,11833),(14660,11834),(14661,11835),(14662,11836),(14663,11837),(14664,11838),(14665,11839),(14666,11840),(14667,11841),(14668,11842),(14669,11843),(14670,11844),(14671,11845),(14672,11846),(14673,11847),(14674,11848),(14675,11849),(14676,11850),(14677,11851),(14678,11852),(14679,11853),(14680,11854),(14681,11855),(14682,11856),(14683,11857),(14684,11858),(14685,11859),(14686,11860),(14687,11861),(14688,11862),(14689,11863),(14690,11864),(14691,11865),(14692,11866),(14693,11867),(14694,11868),(14695,11869),(14696,11870),(14697,11871),(14698,11872),(14699,11873),(14700,11874),(14701,11875),(14702,11876),(14703,11877),(14704,11878),(14705,11879),(14706,11880),(14707,11881),(14708,11882),(14709,11883),(14710,11884),(14711,11885),(14712,11886),(14713,11887),(14715,11891),(14716,11892),(14717,11893),(14718,11894),(14719,11895),(14720,11896),(14721,11897),(14722,11898),(14723,11899),(14724,11900),(14730,11901),(14731,11902),(14732,11903),(14733,11904),(14734,11905),(14735,11906),(14736,11907),(14737,11908),(14738,11909),(14739,11910),(14740,11911),(14741,11912),(14742,11913),(14743,11914),(14744,11915),(14745,11916),(14746,11917),(14747,11919),(14748,11920),(14749,11921),(14750,11922),(14751,11923),(14752,11924),(14753,11925),(14754,11926),(14755,11927),(14756,11928),(14757,11929),(14758,11930),(14759,11931),(14760,11932),(14761,11933),(14762,11934),(14763,11935),(14764,11936),(14765,11937),(14766,11938),(14767,11939),(14768,11940),(14769,11941),(14770,11942),(14771,11943),(14772,11944),(14773,11945),(14774,11946),(14775,11947),(14776,11948),(14777,11949),(14778,11950),(14779,11951),(14780,11952),(14781,11953),(14782,11954),(14783,11955),(14784,11956),(14785,11957),(14786,11958),(14787,11959),(14788,11960),(14789,11961),(14790,11962),(14791,11963),(14792,11964),(14793,11965),(14794,11966),(14795,11967),(14796,11968),(14797,11969),(14798,11970),(14799,11971),(14800,11972),(14801,11973),(14802,11974),(14803,11975),(14804,11976),(14805,11977),(14806,11978),(14807,11979),(14808,11980),(14809,11981),(14810,11982),(14811,11983),(14812,11984),(14813,11985),(14814,11986),(14815,11987),(14816,11988),(14817,11989),(14818,11990),(14819,11991),(14820,11992),(14821,11993),(14822,11994),(14823,11995),(14824,11997),(14825,11998),(14826,11999),(14827,12000),(14828,12001),(14829,12002),(14830,12003),(14831,12004),(14832,12005),(14833,12006),(14834,12007),(14835,12008),(14836,12009),(14837,12010),(14838,12011),(14839,12012),(14840,12013),(14841,12014),(14842,12015),(14843,12016),(14844,12017),(14845,12019),(14846,12020),(14847,12021),(14848,12022),(14849,12023),(14850,12024),(14851,12025),(14852,12026),(14853,12027),(14854,12028),(14855,12029),(14856,12030),(14857,12031),(14858,12032),(14859,12033),(14860,12034),(14861,12035),(14862,12036),(14863,12037),(14864,12038),(14865,12039),(14866,12040),(14867,12041),(14868,12042),(14869,12043),(14870,12044),(14871,12045),(14872,12046),(14873,12047),(14874,12048),(14875,12049),(14876,12050),(14877,12051),(14878,12052),(14879,12053),(14880,12054),(14881,12055),(14882,12056),(14883,12057),(14884,12058),(14885,12059),(14886,12060),(14887,12061),(14888,12062),(14889,12063),(14890,12064),(14891,12065),(14892,12066),(14893,12067),(14894,12068),(14895,12069),(14896,12070),(14897,12071),(14898,12072),(14899,12073),(14900,12074),(14901,12075),(14902,12076),(14903,12077),(14904,12078),(14905,12079),(14906,12080),(14907,12081),(14908,12082),(14909,12083),(14910,12084),(14911,12085),(14912,12086),(14913,12087),(14914,12088),(14915,12089),(14916,12090),(14917,12091),(14918,12092),(14919,12093),(14920,12094),(14921,12095),(14922,12096),(14923,12097),(14924,12098),(14925,12099),(14926,12100),(14927,12101),(14928,12102),(14929,12103),(14930,12104),(14931,12105),(14932,12106),(14933,12107),(14934,12108),(14935,12109),(14936,12110),(14937,12111),(14938,12112),(14939,12113),(14940,12114),(14941,12115),(14942,12116),(14943,12117),(14944,12118),(14945,12119),(14946,12120),(14947,12121),(14948,12122),(14949,12123),(14950,12124),(14951,12125),(14952,12126),(14953,12127),(14954,12128),(14955,12129),(14956,12130),(14957,12131),(14958,12132),(14959,12133),(14960,12134),(14961,12135),(14962,12136),(14963,12137),(14964,12138),(14965,12139),(14966,12140),(14967,12141),(14968,12142),(14969,12143),(14970,12144),(14971,12145),(14972,12146),(14973,12147),(14974,12148),(14975,12149),(14976,12150),(14977,12151),(14978,12152),(14979,12153),(14980,12154),(14981,12155),(14982,12156),(14983,12157),(14984,12158),(14985,12159),(14986,12160),(14987,12161),(14988,12162),(14989,12163),(14990,12164),(14991,12165),(14992,12166),(14993,12167),(14994,12168),(14995,12169),(14996,12170),(14997,12171),(14998,12172),(14999,12173),(15000,12174),(15001,12175),(15002,12176),(15003,12177),(15004,12178),(15005,12179),(15006,12180),(15007,12181),(15008,12182),(15009,12183),(15010,12184),(15011,12185),(15012,12186),(15013,12187),(15014,12188),(15015,12189),(15016,12190),(15017,12191),(15018,12192),(15019,12193),(15020,12194),(15021,12195),(15022,12196),(15023,12197),(15024,12198),(15025,12199),(15026,12200),(15027,12201),(15028,12202),(15029,12203),(15030,12204),(15031,12205),(15032,12207),(15033,12208),(15034,12209),(15035,12210),(15036,12211),(15037,12212),(15038,12213),(15039,12214),(15040,12215),(15041,12216),(15042,12217),(15043,12218),(15044,12219),(15045,12221),(15046,12222),(15047,12224),(15048,12225),(15049,12226),(15050,12227),(15051,12228),(15052,12229),(15053,12230),(15054,12231),(15055,12233),(15056,12234),(15057,12235),(15058,12236),(15059,12237),(15060,12238),(15061,12240),(15062,12241),(15063,12243),(15064,12244),(15065,12246),(15066,12247),(15067,12248),(15068,12249),(15069,12250),(15070,12251),(15071,12252),(15072,12253),(15073,12254),(15074,12255),(15075,12256),(15076,12257),(15077,12258),(15078,12259),(15079,12260),(15080,12261),(15081,12262),(15082,12263),(15083,12265),(15084,12266),(15085,12267),(15086,12268),(15087,12269),(15088,12270),(15089,12271),(15090,12272),(15091,12273),(15092,12274),(15093,12275),(15094,12276),(15095,12277),(15096,12278),(15097,12279),(15098,12280),(15099,12281),(15100,12283),(15101,12284),(15102,12285),(15103,12286),(15104,12287),(15105,12288),(15106,12289),(15107,12290),(15108,12291),(15109,12292),(15110,12294),(15111,12295),(15112,12296),(15113,12297),(15114,12298),(15115,12299),(15116,12300),(15117,12301),(15118,12303),(15119,12304),(15120,12305),(15121,12306),(15122,12307),(15123,12309),(15124,12310),(15125,12311),(15126,12312),(15127,12313),(15128,12314),(15129,12315),(15130,12316),(15131,12317),(15132,12318),(15133,12319),(15134,12320),(15135,12321),(15136,12323),(15137,12324),(15138,12325),(15139,12326),(15140,12327),(15141,12328),(15142,12329),(15143,12330),(15144,12331),(15146,12333),(15147,12334),(15148,12335),(15149,12336),(15150,12337),(15151,12338),(15152,12339),(15153,12340),(15154,12341),(15155,12342),(15156,12343),(15157,12344),(15158,12345),(15159,12346),(15160,12347),(15161,12348),(15162,12349),(15163,12350),(15164,12352),(15165,12353),(15166,12354),(15167,12355),(15168,12356),(15169,12357),(15170,12358),(15171,12359),(15172,12360),(15173,12361),(15174,12362),(15175,12363),(15176,12364),(15177,12365),(15178,12366),(15179,12367),(15180,12368),(15181,12369),(15182,12370),(15183,12371),(15184,12372),(15185,12373),(15186,12374),(15187,12375),(15188,12376),(15189,12378),(15190,12379),(15191,12380),(15192,12381),(15193,12382),(15194,12383),(15195,12384),(15196,12385),(15197,12386),(15198,12387),(15199,12388),(15200,12389),(15201,12390),(15202,12391),(15203,12392),(15204,12393),(15205,12394),(15206,12395),(15207,12396),(15208,12397),(15209,12398),(15210,12399),(15211,12400),(15212,12401),(15213,12402),(15214,12403),(15215,12404),(15216,12405),(15217,12406),(15218,12407),(15219,12408),(15220,12409),(15221,12410),(15222,12411),(15223,12412),(15224,12413),(15225,12415),(15226,12416),(15227,12417),(15228,12418),(15229,12419),(15230,12420),(15231,12421),(15232,12422),(15233,12423),(15234,12424),(15235,12425),(15236,12426),(15237,12427),(15238,12428),(15239,12429),(15240,12430),(15241,12432),(15242,12433),(15243,12434),(15244,12435),(15245,12436),(15246,12438),(15247,12439),(15248,12440),(15249,12441),(15250,12442),(15251,12443),(15252,12444),(15253,12445),(15254,12446),(15255,12448),(15256,12449),(15257,12450),(15258,12451),(15259,12452),(15260,12453),(15261,12454),(15262,12455),(15263,12457),(15264,12458),(15265,12459),(15266,12460),(15267,12461),(15268,12462),(15269,12463),(15270,12464),(15271,12465),(15272,12466),(15273,12467),(15274,12468),(15275,12469),(15276,12470),(15277,12471),(15278,12472),(15279,12473),(15280,12474),(15281,12475),(15282,12476),(15283,12477),(15284,12478),(15285,12479),(15286,12480),(15287,12481),(15288,12482),(15289,12483),(15290,12484),(15291,12485),(15292,12488),(15293,12489),(15294,12490),(15295,12491),(15296,12492),(15297,12493),(15298,12494),(15299,12495),(15300,12496),(15301,12498),(15302,12499),(15303,12500),(15304,12501),(15305,12502),(15306,12503),(15307,12504),(15308,12505),(15309,12507),(15310,12508),(15311,12509),(15312,12510),(15313,12511),(15314,12512),(15315,12513),(15316,12515),(15317,12516),(15318,12517),(15319,12518),(15320,12519),(15321,12520),(15322,12521),(15323,12522),(15324,12523),(15325,12524),(15326,12525),(15327,12526),(15328,12527),(15329,12528),(15330,12529),(15331,12530),(15332,12531),(15333,12532),(15334,12533),(15335,12534),(15336,12536),(15337,12537),(15338,12538),(15339,12539),(15340,12540),(15341,12541),(15342,12542),(15343,12543),(15344,12544),(15345,12545),(15346,12546),(15347,12547),(15348,12548),(15349,12549),(15350,12550),(15351,12551),(15352,12552),(15353,12553),(15354,12554),(15355,12555),(15356,12556),(15357,12557),(15358,12558),(15359,12559),(15360,12560),(15361,12561),(15362,12562),(15363,12563),(15364,12564),(15365,12565),(15366,12566),(15367,12567),(15368,12568),(15369,12569),(15370,12570),(15371,12571),(15372,12574),(15373,12575),(15374,12576),(15375,12577),(15376,12578),(15377,12579),(15378,12580),(15379,12581),(15380,12582),(15381,12584),(15382,12585),(15383,12586),(15384,12587),(15385,12588),(15386,12589),(15387,12590),(15388,12591),(15389,12592),(15390,12595),(15391,12596),(15392,12597),(15394,12599),(15395,12601),(15396,12602),(15397,12603),(15398,12604),(15399,12605),(15400,12606),(15401,12607),(15402,12608),(15403,12609),(15404,12610),(15405,12611),(15406,12612),(15407,12614),(15408,12616),(15409,12617),(15410,12619),(15411,12620),(15412,12622),(15413,12623),(15414,12625),(15415,12626),(15416,12627),(15417,12628),(15418,12630),(15419,12631),(15420,12632),(15421,12633),(15422,12634),(15423,12635),(15424,12636),(15425,12637),(15426,12638),(15427,12640),(15428,12641),(15429,12642),(15430,12643),(15431,12645),(15432,12646),(15433,12647),(15434,12648),(15435,12649),(15436,12651),(15437,12652),(15438,12653),(15439,12654),(15440,12655),(15441,12656),(15442,12657),(15443,12658),(15444,12659),(15445,12661),(15446,12662),(15447,12663),(15448,12664),(15449,12666),(15450,12667),(15451,12668),(15452,12669),(15453,12671),(15454,12672),(15455,12673),(15456,12674),(15457,12676),(15458,12677),(15459,12678),(15460,12679),(15461,12680),(15462,12682),(15463,12683),(15464,12684),(15465,12685),(15466,12686),(15467,12688),(15468,12689),(15469,12691),(15470,12692),(15471,12694),(15472,12695),(15473,12696),(15474,12697),(15475,12698),(15476,12699),(15477,12700),(15478,12701),(15479,12702),(15480,12703),(15481,12704),(15482,12705),(15483,12706),(15484,12707),(15485,12708),(15486,12709),(15487,12711),(15488,12712),(15489,12713),(15490,12714),(15491,12715),(15492,12716),(15493,12717),(15494,12719),(15495,12720),(15496,12721),(15497,12722),(15498,12723),(15499,12724),(15500,12726),(15501,12727),(15502,12728),(15503,12729),(15504,12730),(15506,12732),(15507,12733),(15508,12734),(15509,12736),(15510,12737),(15511,12738),(15512,12740),(15513,12741),(15514,12742),(15515,12745),(15516,12746),(15517,12747),(15518,12748),(15519,12749),(15520,12750),(15521,12751),(15522,12752),(15523,12753),(15524,12754),(15525,12755),(15526,12756),(15527,12757),(15528,12758),(15529,12760),(15530,12761),(15531,12762),(15532,12763),(15533,12764),(15534,12765),(15535,12766),(15536,12767),(15537,12768),(15538,12769),(15539,12770),(15540,12771),(15542,12773),(15543,12774),(15544,12775),(15545,12778),(15546,12779),(15547,12780),(15548,12781),(15549,12782),(15550,12783),(15551,12784),(15552,12785),(15553,12786),(15554,12787),(15555,12788),(15556,12789),(15557,12791),(15558,12792),(15559,12793),(15560,12794),(15561,12795),(15562,12796),(15563,12797),(15564,12798),(15565,12799),(15567,12801),(15568,12802),(15569,12803),(15570,12805),(15571,12806),(15572,12807),(15573,12808),(15574,12809),(15575,12810),(15576,12811),(15577,12813),(15578,12814),(15579,12815),(15580,12817),(15581,12818),(15582,12819),(15583,12820),(15584,12821),(15585,12822),(15586,12823),(15587,12824),(15588,12825),(15589,12826),(15590,12827),(15591,12828),(15592,12829),(15593,12830),(15594,12831),(15596,12833),(15597,12834),(15598,12835),(15599,12837),(15600,12838),(15601,12839),(15602,12840),(15603,12841),(15604,12842),(15605,12843),(15606,12844),(15607,12845),(15608,12846),(15609,12847),(15610,12848),(15611,12849),(15612,12850),(15613,12851),(15614,12852),(15615,12853),(15616,12854),(15617,12855),(15618,12856),(15619,12857),(15620,12858),(15621,12859),(15622,12860),(15623,12861),(15624,12862),(15625,12863),(15626,12864),(15627,12865),(15628,12866),(15629,12867),(15630,12868),(15631,12869),(15632,12870),(15633,12871),(15634,12872),(15635,12873),(15636,12874),(15637,12875),(15638,12877),(15639,12878),(15640,12879),(15641,12881),(15642,12882),(15643,12883),(15644,12884),(15645,12885),(15646,12886),(15647,12887),(15648,12888),(15649,12889),(15650,12890),(15651,12891),(15652,12892),(15653,12893),(15654,12894),(15655,12895),(15656,12896),(15657,12898),(15658,12899),(15659,12900),(15660,12901),(15661,12902),(15662,12903),(15663,12905),(15664,12906),(15665,12907),(15666,12908),(15668,12910),(15669,12913),(15670,12914),(15671,12915),(15672,12916),(15673,12917),(15674,12918),(15675,12920),(15676,12921),(15677,12922),(15678,12923),(15679,12924),(15680,12925),(15681,12926),(15682,12927),(15683,12928),(15684,12929),(15685,12930),(15686,12932),(15687,12933),(15688,12934),(15689,12935),(15690,12936),(15691,12937),(15692,12938),(15693,12939),(15694,12940),(15695,12941),(15696,12942),(15697,12943),(15698,12944),(15699,12945),(15700,12946),(15701,12947),(15702,12948),(15703,12949),(15704,12950),(15705,12951),(15706,12952),(15707,12953),(15708,12954),(15709,12955),(15710,12956),(15711,12957),(15712,12958),(15713,12959),(15714,12960),(15715,12961),(15716,12962),(15717,12963),(15718,12964),(15719,12965),(15720,12966),(15721,12967),(15722,12968),(15723,12969),(15724,12970),(15725,12971),(15726,12972),(15727,12973),(15728,12974),(15729,12975),(15730,12976),(15731,12977),(15732,12978),(15733,12979),(15734,12980),(15735,12981),(15736,12982),(15737,12983),(15738,12984),(15739,12985),(15740,12986),(15741,12987),(15742,12988),(15743,12989),(15744,12990),(15745,12991),(15746,12992),(15747,12993),(15748,12994),(15749,12995),(15750,12996),(15751,12997),(15752,12998),(15753,12999),(15754,13000),(15755,13001),(15756,13002),(15757,13003),(15758,13004),(15759,13005),(15760,13006),(15761,13007),(15762,13008),(15763,13009),(15764,13010),(15765,13011),(15766,13012),(15767,13013),(15768,13014),(15769,13015),(15770,13016),(15771,13017),(15772,13018),(15773,13019),(15774,13020),(15775,13021),(15776,13022),(15777,13023),(15778,13024),(15779,13025),(15780,13026),(15781,13027),(15782,13028),(15783,13029),(15784,13030),(15785,13031),(15786,13032),(15787,13033),(15788,13034),(15789,13035),(15790,13036),(15791,13037),(15792,13038),(15793,13039),(15794,13040),(15795,13041),(15796,13042),(15797,13043),(15798,13044),(15799,13045),(15800,13046),(15801,13047),(15802,13048),(15803,13049),(15804,13050),(15805,13051),(15806,13052),(15807,13053),(15808,13054),(15809,13055),(15810,13056),(15811,13057),(15812,13058),(15813,13059),(15814,13060),(15815,13061),(15816,13062),(15817,13063),(15818,13064),(15819,13065),(15820,13066),(15821,13067),(15822,13068),(15823,13069),(15824,13070),(15825,13071),(15826,13072),(15827,13073),(15828,13074),(15829,13075),(15830,13076),(15831,13077),(15832,13078),(15833,13079),(15834,13080),(15835,13081),(15836,13082),(15837,13083),(15838,13084),(15839,13085),(15840,13086),(15841,13087),(15842,13088),(15843,13089),(15844,13090),(15845,13091),(15846,13092),(15847,13093),(15848,13094),(15849,13095),(15850,13096),(15851,13097),(15852,13098),(15853,13099),(15854,13101),(15855,13102),(15856,13103),(15857,13104),(15858,13105),(15859,13107),(15860,13109),(15861,13110),(15862,13111),(15863,13112),(15864,13113),(15865,13114),(15866,13116),(15867,13117),(15868,13118),(15869,13119),(15870,13120),(15871,13121),(15872,13122),(15873,13123),(15874,13124),(15875,13125),(15876,13126),(15877,13127),(15878,13128),(15879,13129),(15880,13130),(15881,13131),(15882,13132),(15883,13133),(15884,13134),(15885,13135),(15886,13136),(15887,13137),(15888,13138),(15889,13139),(15890,13140),(15891,13141),(15892,13142),(15893,13143),(15894,13144),(15895,13145),(15896,13146),(15897,13147),(15898,13148),(15899,13149),(15900,13150),(15901,13151),(15902,13152),(15903,13153),(15904,13154),(15905,13155),(15906,13156),(15907,13157),(15908,13158),(15909,13159),(15910,13160),(15911,13161),(15912,13162),(15913,13163),(15914,13164),(15915,13165),(15916,13166),(15917,13167),(15918,13168),(15919,13169),(15920,13170),(15921,13171),(15922,13172),(15923,13173),(15924,13174),(15925,13175),(15926,13176),(15927,13177),(15928,13178),(15929,13179),(15930,13180),(15931,13181),(15933,13183),(15934,13184),(15936,13191),(15938,13192),(15940,13193),(15941,13194),(15942,13195),(15945,13196),(15946,13197),(15947,13198),(15948,13199),(15949,13200),(15952,13202),(15953,13204),(15955,13207),(15956,13208),(15958,13209),(15960,13210),(15962,13213),(15963,13214),(15964,13215),(15966,13216),(15967,13217),(15968,13218),(15969,13219),(15972,13220),(15973,13221),(15974,13222),(15976,13223),(15978,13224),(15979,13225),(15980,13226),(15981,13227),(15984,13228),(15985,13230),(15987,13233),(15988,13235),(15990,13238),(15991,13239),(15992,13240),(15993,13241),(15994,13242),(15997,13243),(15998,13244),(16000,13248),(16002,13249),(16003,13250),(16006,13251),(16007,13252),(16008,13253),(16009,13254),(16012,13256),(16014,13258),(16015,13260),(16016,13261),(16017,13262),(16018,13263),(16019,13264),(16020,13265),(16021,13266),(16022,13267),(16023,13268),(16024,13269),(16025,13271),(16026,13274),(16030,13277),(16031,13278),(16032,13279),(16033,13280),(16034,13281),(16035,13282),(16036,13283),(16037,13284),(16038,13285),(16039,13286),(16040,13287),(16041,13288),(16042,13289),(16043,13290),(16044,13291),(16045,13292),(16046,13293),(16047,13294),(16048,13295),(16049,13296),(16050,13297),(16051,13298),(16052,13299),(16053,13300),(16054,13301),(16055,13302),(16056,13303),(16057,13304),(16058,13305),(16059,13306),(16060,13307),(16061,13308),(16062,13309),(16063,13310),(16064,13311),(16065,13312),(16066,13313),(16067,13314),(16068,13315),(16069,13316),(16070,13317),(16071,13318),(16072,13319),(16073,13320),(16074,13321),(16075,13322),(16076,13323),(16077,13324),(16078,13325),(16079,13326),(16080,13327),(16081,13328),(16082,13329),(16083,13330),(16084,13332),(16085,13333),(16086,13334),(16087,13335),(16088,13336),(16092,13337),(16096,13338),(16098,13339),(16100,13340),(16102,13342),(16103,13343),(16104,13344),(16107,13345),(16109,13347),(16112,13348),(16113,13350),(16114,13351),(16120,13352),(16121,13353),(16122,13354),(16123,13355),(16124,13356),(16125,13357),(16126,13358),(16127,13359),(16128,13360),(16129,13361),(16130,13362),(16131,13363),(16132,13364),(16133,13365),(16134,13366),(16135,13368),(16136,13369),(16138,13370),(16139,13371),(16140,13372),(16141,13373),(16142,13374),(16143,13375),(16144,13376),(16145,13377),(16146,13378),(16147,13379),(16148,13380),(16149,13381),(16150,13382),(16151,13383),(16152,13384),(16153,13385),(16154,13387),(16156,13388),(16158,13389),(16160,13390),(16162,13391),(16164,13392),(16166,13393),(16168,13394),(16170,13395),(16172,13396),(16174,13397),(16176,13398),(16178,13399),(16180,13400),(16182,13401),(16184,13402),(16186,13403),(16188,13404),(16190,13405),(16192,13406),(16194,13407),(16196,13408),(16198,13409),(16200,13410),(16202,13411),(16204,13412),(16206,13413),(16208,13414),(16210,13415),(16211,13416),(16212,13418),(16213,13419),(16214,13420),(16216,13421),(16217,13423),(16219,13424),(16221,13425),(16223,13426),(16225,13427),(16227,13428),(16229,13429),(16230,13430),(16231,13431),(16232,13432),(16233,13433),(16235,13435),(16236,13438),(16238,13439),(16240,13440),(16242,13441),(16244,13442),(16245,13443),(16246,13445),(16248,13448),(16249,13449),(16250,13450),(16251,13451),(16252,13452),(16253,13453),(16254,13454),(16255,13455),(16256,13456),(16257,13457),(16258,13458),(16259,13459),(16260,13460),(16261,13461),(16262,13462),(16263,13463),(16264,13464),(16265,13465),(16266,13466),(16267,13467),(16268,13468),(16269,13469),(16270,13470),(16271,13471),(16272,13472),(16273,13473),(16274,13474),(16275,13475),(16276,13476),(16277,13477),(16278,13478),(16279,13479),(16280,13480),(16281,13481),(16282,13482),(16283,13483),(16284,13484),(16285,13485),(16286,13486),(16287,13487),(16288,13488),(16289,13489),(16290,13490),(16291,13491),(16293,13494),(16295,13495),(16296,13496),(16297,13497),(16298,13498),(16299,13499),(16300,13500),(16301,13501),(16302,13502),(16303,13503),(16304,13504),(16305,13505),(16306,13506),(16307,13507),(16308,13509),(16309,13510),(16310,13511),(16311,13512),(16312,13513),(16313,13514),(16314,13515),(16315,13516),(16316,13517),(16318,13518),(16319,13519),(16320,13520),(16321,13521),(16322,13522),(16323,13523),(16324,13524),(16325,13525),(16326,13526),(16327,13527),(16329,13528),(16331,13529),(16333,13530),(16334,13531),(16336,13532),(16339,13533),(16341,13535),(16342,13536),(16344,13537),(16347,13538),(16349,13540),(16350,13541),(16352,13542),(16353,13543),(16356,13544),(16358,13547),(16359,13549),(16360,13550),(16361,13553),(16362,13554),(16363,13555),(16364,13556),(16365,13557),(16366,13558),(16367,13559),(16368,13560),(16369,13561),(16370,13562),(16371,13563),(16372,13564),(16373,13565),(16374,13566),(16375,13567),(16376,13568),(16377,13569),(16378,13570),(16379,13571),(16380,13572),(16381,13573),(16382,13574),(16383,13575),(16384,13576),(16385,13577),(16386,13578),(16387,13579),(16388,13580),(16389,13581),(16390,13582),(16391,13583),(16392,13584),(16394,13585),(16395,13586),(16396,13587),(16397,13588),(16398,13589),(16399,13590),(16400,13591),(16401,13592),(16407,13593),(16409,13594),(16410,13595),(16411,13596),(16412,13597),(16413,13598),(16414,13599),(16416,13600),(16420,13601),(16423,13602),(16427,13603),(16428,13604),(16432,13605),(16433,13607),(16434,13608),(16435,13609),(16437,13610),(16439,13611),(16442,13612),(16443,13613),(16444,13616),(16445,13617),(16446,13618),(16447,13619),(16448,13620),(16449,13621),(16450,13622),(16451,13623),(16452,13624),(16453,13625),(16454,13626),(16455,13627),(16457,13628),(16458,13629),(16459,13630),(16460,13631),(16461,13632),(16462,13633),(16463,13634),(16464,13635),(16465,13636),(16466,13637),(16467,13638),(16468,13639),(16469,13640),(16470,13641),(16471,13642),(16472,13643),(16473,13644),(16474,13645),(16475,13646),(16476,13647),(16477,13648),(16478,13649),(16479,13650),(16480,13651),(16482,13652),(16483,13653),(16485,13654),(16486,13655),(16487,13656),(16488,13657),(16489,13658),(16490,13659),(16491,13660),(16492,13661),(16493,13662),(16494,13663),(16495,13664),(16496,13665),(16497,13666),(16500,13667),(16501,13668),(16503,13669),(16504,13670),(16505,13671),(16506,13672),(16507,13673),(16508,13674),(16509,13675),(16510,13676),(16511,13677),(16512,13678),(16513,13679),(16514,13680),(16515,13681),(16516,13682),(16517,13683),(16518,13684),(16519,13685),(16520,13686),(16521,13687),(16522,13688),(16523,13689),(16524,13690),(16525,13691),(16526,13692),(16527,13693),(16528,13694),(16529,13695),(16530,13696),(16531,13697),(16532,13698),(16533,13699),(16534,13700),(16535,13701),(16536,13702),(16537,13703),(16538,13704),(16539,13705),(16540,13706),(16541,13707),(16542,13708),(16543,13709),(16544,13710),(16545,13711),(16546,13712),(16547,13713),(16548,13714),(16549,13715),(16550,13716),(16551,13717),(16552,13718),(16553,13719),(16554,13720),(16555,13721),(16556,13722),(16557,13723),(16558,13724),(16559,13725),(16560,13726),(16561,13727),(16562,13728),(16563,13729),(16564,13730),(16565,13731),(16566,13732),(16567,13733),(16568,13734),(16569,13735),(16570,13736),(16571,13737),(16572,13738),(16573,13739),(16574,13740),(16575,13741),(16576,13742),(16577,13743),(16578,13744),(16579,13745),(16580,13746),(16581,13747),(16582,13748),(16583,13749),(16584,13750),(16585,13751),(16586,13752),(16587,13753),(16588,13754),(16589,13755),(16590,13756),(16591,13757),(16592,13758),(16593,13759),(16594,13760),(16595,13761),(16596,13762),(16597,13763),(16598,13764),(16599,13765),(16600,13766),(16601,13767),(16602,13768),(16603,13769),(16604,13770),(16605,13773),(16606,13774),(16607,13775),(16608,13776),(16609,13777),(16610,13778),(16611,13779),(16612,13781),(16613,13782),(16614,13783),(16615,13784),(16616,13785),(16617,13786),(16618,13787),(16619,13788),(16620,13789),(16621,13790),(16622,13791),(16623,13792),(16624,13793),(16625,13795),(16626,13796),(16627,13797),(16628,13798),(16629,13799),(16630,13800),(16631,13801),(16632,13802),(16633,13803),(16634,13804),(16635,13805),(16636,13806),(16639,13807),(16640,13808),(16641,13809),(16642,13810),(16643,13811),(16644,13812),(16645,13814),(16646,13815),(16647,13816),(16648,13818),(16649,13819),(16650,13820),(16651,13822),(16652,13823),(16653,13824),(16654,13825),(16655,13826),(16656,13827),(16657,13828),(16660,13829),(16661,13830),(16662,13831),(16664,13833),(16665,13834),(16666,13835),(16667,13836),(16668,13837),(16669,13838),(16670,13839),(16671,13840),(16672,13841),(16673,13842),(16674,13843),(16675,13844),(16676,13845),(16677,13846),(16678,13847),(16679,13848),(16680,13849),(16681,13850),(16682,13851),(16683,13852),(16684,13853),(16686,13855),(16687,13856),(16688,13858),(16689,13859),(16690,13860),(16691,13861),(16692,13862),(16693,13863),(16694,13865),(16695,13866),(16696,13867),(16697,13869),(16698,13870),(16699,13871),(16700,13873),(16701,13874),(16702,13875),(16703,13876),(16704,13877),(16705,13878),(16706,13879),(16707,13881),(16708,13882),(16709,13883),(16710,13885),(16711,13886),(16712,13887),(16713,13889),(16714,13890),(16715,13891),(16716,13892),(16717,13893),(16718,13894),(16719,13895),(16720,13897),(16721,13898),(16722,13899),(16723,13901),(16724,13902),(16725,13903),(16726,13905),(16728,13907),(16729,13908),(16730,13910),(16731,13912),(16732,13913),(16733,13914),(16734,13915),(16735,13917),(16736,13918),(16737,13919),(16738,13920),(16739,13921),(16740,13922),(16741,13923),(16742,13924),(16743,13925),(16744,13926),(16745,13927),(16746,13928),(16747,13929),(16748,13930),(16749,13931),(16750,13932),(16751,13934),(16752,13935),(16753,13936),(16755,13938),(16756,13939),(16757,13941),(16759,13943),(16761,13945),(16762,13946),(16763,13947),(16764,13948),(16765,13949),(16766,13950),(16767,13951),(16768,13952),(16770,13954),(16771,13955),(16772,13956),(16774,13958),(16775,13959),(16776,13961),(16777,13962),(16778,13963),(16779,13964),(16780,13965),(16781,13966),(16782,13967),(16783,13969),(16784,13970),(16785,13971),(16786,13973),(16787,13974),(16788,13975),(16789,13976),(16790,13978),(16791,13979),(16793,13980),(16794,13981),(16795,13982),(16796,13983),(16797,13984),(16799,13985),(16800,13986),(16802,13988),(16803,13989),(16804,13990),(16805,13991),(16806,13992),(16807,13993),(16809,13994),(16811,13995),(16812,13996),(16813,13997),(16814,13999),(16815,14000),(16816,14001),(16817,14002),(16818,14004),(16819,14005),(16820,14006),(16821,14007),(16822,14008),(16823,14009),(16824,14010),(16825,14011),(16827,14014),(16828,14015),(16829,14017),(16830,14018),(16832,14021),(16833,14022),(16835,14025),(16836,14026),(16837,14027),(16838,14028),(16839,14030),(16840,14032),(16841,14035),(16842,14036),(16843,14037),(16844,14038),(16845,14039),(16846,14041),(16847,14042),(16848,14043),(16849,14044),(16850,14045),(16851,14046),(16852,14047),(16853,14048),(16855,14049),(16856,14051),(16857,14052),(16858,14053),(16859,14054),(16861,14055),(16862,14057),(16863,14058),(16864,14059),(16866,14060),(16867,14064),(16868,14065),(16869,14066),(16870,14067),(16872,14068),(16873,14069),(16874,14070),(16875,14071),(16877,14072),(16878,14073),(16879,14074),(16880,14075),(16882,14076),(16886,14078),(16889,14079),(16892,14080),(16894,14085),(16895,14086),(16896,14087),(16897,14088),(16898,14089),(16899,14090),(16900,14092),(16901,14093),(16902,14094),(16904,14095),(16907,14096),(16908,14098),(16910,14100),(16911,14101),(16912,14102),(16914,14103),(16917,14104),(16918,14107),(16919,14108),(16920,14109),(16921,14110),(16922,14113),(16923,14114),(16924,14115),(16925,14116),(16926,14118),(16927,14119),(16928,14120),(16929,14121),(16930,14125),(16931,14126),(16932,14127),(16933,14128),(16934,14129),(16935,14130),(16936,14131),(16937,14132),(16938,14133),(16939,14134),(16940,14135),(16941,14136),(16942,14137),(16943,14138),(16944,14139),(16945,14140),(16951,14142),(16952,14143),(16953,14144),(16955,14146),(16956,14147),(16957,14148),(16958,14149),(16959,14150),(16960,14152),(16962,14153),(16963,14154),(16964,14155),(16965,14156),(16966,14158),(16967,14159),(16968,14161),(16969,14162),(16970,14163),(16971,14166),(16972,14167),(16973,14168),(16974,14169),(16975,14170),(16976,14171),(16977,14172),(16978,14173),(16979,14175),(16980,14178),(16981,14179),(16982,14180),(16983,14181),(16984,14182),(16987,14183),(16988,14185),(16989,14186),(16990,14187),(16991,14188),(16992,14192),(16993,14193),(16994,14194),(16995,14195),(16996,14196),(16997,14197),(16999,14199),(17000,14200),(17001,14202),(17002,14203),(17003,14204),(17004,14205),(17005,14206),(17006,14207),(17007,14208),(17008,14209),(17009,14210),(17010,14211),(17012,14212),(17015,14213),(17016,14215),(17017,14217),(17018,14218),(17019,14219),(17020,14220),(17022,14221),(17025,14222),(17026,14224),(17027,14226),(17028,14227),(17030,14229),(17031,14230),(17032,14231),(17034,14232),(17036,14234),(17037,14235),(17040,14236),(17041,14238),(17042,14239),(17045,14240),(17046,14241),(17049,14242),(17050,14243),(17052,14247),(17053,14248),(17054,14249),(17055,14250),(17056,14251),(17058,14252),(17059,14253),(17060,14255),(17061,14258),(17062,14259),(17063,14260),(17064,14261),(17065,14262),(17066,14263),(17067,14264),(17069,14265),(17072,14266),(17073,14268),(17074,14270),(17075,14271),(17076,14272),(17077,14273),(17079,14274),(17082,14275),(17083,14277),(17084,14279),(17085,14282),(17086,14283),(17087,14284),(17089,14285),(17090,14289),(17093,14290),(17100,14291),(17104,14292),(17113,14293),(17118,14294),(17122,14295),(17130,14296),(17141,14297),(17154,14298),(17156,14299),(17164,14300),(17167,14301),(17173,14302),(17177,14303),(17178,14304),(17183,14305),(17187,14306),(17193,14307),(17198,14308),(17202,14309),(17216,14310),(17218,14311),(17223,14312),(17225,14313),(17229,14314),(17236,14315),(17241,14316),(17247,14317),(17248,14318),(17249,14320),(17251,14321)]
if __name__ == '__main__':
    _run_main(main, 2)
