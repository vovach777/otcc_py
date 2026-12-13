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
    _printf("  --use-rt                  Import shared otcc_rt.py runtime\n\n")
    _printf("Info:\n")
    _printf("  -h, --help                Show this help and exit\n")
    _printf("  --version                 Show version and ABI triplet (any-cpython-any-f64)\n")

def main(argc, argv):
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_parr, loc_dim, loc_pta, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, stat_loc_uid, last_decl_stat, block_depth, sl_buf, sl_len, sl_cap, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_len, id_tok, id_mac, ch_cls, scan_hhead, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_parr, glb_dim, glb_pta, glb_file, glb_line, glb_stat, glb_written, glb_esc, gesc_name, n_gesc, gesc_cap, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, td_name, td_bt, td_ptr, td_dim, td_pta, n_td, td_cap, last_td_ptr, last_td_dim, last_td_pta, dim_len, dim_stride, dim_next, n_dim, dim_cap, iv_buf, iv_len, iv_cap, stmt_elided, fn_cap, opt_no_inline, opt_float_eval_double, has_float, has_fp, has_heap, inc_stdint, inc_inttypes, f32_lit_off, n_f32_lit, f32_lit_cap, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_pdim, inl_ppta, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_dim, sub_pta, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, sw_st, sw_has_c, sw_sp, sw_inner_loop, sw_uid, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_heap_mb, opt_stack_mb, opt_mem_reserve_mb, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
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

_LMAP = [(308,429),(309,430),(310,431),(311,432),(312,434),(313,435),(315,436),(316,437),(318,440),(319,441),(320,442),(321,443),(322,445),(323,446),(325,447),(326,448),(328,451),(330,452),(331,453),(332,454),(333,456),(335,459),(337,460),(338,461),(339,462),(340,464),(342,467),(344,468),(345,469),(346,470),(347,472),(349,476),(350,477),(352,478),(353,479),(354,480),(356,481),(358,482),(359,484),(361,487),(362,488),(364,491),(365,492),(367,493),(369,494),(371,495),(373,496),(375,497),(377,498),(379,499),(381,500),(383,501),(385,502),(387,503),(389,504),(391,505),(393,506),(395,507),(397,508),(399,509),(401,512),(402,513),(403,514),(404,515),(406,516),(408,517),(410,518),(411,520),(412,521),(414,522),(416,523),(417,525),(418,526),(420,527),(422,528),(424,529),(426,530),(427,532),(428,533),(430,534),(432,535),(434,536),(435,538),(436,539),(438,540),(440,541),(442,542),(444,543),(446,544),(447,546),(451,547),(455,548),(456,549),(458,550),(460,551),(461,553),(465,554),(469,555),(473,556),(477,557),(481,558),(485,559),(487,562),(489,563),(490,564),(491,565),(492,566),(493,567),(494,568),(495,570),(496,572),(497,573),(498,574),(499,575),(500,576),(501,577),(502,578),(503,580),(504,581),(505,582),(506,583),(507,584),(508,585),(509,586),(510,587),(512,590),(514,591),(515,592),(516,593),(517,594),(518,595),(519,597),(520,598),(521,599),(522,600),(524,601),(525,603),(526,604),(527,605),(528,606),(529,607),(530,608),(531,609),(532,611),(533,612),(534,613),(535,614),(536,615),(537,616),(538,617),(539,618),(541,621),(543,622),(544,623),(545,624),(546,626),(547,627),(549,630),(550,631),(552,634),(554,635),(555,636),(556,637),(559,638),(560,639),(562,643),(564,644),(565,645),(566,646),(569,647),(570,648),(572,652),(573,653),(574,654),(575,655),(576,656),(581,657),(586,658),(587,660),(588,662),(590,663),(592,666),(593,667),(594,668),(597,671),(598,672),(599,673),(601,674),(603,675),(606,678),(607,679),(608,680),(610,681),(612,682),(614,683),(616,684),(619,687),(621,688),(622,689),(623,690),(624,691),(625,693),(626,694),(628,696),(630,700),(631,701),(632,702),(633,703),(634,704),(636,708),(637,709),(638,710),(639,711),(642,712),(643,714),(645,715),(647,718),(648,719),(649,720),(650,721),(651,722),(653,726),(654,727),(655,728),(656,729),(657,730),(659,734),(660,735),(661,738),(663,739),(665,740),(667,741),(669,742),(671,743),(673,744),(675,745),(677,746),(679,747),(681,748),(683,749),(685,750),(687,751),(689,752),(691,753),(693,754),(695,755),(697,756),(699,757),(701,758),(703,765),(704,766),(705,767),(706,768),(708,769),(709,771),(711,774),(713,775),(714,776),(717,778),(718,779),(720,783),(722,784),(723,785),(724,786),(725,787),(726,788),(727,790),(728,791),(729,792),(731,796),(732,797),(733,798),(734,799),(735,800),(737,804),(738,805),(739,806),(741,809),(743,810),(744,811),(745,812),(746,813),(748,815),(750,819),(752,820),(753,821),(754,822),(756,825),(757,826),(758,827),(759,828),(761,829),(762,831),(764,834),(766,835),(768,836),(769,837),(770,838),(771,839),(772,840),(773,842),(774,843),(776,847),(778,848),(780,849),(781,850),(782,851),(783,852),(784,853),(785,855),(786,856),(788,860),(789,861),(791,862),(793,863),(795,864),(799,865),(801,866),(803,867),(805,868),(807,869),(809,870),(811,871),(813,872),(815,873),(817,874),(819,875),(821,876),(823,877),(825,878),(827,879),(829,880),(831,881),(833,882),(835,883),(837,884),(839,885),(841,886),(843,887),(845,888),(847,889),(849,890),(852,891),(854,894),(856,895),(858,896),(859,897),(860,898),(861,899),(862,900),(863,901),(864,903),(865,904),(866,905),(867,906),(868,907),(870,910),(872,911),(873,912),(874,913),(876,914),(877,916),(878,917),(879,918),(880,919),(881,921),(882,922),(883,923),(884,924),(885,925),(887,928),(888,929),(889,930),(890,931),(891,932),(892,933),(893,934),(894,936),(896,939),(897,940),(898,941),(899,942),(900,943),(901,944),(902,945),(903,946),(905,947),(906,949),(907,950),(908,951),(909,952),(910,953),(911,956),(912,957),(913,959),(914,960),(915,961),(916,962),(917,964),(918,965),(919,967),(920,968),(921,969),(922,970),(923,971),(924,974),(926,977),(927,978),(928,979),(929,980),(930,981),(931,982),(932,984),(934,985),(935,986),(936,988),(937,989),(938,990),(939,991),(940,992),(941,995),(943,996),(945,999),(946,1000),(947,1001),(948,1002),(949,1003),(950,1004),(952,1008),(953,1009),(954,1010),(955,1011),(956,1012),(958,1014),(960,1018),(961,1019),(962,1020),(963,1021),(964,1022),(966,1023),(967,1025),(969,1028),(970,1029),(971,1030),(972,1031),(973,1032),(974,1033),(977,1034),(980,1035),(983,1036),(986,1037),(989,1038),(990,1039),(991,1040),(992,1041),(994,1042),(995,1043),(997,1045),(998,1047),(999,1049),(1001,1052),(1002,1053),(1003,1054),(1004,1055),(1006,1059),(1007,1060),(1009,1061),(1011,1062),(1013,1063),(1015,1066),(1016,1067),(1018,1068),(1020,1071),(1021,1072),(1023,1073),(1025,1074),(1027,1075),(1029,1078),(1030,1079),(1032,1080),(1034,1081),(1036,1084),(1037,1085),(1039,1088),(1041,1089),(1042,1090),(1043,1091),(1045,1092),(1047,1093),(1049,1094),(1051,1095),(1053,1096),(1055,1097),(1057,1098),(1058,1099),(1059,1100),(1060,1101),(1061,1102),(1062,1103),(1063,1104),(1064,1106),(1065,1108),(1066,1109),(1067,1110),(1068,1111),(1069,1112),(1070,1114),(1071,1116),(1073,1120),(1074,1121),(1075,1122),(1076,1123),(1078,1124),(1079,1126),(1081,1129),(1082,1130),(1083,1131),(1085,1132),(1087,1135),(1089,1136),(1090,1137),(1091,1138),(1092,1139),(1093,1140),(1094,1141),(1095,1143),(1096,1144),(1097,1145),(1098,1146),(1099,1147),(1100,1148),(1101,1149),(1102,1151),(1103,1152),(1104,1153),(1105,1154),(1106,1155),(1107,1156),(1108,1157),(1109,1158),(1111,1161),(1112,1162),(1113,1163),(1114,1164),(1117,1165),(1118,1166),(1119,1167),(1120,1168),(1123,1169),(1124,1170),(1126,1173),(1127,1174),(1128,1175),(1131,1178),(1133,1179),(1136,1182),(1138,1183),(1140,1184),(1141,1185),(1142,1186),(1144,1190),(1146,1191),(1147,1192),(1148,1193),(1149,1194),(1150,1196),(1151,1197),(1153,1200),(1155,1201),(1157,1202),(1158,1203),(1159,1204),(1160,1205),(1161,1206),(1163,1210),(1165,1211),(1166,1212),(1167,1213),(1168,1214),(1169,1215),(1170,1217),(1171,1218),(1172,1219),(1173,1220),(1174,1222),(1175,1223),(1176,1224),(1177,1225),(1178,1227),(1179,1228),(1180,1229),(1181,1230),(1183,1231),(1184,1233),(1185,1234),(1187,1236),(1188,1237),(1189,1238),(1190,1240),(1191,1242),(1193,1246),(1194,1247),(1196,1248),(1197,1249),(1199,1250),(1201,1251),(1203,1256),(1205,1257),(1206,1258),(1208,1259),(1209,1260),(1210,1261),(1211,1263),(1212,1264),(1213,1265),(1214,1266),(1215,1267),(1217,1268),(1218,1269),(1219,1270),(1220,1271),(1221,1273),(1222,1274),(1223,1276),(1224,1277),(1225,1278),(1226,1279),(1227,1280),(1228,1282),(1229,1283),(1230,1284),(1231,1285),(1232,1286),(1233,1287),(1234,1289),(1236,1291),(1237,1292),(1238,1294),(1239,1295),(1240,1296),(1241,1298),(1242,1299),(1244,1300),(1245,1301),(1246,1303),(1247,1304),(1248,1305),(1249,1306),(1250,1307),(1251,1308),(1252,1309),(1253,1310),(1254,1311),(1255,1312),(1256,1314),(1257,1315),(1258,1316),(1259,1317),(1260,1319),(1262,1320),(1263,1321),(1264,1322),(1265,1323),(1266,1324),(1267,1325),(1268,1327),(1269,1328),(1270,1329),(1271,1331),(1274,1333),(1275,1334),(1276,1335),(1277,1336),(1278,1339),(1279,1340),(1280,1341),(1281,1342),(1284,1343),(1285,1344),(1286,1346),(1287,1347),(1288,1348),(1289,1350),(1290,1351),(1291,1352),(1292,1354),(1293,1355),(1294,1357),(1295,1358),(1296,1359),(1297,1360),(1298,1361),(1299,1362),(1300,1363),(1301,1364),(1302,1365),(1303,1366),(1304,1367),(1305,1369),(1306,1370),(1307,1371),(1308,1373),(1309,1374),(1310,1375),(1311,1376),(1312,1377),(1313,1378),(1314,1379),(1315,1380),(1316,1382),(1317,1384),(1318,1385),(1319,1387),(1320,1388),(1321,1389),(1322,1391),(1323,1392),(1325,1395),(1327,1396),(1328,1397),(1330,1398),(1331,1399),(1332,1400),(1333,1402),(1334,1403),(1335,1404),(1336,1405),(1337,1406),(1339,1407),(1340,1409),(1343,1410),(1346,1411),(1351,1412),(1353,1415),(1355,1416),(1356,1417),(1357,1418),(1358,1419),(1359,1420),(1361,1421),(1362,1422),(1363,1423),(1364,1424),(1365,1425),(1366,1426),(1368,1427),(1369,1428),(1370,1429),(1373,1430),(1375,1432),(1376,1433),(1377,1434),(1378,1435),(1379,1437),(1380,1438),(1381,1439),(1382,1440),(1383,1441),(1385,1443),(1386,1446),(1388,1448),(1389,1451),(1390,1452),(1392,1455),(1394,1456),(1395,1457),(1396,1458),(1397,1459),(1398,1460),(1400,1461),(1401,1462),(1402,1463),(1403,1464),(1404,1465),(1405,1466),(1407,1467),(1408,1468),(1409,1469),(1411,1471),(1412,1473),(1414,1475),(1415,1478),(1416,1479),(1418,1482),(1420,1483),(1421,1484),(1422,1485),(1423,1486),(1424,1487),(1426,1488),(1427,1489),(1428,1490),(1429,1491),(1430,1492),(1431,1493),(1433,1494),(1436,1495),(1437,1496),(1438,1497),(1439,1498),(1440,1499),(1442,1500),(1445,1501),(1447,1503),(1448,1506),(1449,1507),(1451,1510),(1453,1511),(1454,1512),(1455,1513),(1456,1514),(1457,1515),(1459,1516),(1460,1517),(1461,1518),(1462,1519),(1465,1520),(1468,1521),(1471,1522),(1475,1523),(1476,1524),(1477,1525),(1478,1526),(1479,1527),(1481,1528),(1483,1529),(1486,1530),(1488,1532),(1490,1533),(1492,1534),(1495,1535),(1496,1537),(1497,1539),(1498,1540),(1500,1543),(1502,1544),(1503,1545),(1504,1546),(1505,1547),(1506,1548),(1508,1549),(1509,1550),(1510,1551),(1511,1552),(1512,1553),(1513,1554),(1514,1555),(1515,1556),(1516,1557),(1517,1558),(1518,1559),(1519,1560),(1521,1562),(1522,1565),(1523,1566),(1525,1569),(1527,1570),(1528,1571),(1529,1572),(1530,1573),(1531,1574),(1533,1575),(1534,1576),(1535,1577),(1536,1578),(1537,1579),(1538,1580),(1539,1581),(1541,1583),(1542,1586),(1543,1587),(1545,1590),(1547,1591),(1548,1592),(1549,1593),(1550,1594),(1551,1595),(1553,1596),(1554,1597),(1555,1598),(1556,1599),(1557,1600),(1559,1602),(1560,1605),(1561,1606),(1563,1609),(1565,1610),(1566,1611),(1567,1612),(1568,1613),(1569,1614),(1571,1615),(1572,1616),(1573,1617),(1574,1618),(1575,1619),(1576,1620),(1577,1621),(1579,1623),(1580,1626),(1581,1627),(1583,1630),(1585,1631),(1586,1632),(1587,1633),(1588,1634),(1589,1635),(1591,1636),(1592,1637),(1593,1638),(1594,1639),(1595,1640),(1596,1641),(1598,1642),(1599,1643),(1600,1644),(1601,1645),(1603,1647),(1604,1650),(1605,1651),(1607,1654),(1609,1655),(1610,1656),(1611,1657),(1612,1658),(1613,1659),(1615,1660),(1616,1661),(1617,1662),(1618,1663),(1619,1664),(1620,1665),(1622,1666),(1623,1667),(1624,1668),(1625,1669),(1627,1671),(1628,1674),(1629,1675),(1631,1678),(1633,1679),(1634,1680),(1635,1681),(1637,1682),(1638,1683),(1639,1684),(1640,1685),(1641,1686),(1643,1687),(1644,1688),(1645,1689),(1646,1690),(1648,1691),(1649,1692),(1650,1693),(1651,1694),(1652,1696),(1653,1697),(1655,1698),(1656,1699),(1657,1700),(1658,1701),(1659,1702),(1660,1704),(1661,1705),(1663,1708),(1665,1709),(1666,1710),(1667,1711),(1668,1713),(1670,1716),(1672,1717),(1673,1718),(1674,1719),(1675,1720),(1676,1721),(1677,1722),(1678,1723),(1679,1724),(1680,1725),(1681,1726),(1682,1727),(1683,1728),(1684,1729),(1685,1730),(1686,1731),(1687,1732),(1688,1733),(1689,1736),(1690,1738),(1691,1739),(1692,1740),(1693,1741),(1694,1742),(1695,1743),(1697,1744),(1698,1745),(1699,1747),(1700,1748),(1701,1749),(1702,1750),(1703,1751),(1706,1752),(1707,1753),(1708,1754),(1710,1755),(1711,1756),(1712,1758),(1713,1759),(1714,1760),(1715,1761),(1716,1762),(1717,1763),(1719,1764),(1720,1765),(1721,1768),(1722,1769),(1723,1770),(1725,1771),(1726,1772),(1727,1774),(1728,1776),(1729,1777),(1730,1778),(1731,1779),(1732,1780),(1734,1781),(1735,1782),(1736,1783),(1738,1785),(1739,1786),(1742,1788),(1743,1790),(1744,1791),(1746,1795),(1748,1796),(1749,1797),(1750,1798),(1751,1799),(1752,1800),(1753,1801),(1754,1802),(1755,1803),(1756,1804),(1757,1805),(1760,1807),(1761,1808),(1764,1810),(1765,1811),(1766,1812),(1767,1813),(1769,1814),(1770,1816),(1771,1817),(1772,1818),(1775,1819),(1777,1821),(1778,1822),(1779,1824),(1780,1826),(1781,1827),(1782,1828),(1785,1829),(1787,1830),(1788,1831),(1789,1832),(1792,1833),(1793,1834),(1794,1835),(1797,1836),(1798,1837),(1799,1838),(1800,1841),(1801,1843),(1804,1844),(1805,1845),(1806,1847),(1807,1848),(1808,1849),(1809,1850),(1810,1851),(1811,1853),(1815,1854),(1819,1855),(1820,1856),(1821,1857),(1822,1858),(1823,1859),(1824,1860),(1825,1861),(1826,1862),(1827,1863),(1828,1864),(1829,1868),(1833,1869),(1834,1870),(1835,1871),(1836,1872),(1838,1877),(1839,1878),(1840,1879),(1841,1880),(1843,1881),(1844,1883),(1846,1886),(1847,1887),(1848,1888),(1849,1889),(1852,1890),(1853,1891),(1855,1894),(1857,1895),(1859,1896),(1860,1897),(1862,1898),(1864,1899),(1866,1900),(1868,1901),(1870,1902),(1872,1903),(1874,1904),(1876,1905),(1878,1906),(1880,1907),(1882,1908),(1884,1909),(1885,1910),(1886,1911),(1887,1912),(1888,1914),(1889,1915),(1890,1916),(1891,1917),(1892,1918),(1893,1919),(1894,1920),(1895,1921),(1896,1922),(1897,1923),(1898,1924),(1899,1925),(1900,1927),(1901,1928),(1902,1929),(1903,1930),(1904,1931),(1905,1932),(1906,1933),(1907,1934),(1908,1935),(1909,1936),(1910,1937),(1911,1938),(1912,1940),(1913,1941),(1914,1942),(1915,1943),(1916,1944),(1917,1945),(1918,1946),(1919,1947),(1920,1948),(1921,1949),(1922,1950),(1923,1951),(1924,1953),(1925,1954),(1926,1955),(1927,1956),(1928,1957),(1929,1958),(1930,1959),(1932,1962),(1933,1963),(1934,1964),(1938,1965),(1939,1966),(1942,1967),(1943,1968),(1944,1969),(1945,1970),(1946,1971),(1949,1972),(1950,1973),(1951,1974),(1952,1975),(1953,1976),(1955,1979),(1957,1980),(1958,1981),(1960,1982),(1961,1983),(1962,1984),(1963,1985),(1964,1986),(1965,1987),(1966,1988),(1967,1989),(1968,1990),(1969,1991),(1970,1992),(1971,1993),(1972,1994),(1973,1995),(1974,1996),(1975,1997),(1976,1998),(1977,1999),(1978,2000),(1979,2001),(1981,2005),(1983,2006),(1984,2007),(1985,2008),(1986,2009),(1987,2010),(1988,2011),(1989,2012),(1990,2013),(1991,2014),(1992,2015),(1993,2016),(1994,2017),(1995,2019),(1996,2020),(1997,2021),(1998,2022),(1999,2023),(2000,2024),(2001,2025),(2002,2026),(2003,2027),(2004,2028),(2005,2029),(2006,2031),(2007,2032),(2008,2033),(2009,2034),(2010,2035),(2011,2036),(2013,2037),(2014,2038),(2015,2039),(2016,2040),(2017,2041),(2018,2043),(2019,2044),(2020,2045),(2021,2046),(2022,2047),(2023,2048),(2024,2049),(2025,2050),(2026,2051),(2027,2052),(2030,2054),(2031,2057),(2032,2058),(2033,2059),(2034,2060),(2035,2061),(2036,2063),(2037,2064),(2039,2065),(2040,2066),(2041,2067),(2042,2068),(2043,2069),(2044,2070),(2045,2071),(2047,2073),(2048,2074),(2049,2075),(2050,2076),(2051,2077),(2052,2078),(2053,2079),(2055,2081),(2056,2082),(2057,2083),(2058,2084),(2059,2085),(2060,2086),(2061,2087),(2062,2088),(2065,2090),(2066,2091),(2069,2093),(2070,2094),(2071,2095),(2072,2096),(2074,2097),(2075,2099),(2079,2100),(2081,2101),(2082,2103),(2083,2104),(2084,2105),(2086,2106),(2087,2107),(2088,2108),(2089,2109),(2090,2110),(2091,2111),(2092,2112),(2093,2115),(2094,2117),(2095,2118),(2096,2120),(2098,2121),(2099,2122),(2100,2123),(2102,2127),(2103,2128),(2104,2129),(2105,2130),(2106,2131),(2107,2133),(2108,2134),(2109,2135),(2110,2136),(2111,2137),(2112,2138),(2113,2139),(2114,2140),(2115,2141),(2116,2142),(2117,2143),(2118,2145),(2119,2146),(2120,2147),(2122,2148),(2123,2151),(2124,2152),(2125,2153),(2126,2154),(2128,2155),(2129,2157),(2130,2158),(2131,2159),(2132,2160),(2133,2161),(2134,2163),(2135,2165),(2136,2166),(2137,2167),(2138,2168),(2139,2169),(2140,2171),(2141,2174),(2142,2175),(2143,2176),(2144,2177),(2145,2178),(2146,2179),(2148,2180),(2149,2182),(2150,2183),(2151,2184),(2152,2185),(2155,2186),(2156,2187),(2158,2188),(2159,2189),(2160,2191),(2161,2192),(2162,2194),(2163,2195),(2164,2196),(2165,2197),(2166,2198),(2168,2199),(2170,2200),(2171,2201),(2173,2202),(2174,2203),(2175,2204),(2176,2206),(2177,2207),(2178,2208),(2179,2209),(2180,2210),(2181,2211),(2182,2212),(2183,2213),(2184,2215),(2185,2216),(2186,2217),(2187,2218),(2188,2219),(2189,2220),(2191,2221),(2192,2222),(2193,2223),(2194,2225),(2195,2226),(2196,2228),(2197,2229),(2201,2230),(2204,2231),(2206,2232),(2208,2233),(2212,2234),(2214,2235),(2215,2236),(2216,2237),(2217,2238),(2221,2239),(2224,2240),(2226,2241),(2228,2242),(2229,2243),(2230,2244),(2231,2245),(2232,2246),(2233,2247),(2234,2248),(2235,2249),(2236,2251),(2237,2252),(2239,2253),(2240,2254),(2241,2255),(2242,2256),(2243,2257),(2244,2259),(2245,2263),(2247,2266),(2248,2267),(2250,2268),(2252,2269),(2254,2270),(2256,2271),(2258,2274),(2259,2275),(2261,2276),(2263,2277),(2265,2278),(2267,2279),(2269,2282),(2271,2283),(2272,2284),(2277,2285),(2278,2287),(2279,2288),(2280,2289),(2281,2290),(2282,2291),(2283,2292),(2284,2293),(2285,2294),(2286,2296),(2287,2297),(2290,2298),(2291,2299),(2292,2300),(2293,2301),(2295,2303),(2296,2304),(2297,2305),(2298,2306),(2300,2310),(2302,2311),(2303,2312),(2304,2313),(2305,2314),(2306,2315),(2307,2316),(2309,2319),(2311,2320),(2312,2321),(2315,2322),(2321,2325),(2322,2326),(2324,2327),(2326,2330),(2327,2331),(2329,2332),(2331,2335),(2332,2336),(2334,2337),(2336,2340),(2337,2341),(2338,2342),(2339,2343),(2341,2345),(2343,2349),(2344,2350),(2346,2353),(2348,2354),(2349,2355),(2350,2356),(2351,2357),(2352,2358),(2354,2360),(2355,2362),(2356,2364),(2357,2365),(2358,2366),(2359,2367),(2360,2368),(2361,2369),(2362,2370),(2363,2371),(2364,2372),(2365,2373),(2366,2374),(2367,2376),(2369,2378),(2370,2380),(2371,2382),(2372,2383),(2373,2384),(2374,2385),(2375,2386),(2377,2387),(2379,2388),(2380,2390),(2381,2391),(2382,2392),(2383,2393),(2384,2394),(2385,2395),(2386,2396),(2387,2397),(2388,2398),(2389,2400),(2390,2401),(2391,2403),(2392,2404),(2393,2405),(2394,2407),(2395,2408),(2396,2409),(2397,2411),(2398,2412),(2400,2413),(2401,2415),(2402,2416),(2403,2417),(2404,2418),(2406,2419),(2407,2421),(2409,2422),(2410,2424),(2411,2427),(2412,2430),(2413,2431),(2414,2432),(2415,2433),(2416,2434),(2417,2435),(2418,2436),(2419,2437),(2420,2438),(2422,2439),(2424,2441),(2425,2442),(2426,2443),(2427,2444),(2428,2446),(2429,2447),(2430,2448),(2431,2449),(2432,2450),(2433,2451),(2434,2454),(2435,2455),(2436,2456),(2437,2457),(2438,2458),(2439,2459),(2440,2461),(2441,2462),(2442,2463),(2443,2466),(2444,2467),(2445,2468),(2446,2469),(2447,2470),(2450,2471),(2452,2473),(2453,2474),(2454,2475),(2455,2476),(2456,2477),(2457,2479),(2458,2480),(2459,2481),(2460,2482),(2461,2483),(2462,2484),(2463,2485),(2464,2486),(2465,2487),(2466,2488),(2467,2489),(2468,2490),(2469,2491),(2470,2492),(2473,2493),(2474,2494),(2476,2495),(2477,2496),(2478,2497),(2479,2499),(2480,2500),(2481,2501),(2482,2502),(2483,2503),(2484,2504),(2485,2505),(2486,2506),(2487,2507),(2490,2508),(2491,2509),(2493,2510),(2494,2511),(2495,2512),(2497,2515),(2498,2516),(2499,2517),(2501,2518),(2502,2519),(2503,2520),(2506,2521),(2507,2522),(2508,2523),(2509,2524),(2510,2525),(2512,2526),(2513,2527),(2514,2528),(2515,2531),(2517,2532),(2518,2533),(2519,2534),(2520,2535),(2521,2536),(2522,2537),(2523,2538),(2526,2539),(2529,2540),(2530,2541),(2533,2542),(2534,2544),(2535,2545),(2536,2546),(2537,2547),(2538,2549),(2539,2550),(2540,2551),(2541,2552),(2542,2553),(2543,2554),(2545,2556),(2546,2557),(2549,2558),(2553,2559),(2556,2560),(2558,2562),(2560,2564),(2561,2565),(2562,2566),(2563,2567),(2564,2568),(2567,2569),(2568,2570),(2569,2571),(2570,2572),(2571,2573),(2573,2574),(2575,2575),(2578,2576),(2580,2578),(2582,2579),(2585,2580),(2586,2583),(2587,2584),(2588,2588),(2589,2589),(2590,2590),(2591,2591),(2592,2592),(2593,2593),(2595,2595),(2596,2596),(2597,2598),(2599,2599),(2601,2600),(2602,2601),(2603,2602),(2604,2603),(2605,2604),(2606,2608),(2607,2609),(2608,2610),(2609,2611),(2610,2612),(2611,2613),(2612,2614),(2613,2615),(2614,2616),(2615,2617),(2617,2618),(2618,2620),(2619,2621),(2620,2622),(2622,2623),(2623,2625),(2624,2626),(2626,2628),(2627,2629),(2629,2630),(2630,2632),(2631,2634),(2633,2635),(2634,2636),(2635,2637),(2636,2638),(2638,2639),(2640,2640),(2641,2642),(2642,2643),(2643,2644),(2644,2645),(2645,2646),(2646,2647),(2647,2648),(2648,2649),(2649,2651),(2650,2652),(2652,2653),(2653,2655),(2654,2656),(2655,2657),(2656,2658),(2658,2659),(2659,2661),(2661,2662),(2662,2664),(2663,2666),(2664,2667),(2665,2668),(2666,2670),(2667,2671),(2668,2672),(2669,2673),(2670,2674),(2671,2675),(2672,2676),(2674,2677),(2675,2678),(2676,2679),(2677,2681),(2678,2682),(2679,2683),(2680,2684),(2681,2685),(2682,2686),(2683,2687),(2684,2688),(2685,2689),(2686,2690),(2687,2691),(2689,2692),(2692,2694),(2693,2696),(2694,2698),(2695,2699),(2696,2700),(2697,2701),(2698,2702),(2699,2703),(2700,2704),(2701,2705),(2702,2706),(2703,2707),(2704,2708),(2705,2709),(2706,2710),(2708,2711),(2709,2712),(2710,2714),(2711,2716),(2712,2718),(2713,2719),(2714,2723),(2715,2724),(2716,2725),(2717,2726),(2718,2727),(2719,2728),(2721,2729),(2724,2730),(2725,2731),(2726,2732),(2727,2734),(2728,2735),(2729,2736),(2730,2737),(2731,2738),(2732,2739),(2733,2740),(2734,2741),(2735,2742),(2736,2743),(2739,2744),(2742,2746),(2744,2747),(2745,2748),(2746,2749),(2747,2752),(2750,2753),(2751,2754),(2752,2755),(2753,2758),(2754,2759),(2755,2760),(2756,2761),(2757,2762),(2758,2763),(2759,2764),(2760,2765),(2761,2767),(2762,2768),(2763,2769),(2764,2770),(2765,2771),(2766,2772),(2767,2773),(2768,2774),(2769,2775),(2770,2776),(2771,2777),(2772,2780),(2773,2781),(2774,2782),(2775,2786),(2776,2787),(2778,2788),(2782,2789),(2786,2790),(2790,2791),(2794,2792),(2798,2793),(2802,2794),(2803,2795),(2805,2796),(2809,2797),(2813,2798),(2817,2799),(2821,2800),(2825,2801),(2829,2802),(2833,2803),(2837,2804),(2841,2805),(2845,2806),(2849,2807),(2853,2808),(2857,2809),(2861,2811),(2862,2812),(2863,2813),(2865,2817),(2866,2818),(2867,2819),(2868,2820),(2869,2821),(2870,2822),(2871,2823),(2872,2824),(2873,2825),(2874,2827),(2876,2833),(2877,2834),(2878,2835),(2879,2836),(2881,2837),(2882,2839),(2884,2842),(2886,2843),(2887,2844),(2888,2845),(2889,2846),(2890,2847),(2891,2848),(2892,2849),(2893,2851),(2894,2852),(2895,2853),(2896,2854),(2897,2855),(2898,2856),(2900,2859),(2902,2860),(2903,2861),(2904,2862),(2905,2863),(2906,2864),(2907,2866),(2908,2867),(2909,2868),(2910,2869),(2911,2870),(2913,2873),(2914,2874),(2916,2875),(2918,2878),(2919,2879),(2920,2880),(2921,2881),(2922,2882),(2923,2883),(2924,2885),(2926,2888),(2927,2889),(2929,2890),(2931,2891),(2933,2894),(2934,2895),(2935,2896),(2937,2898),(2938,2899),(2939,2900),(2941,2904),(2942,2905),(2943,2906),(2948,2907),(2950,2909),(2955,2910),(2956,2911),(2957,2912),(2959,2916),(2961,2917),(2962,2918),(2963,2919),(2964,2921),(2966,2924),(2967,2925),(2969,2926),(2971,2927),(2973,2928),(2975,2929),(2977,2932),(2978,2933),(2980,2934),(2982,2935),(2984,2938),(2985,2939),(2987,2942),(2988,2943),(2990,2946),(2991,2947),(2993,2948),(2995,2949),(2997,2952),(2998,2953),(3000,2954),(3002,2955),(3004,2956),(3006,2957),(3008,2958),(3010,2959),(3012,2962),(3013,2963),(3015,2964),(3017,2965),(3018,2966),(3020,2967),(3022,2968),(3024,2969),(3026,2970),(3028,2973),(3029,2974),(3031,2977),(3032,2978),(3034,2981),(3035,2982),(3037,2985),(3038,2986),(3040,2989),(3041,2990),(3043,2993),(3044,2994),(3045,2995),(3046,2996),(3047,2997),(3048,2999),(3050,3002),(3051,3003),(3053,3004),(3054,3005),(3056,3006),(3058,3007),(3060,3008),(3062,3009),(3064,3010),(3066,3011),(3068,3012),(3069,3013),(3070,3014),(3071,3015),(3073,3016),(3075,3017),(3077,3018),(3078,3020),(3080,3023),(3081,3024),(3082,3025),(3083,3026),(3084,3028),(3085,3029),(3086,3030),(3088,3033),(3089,3034),(3090,3035),(3091,3036),(3092,3038),(3097,3039),(3098,3040),(3099,3041),(3101,3044),(3102,3045),(3104,3046),(3106,3047),(3108,3048),(3110,3051),(3111,3052),(3113,3053),(3115,3054),(3117,3055),(3119,3058),(3120,3059),(3122,3060),(3125,3061),(3127,3064),(3128,3065),(3130,3066),(3133,3067),(3135,3070),(3136,3071),(3137,3072),(3143,3073),(3144,3075),(3145,3076),(3150,3077),(3151,3079),(3152,3080),(3156,3081),(3157,3083),(3160,3084),(3164,3087),(3165,3088),(3166,3089),(3167,3090),(3168,3091),(3173,3092),(3174,3094),(3175,3095),(3179,3096),(3180,3099),(3184,3100),(3185,3101),(3187,3104),(3188,3105),(3189,3106),(3190,3107),(3194,3108),(3195,3109),(3196,3110),(3197,3112),(3198,3113),(3201,3114),(3202,3115),(3203,3116),(3204,3118),(3205,3119),(3207,3120),(3208,3121),(3209,3122),(3210,3124),(3211,3125),(3212,3126),(3213,3127),(3214,3128),(3216,3129),(3217,3130),(3221,3132),(3225,3133),(3227,3135),(3228,3136),(3229,3138),(3230,3139),(3232,3140),(3234,3141),(3238,3142),(3239,3144),(3240,3145),(3245,3146),(3247,3147),(3248,3148),(3252,3150),(3256,3151),(3258,3153),(3259,3154),(3260,3156),(3264,3157),(3265,3158),(3267,3161),(3268,3162),(3269,3163),(3273,3164),(3274,3165),(3276,3166),(3277,3167),(3279,3170),(3281,3171),(3282,3172),(3283,3173),(3285,3174),(3286,3176),(3287,3177),(3288,3178),(3289,3180),(3290,3181),(3291,3182),(3293,3185),(3295,3186),(3296,3187),(3297,3188),(3300,3189),(3301,3190),(3302,3191),(3304,3192),(3306,3195),(3307,3196),(3308,3197),(3309,3198),(3310,3200),(3311,3201),(3312,3202),(3316,3204),(3321,3208),(3322,3209),(3324,3212),(3325,3213),(3327,3217),(3328,3218),(3330,3219),(3332,3220),(3334,3224),(3335,3225),(3337,3226),(3339,3227),(3340,3228),(3341,3229),(3343,3230),(3344,3231),(3345,3232),(3346,3233),(3347,3234),(3348,3235),(3349,3236),(3351,3237),(3353,3238),(3354,3240),(3355,3241),(3356,3242),(3357,3243),(3358,3244),(3359,3245),(3360,3246),(3362,3247),(3364,3249),(3366,3252),(3367,3253),(3369,3254),(3371,3255),(3372,3256),(3373,3257),(3374,3258),(3375,3259),(3376,3260),(3378,3261),(3379,3263),(3381,3264),(3383,3265),(3385,3269),(3386,3270),(3388,3273),(3389,3274),(3391,3275),(3393,3278),(3394,3279),(3396,3280),(3397,3281),(3399,3282),(3401,3285),(3402,3286),(3403,3287),(3404,3288),(3406,3289),(3408,3290),(3409,3292),(3411,3293),(3413,3296),(3414,3297),(3416,3298),(3417,3299),(3418,3300),(3420,3301),(3422,3302),(3423,3304),(3425,3305),(3426,3306),(3428,3309),(3429,3310),(3431,3311),(3433,3312),(3435,3315),(3436,3316),(3438,3317),(3440,3318),(3442,3321),(3443,3322),(3445,3323),(3447,3324),(3449,3327),(3450,3328),(3452,3329),(3454,3332),(3455,3333),(3456,3334),(3458,3335),(3460,3336),(3462,3339),(3464,3340),(3465,3341),(3466,3342),(3467,3343),(3469,3345),(3470,3346),(3471,3347),(3473,3351),(3474,3352),(3475,3353),(3476,3354),(3477,3355),(3478,3356),(3479,3357),(3480,3358),(3481,3360),(3483,3364),(3484,3365),(3485,3366),(3486,3367),(3487,3368),(3488,3369),(3489,3370),(3490,3371),(3491,3373),(3493,3377),(3494,3378),(3499,3379),(3502,3380),(3504,3381),(3505,3382),(3506,3383),(3508,3385),(3509,3386),(3510,3387),(3512,3391),(3513,3392),(3516,3393),(3519,3394),(3520,3395),(3521,3396),(3522,3397),(3524,3399),(3525,3400),(3526,3401),(3528,3405),(3529,3406),(3534,3407),(3537,3408),(3539,3409),(3540,3410),(3541,3411),(3543,3413),(3544,3414),(3545,3415),(3547,3419),(3548,3420),(3551,3421),(3554,3422),(3555,3423),(3556,3424),(3557,3425),(3559,3427),(3560,3428),(3561,3429),(3563,3434),(3565,3435),(3566,3436),(3567,3437),(3568,3438),(3572,3439),(3573,3440),(3574,3441),(3580,3442),(3582,3444),(3583,3445),(3584,3446),(3585,3447),(3587,3450),(3588,3451),(3592,3452),(3593,3453),(3594,3454),(3597,3455),(3598,3456),(3599,3457),(3604,3458),(3608,3459),(3610,3461),(3611,3462),(3612,3463),(3613,3464),(3614,3465),(3615,3466),(3616,3467),(3617,3468),(3618,3469),(3620,3474),(3621,3475),(3622,3476),(3623,3477),(3624,3478),(3627,3479),(3628,3480),(3634,3482),(3639,3483),(3640,3484),(3643,3487),(3644,3488),(3647,3489),(3648,3490),(3651,3491),(3652,3492),(3660,3494),(3661,3495),(3666,3496),(3667,3497),(3669,3498),(3671,3499),(3674,3505),(3676,3506),(3677,3507),(3678,3508),(3679,3510),(3680,3511),(3681,3512),(3682,3513),(3684,3516),(3686,3517),(3688,3518),(3689,3519),(3690,3520),(3691,3521),(3693,3522),(3695,3523),(3697,3527),(3699,3528),(3700,3529),(3701,3530),(3702,3532),(3703,3533),(3706,3534),(3709,3535),(3710,3536),(3712,3537),(3713,3538),(3716,3539),(3717,3540),(3719,3541),(3722,3542),(3723,3543),(3724,3545),(3725,3546),(3727,3547),(3730,3548),(3731,3549),(3732,3551),(3733,3552),(3734,3553),(3737,3554),(3738,3555),(3740,3556),(3743,3557),(3744,3558),(3745,3560),(3746,3561),(3751,3562),(3754,3563),(3755,3564),(3756,3565),(3761,3567),(3762,3569),(3763,3570),(3764,3571),(3765,3573),(3766,3574),(3768,3575),(3769,3576),(3770,3577),(3771,3578),(3772,3579),(3773,3581),(3774,3582),(3775,3583),(3776,3584),(3781,3585),(3782,3587),(3783,3588),(3784,3589),(3785,3590),(3786,3591),(3787,3593),(3788,3594),(3790,3597),(3791,3598),(3792,3599),(3795,3600),(3796,3601),(3797,3603),(3798,3604),(3799,3605),(3800,3606),(3801,3608),(3802,3609),(3804,3610),(3805,3611),(3806,3612),(3807,3614),(3808,3615),(3809,3616),(3814,3617),(3815,3619),(3816,3620),(3818,3622),(3820,3626),(3821,3627),(3822,3628),(3823,3629),(3827,3630),(3828,3631),(3829,3632),(3833,3633),(3834,3634),(3835,3635),(3836,3637),(3837,3638),(3840,3639),(3841,3640),(3842,3641),(3843,3642),(3847,3643),(3848,3644),(3849,3646),(3850,3647),(3851,3648),(3852,3649),(3853,3650),(3854,3651),(3855,3652),(3857,3653),(3858,3654),(3863,3655),(3864,3656),(3866,3657),(3867,3658),(3868,3659),(3873,3660),(3874,3661),(3877,3662),(3882,3663),(3884,3665),(3886,3666),(3888,3668),(3889,3669),(3891,3670),(3895,3671),(3896,3672),(3898,3673),(3899,3675),(3900,3676),(3906,3677),(3907,3678),(3911,3680),(3916,3681),(3921,3682),(3922,3684),(3923,3685),(3925,3686),(3929,3687),(3930,3688),(3932,3689),(3933,3691),(3937,3692),(3938,3693),(3939,3694),(3943,3695),(3944,3696),(3946,3700),(3948,3701),(3949,3702),(3950,3703),(3951,3704),(3952,3705),(3953,3706),(3954,3707),(3955,3708),(3956,3710),(3957,3711),(3958,3712),(3959,3713),(3962,3714),(3963,3715),(3968,3716),(3973,3717),(3976,3718),(3978,3719),(3980,3720),(3981,3721),(3984,3722),(3987,3723),(3989,3724),(3994,3725),(3995,3726),(3996,3728),(3997,3729),(3999,3730),(4000,3731),(4001,3732),(4002,3733),(4006,3734),(4008,3735),(4009,3736),(4014,3737),(4019,3738),(4022,3739),(4024,3740),(4025,3741),(4026,3742),(4027,3743),(4030,3744),(4032,3745),(4035,3746),(4040,3747),(4041,3748),(4042,3750),(4043,3751),(4044,3752),(4045,3753),(4046,3754),(4049,3755),(4050,3756),(4052,3757),(4057,3758),(4062,3759),(4065,3760),(4070,3761),(4074,3762),(4075,3763),(4078,3764),(4079,3765),(4081,3766),(4086,3767),(4091,3768),(4094,3769),(4099,3770),(4103,3771),(4104,3772),(4107,3773),(4108,3774),(4110,3775),(4115,3776),(4120,3777),(4123,3778),(4128,3779),(4131,3780),(4136,3782),(4139,3783),(4140,3784),(4145,3785),(4150,3786),(4153,3787),(4158,3788),(4159,3790),(4160,3791),(4161,3792),(4163,3793),(4164,3794),(4165,3795),(4166,3796),(4167,3797),(4168,3798),(4170,3799),(4171,3800),(4172,3801),(4174,3806),(4176,3807),(4177,3808),(4178,3809),(4179,3810),(4180,3811),(4181,3812),(4182,3813),(4183,3814),(4184,3815),(4185,3816),(4186,3817),(4187,3818),(4188,3820),(4189,3821),(4190,3822),(4191,3823),(4192,3824),(4195,3825),(4196,3827),(4197,3828),(4203,3829),(4204,3831),(4205,3832),(4206,3833),(4207,3834),(4208,3835),(4211,3836),(4212,3837),(4213,3838),(4214,3839),(4215,3840),(4216,3841),(4222,3843),(4231,3844),(4233,3845),(4234,3846),(4237,3847),(4240,3848),(4242,3849),(4247,3850),(4248,3851),(4249,3854),(4250,3855),(4252,3856),(4253,3857),(4254,3858),(4255,3859),(4256,3861),(4257,3862),(4259,3863),(4261,3864),(4262,3865),(4263,3866),(4264,3867),(4276,3868),(4288,3869),(4300,3870),(4301,3871),(4302,3872),(4310,3874),(4318,3877),(4319,3878),(4320,3879),(4321,3880),(4322,3881),(4328,3883),(4337,3884),(4339,3885),(4340,3886),(4343,3887),(4345,3888),(4348,3889),(4353,3890),(4354,3891),(4355,3894),(4356,3895),(4357,3896),(4358,3897),(4359,3898),(4363,3899),(4364,3900),(4367,3901),(4371,3902),(4374,3904),(4378,3906),(4379,3907),(4380,3908),(4384,3909),(4385,3910),(4388,3911),(4392,3912),(4395,3914),(4399,3916),(4400,3917),(4401,3918),(4405,3919),(4406,3920),(4409,3921),(4413,3922),(4416,3924),(4420,3926),(4421,3927),(4427,3928),(4433,3929),(4439,3930),(4440,3931),(4441,3932),(4447,3933),(4448,3934),(4449,3935),(4450,3936),(4459,3937),(4460,3938),(4461,3939),(4465,3940),(4466,3941),(4470,3942),(4474,3943),(4477,3945),(4481,3947),(4482,3948),(4483,3949),(4492,3950),(4493,3951),(4494,3952),(4498,3953),(4499,3954),(4503,3955),(4507,3956),(4510,3958),(4514,3960),(4515,3961),(4519,3962),(4520,3963),(4525,3965),(4529,3967),(4530,3969),(4531,3970),(4532,3971),(4534,3972),(4535,3973),(4537,3976),(4538,3977),(4539,3978),(4540,3979),(4541,3980),(4542,3983),(4543,3984),(4544,3985),(4550,3987),(4559,3988),(4560,3989),(4561,3991),(4562,3992),(4563,3993),(4565,3994),(4566,3995),(4567,3996),(4568,3997),(4569,3998),(4570,3999),(4572,4000),(4573,4001),(4574,4002),(4576,4005),(4578,4006),(4579,4007),(4580,4008),(4581,4009),(4582,4010),(4583,4011),(4584,4012),(4585,4013),(4586,4014),(4587,4015),(4588,4016),(4589,4017),(4590,4018),(4591,4019),(4592,4020),(4593,4021),(4594,4022),(4595,4023),(4596,4024),(4597,4025),(4598,4026),(4599,4028),(4602,4029),(4604,4030),(4606,4031),(4608,4032),(4611,4033),(4614,4034),(4617,4035),(4622,4036),(4626,4037),(4629,4038),(4630,4039),(4631,4040),(4632,4041),(4633,4042),(4634,4043),(4635,4044),(4636,4045),(4637,4047),(4638,4049),(4640,4050),(4641,4051),(4642,4052),(4643,4053),(4644,4055),(4645,4056),(4646,4057),(4647,4058),(4648,4059),(4649,4060),(4650,4061),(4651,4062),(4652,4063),(4653,4064),(4654,4065),(4655,4066),(4656,4067),(4657,4068),(4658,4069),(4659,4070),(4660,4072),(4661,4074),(4663,4075),(4665,4076),(4667,4077),(4669,4078),(4671,4079),(4673,4080),(4675,4083),(4676,4084),(4681,4087),(4682,4088),(4687,4089),(4692,4090),(4693,4091),(4694,4092),(4698,4093),(4702,4094),(4708,4095),(4712,4098),(4713,4099),(4716,4100),(4719,4101),(4720,4102),(4721,4103),(4723,4104),(4725,4105),(4728,4106),(4730,4110),(4731,4111),(4732,4112),(4733,4113),(4735,4114),(4736,4116),(4738,4119),(4739,4120),(4740,4121),(4741,4122),(4743,4123),(4744,4125),(4746,4128),(4747,4129),(4748,4130),(4749,4131),(4751,4132),(4752,4134),(4754,4137),(4756,4138),(4758,4139),(4759,4140),(4760,4141),(4761,4143),(4763,4146),(4767,4147),(4768,4148),(4769,4149),(4770,4150),(4771,4151),(4772,4152),(4773,4153),(4774,4154),(4777,4155),(4780,4156),(4781,4157),(4782,4158),(4783,4159),(4784,4160),(4785,4161),(4786,4163),(4787,4164),(4791,4167),(4795,4168),(4796,4169),(4797,4170),(4798,4171),(4799,4172),(4800,4173),(4801,4174),(4802,4175),(4805,4176),(4808,4177),(4809,4178),(4810,4179),(4811,4180),(4812,4181),(4813,4182),(4814,4184),(4815,4185),(4819,4188),(4821,4189),(4822,4190),(4823,4191),(4824,4193),(4826,4196),(4827,4197),(4828,4198),(4832,4201),(4835,4202),(4838,4203),(4841,4204),(4843,4205),(4846,4206),(4852,4209),(4853,4210),(4854,4211),(4858,4214),(4859,4215),(4860,4216),(4864,4219),(4865,4220),(4868,4221),(4871,4222),(4872,4223),(4873,4224),(4875,4225),(4877,4226),(4880,4227),(4882,4230),(4884,4231),(4885,4232),(4886,4233),(4887,4234),(4889,4235),(4891,4236),(4893,4237),(4895,4238),(4897,4240),(4898,4241),(4899,4242),(4900,4243),(4901,4244),(4902,4245),(4903,4246),(4904,4247),(4905,4248),(4906,4249),(4907,4250),(4908,4251),(4909,4252),(4910,4253),(4911,4254),(4912,4256),(4913,4257),(4914,4258),(4915,4259),(4916,4260),(4917,4261),(4918,4262),(4919,4263),(4920,4264),(4921,4265),(4922,4266),(4923,4267),(4924,4268),(4926,4270),(4927,4271),(4928,4272),(4929,4274),(4930,4275),(4933,4278),(4934,4279),(4936,4282),(4937,4283),(4938,4284),(4939,4285),(4941,4286),(4942,4288),(4944,4291),(4945,4292),(4946,4293),(4947,4294),(4949,4295),(4950,4297),(4952,4300),(4954,4301),(4955,4302),(4956,4303),(4957,4304),(4958,4305),(4959,4306),(4960,4307),(4962,4308),(4963,4310),(4964,4311),(4965,4312),(4967,4313),(4969,4314),(4970,4316),(4971,4317),(4972,4318),(4973,4319),(4974,4320),(4977,4321),(4978,4323),(4980,4324),(4981,4325),(4982,4327),(4983,4328),(4984,4329),(4985,4330),(4986,4331),(4987,4332),(4989,4333),(4990,4334),(4991,4335),(4992,4336),(4993,4337),(4994,4338),(4995,4339),(4996,4340),(4997,4341),(4998,4342),(4999,4344),(5000,4345),(5001,4346),(5003,4347),(5004,4348),(5005,4349),(5006,4350),(5007,4351),(5008,4352),(5009,4353),(5010,4355),(5012,4358),(5013,4360),(5014,4361),(5015,4362),(5016,4365),(5020,4366),(5021,4367),(5022,4368),(5023,4370),(5025,4371),(5027,4375),(5028,4376),(5029,4377),(5030,4378),(5032,4380),(5033,4381),(5035,4382),(5037,4385),(5038,4386),(5039,4387),(5040,4388),(5041,4389),(5043,4391),(5044,4392),(5046,4393),(5047,4394),(5049,4395),(5051,4398),(5052,4399),(5053,4400),(5055,4401),(5056,4402),(5058,4403),(5060,4406),(5062,4407),(5063,4408),(5064,4409),(5065,4410),(5066,4411),(5067,4412),(5068,4413),(5069,4414),(5070,4415),(5071,4416),(5072,4417),(5073,4418),(5074,4420),(5075,4421),(5076,4422),(5077,4423),(5078,4424),(5079,4425),(5080,4427),(5081,4428),(5082,4429),(5083,4430),(5084,4431),(5085,4432),(5086,4433),(5088,4436),(5089,4437),(5090,4438),(5091,4439),(5092,4441),(5093,4442),(5095,4443),(5096,4444),(5097,4445),(5099,4447),(5100,4449),(5102,4452),(5104,4453),(5105,4454),(5106,4455),(5107,4456),(5108,4457),(5111,4458),(5112,4459),(5113,4460),(5114,4461),(5115,4462),(5116,4463),(5117,4464),(5118,4465),(5119,4466),(5120,4467),(5121,4468),(5122,4469),(5123,4470),(5124,4471),(5125,4472),(5126,4473),(5127,4474),(5128,4475),(5129,4476),(5130,4478),(5131,4479),(5132,4480),(5133,4481),(5134,4482),(5135,4484),(5136,4485),(5138,4486),(5139,4487),(5140,4488),(5141,4490),(5142,4491),(5144,4492),(5145,4493),(5146,4494),(5147,4496),(5148,4497),(5150,4498),(5151,4499),(5152,4500),(5153,4502),(5154,4503),(5155,4504),(5156,4505),(5157,4507),(5158,4508),(5159,4509),(5160,4511),(5161,4512),(5162,4513),(5163,4515),(5164,4516),(5166,4517),(5169,4518),(5170,4519),(5171,4520),(5172,4521),(5174,4522),(5175,4523),(5177,4524),(5179,4525),(5180,4528),(5181,4530),(5182,4531),(5183,4532),(5184,4533),(5185,4534),(5186,4535),(5187,4536),(5188,4537),(5189,4538),(5190,4540),(5191,4541),(5192,4544),(5193,4545),(5194,4546),(5195,4548),(5196,4549),(5197,4550),(5198,4552),(5199,4553),(5200,4554),(5201,4555),(5202,4556),(5203,4557),(5204,4558),(5205,4559),(5206,4561),(5207,4562),(5208,4563),(5209,4564),(5210,4565),(5211,4567),(5213,4570),(5214,4571),(5215,4572),(5216,4573),(5217,4574),(5218,4575),(5221,4576),(5222,4578),(5223,4579),(5224,4580),(5225,4581),(5226,4582),(5228,4584),(5230,4588),(5231,4589),(5232,4590),(5233,4592),(5234,4593),(5235,4595),(5237,4598),(5238,4599),(5239,4600),(5240,4601),(5242,4602),(5243,4604),(5245,4608),(5246,4609),(5247,4610),(5250,4611),(5252,4612),(5253,4613),(5254,4614),(5256,4615),(5258,4617),(5260,4618),(5262,4622),(5263,4623),(5265,4624),(5266,4625),(5267,4626),(5268,4629),(5270,4632),(5271,4633),(5272,4634),(5273,4635),(5275,4636),(5276,4638),(5278,4644),(5280,4645),(5281,4646),(5282,4647),(5283,4648),(5284,4649),(5285,4650),(5286,4651),(5287,4652),(5288,4653),(5289,4654),(5290,4655),(5291,4656),(5292,4657),(5293,4658),(5294,4659),(5295,4661),(5296,4662),(5297,4663),(5298,4664),(5299,4665),(5300,4666),(5301,4667),(5302,4668),(5303,4669),(5304,4670),(5305,4671),(5306,4672),(5307,4673),(5308,4674),(5309,4675),(5310,4676),(5311,4677),(5312,4679),(5313,4680),(5314,4681),(5315,4682),(5316,4683),(5317,4685),(5318,4686),(5319,4687),(5320,4688),(5321,4689),(5322,4691),(5323,4692),(5324,4693),(5325,4694),(5326,4695),(5327,4696),(5328,4697),(5329,4698),(5330,4699),(5331,4700),(5333,4701),(5335,4703),(5336,4704),(5338,4706),(5339,4707),(5340,4708),(5341,4709),(5343,4710),(5344,4711),(5346,4712),(5348,4713),(5349,4716),(5350,4718),(5351,4719),(5352,4720),(5353,4721),(5354,4722),(5355,4723),(5357,4724),(5358,4726),(5359,4727),(5360,4728),(5361,4729),(5366,4731),(5367,4734),(5368,4735),(5369,4736),(5370,4737),(5372,4738),(5373,4739),(5374,4740),(5375,4741),(5376,4742),(5377,4743),(5378,4744),(5379,4745),(5380,4746),(5381,4747),(5382,4748),(5383,4749),(5384,4750),(5385,4752),(5386,4753),(5387,4754),(5389,4755),(5391,4756),(5397,4757),(5398,4758),(5401,4760),(5404,4763),(5406,4765),(5408,4766),(5409,4767),(5411,4768),(5413,4769),(5415,4770),(5418,4771),(5421,4772),(5423,4776),(5424,4777),(5425,4778),(5426,4779),(5427,4780),(5428,4781),(5429,4782),(5430,4783),(5431,4784),(5432,4785),(5433,4786),(5434,4787),(5435,4788),(5436,4789),(5437,4791),(5438,4792),(5439,4793),(5441,4794),(5443,4795),(5449,4796),(5450,4797),(5452,4799),(5453,4801),(5454,4802),(5457,4803),(5458,4804),(5459,4805),(5460,4806),(5461,4808),(5462,4809),(5463,4810),(5464,4811),(5465,4813),(5466,4814),(5467,4815),(5468,4816),(5469,4817),(5470,4818),(5471,4819),(5472,4820),(5473,4821),(5474,4822),(5478,4823),(5479,4824),(5480,4825),(5482,4827),(5484,4828),(5486,4832),(5487,4833),(5488,4834),(5489,4836),(5490,4837),(5491,4840),(5492,4841),(5493,4842),(5494,4843),(5495,4844),(5496,4845),(5497,4847),(5498,4849),(5499,4850),(5500,4851),(5501,4852),(5502,4854),(5503,4856),(5504,4858),(5505,4859),(5508,4860),(5512,4861),(5519,4864),(5520,4865),(5521,4866),(5522,4867),(5523,4868),(5525,4869),(5526,4871),(5528,4874),(5530,4875),(5531,4876),(5532,4877),(5533,4878),(5534,4879),(5535,4880),(5536,4881),(5537,4882),(5538,4883),(5539,4884),(5540,4885),(5541,4886),(5542,4887),(5544,4889),(5545,4890),(5546,4891),(5547,4892),(5548,4894),(5549,4895),(5550,4897),(5551,4899),(5552,4900),(5553,4901),(5554,4902),(5555,4903),(5556,4904),(5557,4905),(5558,4906),(5559,4907),(5560,4908),(5561,4909),(5562,4910),(5563,4911),(5564,4912),(5565,4913),(5566,4914),(5567,4915),(5568,4916),(5569,4917),(5570,4918),(5571,4919),(5572,4920),(5573,4921),(5574,4922),(5575,4923),(5576,4924),(5577,4925),(5578,4926),(5579,4927),(5580,4928),(5585,4931),(5586,4932),(5589,4933),(5590,4934),(5591,4935),(5592,4936),(5593,4937),(5594,4938),(5595,4939),(5596,4940),(5597,4941),(5598,4942),(5599,4943),(5600,4944),(5601,4945),(5602,4946),(5603,4947),(5604,4948),(5605,4949),(5606,4950),(5607,4951),(5608,4952),(5609,4953),(5611,4956),(5612,4957),(5614,4958),(5616,4959),(5618,4960),(5620,4961),(5622,4962),(5624,4963),(5626,4964),(5627,4965),(5629,4966),(5631,4969),(5632,4970),(5633,4971),(5635,4972),(5637,4975),(5638,4976),(5639,4977),(5640,4978),(5641,4979),(5643,4981),(5644,4982),(5646,4983),(5647,4984),(5649,4985),(5651,4988),(5652,4989),(5653,4990),(5654,4991),(5655,4992),(5657,4994),(5658,4995),(5660,4996),(5662,4999),(5663,5000),(5664,5001),(5665,5002),(5666,5003),(5668,5005),(5669,5006),(5671,5007),(5673,5010),(5674,5011),(5675,5012),(5676,5013),(5677,5014),(5679,5016),(5680,5017),(5682,5018),(5684,5021),(5685,5022),(5686,5023),(5687,5024),(5689,5025),(5691,5026),(5693,5027),(5694,5029),(5695,5030),(5697,5031),(5699,5032),(5701,5033),(5702,5035),(5703,5036),(5705,5037),(5707,5038),(5708,5040),(5709,5041),(5711,5042),(5713,5043),(5715,5044),(5717,5045),(5718,5047),(5719,5048),(5721,5049),(5722,5051),(5723,5052),(5725,5053),(5727,5054),(5728,5056),(5729,5057),(5731,5058),(5732,5060),(5733,5061),(5735,5062),(5737,5063),(5739,5064),(5740,5066),(5741,5067),(5743,5068),(5745,5069),(5746,5071),(5748,5074),(5749,5075),(5751,5076),(5753,5077),(5755,5078),(5757,5079),(5759,5080),(5761,5081),(5763,5082),(5765,5083),(5767,5084),(5769,5085),(5771,5086),(5773,5087),(5775,5088),(5777,5089),(5779,5090),(5781,5091),(5783,5092),(5785,5093),(5787,5094),(5789,5095),(5791,5096),(5793,5097),(5795,5104),(5797,5105),(5798,5106),(5799,5107),(5800,5108),(5801,5109),(5802,5110),(5803,5111),(5804,5112),(5806,5114),(5807,5116),(5808,5117),(5809,5118),(5812,5119),(5813,5120),(5814,5121),(5815,5122),(5816,5123),(5818,5124),(5821,5125),(5823,5126),(5824,5127),(5825,5129),(5826,5130),(5827,5131),(5830,5132),(5831,5133),(5832,5134),(5833,5135),(5835,5136),(5836,5137),(5837,5138),(5838,5139),(5839,5140),(5840,5141),(5841,5142),(5844,5143),(5848,5144),(5849,5145),(5850,5146),(5851,5147),(5852,5148),(5853,5149),(5854,5150),(5856,5151),(5857,5152),(5858,5153),(5861,5154),(5863,5155),(5865,5156),(5866,5157),(5869,5158),(5871,5159),(5873,5161),(5874,5162),(5875,5163),(5876,5164),(5877,5165),(5878,5166),(5879,5167),(5880,5168),(5881,5169),(5882,5170),(5883,5171),(5884,5172),(5891,5173),(5892,5175),(5893,5176),(5894,5177),(5895,5178),(5896,5180),(5897,5181),(5898,5182),(5899,5183),(5900,5184),(5901,5185),(5902,5186),(5903,5187),(5904,5188),(5907,5189),(5908,5190),(5909,5191),(5914,5192),(5919,5194),(5920,5195),(5923,5196),(5924,5197),(5925,5198),(5930,5199),(5933,5200),(5934,5203),(5935,5204),(5937,5205),(5938,5206),(5939,5207),(5940,5208),(5941,5209),(5942,5210),(5943,5211),(5945,5212),(5948,5213),(5949,5214),(5950,5216),(5951,5217),(5952,5218),(5953,5219),(5954,5220),(5955,5221),(5956,5222),(5957,5223),(5958,5224),(5959,5225),(5962,5226),(5963,5227),(5964,5228),(5965,5229),(5966,5230),(5967,5231),(5968,5232),(5969,5233),(5970,5234),(5971,5235),(5972,5236),(5973,5237),(5974,5238),(5975,5239),(5976,5240),(5977,5241),(5978,5242),(5979,5243),(5984,5244),(5987,5245),(5988,5246),(5989,5248),(5990,5249),(5992,5250),(5993,5251),(5996,5252),(5999,5253),(6000,5254),(6001,5255),(6002,5256),(6003,5257),(6004,5259),(6005,5260),(6006,5261),(6007,5262),(6008,5263),(6009,5264),(6010,5265),(6011,5266),(6012,5267),(6013,5268),(6014,5269),(6015,5270),(6016,5271),(6017,5272),(6018,5275),(6019,5276),(6020,5278),(6021,5279),(6022,5280),(6024,5281),(6025,5282),(6027,5283),(6030,5284),(6032,5285),(6033,5286),(6034,5287),(6035,5288),(6036,5289),(6037,5290),(6038,5291),(6039,5292),(6040,5293),(6041,5294),(6042,5295),(6044,5296),(6045,5297),(6046,5298),(6049,5299),(6051,5300),(6053,5301),(6054,5302),(6057,5303),(6059,5304),(6061,5306),(6062,5307),(6063,5308),(6064,5309),(6065,5310),(6066,5311),(6067,5312),(6068,5313),(6069,5314),(6070,5315),(6071,5316),(6072,5317),(6081,5318),(6082,5320),(6083,5321),(6084,5322),(6085,5323),(6086,5325),(6087,5326),(6088,5327),(6089,5328),(6090,5329),(6091,5330),(6092,5331),(6093,5332),(6094,5333),(6099,5334),(6100,5335),(6101,5336),(6106,5337),(6111,5339),(6112,5340),(6115,5341),(6116,5342),(6117,5343),(6122,5344),(6125,5345),(6126,5348),(6127,5349),(6129,5350),(6130,5351),(6132,5352),(6135,5353),(6137,5354),(6138,5355),(6139,5356),(6140,5357),(6141,5358),(6142,5360),(6143,5361),(6144,5362),(6145,5365),(6146,5366),(6147,5367),(6149,5368),(6151,5369),(6153,5370),(6155,5371),(6156,5372),(6157,5373),(6158,5374),(6159,5375),(6160,5376),(6163,5377),(6164,5378),(6165,5379),(6168,5381),(6171,5382),(6174,5385),(6175,5386),(6176,5387),(6178,5388),(6181,5389),(6182,5390),(6183,5391),(6184,5392),(6185,5393),(6186,5394),(6189,5396),(6190,5397),(6193,5398),(6196,5399),(6197,5400),(6198,5402),(6201,5403),(6203,5404),(6205,5405),(6207,5406),(6208,5407),(6209,5408),(6210,5409),(6211,5413),(6212,5414),(6213,5415),(6214,5416),(6215,5417),(6216,5418),(6217,5419),(6218,5420),(6219,5421),(6220,5422),(6221,5423),(6222,5424),(6223,5425),(6224,5426),(6225,5427),(6226,5428),(6227,5429),(6228,5430),(6229,5432),(6230,5433),(6231,5434),(6232,5435),(6233,5436),(6234,5437),(6235,5438),(6236,5439),(6237,5440),(6238,5441),(6239,5442),(6240,5443),(6241,5444),(6242,5445),(6244,5446),(6246,5447),(6249,5448),(6251,5449),(6252,5450),(6253,5451),(6256,5452),(6257,5455),(6258,5456),(6259,5457),(6260,5458),(6261,5460),(6262,5461),(6263,5462),(6264,5463),(6265,5464),(6266,5465),(6267,5466),(6268,5467),(6269,5468),(6270,5469),(6271,5470),(6272,5471),(6273,5472),(6274,5473),(6275,5474),(6278,5475),(6279,5478),(6280,5479),(6281,5480),(6282,5481),(6283,5482),(6284,5483),(6285,5484),(6286,5486),(6287,5487),(6288,5488),(6289,5489),(6290,5490),(6291,5492),(6292,5493),(6293,5494),(6294,5496),(6295,5497),(6296,5498),(6297,5499),(6298,5500),(6299,5502),(6301,5504),(6302,5505),(6303,5506),(6304,5507),(6305,5508),(6306,5509),(6307,5510),(6308,5511),(6309,5512),(6310,5513),(6311,5514),(6312,5515),(6313,5516),(6315,5517),(6319,5518),(6322,5519),(6323,5520),(6324,5521),(6325,5522),(6326,5523),(6327,5526),(6328,5527),(6329,5528),(6330,5529),(6331,5530),(6332,5531),(6333,5532),(6334,5533),(6335,5534),(6336,5535),(6337,5536),(6338,5537),(6339,5538),(6340,5539),(6341,5540),(6342,5541),(6343,5542),(6344,5543),(6345,5544),(6346,5545),(6348,5546),(6349,5548),(6350,5549),(6351,5550),(6352,5551),(6353,5552),(6354,5553),(6355,5554),(6356,5555),(6357,5556),(6358,5558),(6359,5559),(6360,5560),(6361,5561),(6362,5562),(6363,5563),(6365,5564),(6367,5565),(6368,5567),(6369,5568),(6371,5569),(6373,5570),(6375,5572),(6376,5573),(6377,5574),(6378,5575),(6379,5576),(6380,5577),(6381,5578),(6382,5579),(6383,5580),(6384,5581),(6385,5582),(6386,5583),(6387,5584),(6388,5585),(6389,5586),(6390,5587),(6391,5589),(6392,5590),(6393,5591),(6394,5592),(6395,5593),(6396,5594),(6397,5595),(6398,5596),(6399,5597),(6400,5598),(6401,5599),(6402,5600),(6403,5601),(6404,5602),(6409,5603),(6410,5604),(6411,5605),(6412,5606),(6413,5607),(6414,5608),(6416,5610),(6417,5611),(6418,5612),(6419,5613),(6420,5614),(6421,5615),(6422,5616),(6423,5617),(6424,5618),(6425,5619),(6426,5620),(6427,5622),(6428,5623),(6429,5624),(6430,5625),(6431,5626),(6432,5627),(6433,5628),(6436,5629),(6437,5630),(6441,5632),(6444,5634),(6445,5635),(6446,5639),(6449,5640),(6452,5641),(6453,5642),(6454,5643),(6455,5644),(6456,5645),(6457,5646),(6458,5647),(6459,5648),(6460,5649),(6461,5650),(6462,5651),(6463,5652),(6464,5653),(6465,5654),(6468,5655),(6469,5656),(6470,5657),(6471,5658),(6472,5659),(6475,5660),(6478,5662),(6479,5663),(6480,5664),(6481,5665),(6482,5666),(6483,5667),(6484,5668),(6485,5669),(6486,5670),(6491,5671),(6492,5674),(6493,5675),(6494,5676),(6495,5677),(6496,5678),(6497,5679),(6498,5680),(6499,5681),(6504,5682),(6505,5684),(6506,5685),(6507,5686),(6508,5687),(6509,5689),(6511,5690),(6512,5691),(6513,5692),(6515,5693),(6516,5694),(6517,5695),(6518,5696),(6519,5697),(6521,5698),(6523,5699),(6524,5700),(6525,5701),(6526,5702),(6527,5703),(6528,5706),(6529,5707),(6530,5708),(6531,5709),(6532,5710),(6533,5711),(6534,5712),(6535,5713),(6538,5714),(6540,5715),(6542,5717),(6544,5718),(6545,5719),(6546,5720),(6547,5721),(6548,5722),(6549,5723),(6550,5724),(6551,5725),(6554,5727),(6555,5729),(6556,5730),(6557,5731),(6558,5732),(6561,5733),(6562,5734),(6564,5735),(6567,5737),(6568,5739),(6569,5741),(6570,5742),(6573,5743),(6574,5745),(6575,5747),(6576,5748),(6577,5749),(6578,5750),(6580,5751),(6581,5752),(6582,5753),(6583,5754),(6585,5755),(6586,5756),(6587,5757),(6590,5758),(6591,5759),(6593,5761),(6596,5763),(6597,5764),(6598,5765),(6599,5766),(6600,5770),(6601,5771),(6602,5772),(6603,5773),(6604,5774),(6605,5775),(6606,5776),(6607,5777),(6608,5778),(6609,5779),(6610,5780),(6611,5781),(6612,5782),(6613,5783),(6615,5784),(6616,5785),(6617,5786),(6618,5787),(6619,5788),(6622,5789),(6623,5790),(6626,5791),(6627,5792),(6630,5793),(6634,5794),(6638,5796),(6639,5797),(6640,5798),(6641,5799),(6642,5800),(6647,5801),(6649,5802),(6650,5803),(6652,5804),(6653,5805),(6656,5806),(6657,5807),(6658,5808),(6659,5809),(6660,5810),(6661,5811),(6666,5812),(6668,5813),(6669,5814),(6671,5815),(6674,5816),(6675,5817),(6678,5818),(6679,5819),(6680,5820),(6682,5821),(6683,5822),(6684,5823),(6686,5824),(6687,5825),(6688,5826),(6690,5827),(6693,5828),(6694,5829),(6696,5830),(6697,5831),(6700,5832),(6701,5833),(6703,5834),(6704,5835),(6706,5836),(6707,5837),(6708,5838),(6712,5839),(6713,5840),(6714,5841),(6717,5842),(6718,5843),(6722,5844),(6724,5845),(6727,5846),(6729,5848),(6731,5849),(6732,5850),(6733,5851),(6734,5852),(6737,5853),(6738,5854),(6741,5855),(6742,5857),(6743,5858),(6744,5859),(6748,5861),(6749,5862),(6750,5863),(6751,5864),(6752,5865),(6753,5866),(6755,5867),(6756,5868),(6757,5869),(6760,5870),(6762,5871),(6764,5872),(6765,5873),(6768,5874),(6770,5875),(6772,5877),(6773,5878),(6774,5879),(6775,5880),(6776,5881),(6777,5882),(6778,5883),(6779,5884),(6780,5885),(6781,5886),(6782,5887),(6783,5888),(6788,5889),(6789,5891),(6790,5892),(6791,5893),(6792,5894),(6793,5896),(6794,5897),(6795,5898),(6796,5899),(6797,5900),(6798,5901),(6799,5902),(6800,5903),(6801,5904),(6802,5905),(6803,5906),(6804,5907),(6809,5908),(6814,5910),(6815,5911),(6818,5912),(6819,5913),(6820,5914),(6825,5915),(6828,5916),(6829,5919),(6830,5920),(6832,5921),(6833,5922),(6834,5923),(6835,5924),(6836,5925),(6837,5926),(6839,5927),(6842,5928),(6843,5929),(6844,5933),(6845,5934),(6846,5935),(6847,5936),(6848,5937),(6849,5938),(6850,5939),(6851,5940),(6852,5941),(6853,5942),(6854,5943),(6855,5944),(6856,5945),(6857,5946),(6858,5947),(6859,5948),(6860,5949),(6861,5950),(6865,5951),(6866,5952),(6867,5954),(6868,5957),(6869,5958),(6870,5959),(6871,5960),(6872,5961),(6873,5962),(6874,5963),(6876,5965),(6877,5966),(6878,5967),(6880,5969),(6881,5970),(6882,5972),(6883,5973),(6884,5974),(6885,5975),(6886,5976),(6887,5977),(6888,5978),(6889,5979),(6891,5980),(6892,5981),(6893,5982),(6894,5983),(6895,5984),(6896,5985),(6897,5986),(6898,5987),(6899,5988),(6900,5989),(6901,5990),(6902,5991),(6904,5992),(6906,5993),(6908,5994),(6909,5995),(6911,5997),(6912,5998),(6913,5999),(6914,6000),(6915,6001),(6916,6002),(6920,6003),(6921,6004),(6922,6005),(6923,6008),(6924,6009),(6925,6010),(6926,6011),(6927,6013),(6928,6014),(6929,6015),(6930,6016),(6931,6017),(6935,6018),(6936,6019),(6937,6020),(6938,6021),(6940,6022),(6942,6024),(6943,6025),(6944,6026),(6946,6029),(6947,6030),(6948,6031),(6950,6032),(6951,6033),(6952,6034),(6953,6035),(6954,6036),(6955,6037),(6957,6038),(6960,6039),(6961,6040),(6962,6042),(6963,6043),(6964,6044),(6966,6045),(6967,6046),(6968,6047),(6969,6048),(6970,6049),(6971,6050),(6973,6051),(6976,6052),(6977,6053),(6978,6055),(6979,6056),(6981,6057),(6982,6058),(6983,6059),(6984,6060),(6985,6061),(6986,6062),(6988,6063),(6989,6064),(6990,6065),(6991,6069),(6992,6070),(6993,6071),(6994,6072),(6995,6073),(6996,6074),(6997,6075),(6998,6076),(6999,6077),(7001,6078),(7002,6079),(7003,6080),(7004,6081),(7005,6082),(7006,6083),(7007,6084),(7010,6085),(7012,6086),(7013,6087),(7014,6088),(7015,6089),(7016,6090),(7017,6092),(7018,6094),(7019,6099),(7020,6100),(7021,6101),(7022,6102),(7023,6103),(7024,6104),(7025,6105),(7026,6106),(7028,6108),(7029,6110),(7030,6111),(7031,6112),(7032,6113),(7033,6114),(7034,6115),(7036,6116),(7037,6117),(7039,6118),(7042,6119),(7043,6120),(7044,6121),(7045,6122),(7047,6123),(7048,6124),(7049,6125),(7052,6126),(7053,6127),(7055,6129),(7058,6131),(7059,6132),(7060,6133),(7061,6136),(7062,6137),(7063,6138),(7064,6139),(7065,6140),(7066,6141),(7068,6144),(7072,6145),(7073,6146),(7074,6147),(7075,6148),(7076,6149),(7077,6150),(7080,6151),(7084,6152),(7085,6153),(7086,6154),(7087,6155),(7089,6156),(7090,6157),(7095,6158),(7096,6159),(7097,6160),(7103,6161),(7104,6163),(7105,6164),(7106,6165),(7107,6166),(7109,6167),(7110,6169),(7111,6170),(7113,6171),(7115,6172),(7118,6173),(7120,6175),(7123,6176),(7130,6177),(7131,6178),(7132,6179),(7133,6180),(7134,6181),(7135,6182),(7137,6185),(7138,6186),(7139,6187),(7140,6188),(7141,6189),(7142,6190),(7143,6192),(7144,6193),(7145,6194),(7146,6195),(7147,6196),(7149,6197),(7150,6198),(7152,6199),(7155,6200),(7157,6201),(7158,6202),(7159,6203),(7160,6204),(7161,6205),(7162,6207),(7163,6208),(7164,6209),(7165,6210),(7166,6211),(7167,6212),(7168,6213),(7169,6214),(7170,6215),(7175,6216),(7176,6217),(7177,6218),(7183,6219),(7184,6220),(7186,6221),(7187,6222),(7188,6223),(7189,6224),(7191,6225),(7192,6226),(7194,6228),(7196,6230),(7197,6231),(7198,6232),(7199,6233),(7200,6234),(7201,6235),(7202,6236),(7204,6237),(7207,6238),(7208,6239),(7209,6240),(7210,6241),(7211,6242),(7212,6243),(7214,6244),(7215,6245),(7218,6246),(7221,6247),(7222,6248),(7223,6249),(7224,6250),(7225,6251),(7226,6253),(7227,6254),(7228,6255),(7231,6256),(7233,6258),(7234,6259),(7235,6260),(7236,6261),(7238,6262),(7239,6263),(7240,6264),(7242,6265),(7245,6266),(7246,6267),(7247,6268),(7248,6269),(7249,6270),(7250,6272),(7251,6273),(7252,6274),(7254,6275),(7255,6276),(7256,6277),(7257,6278),(7258,6279),(7263,6280),(7264,6283),(7265,6284),(7266,6285),(7268,6286),(7270,6288),(7271,6289),(7272,6290),(7273,6291),(7275,6293),(7276,6295),(7277,6296),(7278,6297),(7280,6298),(7281,6299),(7282,6300),(7284,6301),(7285,6302),(7289,6304),(7290,6306),(7291,6307),(7292,6308),(7293,6309),(7294,6310),(7296,6312),(7297,6313),(7303,6314),(7306,6315),(7309,6316),(7310,6317),(7311,6320),(7312,6321),(7314,6323),(7315,6324),(7316,6325),(7317,6328),(7318,6329),(7319,6330),(7320,6331),(7321,6332),(7322,6333),(7323,6334),(7324,6335),(7326,6336),(7327,6337),(7328,6338),(7329,6339),(7330,6340),(7331,6341),(7332,6342),(7334,6344),(7335,6346),(7336,6347),(7337,6348),(7338,6349),(7339,6350),(7340,6351),(7341,6352),(7342,6353),(7343,6354),(7344,6355),(7345,6356),(7346,6357),(7347,6358),(7348,6359),(7350,6360),(7351,6361),(7353,6363),(7354,6364),(7355,6365),(7356,6366),(7357,6367),(7358,6368),(7359,6369),(7360,6370),(7362,6371),(7363,6372),(7366,6375),(7367,6376),(7368,6377),(7369,6378),(7370,6379),(7372,6380),(7373,6381),(7376,6382),(7377,6386),(7378,6387),(7379,6388),(7380,6389),(7384,6390),(7387,6391),(7388,6392),(7389,6393),(7390,6394),(7391,6395),(7392,6397),(7393,6398),(7394,6399),(7395,6400),(7396,6401),(7397,6402),(7398,6403),(7399,6404),(7400,6405),(7401,6406),(7402,6407),(7403,6408),(7404,6409),(7405,6410),(7406,6411),(7407,6412),(7408,6416),(7409,6417),(7410,6418),(7411,6419),(7412,6420),(7413,6421),(7414,6422),(7415,6423),(7416,6424),(7417,6425),(7418,6426),(7422,6427),(7425,6429),(7426,6430),(7428,6432),(7432,6433),(7435,6434),(7436,6435),(7437,6436),(7438,6437),(7439,6438),(7440,6440),(7441,6441),(7442,6442),(7443,6443),(7444,6444),(7448,6445),(7451,6446),(7452,6448),(7453,6449),(7454,6450),(7455,6452),(7456,6453),(7457,6454),(7458,6455),(7459,6456),(7460,6457),(7461,6458),(7462,6459),(7464,6460),(7467,6461),(7468,6462),(7469,6463),(7470,6465),(7472,6466),(7473,6467),(7475,6468),(7478,6469),(7479,6470),(7486,6471),(7493,6472),(7494,6473),(7496,6474),(7501,6475),(7505,6477),(7506,6478),(7507,6479),(7508,6480),(7510,6481),(7515,6482),(7518,6484),(7519,6485),(7520,6486),(7522,6487),(7523,6488),(7524,6489),(7525,6490),(7526,6491),(7527,6492),(7528,6493),(7529,6495),(7530,6496),(7531,6497),(7532,6498),(7533,6499),(7534,6500),(7535,6502),(7536,6503),(7537,6504),(7538,6505),(7539,6506),(7540,6507),(7541,6508),(7542,6509),(7543,6510),(7544,6511),(7545,6512),(7546,6513),(7547,6514),(7549,6515),(7550,6516),(7551,6517),(7552,6518),(7553,6519),(7554,6520),(7557,6521),(7559,6522),(7560,6523),(7561,6525),(7562,6526),(7563,6527),(7564,6528),(7565,6529),(7566,6530),(7567,6531),(7568,6532),(7569,6533),(7570,6534),(7571,6535),(7572,6536),(7573,6537),(7574,6538),(7576,6539),(7577,6540),(7578,6541),(7579,6542),(7580,6543),(7581,6544),(7582,6545),(7585,6546),(7586,6547),(7587,6549),(7588,6550),(7589,6551),(7590,6552),(7591,6553),(7592,6554),(7593,6555),(7594,6556),(7595,6557),(7596,6558),(7597,6559),(7598,6560),(7599,6561),(7600,6562),(7601,6563),(7602,6564),(7603,6565),(7604,6566),(7605,6567),(7606,6568),(7608,6569),(7611,6570),(7612,6571),(7613,6573),(7614,6574),(7615,6575),(7616,6576),(7617,6577),(7618,6578),(7619,6579),(7621,6580),(7622,6581),(7623,6582),(7624,6583),(7625,6584),(7626,6585),(7628,6586),(7631,6587),(7632,6588),(7633,6590),(7634,6591),(7635,6592),(7637,6593),(7638,6594),(7639,6595),(7640,6596),(7641,6597),(7642,6598),(7644,6599),(7645,6600),(7646,6601),(7647,6603),(7648,6604),(7649,6605),(7650,6607),(7651,6608),(7652,6609),(7653,6610),(7654,6611),(7655,6613),(7656,6614),(7657,6615),(7658,6616),(7659,6617),(7660,6618),(7661,6619),(7662,6620),(7663,6623),(7664,6624),(7665,6625),(7666,6626),(7667,6627),(7668,6628),(7669,6629),(7670,6630),(7671,6631),(7672,6632),(7675,6633),(7676,6636),(7679,6638),(7680,6639),(7681,6640),(7682,6642),(7683,6643),(7684,6644),(7685,6645),(7686,6646),(7687,6647),(7688,6648),(7689,6649),(7690,6650),(7692,6652),(7693,6654),(7694,6655),(7695,6656),(7696,6657),(7697,6658),(7698,6659),(7699,6660),(7700,6661),(7701,6662),(7702,6663),(7703,6664),(7704,6665),(7705,6666),(7706,6667),(7708,6668),(7709,6669),(7710,6670),(7711,6672),(7712,6673),(7713,6674),(7714,6675),(7715,6676),(7716,6677),(7717,6678),(7718,6679),(7720,6680),(7721,6681),(7723,6682),(7724,6684),(7725,6687),(7726,6688),(7727,6689),(7728,6690),(7729,6691),(7730,6692),(7731,6693),(7732,6694),(7733,6695),(7736,6696),(7737,6697),(7738,6698),(7739,6699),(7740,6700),(7741,6701),(7742,6702),(7743,6703),(7746,6704),(7747,6705),(7748,6706),(7749,6707),(7750,6708),(7751,6709),(7752,6710),(7753,6711),(7755,6712),(7758,6713),(7759,6714),(7761,6715),(7762,6716),(7763,6717),(7764,6718),(7765,6719),(7766,6720),(7769,6721),(7770,6722),(7773,6723),(7774,6724),(7775,6725),(7777,6726),(7778,6727),(7779,6728),(7780,6729),(7781,6730),(7782,6731),(7786,6732),(7787,6733),(7788,6734),(7791,6735),(7792,6736),(7796,6737),(7799,6739),(7800,6740),(7801,6741),(7802,6742),(7803,6743),(7806,6744),(7807,6745),(7808,6747),(7809,6748),(7810,6749),(7812,6750),(7813,6751),(7814,6752),(7815,6753),(7816,6754),(7817,6755),(7819,6756),(7825,6757),(7826,6758),(7827,6760),(7831,6764),(7833,6765),(7834,6766),(7836,6767),(7837,6768),(7838,6769),(7839,6770),(7840,6772),(7841,6774),(7842,6775),(7843,6776),(7844,6777),(7845,6779),(7846,6780),(7848,6783),(7850,6784),(7851,6785),(7852,6786),(7854,6787),(7855,6788),(7856,6789),(7857,6790),(7858,6791),(7860,6792),(7863,6793),(7865,6794),(7866,6795),(7868,6796),(7869,6797),(7870,6798),(7871,6799),(7872,6800),(7873,6801),(7874,6802),(7876,6803),(7879,6804),(7881,6805),(7882,6806),(7883,6807),(7885,6808),(7887,6809),(7888,6810),(7889,6811),(7890,6812),(7892,6813),(7895,6814),(7898,6816),(7901,6817),(7903,6820),(7904,6821),(7905,6822),(7910,6823),(7912,6825),(7914,6826),(7919,6827),(7920,6830),(7921,6831),(7925,6832),(7933,6833),(7934,6834),(7935,6836),(7936,6837),(7937,6840),(7938,6841),(7940,6842),(7941,6843),(7945,6844),(7951,6846),(7952,6847),(7956,6848),(7963,6851),(7964,6852),(7968,6853),(7974,6855),(7975,6856),(7979,6857),(7985,6862),(7988,6863),(7989,6864),(7990,6865),(7992,6866),(7994,6867),(8001,6868),(8008,6869),(8010,6871),(8011,6872),(8012,6873),(8015,6874),(8016,6875),(8020,6878),(8021,6879),(8022,6880),(8023,6881),(8024,6882),(8025,6883),(8028,6887),(8029,6888),(8031,6889),(8032,6890),(8033,6891),(8036,6892),(8037,6893),(8038,6894),(8041,6896),(8044,6898),(8045,6899),(8049,6900),(8050,6901),(8053,6902),(8057,6903),(8060,6905),(8063,6906),(8064,6908),(8065,6909),(8066,6910),(8070,6911),(8071,6913),(8072,6914),(8075,6915),(8076,6916),(8078,6917),(8081,6918),(8082,6919),(8083,6920),(8084,6921),(8088,6922),(8089,6924),(8091,6926),(8092,6927),(8095,6928),(8096,6929),(8098,6930),(8101,6931),(8102,6932),(8103,6933),(8104,6935),(8105,6936),(8106,6937),(8107,6938),(8108,6939),(8109,6940),(8112,6941),(8114,6942),(8115,6943),(8117,6944),(8118,6946),(8119,6947),(8121,6948),(8122,6949),(8123,6950),(8124,6951),(8125,6952),(8127,6953),(8130,6954),(8132,6955),(8134,6958),(8136,6959),(8137,6960),(8138,6961),(8140,6962),(8141,6963),(8142,6964),(8143,6965),(8144,6966),(8146,6967),(8149,6968),(8151,6969),(8152,6970),(8153,6971),(8154,6972),(8155,6973),(8156,6974),(8158,6975),(8159,6976),(8160,6977),(8161,6978),(8164,6979),(8166,6980),(8167,6981),(8171,6982),(8172,6983),(8173,6984),(8174,6985),(8175,6986),(8176,6987),(8179,6988),(8181,6990),(8182,6991),(8183,6993),(8184,6994),(8185,6995),(8186,6996),(8187,6997),(8188,6999),(8189,7000),(8190,7001),(8191,7002),(8192,7003),(8194,7004),(8199,7005),(8200,7006),(8204,7007),(8205,7008),(8206,7009),(8207,7010),(8208,7011),(8209,7012),(8210,7013),(8211,7014),(8212,7015),(8213,7016),(8214,7017),(8216,7019),(8218,7021),(8219,7022),(8220,7023),(8221,7024),(8222,7025),(8224,7026),(8229,7027),(8230,7028),(8231,7029),(8232,7030),(8233,7031),(8234,7032),(8235,7033),(8243,7034),(8244,7035),(8245,7036),(8248,7037),(8250,7039),(8251,7040),(8254,7041),(8258,7042),(8259,7044),(8260,7045),(8261,7046),(8264,7047),(8265,7048),(8266,7049),(8267,7050),(8269,7051),(8275,7053),(8276,7054),(8277,7055),(8279,7056),(8281,7057),(8282,7058),(8283,7059),(8285,7060),(8290,7061),(8293,7063),(8298,7064),(8299,7066),(8300,7067),(8306,7068),(8314,7069),(8315,7070),(8316,7072),(8317,7073),(8318,7074),(8320,7075),(8321,7076),(8325,7077),(8331,7079),(8332,7080),(8336,7081),(8342,7083),(8345,7084),(8346,7085),(8347,7086),(8350,7087),(8351,7088),(8354,7091),(8355,7092),(8357,7093),(8358,7094),(8363,7095),(8364,7096),(8365,7097),(8368,7099),(8371,7101),(8372,7102),(8376,7103),(8377,7104),(8382,7105),(8386,7106),(8389,7108),(8394,7109),(8395,7111),(8396,7112),(8397,7113),(8400,7114),(8401,7115),(8402,7116),(8405,7117),(8407,7118),(8408,7119),(8410,7120),(8411,7123),(8412,7124),(8414,7125),(8415,7126),(8416,7127),(8417,7128),(8418,7129),(8420,7130),(8423,7131),(8425,7132),(8427,7135),(8429,7136),(8430,7137),(8431,7138),(8433,7139),(8434,7140),(8435,7141),(8436,7142),(8437,7143),(8439,7144),(8442,7145),(8444,7146),(8445,7147),(8447,7148),(8448,7149),(8449,7150),(8450,7152),(8451,7153),(8452,7154),(8454,7155),(8455,7156),(8456,7157),(8457,7159),(8458,7160),(8459,7161),(8463,7162),(8469,7164),(8472,7165),(8473,7166),(8474,7167),(8475,7168),(8479,7171),(8482,7174),(8483,7175),(8485,7176),(8486,7177),(8487,7178),(8488,7179),(8491,7180),(8492,7181),(8499,7183),(8502,7184),(8503,7185),(8512,7188),(8515,7189),(8516,7190),(8524,7192),(8525,7193),(8530,7195),(8531,7196),(8534,7197),(8535,7198),(8536,7199),(8537,7200),(8538,7201),(8542,7202),(8545,7203),(8546,7204),(8549,7207),(8550,7208),(8551,7209),(8552,7210),(8553,7211),(8554,7212),(8557,7213),(8559,7214),(8560,7215),(8562,7216),(8563,7218),(8564,7219),(8566,7220),(8567,7221),(8568,7222),(8569,7223),(8570,7224),(8572,7225),(8575,7226),(8577,7227),(8579,7230),(8581,7231),(8582,7232),(8583,7233),(8585,7234),(8586,7235),(8587,7236),(8588,7237),(8589,7238),(8591,7239),(8594,7240),(8596,7241),(8597,7242),(8599,7243),(8600,7244),(8601,7245),(8602,7246),(8603,7247),(8604,7248),(8605,7249),(8606,7250),(8607,7252),(8612,7253),(8616,7254),(8617,7255),(8618,7256),(8620,7257),(8622,7258),(8625,7259),(8626,7260),(8631,7261),(8632,7262),(8637,7263),(8645,7264),(8646,7266),(8647,7267),(8648,7268),(8650,7269),(8652,7270),(8653,7271),(8654,7272),(8655,7273),(8657,7274),(8659,7275),(8662,7276),(8663,7277),(8664,7278),(8665,7279),(8667,7280),(8668,7281),(8673,7282),(8681,7283),(8682,7285),(8683,7286),(8684,7287),(8685,7288),(8686,7289),(8687,7290),(8688,7291),(8689,7292),(8690,7295),(8691,7296),(8692,7297),(8693,7298),(8694,7299),(8696,7301),(8697,7303),(8699,7304),(8701,7305),(8704,7306),(8705,7307),(8706,7308),(8707,7309),(8708,7310),(8710,7312),(8711,7314),(8712,7315),(8713,7316),(8714,7317),(8715,7318),(8716,7319),(8717,7320),(8720,7321),(8725,7323),(8726,7324),(8728,7325),(8729,7326),(8730,7327),(8731,7328),(8732,7329),(8734,7330),(8737,7331),(8739,7332),(8742,7333),(8744,7336),(8746,7337),(8747,7338),(8748,7339),(8750,7340),(8751,7341),(8752,7342),(8753,7343),(8754,7344),(8756,7345),(8759,7346),(8761,7347),(8762,7348),(8764,7349),(8765,7350),(8766,7351),(8767,7352),(8768,7353),(8769,7354),(8770,7355),(8771,7356),(8776,7357),(8780,7358),(8781,7359),(8782,7360),(8784,7361),(8786,7362),(8787,7363),(8788,7364),(8789,7365),(8792,7366),(8793,7367),(8794,7368),(8795,7369),(8797,7370),(8798,7371),(8803,7372),(8811,7373),(8812,7375),(8813,7376),(8814,7377),(8815,7378),(8816,7379),(8817,7380),(8818,7381),(8819,7382),(8820,7385),(8821,7386),(8822,7387),(8823,7388),(8824,7389),(8826,7391),(8827,7393),(8830,7394),(8831,7395),(8832,7396),(8833,7397),(8834,7398),(8836,7400),(8837,7402),(8838,7403),(8839,7404),(8840,7405),(8841,7406),(8842,7407),(8843,7408),(8846,7409),(8851,7411),(8852,7412),(8854,7413),(8855,7414),(8856,7415),(8857,7416),(8858,7417),(8860,7418),(8863,7419),(8865,7420),(8868,7421),(8870,7424),(8872,7425),(8873,7426),(8874,7427),(8876,7428),(8877,7429),(8878,7430),(8879,7431),(8880,7432),(8882,7433),(8885,7434),(8887,7435),(8888,7436),(8890,7437),(8891,7438),(8892,7439),(8893,7440),(8894,7441),(8895,7442),(8897,7443),(8900,7444),(8902,7445),(8903,7446),(8904,7448),(8905,7449),(8906,7450),(8909,7451),(8910,7452),(8914,7454),(8915,7455),(8919,7457),(8920,7458),(8923,7459),(8924,7460),(8925,7461),(8928,7462),(8929,7463),(8930,7464),(8933,7465),(8935,7466),(8936,7467),(8941,7468),(8942,7469),(8948,7471),(8949,7472),(8950,7473),(8951,7474),(8952,7475),(8955,7476),(8956,7477),(8959,7478),(8960,7479),(8963,7480),(8964,7481),(8967,7485),(8968,7486),(8969,7487),(8970,7488),(8971,7489),(8972,7490),(8975,7491),(8977,7492),(8978,7493),(8980,7494),(8981,7496),(8982,7497),(8984,7498),(8985,7499),(8986,7500),(8987,7501),(8988,7502),(8990,7503),(8993,7504),(8995,7505),(8997,7508),(8999,7509),(9000,7510),(9001,7511),(9003,7512),(9004,7513),(9005,7514),(9006,7515),(9007,7516),(9009,7517),(9012,7518),(9014,7519),(9015,7520),(9017,7521),(9018,7522),(9019,7523),(9020,7524),(9021,7525),(9022,7526),(9025,7527),(9027,7528),(9028,7529),(9029,7530),(9032,7531),(9033,7532),(9037,7534),(9038,7535),(9042,7537),(9043,7538),(9046,7539),(9047,7540),(9048,7541),(9051,7542),(9052,7543),(9053,7544),(9054,7545),(9055,7546),(9058,7547),(9059,7548),(9060,7549),(9061,7550),(9064,7551),(9065,7552),(9068,7555),(9069,7556),(9070,7557),(9071,7558),(9072,7559),(9073,7560),(9076,7561),(9078,7562),(9079,7563),(9081,7564),(9082,7566),(9083,7567),(9085,7568),(9086,7569),(9087,7570),(9088,7571),(9089,7572),(9091,7573),(9094,7574),(9096,7575),(9098,7578),(9100,7579),(9101,7580),(9102,7581),(9104,7582),(9105,7583),(9106,7584),(9107,7585),(9108,7586),(9110,7587),(9113,7588),(9115,7589),(9116,7590),(9118,7591),(9119,7592),(9120,7593),(9121,7594),(9122,7595),(9123,7596),(9126,7597),(9128,7598),(9129,7599),(9130,7600),(9133,7601),(9134,7602),(9138,7604),(9139,7605),(9143,7607),(9144,7608),(9147,7609),(9148,7610),(9149,7611),(9152,7612),(9153,7613),(9154,7614),(9155,7615),(9156,7616),(9159,7617),(9160,7618),(9161,7619),(9162,7620),(9165,7621),(9166,7622),(9169,7625),(9170,7626),(9171,7627),(9172,7628),(9173,7629),(9174,7630),(9177,7631),(9179,7632),(9180,7633),(9182,7634),(9183,7636),(9184,7637),(9186,7638),(9187,7639),(9188,7640),(9189,7641),(9190,7642),(9192,7643),(9195,7644),(9197,7645),(9199,7648),(9201,7649),(9202,7650),(9203,7651),(9205,7652),(9206,7653),(9207,7654),(9208,7655),(9209,7656),(9211,7657),(9214,7658),(9216,7659),(9217,7660),(9219,7661),(9224,7662),(9225,7663),(9226,7664),(9227,7665),(9228,7666),(9229,7667),(9230,7668),(9231,7669),(9232,7670),(9233,7671),(9234,7672),(9235,7673),(9236,7674),(9237,7675),(9238,7676),(9239,7677),(9240,7678),(9241,7679),(9242,7680),(9245,7681),(9250,7682),(9251,7684),(9252,7685),(9254,7686),(9255,7687),(9256,7688),(9257,7689),(9258,7690),(9260,7691),(9263,7692),(9265,7693),(9267,7696),(9269,7697),(9270,7698),(9271,7699),(9273,7700),(9274,7701),(9275,7702),(9276,7703),(9277,7704),(9279,7705),(9282,7706),(9284,7707),(9285,7708),(9287,7709),(9292,7710),(9293,7711),(9294,7712),(9295,7713),(9296,7714),(9297,7715),(9298,7716),(9299,7717),(9300,7718),(9301,7719),(9302,7720),(9303,7721),(9304,7722),(9305,7723),(9306,7724),(9307,7725),(9308,7726),(9309,7727),(9310,7728),(9313,7729),(9318,7730),(9319,7732),(9320,7733),(9322,7734),(9323,7735),(9324,7736),(9325,7737),(9326,7738),(9328,7739),(9331,7740),(9333,7741),(9335,7744),(9337,7745),(9338,7746),(9339,7747),(9341,7748),(9342,7749),(9343,7750),(9344,7751),(9345,7752),(9347,7753),(9350,7754),(9352,7755),(9353,7756),(9358,7757),(9359,7758),(9360,7759),(9361,7760),(9362,7761),(9363,7762),(9365,7763),(9366,7764),(9367,7765),(9368,7766),(9371,7767),(9372,7768),(9373,7769),(9374,7770),(9375,7771),(9376,7772),(9378,7773),(9379,7774),(9380,7775),(9381,7776),(9384,7777),(9385,7778),(9388,7780),(9389,7781),(9390,7782),(9391,7783),(9393,7784),(9395,7786),(9396,7787),(9399,7788),(9400,7789),(9401,7790),(9402,7791),(9403,7792),(9406,7793),(9407,7794),(9408,7795),(9409,7796),(9411,7797),(9412,7798),(9413,7799),(9414,7800),(9416,7801),(9417,7802),(9418,7803),(9419,7804),(9420,7805),(9421,7806),(9423,7808),(9426,7810),(9427,7811),(9428,7812),(9429,7813),(9430,7815),(9431,7816),(9433,7817),(9434,7818),(9435,7819),(9436,7820),(9437,7821),(9439,7822),(9442,7823),(9444,7824),(9446,7827),(9448,7828),(9449,7829),(9450,7830),(9451,7831),(9452,7832),(9453,7833),(9454,7834),(9455,7835),(9456,7836),(9457,7837),(9458,7838),(9459,7839),(9461,7840),(9464,7841),(9465,7842),(9466,7843),(9468,7844),(9469,7846),(9470,7847),(9471,7848),(9472,7849),(9473,7850),(9474,7851),(9475,7852),(9476,7853),(9478,7854),(9481,7855),(9485,7856),(9489,7857),(9490,7859),(9491,7860),(9493,7861),(9494,7862),(9495,7863),(9496,7864),(9497,7865),(9498,7866),(9501,7867),(9502,7868),(9503,7869),(9504,7871),(9505,7872),(9506,7874),(9507,7875),(9508,7876),(9509,7877),(9510,7878),(9513,7879),(9514,7880),(9515,7881),(9516,7882),(9517,7883),(9518,7884),(9519,7885),(9520,7886),(9521,7887),(9523,7888),(9525,7889),(9526,7891),(9527,7892),(9528,7893),(9529,7894),(9530,7895),(9531,7896),(9532,7897),(9533,7898),(9534,7899),(9535,7900),(9536,7901),(9538,7902),(9541,7903),(9542,7904),(9543,7905),(9545,7906),(9552,7907),(9553,7909),(9554,7910),(9555,7911),(9556,7912),(9557,7913),(9558,7914),(9559,7915),(9560,7916),(9561,7917),(9562,7918),(9563,7919),(9564,7920),(9566,7921),(9569,7922),(9573,7923),(9577,7924),(9578,7926),(9579,7927),(9581,7928),(9582,7929),(9583,7930),(9584,7931),(9585,7932),(9586,7933),(9589,7934),(9590,7935),(9591,7936),(9592,7939),(9593,7940),(9594,7942),(9595,7943),(9596,7944),(9597,7945),(9598,7946),(9599,7947),(9600,7948),(9601,7949),(9603,7950),(9605,7951),(9606,7953),(9607,7954),(9608,7955),(9609,7956),(9610,7957),(9611,7958),(9612,7959),(9614,7960),(9616,7961),(9617,7963),(9618,7965),(9619,7966),(9620,7967),(9621,7968),(9622,7969),(9626,7970),(9627,7971),(9632,7972),(9634,7973),(9635,7974),(9636,7975),(9637,7976),(9638,7977),(9639,7978),(9642,7979),(9643,7980),(9644,7981),(9645,7982),(9647,7983),(9652,7984),(9654,7986),(9655,7987),(9656,7988),(9657,7989),(9658,7990),(9659,7991),(9660,7992),(9662,7993),(9665,7995),(9666,7996),(9667,7997),(9668,7998),(9669,7999),(9670,8000),(9671,8001),(9672,8002),(9674,8003),(9676,8006),(9678,8008),(9679,8010),(9680,8011),(9681,8012),(9682,8013),(9684,8014),(9687,8015),(9688,8016),(9689,8017),(9691,8018),(9698,8019),(9699,8021),(9700,8022),(9701,8023),(9702,8024),(9703,8025),(9704,8026),(9705,8027),(9706,8028),(9707,8029),(9708,8030),(9709,8031),(9710,8032),(9712,8033),(9715,8034),(9719,8035),(9723,8036),(9724,8038),(9725,8039),(9727,8040),(9728,8041),(9729,8042),(9730,8043),(9731,8044),(9732,8045),(9735,8046),(9736,8047),(9737,8048),(9738,8051),(9739,8052),(9740,8054),(9741,8055),(9742,8056),(9743,8057),(9744,8060),(9745,8061),(9746,8062),(9747,8063),(9748,8064),(9749,8065),(9750,8066),(9751,8067),(9752,8068),(9753,8070),(9755,8071),(9756,8072),(9757,8073),(9760,8074),(9761,8075),(9765,8076),(9766,8077),(9767,8078),(9768,8079),(9769,8080),(9770,8081),(9771,8082),(9772,8083),(9773,8084),(9774,8085),(9775,8086),(9776,8087),(9777,8088),(9778,8089),(9780,8091),(9782,8094),(9783,8095),(9786,8096),(9787,8097),(9788,8098),(9789,8099),(9790,8100),(9792,8101),(9794,8102),(9796,8103),(9797,8104),(9809,8105),(9821,8106),(9834,8108),(9835,8109),(9843,8111),(9851,8114),(9852,8115),(9853,8116),(9854,8117),(9855,8118),(9856,8119),(9859,8120),(9860,8121),(9861,8122),(9862,8123),(9863,8124),(9865,8125),(9868,8126),(9869,8127),(9870,8128),(9871,8129),(9872,8130),(9873,8131),(9874,8132),(9878,8133),(9879,8134),(9883,8135),(9887,8136),(9888,8137),(9889,8138),(9893,8139),(9894,8140),(9898,8141),(9902,8142),(9904,8144),(9908,8145),(9909,8146),(9910,8147),(9917,8149),(9918,8150),(9920,8151),(9923,8152),(9924,8153),(9925,8155),(9929,8156),(9930,8158),(9931,8159),(9932,8160),(9933,8161),(9934,8162),(9936,8164),(9937,8166),(9938,8167),(9939,8168),(9940,8169),(9943,8170),(9944,8171),(9952,8172),(9953,8173),(9954,8174),(9958,8176),(9960,8179),(9962,8180),(9967,8181),(9972,8182),(9977,8183),(9985,8184),(9993,8185),(9998,8186),(10003,8187),(10008,8188),(10014,8189),(10018,8190),(10019,8191),(10020,8192),(10021,8193),(10022,8194),(10024,8196),(10025,8200),(10026,8201),(10027,8202),(10031,8203),(10032,8204),(10034,8205),(10035,8206),(10037,8208),(10038,8209),(10039,8210),(10040,8211),(10041,8212),(10042,8214),(10043,8215),(10044,8216),(10046,8217),(10047,8218),(10048,8219),(10049,8220),(10050,8221),(10053,8222),(10059,8223),(10060,8224),(10061,8228),(10062,8229),(10063,8230),(10064,8231),(10065,8232),(10066,8233),(10067,8234),(10068,8235),(10070,8236),(10072,8237),(10073,8239),(10074,8240),(10077,8241),(10078,8243),(10079,8244),(10080,8245),(10081,8246),(10082,8247),(10083,8248),(10084,8249),(10087,8250),(10088,8251),(10089,8252),(10092,8253),(10094,8254),(10095,8255),(10096,8256),(10097,8257),(10098,8258),(10099,8259),(10102,8260),(10103,8261),(10104,8262),(10105,8263),(10107,8264),(10110,8265),(10112,8266),(10115,8268),(10116,8269),(10117,8270),(10118,8271),(10119,8272),(10120,8273),(10121,8274),(10124,8275),(10125,8276),(10127,8278),(10128,8279),(10129,8280),(10130,8281),(10131,8282),(10132,8283),(10133,8284),(10134,8285),(10137,8286),(10139,8289),(10141,8291),(10142,8293),(10143,8294),(10144,8295),(10145,8296),(10147,8297),(10150,8298),(10151,8299),(10152,8300),(10154,8301),(10161,8302),(10162,8304),(10163,8305),(10164,8306),(10165,8307),(10166,8308),(10167,8309),(10168,8310),(10169,8311),(10170,8312),(10171,8313),(10172,8314),(10173,8315),(10175,8316),(10178,8317),(10182,8318),(10186,8319),(10187,8321),(10188,8322),(10190,8323),(10191,8324),(10192,8325),(10193,8326),(10194,8327),(10195,8328),(10198,8329),(10199,8330),(10200,8331),(10201,8336),(10202,8338),(10204,8341),(10206,8342),(10207,8343),(10209,8344),(10210,8345),(10211,8346),(10212,8347),(10213,8348),(10214,8349),(10215,8350),(10216,8351),(10217,8352),(10218,8353),(10219,8354),(10222,8355),(10223,8357),(10224,8358),(10225,8359),(10226,8360),(10227,8361),(10230,8362),(10231,8363),(10232,8365),(10233,8366),(10234,8367),(10235,8368),(10236,8369),(10237,8370),(10239,8371),(10240,8372),(10242,8376),(10244,8377),(10245,8378),(10246,8379),(10247,8380),(10248,8381),(10249,8382),(10250,8383),(10251,8384),(10252,8385),(10253,8386),(10254,8387),(10255,8388),(10257,8389),(10260,8390),(10261,8391),(10262,8392),(10263,8393),(10264,8395),(10265,8396),(10266,8398),(10267,8399),(10268,8400),(10269,8401),(10270,8402),(10273,8403),(10274,8404),(10275,8405),(10276,8406),(10277,8407),(10278,8408),(10279,8409),(10280,8410),(10282,8411),(10284,8412),(10285,8414),(10286,8415),(10287,8416),(10288,8417),(10289,8418),(10290,8419),(10291,8420),(10292,8421),(10293,8422),(10294,8423),(10296,8424),(10299,8425),(10300,8426),(10301,8427),(10302,8428),(10303,8429),(10307,8430),(10308,8431),(10309,8432),(10313,8433),(10314,8434),(10315,8435),(10316,8438),(10317,8439),(10318,8441),(10319,8442),(10320,8443),(10321,8444),(10322,8447),(10323,8448),(10324,8449),(10327,8451),(10328,8452),(10330,8454),(10331,8455),(10332,8456),(10333,8457),(10334,8458),(10336,8459),(10338,8460),(10339,8462),(10340,8463),(10341,8464),(10342,8465),(10343,8466),(10344,8467),(10345,8468),(10346,8469),(10347,8470),(10348,8471),(10349,8472),(10350,8473),(10351,8474),(10354,8475),(10357,8476),(10358,8478),(10359,8479),(10361,8480),(10362,8481),(10363,8482),(10364,8484),(10367,8485),(10368,8488),(10369,8489),(10371,8490),(10372,8496),(10373,8497),(10374,8498),(10375,8499),(10376,8500),(10377,8501),(10378,8502),(10379,8503),(10380,8504),(10381,8505),(10382,8506),(10383,8507),(10384,8508),(10385,8509),(10386,8510),(10390,8511),(10392,8512),(10393,8513),(10394,8514),(10397,8515),(10401,8516),(10402,8517),(10403,8518),(10408,8519),(10412,8520),(10413,8521),(10414,8522),(10419,8523),(10423,8524),(10424,8525),(10428,8526),(10433,8527),(10437,8528),(10440,8529),(10442,8531),(10447,8532),(10451,8534),(10452,8535),(10453,8537),(10454,8538),(10455,8539),(10456,8540),(10460,8541),(10461,8542),(10462,8543),(10463,8544),(10464,8545),(10467,8546),(10468,8547),(10469,8548),(10470,8549),(10471,8550),(10473,8551),(10474,8552),(10477,8553),(10478,8554),(10480,8555),(10481,8556),(10484,8557),(10485,8558),(10486,8559),(10489,8560),(10490,8561),(10493,8562),(10495,8564),(10498,8565),(10499,8567),(10500,8572),(10501,8573),(10502,8574),(10503,8575),(10504,8576),(10505,8577),(10506,8578),(10507,8579),(10508,8580),(10509,8582),(10511,8583),(10514,8584),(10515,8585),(10519,8586),(10520,8587),(10521,8588),(10522,8589),(10523,8590),(10524,8591),(10525,8592),(10526,8593),(10527,8594),(10528,8595),(10529,8596),(10530,8597),(10534,8598),(10536,8599),(10537,8600),(10540,8601),(10543,8603),(10544,8604),(10550,8605),(10551,8606),(10552,8607),(10553,8608),(10555,8609),(10557,8610),(10559,8611),(10560,8612),(10572,8613),(10584,8614),(10597,8616),(10598,8617),(10606,8619),(10614,8622),(10615,8623),(10616,8624),(10617,8625),(10618,8626),(10621,8627),(10622,8628),(10623,8629),(10625,8630),(10627,8631),(10632,8632),(10634,8634),(10636,8635),(10641,8636),(10646,8637),(10651,8638),(10659,8639),(10667,8640),(10672,8641),(10677,8642),(10682,8643),(10688,8644),(10692,8645),(10693,8646),(10694,8647),(10698,8648),(10703,8649),(10704,8650),(10710,8651),(10714,8652),(10717,8653),(10721,8654),(10722,8655),(10726,8656),(10732,8657),(10733,8658),(10735,8660),(10736,8664),(10737,8665),(10738,8667),(10739,8668),(10740,8669),(10741,8670),(10742,8671),(10743,8672),(10744,8673),(10745,8674),(10746,8675),(10747,8676),(10748,8677),(10749,8678),(10750,8679),(10751,8680),(10752,8681),(10754,8683),(10756,8687),(10757,8688),(10759,8691),(10760,8692),(10761,8693),(10762,8694),(10763,8695),(10764,8696),(10766,8697),(10768,8698),(10770,8699),(10771,8700),(10783,8701),(10795,8702),(10808,8704),(10809,8705),(10817,8707),(10825,8710),(10826,8711),(10827,8712),(10828,8714),(10829,8715),(10833,8716),(10845,8717),(10861,8718),(10874,8719),(10876,8721),(10877,8722),(10881,8723),(10893,8724),(10909,8725),(10922,8726),(10924,8728),(10925,8729),(10937,8730),(10953,8731),(10966,8732),(10968,8734),(10969,8735),(10977,8736),(10978,8737),(10982,8738),(10987,8739),(10988,8740),(10991,8742),(10993,8745),(10994,8746),(11002,8747),(11006,8748),(11008,8750),(11009,8751),(11017,8752),(11029,8753),(11041,8754),(11058,8755),(11060,8757),(11061,8758),(11069,8759),(11081,8760),(11098,8761),(11100,8763),(11101,8764),(11118,8765),(11120,8767),(11121,8768),(11133,8769),(11150,8770),(11153,8773),(11165,8774),(11182,8775),(11184,8777),(11185,8781),(11186,8782),(11187,8783),(11188,8784),(11189,8785),(11190,8786),(11191,8787),(11193,8788),(11195,8789),(11196,8791),(11197,8792),(11200,8793),(11201,8795),(11202,8796),(11203,8797),(11204,8798),(11205,8799),(11206,8800),(11207,8801),(11208,8802),(11209,8803),(11212,8805),(11213,8806),(11214,8807),(11216,8809),(11217,8810),(11218,8811),(11220,8812),(11221,8813),(11222,8814),(11223,8815),(11224,8816),(11225,8817),(11228,8818),(11229,8819),(11230,8820),(11231,8821),(11232,8822),(11234,8823),(11238,8824),(11240,8825),(11243,8827),(11244,8828),(11245,8829),(11246,8830),(11247,8831),(11248,8832),(11249,8833),(11252,8834),(11253,8835),(11255,8837),(11256,8838),(11257,8839),(11258,8840),(11259,8841),(11263,8842),(11265,8845),(11267,8847),(11268,8849),(11269,8850),(11270,8851),(11272,8852),(11275,8853),(11276,8854),(11277,8855),(11278,8856),(11279,8857),(11280,8862),(11281,8865),(11282,8866),(11283,8867),(11285,8870),(11287,8871),(11288,8872),(11289,8873),(11290,8874),(11291,8875),(11292,8876),(11293,8877),(11294,8878),(11295,8879),(11297,8881),(11298,8882),(11299,8884),(11300,8885),(11301,8886),(11302,8887),(11303,8888),(11304,8889),(11305,8891),(11306,8893),(11307,8894),(11308,8895),(11309,8896),(11310,8897),(11312,8899),(11314,8907),(11315,8908),(11316,8909),(11317,8910),(11318,8911),(11319,8912),(11320,8914),(11322,8915),(11323,8916),(11324,8917),(11326,8920),(11327,8921),(11330,8922),(11333,8923),(11336,8924),(11339,8925),(11341,8928),(11342,8929),(11343,8930),(11344,8931),(11346,8932),(11347,8933),(11349,8934),(11351,8936),(11353,8939),(11354,8940),(11355,8941),(11356,8942),(11358,8943),(11359,8944),(11360,8946),(11362,8949),(11363,8950),(11364,8951),(11365,8952),(11367,8953),(11368,8954),(11369,8956),(11371,8959),(11372,8960),(11373,8961),(11374,8962),(11376,8963),(11377,8964),(11379,8965),(11382,8966),(11383,8968),(11385,8972),(11386,8973),(11387,8974),(11388,8975),(11391,8976),(11392,8977),(11393,8978),(11394,8979),(11395,8980),(11396,8981),(11397,8982),(11398,8983),(11400,8985),(11401,8986),(11402,8987),(11403,8988),(11406,8989),(11407,8990),(11408,8992),(11409,8994),(11410,8995),(11411,8996),(11412,8997),(11413,8998),(11414,8999),(11416,9000),(11419,9001),(11420,9002),(11421,9004),(11424,9005),(11426,9007),(11427,9008),(11430,9009),(11431,9010),(11432,9012),(11437,9013),(11438,9015),(11439,9016),(11440,9017),(11443,9021),(11446,9022),(11447,9023),(11448,9024),(11449,9025),(11450,9026),(11451,9027),(11452,9028),(11457,9029),(11458,9030),(11459,9031),(11460,9032),(11466,9033),(11468,9034),(11469,9035),(11470,9036),(11472,9038),(11474,9039),(11475,9040),(11476,9042),(11477,9043),(11478,9044),(11479,9045),(11480,9046),(11481,9047),(11483,9048),(11484,9049),(11486,9051),(11488,9052),(11489,9053),(11490,9054),(11491,9055),(11492,9057),(11495,9058),(11496,9060),(11500,9063),(11501,9064),(11502,9065),(11503,9066),(11504,9067),(11506,9068),(11508,9069),(11510,9073),(11514,9074),(11515,9075),(11516,9076),(11517,9077),(11518,9078),(11519,9079),(11520,9080),(11521,9081),(11522,9082),(11523,9083),(11524,9084),(11529,9085),(11530,9086),(11531,9087),(11532,9088),(11538,9089),(11540,9090),(11541,9091),(11542,9092),(11544,9094),(11546,9095),(11547,9096),(11548,9098),(11549,9099),(11550,9100),(11551,9101),(11552,9102),(11555,9103),(11556,9105),(11557,9106),(11558,9107),(11559,9108),(11560,9109),(11561,9110),(11562,9111),(11566,9112),(11567,9113),(11568,9114),(11570,9116),(11571,9117),(11572,9118),(11573,9119),(11574,9120),(11575,9121),(11576,9122),(11577,9123),(11578,9124),(11579,9125),(11580,9126),(11581,9127),(11583,9128),(11584,9129),(11585,9130),(11587,9131),(11588,9132),(11589,9133),(11590,9134),(11591,9136),(11592,9137),(11593,9138),(11595,9140),(11596,9141),(11597,9142),(11598,9143),(11599,9144),(11600,9145),(11601,9146),(11602,9147),(11603,9148),(11604,9149),(11605,9150),(11606,9151),(11607,9152),(11608,9153),(11609,9154),(11610,9155),(11611,9156),(11612,9157),(11613,9158),(11614,9159),(11615,9160),(11616,9161),(11617,9162),(11618,9163),(11620,9164),(11622,9165),(11625,9166),(11626,9167),(11627,9168),(11631,9169),(11634,9170),(11635,9171),(11636,9172),(11638,9173),(11640,9174),(11641,9176),(11642,9177),(11643,9178),(11644,9179),(11645,9180),(11646,9181),(11647,9182),(11649,9183),(11652,9184),(11653,9185),(11655,9186),(11656,9187),(11657,9188),(11659,9190),(11660,9192),(11661,9194),(11664,9195),(11665,9196),(11666,9197),(11667,9198),(11671,9199),(11674,9200),(11677,9202),(11679,9206),(11681,9207),(11685,9210),(11686,9211),(11687,9212),(11688,9213),(11689,9214),(11690,9215),(11691,9216),(11692,9217),(11694,9218),(11697,9219),(11698,9220),(11699,9221),(11700,9222),(11701,9223),(11702,9224),(11705,9225),(11706,9228),(11707,9229),(11708,9230),(11709,9231),(11710,9232),(11711,9233),(11712,9235),(11713,9236),(11715,9238),(11716,9241),(11717,9242),(11718,9243),(11722,9244),(11723,9245),(11726,9246),(11727,9247),(11728,9248),(11729,9249),(11733,9251),(11735,9252),(11738,9253),(11739,9256),(11740,9257),(11743,9258),(11744,9260),(11745,9261),(11746,9262),(11747,9263),(11748,9264),(11749,9265),(11750,9266),(11751,9267),(11752,9268),(11754,9269),(11756,9270),(11758,9271),(11761,9272),(11762,9273),(11763,9274),(11764,9275),(11765,9276),(11770,9277),(11773,9278),(11774,9279),(11775,9280),(11777,9281),(11780,9282),(11781,9284),(11782,9285),(11783,9286),(11784,9287),(11785,9288),(11786,9289),(11787,9290),(11789,9291),(11792,9292),(11793,9293),(11795,9294),(11796,9295),(11797,9296),(11799,9298),(11800,9300),(11801,9302),(11803,9303),(11806,9304),(11807,9305),(11808,9306),(11809,9307),(11810,9308),(11811,9309),(11816,9310),(11819,9311),(11823,9313),(11825,9317),(11827,9318),(11829,9319),(11832,9320),(11833,9321),(11834,9323),(11835,9324),(11836,9325),(11837,9326),(11838,9327),(11840,9328),(11843,9329),(11844,9330),(11845,9331),(11849,9332),(11850,9333),(11853,9334),(11855,9335),(11858,9336),(11859,9337),(11861,9339),(11862,9340),(11866,9341),(11869,9342),(11870,9343),(11871,9345),(11872,9346),(11873,9347),(11874,9348),(11875,9349),(11877,9350),(11880,9351),(11881,9352),(11882,9353),(11883,9354),(11884,9355),(11885,9356),(11886,9357),(11887,9358),(11888,9359),(11891,9360),(11892,9361),(11896,9363),(11898,9367),(11899,9368),(11900,9369),(11901,9370),(11903,9373),(11906,9374),(11909,9375),(11910,9376),(11911,9378),(11912,9379),(11915,9380),(11916,9382),(11918,9383),(11922,9386),(11924,9387),(11925,9388),(11926,9389),(11927,9390),(11928,9391),(11929,9392),(11930,9393),(11933,9394),(11934,9395),(11937,9396),(11940,9397),(11941,9398),(11943,9400),(11944,9401),(11945,9402),(11946,9403),(11947,9405),(11948,9406),(11949,9407),(11950,9408),(11952,9411),(11953,9412),(11955,9413),(11957,9414),(11958,9415),(11959,9416),(11960,9417),(11961,9418),(11963,9419),(11965,9420),(11967,9421),(11968,9423),(11970,9426),(11971,9427),(11972,9428),(11973,9429),(11974,9430),(11975,9431),(11977,9432),(11979,9433),(11980,9435),(11981,9437),(11983,9438),(11984,9439),(11985,9440),(11986,9441),(11987,9442),(11989,9443),(11991,9444),(11993,9445),(11995,9446),(11996,9448),(11998,9451),(11999,9452),(12000,9453),(12001,9454),(12002,9455),(12003,9456),(12004,9457),(12005,9458),(12006,9459),(12007,9460),(12009,9461),(12010,9462),(12011,9463),(12012,9465),(12013,9466),(12014,9467),(12015,9469),(12016,9470),(12017,9471),(12018,9472),(12020,9473),(12021,9474),(12022,9475),(12024,9478),(12025,9479),(12026,9480),(12027,9482),(12028,9483),(12029,9485),(12031,9488),(12032,9489),(12033,9490),(12034,9491),(12035,9492),(12036,9493),(12037,9494),(12038,9495),(12044,9496),(12050,9497),(12054,9498),(12055,9499),(12056,9500),(12057,9501),(12058,9502),(12059,9504),(12060,9505),(12061,9506),(12062,9508),(12063,9509),(12064,9510),(12065,9511),(12066,9512),(12067,9514),(12068,9515),(12069,9516),(12070,9517),(12071,9518),(12072,9519),(12073,9520),(12076,9521),(12079,9522),(12080,9524),(12082,9526),(12083,9528),(12086,9530),(12087,9532),(12089,9535),(12090,9536),(12092,9537),(12093,9538),(12094,9539),(12095,9540),(12097,9541),(12099,9542),(12101,9546),(12102,9547),(12103,9548),(12104,9549),(12105,9550),(12106,9551),(12108,9552),(12110,9553),(12111,9555),(12112,9557),(12115,9558),(12116,9559),(12119,9560),(12122,9561),(12123,9563),(12124,9564),(12127,9565),(12128,9567),(12129,9568),(12131,9569),(12134,9570),(12136,9571),(12137,9573),(12139,9574),(12142,9577),(12144,9578),(12145,9579),(12146,9580),(12147,9581),(12148,9582),(12149,9583),(12152,9585),(12153,9586),(12154,9587),(12155,9588),(12156,9589),(12158,9590),(12160,9595),(12162,9596),(12163,9597),(12164,9598),(12167,9599),(12170,9600),(12171,9602),(12172,9603),(12173,9604),(12174,9605),(12175,9606),(12176,9607),(12177,9608),(12178,9609),(12179,9610),(12180,9611),(12181,9612),(12183,9613),(12184,9614),(12185,9615),(12186,9616),(12187,9617),(12188,9618),(12189,9619),(12190,9620),(12191,9621),(12192,9622),(12193,9623),(12194,9624),(12195,9625),(12196,9626),(12197,9627),(12198,9628),(12199,9629),(12200,9630),(12201,9631),(12203,9632),(12204,9633),(12205,9634),(12206,9635),(12208,9637),(12209,9638),(12211,9639),(12212,9640),(12213,9641),(12214,9642),(12215,9645),(12216,9648),(12217,9649),(12218,9650),(12219,9651),(12220,9652),(12221,9653),(12222,9654),(12223,9655),(12224,9656),(12225,9657),(12226,9658),(12228,9659),(12229,9660),(12230,9661),(12232,9662),(12233,9663),(12234,9664),(12235,9665),(12236,9666),(12237,9667),(12238,9668),(12239,9669),(12240,9670),(12241,9673),(12242,9674),(12243,9675),(12244,9676),(12245,9677),(12246,9678),(12247,9681),(12248,9682),(12249,9683),(12250,9684),(12251,9685),(12254,9686),(12255,9687),(12256,9688),(12257,9689),(12258,9690),(12261,9692),(12263,9694),(12265,9695),(12266,9696),(12270,9697),(12273,9698),(12274,9699),(12277,9700),(12282,9701),(12283,9703),(12287,9704),(12291,9705),(12295,9706),(12298,9707),(12299,9708),(12302,9709),(12307,9710),(12308,9712),(12312,9713),(12313,9714),(12314,9715),(12315,9716),(12319,9717),(12320,9718),(12321,9719),(12323,9720),(12324,9721),(12325,9722),(12329,9723),(12330,9724),(12331,9725),(12335,9726),(12339,9727),(12344,9728),(12346,9729),(12347,9731),(12351,9732),(12352,9733),(12353,9734),(12355,9735),(12357,9736),(12358,9737),(12360,9738),(12362,9741),(12363,9742),(12365,9743),(12366,9744),(12367,9745),(12368,9746),(12369,9747),(12370,9748),(12371,9749),(12374,9750),(12376,9752),(12379,9753),(12380,9754),(12381,9755),(12384,9756),(12385,9758),(12387,9759),(12388,9760),(12390,9761),(12391,9762),(12392,9763),(12393,9764),(12394,9765),(12395,9766),(12396,9767),(12397,9768),(12398,9769),(12399,9770),(12400,9771),(12401,9773),(12402,9775),(12403,9776),(12404,9777),(12405,9778),(12406,9779),(12407,9780),(12409,9782),(12410,9785),(12411,9786),(12412,9787),(12413,9788),(12414,9789),(12415,9790),(12416,9791),(12417,9792),(12418,9794),(12419,9797),(12420,9798),(12421,9799),(12423,9801),(12424,9802),(12425,9803),(12426,9804),(12429,9805),(12430,9807),(12431,9810),(12432,9811),(12433,9812),(12434,9813),(12435,9814),(12436,9815),(12438,9816),(12440,9817),(12441,9819),(12442,9821),(12443,9822),(12444,9823),(12445,9824),(12446,9825),(12447,9826),(12451,9827),(12452,9828),(12454,9829),(12455,9830),(12456,9831),(12460,9832),(12461,9833),(12462,9834),(12466,9835),(12467,9836),(12468,9837),(12470,9838),(12471,9840),(12472,9841),(12473,9842),(12474,9843),(12475,9844),(12476,9845),(12477,9846),(12478,9847),(12479,9848),(12480,9849),(12481,9850),(12482,9851),(12483,9852),(12486,9853),(12488,9855),(12489,9856),(12491,9857),(12492,9858),(12493,9859),(12494,9860),(12495,9861),(12496,9862),(12497,9863),(12498,9864),(12499,9865),(12500,9866),(12501,9867),(12502,9868),(12503,9869),(12504,9870),(12507,9871),(12510,9873),(12512,9875),(12513,9876),(12515,9877),(12516,9878),(12517,9879),(12518,9880),(12519,9881),(12520,9882),(12521,9883),(12522,9885),(12523,9886),(12524,9887),(12525,9888),(12526,9889),(12527,9890),(12528,9891),(12530,9893),(12531,9894),(12532,9895),(12533,9896),(12534,9897),(12535,9898),(12538,9899),(12541,9901),(12543,9903),(12544,9904),(12546,9905),(12547,9906),(12548,9907),(12549,9908),(12550,9909),(12551,9910),(12552,9911),(12553,9912),(12554,9914),(12555,9915),(12556,9916),(12557,9917),(12558,9920),(12559,9921),(12560,9922),(12561,9923),(12562,9924),(12563,9925),(12564,9926),(12567,9928),(12568,9929),(12570,9930),(12573,9931),(12574,9932),(12575,9933),(12576,9934),(12577,9935),(12578,9937),(12581,9938),(12582,9939),(12585,9940),(12586,9941),(12589,9943),(12590,9944),(12595,9945),(12600,9947),(12602,9950),(12603,9951),(12604,9952),(12605,9954),(12606,9956),(12607,9957),(12608,9960),(12609,9961),(12610,9962),(12611,9963),(12612,9964),(12613,9965),(12614,9966),(12615,9967),(12616,9968),(12617,9969),(12618,9970),(12619,9971),(12620,9972),(12621,9973),(12622,9974),(12623,9975),(12624,9976),(12628,9977),(12629,9978),(12632,9979),(12633,9980),(12635,9981),(12636,9982),(12637,9983),(12638,9984),(12642,9985),(12643,9986),(12645,9987),(12646,9988),(12647,9989),(12648,9990),(12649,9991),(12650,9992),(12651,9993),(12652,9994),(12653,9995),(12654,9996),(12655,9999),(12656,10000),(12657,10001),(12658,10002),(12659,10005),(12660,10006),(12661,10007),(12662,10008),(12663,10009),(12664,10010),(12665,10011),(12666,10012),(12667,10013),(12668,10014),(12669,10015),(12670,10016),(12673,10017),(12675,10018),(12676,10019),(12677,10020),(12678,10021),(12679,10024),(12680,10025),(12681,10026),(12682,10027),(12683,10028),(12684,10029),(12685,10030),(12686,10031),(12687,10032),(12688,10033),(12689,10034),(12690,10035),(12693,10036),(12694,10037),(12695,10039),(12696,10040),(12697,10041),(12698,10042),(12699,10044),(12700,10045),(12701,10046),(12702,10047),(12703,10049),(12704,10050),(12705,10051),(12706,10052),(12707,10053),(12708,10054),(12709,10055),(12710,10056),(12711,10057),(12714,10058),(12716,10059),(12717,10061),(12718,10062),(12719,10064),(12720,10066),(12721,10067),(12722,10068),(12723,10069),(12724,10070),(12725,10071),(12728,10072),(12729,10073),(12730,10074),(12731,10075),(12732,10077),(12733,10079),(12734,10080),(12735,10082),(12739,10083),(12744,10084),(12746,10085),(12747,10087),(12748,10089),(12749,10090),(12750,10091),(12751,10092),(12752,10093),(12753,10094),(12757,10095),(12758,10096),(12759,10097),(12760,10100),(12761,10101),(12764,10102),(12767,10103),(12770,10105),(12771,10108),(12772,10109),(12773,10110),(12777,10111),(12778,10112),(12779,10113),(12783,10115),(12784,10116),(12786,10117),(12787,10118),(12788,10119),(12789,10120),(12790,10121),(12791,10122),(12792,10123),(12793,10124),(12794,10125),(12795,10126),(12796,10127),(12797,10128),(12798,10129),(12799,10130),(12802,10131),(12804,10133),(12805,10134),(12806,10135),(12807,10138),(12808,10139),(12809,10140),(12810,10142),(12811,10143),(12812,10144),(12813,10145),(12814,10146),(12815,10147),(12820,10148),(12822,10149),(12823,10151),(12824,10152),(12826,10154),(12827,10155),(12831,10156),(12833,10157),(12834,10158),(12835,10159),(12836,10160),(12837,10161),(12838,10162),(12839,10163),(12844,10164),(12847,10165),(12848,10167),(12850,10169),(12851,10170),(12852,10171),(12853,10172),(12854,10173),(12855,10174),(12856,10175),(12861,10176),(12862,10177),(12864,10178),(12865,10179),(12866,10181),(12867,10183),(12869,10187),(12870,10188),(12874,10189),(12876,10190),(12877,10191),(12881,10193),(12882,10194),(12883,10195),(12884,10196),(12886,10197),(12887,10198),(12888,10200),(12889,10203),(12890,10204),(12891,10205),(12892,10206),(12893,10207),(12897,10208),(12898,10209),(12901,10210),(12902,10211),(12905,10212),(12908,10213),(12909,10215),(12910,10216),(12911,10218),(12912,10219),(12914,10220),(12915,10221),(12916,10222),(12917,10223),(12920,10224),(12921,10225),(12925,10227),(12926,10229),(12927,10232),(12928,10233),(12929,10234),(12930,10235),(12931,10236),(12932,10237),(12933,10238),(12934,10239),(12935,10242),(12936,10243),(12937,10244),(12938,10245),(12939,10246),(12940,10247),(12942,10248),(12943,10251),(12944,10252),(12945,10253),(12946,10254),(12947,10255),(12948,10256),(12949,10257),(12954,10259),(12956,10261),(12957,10264),(12958,10265),(12960,10269),(12961,10270),(12962,10271),(12963,10272),(12964,10273),(12965,10274),(12966,10275),(12967,10276),(12969,10277),(12970,10279),(12971,10280),(12972,10281),(12973,10282),(12974,10283),(12976,10285),(12977,10287),(12978,10289),(12979,10291),(12982,10294),(12986,10295),(12987,10296),(12990,10297),(12991,10298),(12992,10299),(12993,10301),(12994,10302),(12995,10303),(12996,10304),(12997,10305),(12999,10306),(13001,10307),(13003,10308),(13004,10310),(13005,10311),(13006,10312),(13007,10313),(13008,10314),(13009,10315),(13010,10316),(13011,10318),(13012,10319),(13014,10321),(13015,10322),(13016,10323),(13017,10324),(13018,10325),(13019,10327),(13020,10328),(13021,10329),(13022,10330),(13027,10331),(13028,10332),(13029,10333),(13030,10334),(13036,10335),(13038,10336),(13039,10337),(13040,10338),(13042,10340),(13044,10341),(13045,10342),(13046,10345),(13047,10346),(13048,10347),(13049,10348),(13050,10349),(13051,10350),(13052,10351),(13053,10352),(13054,10353),(13055,10354),(13056,10355),(13057,10356),(13058,10357),(13059,10358),(13060,10359),(13061,10360),(13062,10361),(13063,10362),(13064,10363),(13065,10365),(13070,10366),(13071,10367),(13072,10368),(13073,10369),(13079,10370),(13082,10371),(13083,10372),(13084,10373),(13085,10374),(13086,10376),(13087,10377),(13088,10378),(13089,10379),(13090,10380),(13091,10381),(13093,10382),(13094,10383),(13096,10385),(13098,10386),(13099,10387),(13100,10388),(13101,10389),(13102,10390),(13103,10391),(13104,10392),(13105,10393),(13106,10394),(13107,10396),(13108,10397),(13109,10398),(13110,10399),(13111,10400),(13112,10402),(13113,10403),(13114,10404),(13115,10405),(13116,10406),(13117,10407),(13118,10409),(13121,10410),(13122,10413),(13123,10416),(13124,10417),(13125,10418),(13126,10419),(13127,10420),(13128,10421),(13129,10422),(13130,10423),(13131,10424),(13136,10425),(13137,10426),(13138,10427),(13139,10428),(13145,10429),(13147,10430),(13148,10431),(13149,10432),(13151,10434),(13153,10435),(13154,10436),(13155,10438),(13156,10439),(13157,10440),(13158,10441),(13159,10442),(13160,10443),(13162,10444),(13163,10445),(13165,10447),(13167,10448),(13168,10449),(13169,10450),(13170,10451),(13171,10452),(13172,10453),(13173,10454),(13174,10455),(13175,10457),(13176,10458),(13177,10459),(13178,10460),(13179,10461),(13180,10462),(13181,10463),(13182,10464),(13183,10465),(13184,10467),(13185,10469),(13188,10470),(13189,10472),(13190,10476),(13191,10477),(13192,10478),(13193,10479),(13194,10480),(13195,10481),(13196,10482),(13197,10483),(13198,10484),(13199,10485),(13200,10486),(13201,10487),(13202,10488),(13203,10489),(13206,10490),(13208,10492),(13209,10494),(13210,10495),(13211,10496),(13212,10497),(13213,10498),(13214,10499),(13216,10500),(13217,10501),(13218,10502),(13223,10503),(13225,10504),(13226,10505),(13227,10506),(13228,10507),(13229,10508),(13230,10509),(13231,10510),(13232,10511),(13233,10512),(13236,10513),(13239,10514),(13244,10516),(13246,10519),(13249,10520),(13250,10521),(13251,10522),(13254,10523),(13255,10524),(13256,10525),(13258,10526),(13259,10528),(13261,10529),(13262,10530),(13263,10531),(13264,10532),(13265,10533),(13266,10534),(13267,10535),(13268,10536),(13269,10537),(13270,10538),(13271,10539),(13272,10540),(13273,10541),(13274,10542),(13275,10543),(13276,10544),(13277,10546),(13278,10547),(13281,10548),(13285,10549),(13287,10550),(13290,10551),(13291,10552),(13292,10553),(13293,10554),(13294,10555),(13295,10556),(13296,10557),(13300,10558),(13301,10559),(13309,10561),(13311,10565),(13314,10566),(13315,10568),(13316,10569),(13317,10572),(13318,10573),(13319,10574),(13320,10575),(13321,10576),(13323,10577),(13325,10578),(13326,10579),(13327,10580),(13328,10581),(13329,10582),(13330,10583),(13331,10584),(13334,10585),(13337,10586),(13338,10587),(13339,10588),(13340,10589),(13343,10590),(13346,10592),(13347,10593),(13348,10594),(13349,10595),(13352,10596),(13353,10598),(13354,10600),(13355,10601),(13356,10602),(13358,10603),(13359,10605),(13360,10606),(13361,10607),(13362,10609),(13363,10610),(13364,10611),(13365,10612),(13370,10613),(13371,10614),(13372,10615),(13374,10616),(13375,10618),(13376,10619),(13377,10620),(13378,10621),(13379,10622),(13380,10623),(13381,10624),(13382,10625),(13383,10626),(13384,10627),(13385,10628),(13386,10629),(13387,10631),(13388,10632),(13389,10633),(13390,10634),(13391,10635),(13392,10636),(13393,10637),(13394,10638),(13395,10640),(13396,10641),(13397,10642),(13398,10643),(13399,10644),(13400,10645),(13401,10646),(13402,10647),(13403,10648),(13404,10649),(13405,10651),(13406,10652),(13407,10653),(13408,10654),(13409,10655),(13410,10656),(13411,10657),(13412,10659),(13413,10660),(13414,10661),(13415,10662),(13416,10663),(13417,10666),(13418,10667),(13419,10668),(13420,10669),(13422,10671),(13426,10673),(13427,10674),(13428,10675),(13429,10676),(13430,10677),(13431,10678),(13432,10679),(13433,10680),(13435,10681),(13436,10682),(13437,10683),(13438,10684),(13439,10685),(13440,10686),(13441,10688),(13443,10689),(13444,10690),(13445,10691),(13446,10692),(13447,10693),(13448,10694),(13451,10695),(13454,10696),(13455,10697),(13456,10698),(13459,10699),(13462,10700),(13463,10702),(13464,10703),(13465,10704),(13466,10705),(13467,10706),(13468,10707),(13469,10708),(13470,10709),(13471,10710),(13472,10711),(13473,10712),(13474,10713),(13475,10714),(13476,10715),(13477,10716),(13478,10717),(13479,10718),(13480,10719),(13481,10720),(13482,10721),(13483,10722),(13484,10723),(13485,10724),(13486,10725),(13488,10727),(13489,10728),(13490,10729),(13491,10730),(13492,10731),(13493,10732),(13494,10733),(13495,10734),(13496,10736),(13497,10738),(13498,10740),(13499,10741),(13500,10742),(13501,10743),(13502,10744),(13503,10745),(13504,10746),(13505,10747),(13509,10748),(13510,10749),(13511,10750),(13515,10751),(13517,10753),(13518,10756),(13519,10757),(13520,10758),(13521,10759),(13522,10760),(13523,10761),(13527,10762),(13528,10763),(13529,10764),(13530,10765),(13531,10766),(13532,10767),(13533,10769),(13534,10770),(13535,10771),(13538,10772),(13541,10774),(13542,10775),(13543,10776),(13544,10777),(13546,10778),(13547,10779),(13550,10780),(13551,10781),(13552,10782),(13553,10783),(13554,10784),(13556,10785),(13557,10786),(13560,10787),(13561,10789),(13562,10790),(13563,10791),(13564,10792),(13565,10793),(13568,10794),(13569,10795),(13570,10797),(13572,10798),(13574,10801),(13575,10802),(13576,10803),(13577,10804),(13578,10805),(13579,10806),(13580,10807),(13585,10808),(13586,10809),(13587,10810),(13593,10811),(13595,10812),(13596,10813),(13597,10814),(13599,10816),(13601,10817),(13602,10818),(13603,10821),(13604,10822),(13605,10823),(13606,10824),(13607,10825),(13608,10826),(13609,10827),(13610,10828),(13613,10829),(13616,10830),(13621,10832),(13622,10834),(13625,10835),(13626,10837),(13627,10838),(13628,10839),(13629,10840),(13630,10841),(13631,10842),(13632,10843),(13636,10844),(13637,10845),(13638,10846),(13640,10848),(13641,10849),(13642,10850),(13643,10851),(13644,10852),(13645,10853),(13646,10854),(13647,10855),(13648,10856),(13649,10857),(13650,10858),(13651,10859),(13653,10860),(13654,10861),(13655,10862),(13657,10863),(13658,10864),(13659,10865),(13660,10866),(13661,10868),(13662,10869),(13663,10870),(13665,10872),(13666,10873),(13667,10874),(13670,10875),(13674,10876),(13676,10877),(13677,10878),(13678,10879),(13679,10880),(13680,10881),(13681,10882),(13682,10883),(13683,10884),(13684,10885),(13685,10886),(13686,10887),(13688,10888),(13691,10889),(13692,10890),(13694,10891),(13695,10892),(13697,10894),(13698,10897),(13699,10898),(13700,10899),(13701,10900),(13703,10901),(13705,10903),(13706,10904),(13707,10905),(13708,10906),(13711,10907),(13712,10910),(13714,10911),(13715,10912),(13716,10913),(13717,10914),(13718,10915),(13719,10916),(13720,10917),(13721,10918),(13722,10919),(13725,10920),(13726,10921),(13727,10922),(13728,10923),(13729,10924),(13730,10925),(13731,10926),(13732,10927),(13733,10928),(13734,10929),(13735,10930),(13736,10931),(13738,10933),(13739,10934),(13740,10935),(13741,10936),(13742,10937),(13743,10938),(13744,10939),(13745,10940),(13746,10941),(13747,10942),(13748,10943),(13749,10944),(13750,10945),(13751,10946),(13752,10947),(13753,10949),(13754,10950),(13757,10951),(13758,10952),(13759,10953),(13760,10954),(13761,10955),(13762,10956),(13763,10957),(13764,10958),(13765,10959),(13766,10960),(13767,10961),(13768,10962),(13769,10963),(13770,10964),(13771,10965),(13772,10966),(13773,10967),(13777,10968),(13778,10969),(13779,10970),(13780,10971),(13784,10972),(13787,10973),(13788,10974),(13789,10975),(13791,10976),(13794,10977),(13795,10979),(13796,10980),(13797,10981),(13798,10982),(13799,10983),(13803,10984),(13806,10985),(13810,10987),(13811,10990),(13812,10991),(13813,10992),(13817,10993),(13818,10994),(13819,10995),(13820,10996),(13821,10997),(13823,10999),(13824,11000),(13825,11002),(13828,11004),(13829,11005),(13830,11006),(13832,11007),(13835,11008),(13836,11009),(13837,11010),(13839,11012),(13840,11013),(13841,11015),(13842,11019),(13845,11020),(13846,11022),(13847,11025),(13848,11026),(13849,11027),(13850,11028),(13853,11029),(13854,11030),(13856,11031),(13860,11037),(13861,11038),(13863,11039),(13865,11040),(13866,11041),(13869,11042),(13870,11044),(13871,11045),(13872,11046),(13876,11047),(13877,11056),(13878,11057),(13879,11058),(13884,11059),(13885,11063),(13886,11065),(13888,11068),(13889,11069),(13891,11070),(13893,11071),(13895,11072),(13897,11073),(13899,11076),(13901,11077),(13902,11078),(13903,11079),(13904,11080),(13905,11081),(13907,11082),(13908,11084),(13909,11085),(13910,11086),(13912,11087),(13914,11088),(13915,11090),(13916,11091),(13918,11092),(13919,11093),(13922,11094),(13923,11096),(13925,11097),(13926,11099),(13927,11100),(13928,11101),(13930,11102),(13931,11103),(13934,11104),(13936,11105),(13938,11106),(13939,11107),(13940,11108),(13942,11109),(13944,11111),(13945,11113),(13946,11114),(13947,11115),(13948,11116),(13950,11117),(13951,11119),(13953,11120),(13954,11121),(13955,11122),(13957,11123),(13959,11125),(13960,11126),(13962,11127),(13964,11128),(13966,11130),(13967,11131),(13968,11132),(13971,11134),(13972,11136),(13974,11140),(13975,11141),(13977,11142),(13978,11143),(13979,11144),(13980,11145),(13981,11146),(13982,11147),(13983,11148),(13984,11149),(13985,11150),(13986,11151),(13987,11152),(13988,11153),(13989,11154),(13990,11155),(13991,11156),(13992,11157),(13993,11158),(13994,11159),(13996,11161),(13997,11163),(13998,11164),(13999,11165),(14000,11166),(14001,11167),(14002,11168),(14003,11169),(14004,11170),(14005,11171),(14006,11172),(14007,11173),(14008,11174),(14009,11175),(14010,11176),(14011,11177),(14012,11178),(14013,11179),(14014,11180),(14015,11181),(14016,11182),(14017,11183),(14018,11184),(14019,11185),(14020,11186),(14021,11187),(14022,11188),(14023,11189),(14024,11190),(14025,11191),(14026,11192),(14027,11193),(14028,11194),(14029,11195),(14030,11196),(14031,11197),(14032,11198),(14033,11199),(14034,11200),(14035,11201),(14036,11202),(14037,11203),(14038,11204),(14039,11205),(14040,11206),(14041,11207),(14042,11208),(14043,11209),(14044,11210),(14045,11211),(14046,11212),(14047,11213),(14048,11214),(14049,11215),(14050,11216),(14051,11217),(14053,11219),(14054,11220),(14055,11221),(14056,11222),(14057,11224),(14058,11225),(14059,11226),(14060,11227),(14061,11228),(14062,11229),(14063,11230),(14064,11231),(14065,11232),(14066,11233),(14067,11234),(14068,11235),(14069,11236),(14070,11237),(14071,11238),(14072,11239),(14073,11240),(14074,11241),(14075,11242),(14076,11243),(14077,11244),(14078,11245),(14079,11246),(14080,11247),(14081,11248),(14082,11249),(14083,11250),(14085,11255),(14086,11256),(14087,11257),(14088,11258),(14089,11259),(14090,11260),(14091,11261),(14092,11262),(14093,11263),(14094,11264),(14095,11265),(14096,11266),(14097,11267),(14098,11268),(14099,11269),(14100,11270),(14101,11271),(14102,11272),(14103,11273),(14104,11274),(14105,11275),(14106,11276),(14107,11277),(14108,11278),(14109,11279),(14110,11280),(14111,11281),(14112,11282),(14113,11283),(14114,11284),(14115,11285),(14116,11286),(14117,11287),(14118,11288),(14119,11289),(14120,11290),(14121,11291),(14122,11292),(14123,11293),(14124,11294),(14125,11295),(14126,11296),(14127,11297),(14128,11298),(14129,11299),(14130,11300),(14131,11301),(14132,11302),(14133,11303),(14134,11304),(14135,11305),(14136,11306),(14137,11307),(14138,11308),(14139,11309),(14140,11310),(14141,11311),(14142,11312),(14143,11313),(14144,11314),(14145,11315),(14146,11316),(14147,11317),(14148,11318),(14149,11319),(14150,11320),(14151,11321),(14152,11322),(14153,11323),(14154,11324),(14155,11325),(14156,11326),(14157,11327),(14158,11328),(14159,11329),(14160,11330),(14161,11331),(14162,11332),(14163,11333),(14164,11334),(14165,11335),(14166,11336),(14167,11337),(14168,11338),(14169,11339),(14170,11340),(14171,11341),(14172,11342),(14173,11343),(14174,11344),(14175,11345),(14176,11346),(14177,11347),(14178,11348),(14179,11349),(14180,11350),(14181,11351),(14182,11352),(14183,11353),(14184,11354),(14185,11355),(14186,11356),(14187,11357),(14188,11358),(14189,11359),(14190,11360),(14191,11361),(14192,11362),(14193,11363),(14194,11364),(14195,11365),(14196,11366),(14197,11367),(14198,11368),(14199,11369),(14200,11370),(14201,11371),(14202,11372),(14203,11373),(14204,11374),(14205,11375),(14206,11376),(14207,11377),(14208,11378),(14209,11379),(14210,11380),(14211,11381),(14212,11382),(14213,11383),(14214,11384),(14215,11385),(14216,11386),(14217,11387),(14218,11388),(14219,11389),(14220,11390),(14221,11391),(14222,11392),(14223,11393),(14224,11394),(14225,11395),(14226,11396),(14227,11397),(14228,11398),(14229,11399),(14230,11400),(14231,11401),(14232,11402),(14233,11403),(14234,11404),(14235,11405),(14236,11406),(14237,11407),(14238,11408),(14239,11409),(14240,11410),(14241,11411),(14242,11412),(14243,11413),(14244,11414),(14245,11415),(14246,11416),(14247,11417),(14248,11418),(14249,11419),(14250,11420),(14251,11421),(14252,11422),(14253,11423),(14254,11424),(14255,11425),(14256,11426),(14257,11427),(14258,11428),(14259,11429),(14260,11430),(14261,11431),(14262,11432),(14263,11433),(14264,11434),(14265,11435),(14266,11436),(14267,11437),(14268,11438),(14269,11439),(14270,11440),(14271,11441),(14272,11442),(14273,11443),(14274,11444),(14275,11445),(14276,11446),(14277,11447),(14278,11448),(14279,11449),(14280,11450),(14281,11451),(14282,11452),(14283,11453),(14284,11454),(14285,11455),(14286,11456),(14287,11457),(14288,11458),(14289,11459),(14290,11460),(14291,11461),(14292,11462),(14293,11463),(14294,11464),(14295,11465),(14296,11466),(14297,11467),(14298,11468),(14299,11469),(14300,11470),(14301,11471),(14302,11472),(14303,11473),(14304,11474),(14305,11475),(14306,11476),(14307,11477),(14308,11478),(14309,11479),(14310,11480),(14311,11481),(14312,11482),(14313,11483),(14314,11484),(14315,11485),(14316,11486),(14317,11487),(14318,11488),(14319,11489),(14320,11490),(14321,11491),(14322,11492),(14323,11493),(14324,11494),(14325,11495),(14326,11496),(14327,11497),(14328,11498),(14329,11499),(14330,11500),(14331,11501),(14332,11502),(14333,11503),(14334,11504),(14335,11505),(14336,11506),(14337,11507),(14338,11508),(14339,11509),(14340,11510),(14341,11511),(14342,11512),(14343,11513),(14344,11514),(14345,11515),(14346,11516),(14347,11517),(14348,11518),(14349,11519),(14350,11520),(14351,11521),(14352,11522),(14353,11523),(14354,11524),(14355,11525),(14356,11526),(14357,11527),(14358,11528),(14359,11529),(14360,11530),(14361,11531),(14362,11532),(14363,11533),(14364,11534),(14365,11535),(14366,11536),(14367,11537),(14368,11538),(14369,11539),(14370,11540),(14371,11541),(14372,11542),(14373,11543),(14374,11544),(14375,11545),(14376,11546),(14377,11547),(14378,11548),(14379,11549),(14380,11550),(14381,11551),(14382,11552),(14383,11553),(14384,11554),(14385,11555),(14386,11556),(14387,11557),(14388,11558),(14389,11559),(14390,11560),(14391,11561),(14392,11562),(14393,11563),(14394,11564),(14395,11565),(14396,11566),(14397,11567),(14398,11568),(14399,11569),(14400,11570),(14401,11571),(14402,11572),(14403,11573),(14404,11574),(14405,11575),(14406,11576),(14407,11577),(14408,11578),(14409,11579),(14410,11580),(14411,11581),(14412,11582),(14413,11583),(14414,11584),(14415,11585),(14416,11586),(14417,11587),(14418,11588),(14419,11589),(14420,11590),(14421,11591),(14423,11595),(14424,11596),(14425,11597),(14426,11598),(14427,11599),(14428,11600),(14429,11601),(14430,11602),(14431,11603),(14432,11604),(14438,11605),(14439,11606),(14440,11607),(14441,11608),(14442,11609),(14443,11610),(14444,11611),(14445,11612),(14446,11613),(14447,11614),(14448,11615),(14449,11616),(14450,11617),(14451,11618),(14452,11619),(14453,11620),(14454,11621),(14455,11623),(14456,11624),(14457,11625),(14458,11626),(14459,11627),(14460,11628),(14461,11629),(14462,11630),(14463,11631),(14464,11632),(14465,11633),(14466,11634),(14467,11635),(14468,11636),(14469,11637),(14470,11638),(14471,11639),(14472,11640),(14473,11641),(14474,11642),(14475,11643),(14476,11644),(14477,11645),(14478,11646),(14479,11647),(14480,11648),(14481,11649),(14482,11650),(14483,11651),(14484,11652),(14485,11653),(14486,11654),(14487,11655),(14488,11656),(14489,11657),(14490,11658),(14491,11659),(14492,11660),(14493,11661),(14494,11662),(14495,11663),(14496,11664),(14497,11665),(14498,11666),(14499,11667),(14500,11668),(14501,11669),(14502,11670),(14503,11671),(14504,11672),(14505,11673),(14506,11674),(14507,11675),(14508,11676),(14509,11677),(14510,11678),(14511,11679),(14512,11680),(14513,11681),(14514,11682),(14515,11683),(14516,11684),(14517,11685),(14518,11686),(14519,11687),(14520,11688),(14521,11689),(14522,11690),(14523,11691),(14524,11692),(14525,11693),(14526,11694),(14527,11695),(14528,11696),(14529,11697),(14530,11698),(14531,11699),(14532,11701),(14533,11702),(14534,11703),(14535,11704),(14536,11705),(14537,11706),(14538,11707),(14539,11708),(14540,11709),(14541,11710),(14542,11711),(14543,11712),(14544,11713),(14545,11714),(14546,11715),(14547,11716),(14548,11717),(14549,11718),(14550,11719),(14551,11720),(14552,11721),(14553,11723),(14554,11724),(14555,11725),(14556,11726),(14557,11727),(14558,11728),(14559,11729),(14560,11730),(14561,11731),(14562,11732),(14563,11733),(14564,11734),(14565,11735),(14566,11736),(14567,11737),(14568,11738),(14569,11739),(14570,11740),(14571,11741),(14572,11742),(14573,11743),(14574,11744),(14575,11745),(14576,11746),(14577,11747),(14578,11748),(14579,11749),(14580,11750),(14581,11751),(14582,11752),(14583,11753),(14584,11754),(14585,11755),(14586,11756),(14587,11757),(14588,11758),(14589,11759),(14590,11760),(14591,11761),(14592,11762),(14593,11763),(14594,11764),(14595,11765),(14596,11766),(14597,11767),(14598,11768),(14599,11769),(14600,11770),(14601,11771),(14602,11772),(14603,11773),(14604,11774),(14605,11775),(14606,11776),(14607,11777),(14608,11778),(14609,11779),(14610,11780),(14611,11781),(14612,11782),(14613,11783),(14614,11784),(14615,11785),(14616,11786),(14617,11787),(14618,11788),(14619,11789),(14620,11790),(14621,11791),(14622,11792),(14623,11793),(14624,11794),(14625,11795),(14626,11796),(14627,11797),(14628,11798),(14629,11799),(14630,11800),(14631,11801),(14632,11802),(14633,11803),(14634,11804),(14635,11805),(14636,11806),(14637,11807),(14638,11808),(14639,11809),(14640,11810),(14641,11811),(14642,11812),(14643,11813),(14644,11814),(14645,11815),(14646,11816),(14647,11817),(14648,11818),(14649,11819),(14650,11820),(14651,11821),(14652,11822),(14653,11823),(14654,11824),(14655,11825),(14656,11826),(14657,11827),(14658,11828),(14659,11829),(14660,11830),(14661,11831),(14662,11832),(14663,11833),(14664,11834),(14665,11835),(14666,11836),(14667,11837),(14668,11838),(14669,11839),(14670,11840),(14671,11841),(14672,11842),(14673,11843),(14674,11844),(14675,11845),(14676,11846),(14677,11847),(14678,11848),(14679,11849),(14680,11850),(14681,11851),(14682,11852),(14683,11853),(14684,11854),(14685,11855),(14686,11856),(14687,11857),(14688,11858),(14689,11859),(14690,11860),(14691,11861),(14692,11862),(14693,11863),(14694,11864),(14695,11865),(14696,11866),(14697,11867),(14698,11868),(14699,11869),(14700,11870),(14701,11871),(14702,11872),(14703,11873),(14704,11874),(14705,11875),(14706,11876),(14707,11877),(14708,11878),(14709,11879),(14710,11880),(14711,11881),(14712,11882),(14713,11883),(14714,11884),(14715,11885),(14716,11886),(14717,11887),(14718,11888),(14719,11889),(14720,11890),(14721,11891),(14722,11892),(14723,11893),(14724,11894),(14725,11895),(14726,11896),(14727,11897),(14728,11898),(14729,11899),(14730,11900),(14731,11901),(14732,11902),(14733,11903),(14734,11904),(14735,11905),(14736,11906),(14737,11907),(14738,11908),(14739,11909),(14740,11911),(14741,11912),(14742,11913),(14743,11914),(14744,11915),(14745,11916),(14746,11917),(14747,11918),(14748,11919),(14749,11920),(14750,11921),(14751,11922),(14752,11923),(14753,11925),(14754,11926),(14755,11928),(14756,11929),(14757,11930),(14758,11931),(14759,11932),(14760,11933),(14761,11934),(14762,11935),(14763,11937),(14764,11938),(14765,11939),(14766,11940),(14767,11941),(14768,11942),(14769,11944),(14770,11945),(14771,11947),(14772,11948),(14773,11950),(14774,11951),(14775,11952),(14776,11953),(14777,11954),(14778,11955),(14779,11956),(14780,11957),(14781,11958),(14782,11959),(14783,11960),(14784,11961),(14785,11962),(14786,11963),(14787,11964),(14788,11965),(14789,11966),(14790,11967),(14791,11969),(14792,11970),(14793,11971),(14794,11972),(14795,11973),(14796,11974),(14797,11975),(14798,11976),(14799,11977),(14800,11978),(14801,11979),(14802,11980),(14803,11981),(14804,11982),(14805,11983),(14806,11984),(14807,11985),(14808,11987),(14809,11988),(14810,11989),(14811,11990),(14812,11991),(14813,11992),(14814,11993),(14815,11994),(14816,11995),(14817,11996),(14818,11998),(14819,11999),(14820,12000),(14821,12001),(14822,12002),(14823,12003),(14824,12004),(14825,12005),(14826,12007),(14827,12008),(14828,12009),(14829,12010),(14830,12011),(14831,12013),(14832,12014),(14833,12015),(14834,12016),(14835,12017),(14836,12018),(14837,12019),(14838,12020),(14839,12021),(14840,12022),(14841,12023),(14842,12024),(14843,12025),(14844,12027),(14845,12028),(14846,12029),(14847,12030),(14848,12031),(14849,12032),(14850,12033),(14851,12034),(14852,12035),(14854,12037),(14855,12038),(14856,12039),(14857,12040),(14858,12041),(14859,12042),(14860,12043),(14861,12044),(14862,12045),(14863,12046),(14864,12047),(14865,12048),(14866,12049),(14867,12050),(14868,12051),(14869,12052),(14870,12053),(14871,12054),(14872,12056),(14873,12057),(14874,12058),(14875,12059),(14876,12060),(14877,12061),(14878,12062),(14879,12063),(14880,12064),(14881,12065),(14882,12066),(14883,12067),(14884,12068),(14885,12069),(14886,12070),(14887,12071),(14888,12072),(14889,12073),(14890,12074),(14891,12075),(14892,12076),(14893,12077),(14894,12078),(14895,12079),(14896,12080),(14897,12082),(14898,12083),(14899,12084),(14900,12085),(14901,12086),(14902,12087),(14903,12088),(14904,12089),(14905,12090),(14906,12091),(14907,12092),(14908,12093),(14909,12094),(14910,12095),(14911,12096),(14912,12097),(14913,12098),(14914,12099),(14915,12100),(14916,12101),(14917,12102),(14918,12103),(14919,12104),(14920,12105),(14921,12106),(14922,12107),(14923,12108),(14924,12109),(14925,12110),(14926,12111),(14927,12112),(14928,12113),(14929,12114),(14930,12115),(14931,12116),(14932,12117),(14933,12119),(14934,12120),(14935,12121),(14936,12122),(14937,12123),(14938,12124),(14939,12125),(14940,12126),(14941,12127),(14942,12128),(14943,12129),(14944,12130),(14945,12131),(14946,12132),(14947,12133),(14948,12134),(14949,12136),(14950,12137),(14951,12138),(14952,12139),(14953,12140),(14954,12142),(14955,12143),(14956,12144),(14957,12145),(14958,12146),(14959,12147),(14960,12148),(14961,12149),(14962,12150),(14963,12152),(14964,12153),(14965,12154),(14966,12155),(14967,12156),(14968,12157),(14969,12158),(14970,12159),(14971,12161),(14972,12162),(14973,12163),(14974,12164),(14975,12165),(14976,12166),(14977,12167),(14978,12168),(14979,12169),(14980,12170),(14981,12171),(14982,12172),(14983,12173),(14984,12174),(14985,12175),(14986,12176),(14987,12177),(14988,12178),(14989,12179),(14990,12180),(14991,12181),(14992,12182),(14993,12183),(14994,12184),(14995,12185),(14996,12186),(14997,12187),(14998,12188),(14999,12189),(15000,12192),(15001,12193),(15002,12194),(15003,12195),(15004,12196),(15005,12197),(15006,12198),(15007,12199),(15008,12200),(15009,12202),(15010,12203),(15011,12204),(15012,12205),(15013,12206),(15014,12207),(15015,12208),(15016,12209),(15017,12211),(15018,12212),(15019,12213),(15020,12214),(15021,12215),(15022,12216),(15023,12217),(15024,12219),(15025,12220),(15026,12221),(15027,12222),(15028,12223),(15029,12224),(15030,12225),(15031,12226),(15032,12227),(15033,12228),(15034,12229),(15035,12230),(15036,12231),(15037,12232),(15038,12233),(15039,12234),(15040,12235),(15041,12236),(15042,12237),(15043,12238),(15044,12240),(15045,12241),(15046,12242),(15047,12243),(15048,12244),(15049,12245),(15050,12246),(15051,12247),(15052,12248),(15053,12249),(15054,12250),(15055,12251),(15056,12252),(15057,12253),(15058,12254),(15059,12255),(15060,12256),(15061,12257),(15062,12258),(15063,12259),(15064,12260),(15065,12261),(15066,12262),(15067,12263),(15068,12264),(15069,12265),(15070,12266),(15071,12267),(15072,12268),(15073,12269),(15074,12270),(15075,12271),(15076,12272),(15077,12273),(15078,12274),(15079,12275),(15080,12278),(15081,12279),(15082,12280),(15083,12281),(15084,12282),(15085,12283),(15086,12284),(15087,12285),(15088,12286),(15089,12288),(15090,12289),(15091,12290),(15092,12291),(15093,12292),(15094,12293),(15095,12294),(15096,12295),(15097,12296),(15098,12299),(15099,12300),(15100,12301),(15102,12303),(15103,12305),(15104,12306),(15105,12307),(15106,12308),(15107,12309),(15108,12310),(15109,12311),(15110,12312),(15111,12313),(15112,12314),(15113,12315),(15114,12316),(15115,12318),(15116,12320),(15117,12321),(15118,12323),(15119,12324),(15120,12326),(15121,12327),(15122,12329),(15123,12330),(15124,12331),(15125,12332),(15126,12334),(15127,12335),(15128,12336),(15129,12337),(15130,12338),(15131,12339),(15132,12340),(15133,12341),(15134,12342),(15135,12344),(15136,12345),(15137,12346),(15138,12347),(15139,12349),(15140,12350),(15141,12351),(15142,12352),(15143,12353),(15144,12355),(15145,12356),(15146,12357),(15147,12358),(15148,12359),(15149,12360),(15150,12361),(15151,12362),(15152,12363),(15153,12365),(15154,12366),(15155,12367),(15156,12368),(15157,12370),(15158,12371),(15159,12372),(15160,12373),(15161,12375),(15162,12376),(15163,12377),(15164,12378),(15165,12380),(15166,12381),(15167,12382),(15168,12383),(15169,12384),(15170,12386),(15171,12387),(15172,12388),(15173,12389),(15174,12390),(15175,12392),(15176,12393),(15177,12395),(15178,12396),(15179,12398),(15180,12399),(15181,12400),(15182,12401),(15183,12402),(15184,12403),(15185,12404),(15186,12405),(15187,12406),(15188,12407),(15189,12408),(15190,12409),(15191,12410),(15192,12411),(15193,12412),(15194,12413),(15195,12415),(15196,12416),(15197,12417),(15198,12418),(15199,12419),(15200,12420),(15201,12421),(15202,12423),(15203,12424),(15204,12425),(15205,12426),(15206,12427),(15207,12428),(15208,12430),(15209,12431),(15210,12432),(15211,12433),(15212,12434),(15214,12436),(15215,12437),(15216,12438),(15217,12440),(15218,12441),(15219,12442),(15220,12444),(15221,12445),(15222,12446),(15223,12449),(15224,12450),(15225,12451),(15226,12452),(15227,12453),(15228,12454),(15229,12455),(15230,12456),(15231,12457),(15232,12458),(15233,12459),(15234,12460),(15235,12461),(15236,12462),(15237,12464),(15238,12465),(15239,12466),(15240,12467),(15241,12468),(15242,12469),(15243,12470),(15244,12471),(15245,12472),(15246,12473),(15247,12474),(15248,12475),(15250,12477),(15251,12478),(15252,12479),(15253,12482),(15254,12483),(15255,12484),(15256,12485),(15257,12486),(15258,12487),(15259,12488),(15260,12489),(15261,12490),(15262,12491),(15263,12492),(15264,12493),(15265,12495),(15266,12496),(15267,12497),(15268,12498),(15269,12499),(15270,12500),(15271,12501),(15272,12502),(15273,12503),(15275,12505),(15276,12506),(15277,12507),(15278,12509),(15279,12510),(15280,12511),(15281,12512),(15282,12513),(15283,12514),(15284,12515),(15285,12517),(15286,12518),(15287,12519),(15288,12521),(15289,12522),(15290,12523),(15291,12524),(15292,12525),(15293,12526),(15294,12527),(15295,12528),(15296,12529),(15297,12530),(15298,12531),(15299,12532),(15300,12533),(15301,12534),(15302,12535),(15304,12537),(15305,12538),(15306,12539),(15307,12541),(15308,12542),(15309,12543),(15310,12544),(15311,12545),(15312,12546),(15313,12547),(15314,12548),(15315,12549),(15316,12550),(15317,12551),(15318,12552),(15319,12553),(15320,12554),(15321,12555),(15322,12556),(15323,12557),(15324,12558),(15325,12559),(15326,12560),(15327,12561),(15328,12562),(15329,12563),(15330,12564),(15331,12565),(15332,12566),(15333,12567),(15334,12568),(15335,12569),(15336,12570),(15337,12571),(15338,12572),(15339,12573),(15340,12574),(15341,12575),(15342,12576),(15343,12577),(15344,12578),(15345,12579),(15346,12581),(15347,12582),(15348,12583),(15349,12585),(15350,12586),(15351,12587),(15352,12588),(15353,12589),(15354,12590),(15355,12591),(15356,12592),(15357,12593),(15358,12594),(15359,12595),(15360,12596),(15361,12597),(15362,12598),(15363,12599),(15364,12600),(15365,12602),(15366,12603),(15367,12604),(15368,12605),(15369,12606),(15370,12607),(15371,12609),(15372,12611),(15373,12612),(15374,12613),(15375,12614),(15376,12615),(15377,12616),(15378,12618),(15379,12619),(15380,12620),(15381,12621),(15382,12622),(15383,12623),(15384,12624),(15385,12625),(15386,12626),(15387,12627),(15388,12628),(15389,12630),(15390,12631),(15391,12632),(15392,12633),(15393,12634),(15394,12635),(15395,12636),(15396,12637),(15397,12638),(15398,12639),(15399,12640),(15400,12641),(15401,12642),(15402,12643),(15403,12644),(15404,12645),(15405,12646),(15406,12647),(15407,12648),(15408,12649),(15409,12650),(15410,12651),(15411,12652),(15412,12653),(15413,12654),(15414,12655),(15415,12656),(15416,12657),(15417,12658),(15418,12659),(15419,12660),(15420,12661),(15421,12662),(15422,12663),(15423,12664),(15424,12665),(15425,12666),(15426,12667),(15427,12668),(15428,12669),(15429,12670),(15430,12671),(15431,12672),(15432,12673),(15433,12674),(15434,12675),(15435,12676),(15436,12677),(15437,12678),(15438,12679),(15439,12680),(15440,12681),(15441,12682),(15442,12683),(15443,12684),(15444,12685),(15445,12686),(15446,12687),(15447,12688),(15448,12689),(15449,12690),(15450,12691),(15451,12692),(15452,12693),(15453,12694),(15454,12695),(15455,12696),(15456,12697),(15457,12698),(15458,12699),(15459,12700),(15460,12701),(15461,12702),(15462,12703),(15463,12704),(15464,12705),(15465,12706),(15466,12707),(15467,12708),(15468,12709),(15469,12710),(15470,12711),(15471,12712),(15472,12713),(15473,12714),(15474,12715),(15475,12716),(15476,12717),(15477,12718),(15478,12719),(15479,12720),(15480,12721),(15481,12722),(15482,12723),(15483,12724),(15484,12725),(15485,12726),(15486,12727),(15487,12728),(15488,12729),(15489,12730),(15490,12731),(15491,12732),(15492,12733),(15493,12734),(15494,12735),(15495,12736),(15496,12737),(15497,12738),(15498,12739),(15499,12740),(15500,12741),(15501,12742),(15502,12743),(15503,12744),(15504,12745),(15505,12746),(15506,12747),(15507,12748),(15508,12749),(15509,12750),(15510,12751),(15511,12752),(15512,12753),(15513,12754),(15514,12755),(15515,12756),(15516,12757),(15517,12758),(15518,12759),(15519,12760),(15520,12761),(15521,12762),(15522,12763),(15523,12764),(15524,12765),(15525,12766),(15526,12767),(15527,12768),(15528,12769),(15529,12770),(15530,12771),(15531,12772),(15532,12773),(15533,12774),(15534,12775),(15535,12776),(15536,12777),(15537,12778),(15538,12779),(15539,12780),(15540,12781),(15541,12782),(15542,12783),(15543,12784),(15544,12785),(15545,12786),(15546,12787),(15547,12788),(15548,12789),(15549,12790),(15550,12791),(15551,12792),(15552,12793),(15553,12794),(15554,12795),(15555,12796),(15556,12797),(15557,12799),(15558,12800),(15559,12801),(15560,12802),(15561,12803),(15562,12805),(15563,12807),(15564,12808),(15565,12809),(15566,12810),(15567,12811),(15568,12812),(15569,12814),(15570,12815),(15571,12816),(15572,12817),(15573,12818),(15574,12819),(15575,12820),(15576,12821),(15577,12822),(15578,12823),(15579,12824),(15580,12825),(15581,12826),(15582,12827),(15583,12828),(15584,12829),(15585,12830),(15586,12831),(15587,12832),(15588,12833),(15589,12834),(15590,12835),(15591,12836),(15592,12837),(15593,12838),(15594,12839),(15595,12840),(15596,12841),(15597,12842),(15598,12843),(15599,12844),(15600,12845),(15601,12846),(15602,12847),(15603,12848),(15604,12849),(15605,12850),(15606,12851),(15607,12852),(15608,12853),(15609,12854),(15610,12855),(15611,12856),(15612,12857),(15613,12858),(15614,12859),(15615,12860),(15616,12861),(15617,12862),(15618,12863),(15619,12864),(15620,12865),(15621,12866),(15622,12867),(15623,12868),(15624,12869),(15625,12870),(15626,12871),(15627,12872),(15628,12873),(15629,12874),(15630,12875),(15631,12876),(15632,12877),(15633,12878),(15634,12879),(15636,12881),(15637,12882),(15639,12889),(15641,12890),(15643,12891),(15644,12892),(15645,12893),(15648,12894),(15649,12895),(15650,12896),(15651,12897),(15652,12898),(15655,12900),(15656,12902),(15658,12905),(15659,12906),(15661,12907),(15663,12908),(15665,12911),(15666,12912),(15667,12913),(15669,12914),(15670,12915),(15671,12916),(15672,12917),(15675,12918),(15676,12919),(15677,12920),(15679,12921),(15681,12922),(15682,12923),(15683,12924),(15684,12925),(15687,12926),(15688,12928),(15690,12931),(15691,12933),(15693,12936),(15694,12937),(15695,12938),(15696,12939),(15697,12940),(15700,12941),(15701,12942),(15703,12946),(15705,12947),(15706,12948),(15709,12949),(15710,12950),(15711,12951),(15712,12952),(15715,12954),(15717,12956),(15718,12958),(15719,12959),(15720,12960),(15721,12961),(15722,12962),(15723,12963),(15724,12964),(15725,12965),(15726,12966),(15727,12967),(15728,12969),(15729,12972),(15733,12975),(15734,12976),(15735,12977),(15736,12978),(15737,12979),(15738,12980),(15739,12981),(15740,12982),(15741,12983),(15742,12984),(15743,12985),(15744,12986),(15745,12987),(15746,12988),(15747,12989),(15748,12990),(15749,12991),(15750,12992),(15751,12993),(15752,12994),(15753,12995),(15754,12996),(15755,12997),(15756,12998),(15757,12999),(15758,13000),(15759,13001),(15760,13002),(15761,13003),(15762,13004),(15763,13005),(15764,13006),(15765,13007),(15766,13008),(15767,13009),(15768,13010),(15769,13011),(15770,13012),(15771,13013),(15772,13014),(15773,13015),(15774,13016),(15775,13017),(15776,13018),(15777,13019),(15778,13020),(15779,13021),(15780,13022),(15781,13023),(15782,13024),(15783,13025),(15784,13026),(15785,13027),(15786,13028),(15787,13030),(15788,13031),(15789,13032),(15790,13033),(15791,13034),(15795,13035),(15799,13036),(15801,13037),(15803,13038),(15805,13040),(15806,13041),(15807,13042),(15810,13043),(15812,13045),(15815,13046),(15816,13048),(15817,13049),(15823,13050),(15824,13051),(15825,13052),(15826,13053),(15827,13054),(15828,13055),(15829,13056),(15830,13057),(15831,13058),(15832,13059),(15833,13060),(15834,13061),(15835,13062),(15836,13063),(15837,13064),(15838,13066),(15839,13067),(15841,13068),(15842,13069),(15843,13070),(15844,13071),(15845,13072),(15846,13073),(15847,13074),(15848,13075),(15849,13076),(15850,13077),(15851,13078),(15852,13079),(15853,13080),(15854,13081),(15855,13082),(15856,13083),(15857,13085),(15859,13086),(15861,13087),(15863,13088),(15865,13089),(15867,13090),(15869,13091),(15871,13092),(15873,13093),(15875,13094),(15877,13095),(15879,13096),(15881,13097),(15883,13098),(15885,13099),(15887,13100),(15889,13101),(15891,13102),(15893,13103),(15895,13104),(15897,13105),(15899,13106),(15901,13107),(15903,13108),(15905,13109),(15907,13110),(15909,13111),(15911,13112),(15913,13113),(15914,13114),(15915,13116),(15916,13117),(15917,13118),(15919,13119),(15920,13121),(15922,13122),(15924,13123),(15926,13124),(15928,13125),(15930,13126),(15932,13127),(15933,13128),(15934,13130),(15936,13131),(15938,13132),(15940,13133),(15942,13134),(15943,13135),(15944,13137),(15946,13140),(15947,13141),(15948,13142),(15949,13143),(15950,13144),(15951,13145),(15952,13146),(15953,13147),(15954,13148),(15955,13149),(15956,13150),(15957,13151),(15958,13152),(15959,13153),(15960,13154),(15961,13155),(15962,13156),(15963,13157),(15964,13158),(15965,13159),(15966,13160),(15967,13161),(15968,13162),(15969,13163),(15970,13164),(15971,13165),(15972,13166),(15973,13167),(15974,13168),(15975,13169),(15976,13170),(15977,13171),(15978,13172),(15979,13173),(15980,13174),(15981,13175),(15982,13176),(15983,13177),(15984,13178),(15985,13179),(15986,13180),(15987,13181),(15988,13182),(15990,13185),(15992,13186),(15993,13187),(15994,13188),(15995,13189),(15996,13190),(15997,13191),(15998,13192),(15999,13193),(16000,13194),(16001,13195),(16002,13196),(16003,13197),(16004,13198),(16005,13200),(16006,13201),(16007,13202),(16008,13203),(16009,13204),(16010,13205),(16011,13206),(16012,13207),(16013,13208),(16015,13209),(16016,13210),(16017,13211),(16018,13212),(16019,13213),(16020,13214),(16021,13215),(16022,13216),(16023,13217),(16024,13218),(16026,13219),(16028,13220),(16030,13221),(16031,13222),(16033,13223),(16036,13224),(16038,13226),(16039,13227),(16041,13228),(16044,13229),(16046,13231),(16047,13232),(16049,13233),(16050,13234),(16053,13235),(16055,13238),(16056,13240),(16057,13241),(16058,13244),(16059,13245),(16060,13246),(16061,13247),(16062,13248),(16063,13249),(16064,13250),(16065,13251),(16066,13252),(16067,13253),(16068,13254),(16069,13255),(16070,13256),(16071,13257),(16072,13258),(16073,13259),(16074,13260),(16075,13261),(16076,13262),(16077,13263),(16078,13264),(16079,13265),(16080,13266),(16081,13267),(16082,13268),(16083,13269),(16084,13270),(16085,13271),(16086,13272),(16087,13273),(16088,13274),(16089,13275),(16091,13276),(16092,13277),(16093,13278),(16094,13279),(16095,13280),(16096,13281),(16097,13282),(16098,13283),(16104,13284),(16106,13285),(16107,13286),(16108,13287),(16109,13288),(16110,13289),(16111,13290),(16113,13291),(16117,13292),(16120,13293),(16124,13294),(16125,13295),(16129,13296),(16130,13298),(16131,13299),(16132,13300),(16134,13301),(16136,13302),(16139,13303),(16140,13304),(16141,13307),(16142,13308),(16143,13309),(16144,13310),(16145,13311),(16146,13312),(16147,13313),(16148,13314),(16149,13315),(16150,13316),(16151,13317),(16152,13318),(16154,13319),(16155,13320),(16156,13321),(16157,13322),(16158,13323),(16159,13324),(16160,13325),(16161,13326),(16162,13327),(16163,13328),(16164,13329),(16165,13330),(16166,13331),(16167,13332),(16168,13333),(16169,13334),(16170,13335),(16171,13336),(16172,13337),(16173,13338),(16174,13339),(16175,13340),(16176,13341),(16177,13342),(16179,13343),(16180,13344),(16182,13345),(16183,13346),(16184,13347),(16185,13348),(16186,13349),(16187,13350),(16188,13351),(16189,13352),(16190,13353),(16191,13354),(16192,13355),(16193,13356),(16194,13357),(16197,13358),(16198,13359),(16200,13360),(16201,13361),(16202,13362),(16203,13363),(16204,13364),(16205,13365),(16206,13366),(16207,13367),(16208,13368),(16209,13369),(16210,13370),(16211,13371),(16212,13372),(16213,13373),(16214,13374),(16215,13375),(16216,13376),(16217,13377),(16218,13378),(16219,13379),(16220,13380),(16221,13381),(16222,13382),(16223,13383),(16224,13384),(16225,13385),(16226,13386),(16227,13387),(16228,13388),(16229,13389),(16230,13390),(16231,13391),(16232,13392),(16233,13393),(16234,13394),(16235,13395),(16236,13396),(16237,13397),(16238,13398),(16239,13399),(16240,13400),(16241,13401),(16242,13402),(16243,13403),(16244,13404),(16245,13405),(16246,13406),(16247,13407),(16248,13408),(16249,13409),(16250,13410),(16251,13411),(16252,13412),(16253,13413),(16254,13414),(16255,13415),(16256,13416),(16257,13417),(16258,13418),(16259,13419),(16260,13420),(16261,13421),(16262,13422),(16263,13423),(16264,13424),(16265,13425),(16266,13426),(16267,13427),(16268,13428),(16269,13429),(16270,13430),(16271,13431),(16272,13432),(16273,13433),(16274,13434),(16275,13435),(16276,13436),(16277,13437),(16278,13438),(16279,13439),(16280,13440),(16281,13441),(16282,13442),(16283,13443),(16284,13444),(16285,13445),(16286,13446),(16287,13447),(16288,13448),(16289,13449),(16290,13450),(16291,13451),(16292,13452),(16293,13453),(16294,13454),(16295,13455),(16296,13456),(16297,13457),(16298,13458),(16299,13459),(16300,13460),(16301,13461),(16302,13464),(16303,13465),(16304,13466),(16305,13467),(16306,13468),(16307,13469),(16308,13470),(16309,13472),(16310,13473),(16311,13474),(16312,13475),(16313,13476),(16314,13477),(16315,13478),(16316,13479),(16317,13480),(16318,13481),(16319,13482),(16320,13483),(16321,13484),(16322,13486),(16323,13487),(16324,13488),(16325,13489),(16326,13490),(16327,13491),(16328,13492),(16329,13493),(16330,13494),(16331,13495),(16332,13496),(16333,13497),(16336,13498),(16337,13499),(16338,13500),(16339,13501),(16340,13502),(16341,13503),(16342,13505),(16343,13506),(16344,13507),(16345,13509),(16346,13510),(16347,13511),(16348,13513),(16349,13514),(16350,13515),(16351,13516),(16352,13517),(16355,13518),(16356,13519),(16357,13520),(16359,13522),(16360,13523),(16361,13524),(16362,13525),(16363,13526),(16364,13527),(16365,13528),(16366,13529),(16367,13530),(16368,13531),(16369,13532),(16370,13533),(16371,13534),(16372,13535),(16373,13536),(16374,13537),(16375,13538),(16376,13539),(16377,13540),(16378,13541),(16379,13542),(16381,13544),(16382,13545),(16383,13547),(16384,13548),(16385,13549),(16386,13550),(16387,13551),(16388,13552),(16389,13554),(16390,13555),(16391,13556),(16392,13558),(16393,13559),(16394,13560),(16395,13562),(16396,13563),(16397,13564),(16398,13565),(16399,13566),(16400,13567),(16401,13568),(16402,13570),(16403,13571),(16404,13572),(16405,13574),(16406,13575),(16407,13576),(16408,13578),(16409,13579),(16410,13580),(16411,13581),(16412,13582),(16413,13583),(16414,13584),(16415,13586),(16416,13587),(16417,13588),(16418,13590),(16419,13591),(16420,13592),(16421,13594),(16423,13596),(16424,13597),(16425,13599),(16426,13601),(16427,13602),(16428,13603),(16429,13604),(16430,13606),(16431,13607),(16432,13608),(16433,13609),(16434,13610),(16435,13611),(16436,13612),(16437,13613),(16438,13614),(16439,13615),(16440,13616),(16441,13617),(16442,13618),(16443,13619),(16444,13620),(16445,13621),(16446,13623),(16447,13624),(16448,13625),(16450,13627),(16451,13628),(16452,13630),(16454,13632),(16456,13634),(16457,13635),(16458,13636),(16459,13637),(16460,13638),(16461,13639),(16462,13640),(16463,13641),(16465,13643),(16466,13644),(16467,13645),(16469,13647),(16470,13648),(16471,13650),(16472,13651),(16473,13652),(16474,13653),(16475,13654),(16476,13655),(16477,13656),(16478,13658),(16479,13659),(16480,13660),(16481,13662),(16482,13663),(16483,13664),(16484,13665),(16485,13667),(16486,13668),(16488,13669),(16489,13670),(16490,13671),(16491,13672),(16492,13673),(16494,13674),(16495,13675),(16497,13677),(16498,13678),(16499,13679),(16500,13680),(16501,13681),(16502,13682),(16504,13683),(16506,13684),(16507,13685),(16508,13686),(16509,13688),(16510,13689),(16511,13690),(16512,13691),(16513,13693),(16514,13694),(16515,13695),(16516,13696),(16517,13697),(16518,13698),(16519,13699),(16520,13700),(16522,13703),(16523,13704),(16524,13706),(16525,13707),(16527,13710),(16528,13711),(16530,13714),(16531,13715),(16532,13716),(16533,13717),(16534,13719),(16535,13721),(16536,13724),(16537,13725),(16538,13726),(16539,13727),(16540,13728),(16541,13730),(16542,13731),(16543,13732),(16544,13733),(16545,13734),(16546,13735),(16547,13736),(16548,13737),(16550,13738),(16551,13740),(16552,13741),(16553,13742),(16554,13743),(16556,13744),(16557,13746),(16558,13747),(16559,13748),(16561,13749),(16562,13753),(16563,13754),(16564,13755),(16565,13756),(16567,13757),(16568,13758),(16569,13759),(16570,13760),(16572,13761),(16573,13762),(16574,13763),(16575,13764),(16577,13765),(16581,13767),(16584,13768),(16587,13769),(16589,13774),(16590,13775),(16591,13776),(16592,13777),(16593,13778),(16594,13779),(16595,13781),(16596,13782),(16597,13783),(16599,13784),(16602,13785),(16603,13787),(16605,13789),(16606,13790),(16607,13791),(16609,13792),(16612,13793),(16613,13796),(16614,13797),(16615,13798),(16616,13799),(16617,13802),(16618,13803),(16619,13804),(16620,13805),(16621,13807),(16622,13808),(16623,13809),(16624,13810),(16625,13814),(16626,13815),(16627,13816),(16628,13817),(16629,13818),(16630,13819),(16631,13820),(16632,13821),(16633,13822),(16634,13823),(16635,13824),(16636,13825),(16637,13826),(16638,13827),(16639,13828),(16640,13829),(16646,13831),(16647,13832),(16648,13833),(16650,13835),(16651,13836),(16652,13837),(16653,13838),(16654,13839),(16655,13841),(16657,13842),(16658,13843),(16659,13844),(16660,13845),(16661,13847),(16662,13848),(16663,13850),(16664,13851),(16665,13852),(16666,13855),(16667,13856),(16668,13857),(16669,13858),(16670,13859),(16671,13860),(16672,13861),(16673,13862),(16674,13864),(16675,13867),(16676,13868),(16677,13869),(16678,13870),(16679,13871),(16682,13872),(16683,13874),(16684,13875),(16685,13876),(16686,13877),(16687,13881),(16688,13882),(16689,13883),(16690,13884),(16691,13885),(16692,13886),(16694,13888),(16695,13889),(16696,13891),(16697,13892),(16698,13893),(16699,13894),(16700,13895),(16701,13896),(16702,13897),(16703,13898),(16704,13899),(16705,13900),(16707,13901),(16710,13902),(16711,13904),(16712,13906),(16713,13907),(16714,13908),(16715,13909),(16717,13910),(16720,13911),(16721,13913),(16722,13915),(16723,13916),(16725,13918),(16726,13919),(16727,13920),(16729,13921),(16731,13923),(16732,13924),(16735,13925),(16736,13927),(16737,13928),(16740,13929),(16741,13930),(16744,13931),(16745,13932),(16747,13936),(16748,13937),(16749,13938),(16750,13939),(16751,13940),(16753,13941),(16754,13942),(16755,13944),(16756,13947),(16757,13948),(16758,13949),(16759,13950),(16760,13951),(16761,13952),(16762,13953),(16764,13954),(16767,13955),(16768,13957),(16769,13959),(16770,13960),(16771,13961),(16772,13962),(16774,13963),(16777,13964),(16778,13966),(16779,13968),(16780,13971),(16781,13972),(16782,13973),(16784,13974),(16785,13978),(16788,13979),(16795,13980),(16799,13981),(16808,13982),(16813,13983),(16817,13984),(16825,13985),(16836,13986),(16849,13987),(16851,13988),(16859,13989),(16862,13990),(16868,13991),(16872,13992),(16873,13993),(16878,13994),(16882,13995),(16888,13996),(16893,13997),(16897,13998),(16911,13999),(16913,14000),(16918,14001),(16920,14002),(16924,14003),(16931,14004),(16936,14005),(16942,14006),(16943,14007),(16944,14009),(16946,14010)]
if __name__ == '__main__':
    _run_main(main, 2)
