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
    for lst, f in ((_Vb,'b'),(_VB,'B'),(_Vh,'h'),(_VH,'H'),(_Vi,'i'),(_VI,'I'),(_Vq,'q'),(_VQ,'Q'),(_Vf,'f'),(_Vd,'d')):
        lst.clear()
        cv = base.cast(f)
        _VCS.append(cv)
        lst.append(cv)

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
                need8 = (need + 7) & ~7
                if eff - (need8 - cur) < _MEM_RES:
                    return 0
                nl = need8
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
def _rh(p): return _uh(_M, p)[0]
def _wh(p, v): _pH(_M, p, v & 65535); return v
def _rH(p): return _uH(_M, p)[0]
def _wH(p, v): _pH(_M, p, v & 65535); return v
def _ri(p): return _ui(_M, p)[0]
def _wi(p, v): _pI(_M, p, v & 4294967295); return v
def _rI(p): return _uI(_M, p)[0]
def _wI(p, v): _pI(_M, p, v & 4294967295); return v
def _rq(p): return _uq(_M, p)[0]
def _wq(p, v): _pQ(_M, p, v & 18446744073709551615); return v
def _rQ(p): return _uQ(_M, p)[0]
def _wQ(p, v): _pQ(_M, p, v & 18446744073709551615); return v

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
    _pi(_M, src + ((src_len := src_len + 1) - 1) * 4, ch)

def pool_push(ch):
    global pool, pool_len, pool_cap
    if pool_len >= pool_cap:
        pool_cap = pool_cap * 2
        pool = grow_i32(pool, pool_len, pool_cap)
    _pi(_M, pool + ((pool_len := pool_len + 1) - 1) * 4, ch)

def str_push(ch):
    global str_buf, str_len, str_cap
    if str_len >= str_cap:
        str_cap = str_cap * 2
        str_buf = grow_i32(str_buf, str_len, str_cap)
    _pi(_M, str_buf + ((str_len := str_len + 1) - 1) * 4, ch)

def pool_eq(a, b):
    if a == b:
        return 1
    i = 0
    while 1:
        if _ui(_M, pool + (a + i) * 4)[0] != _ui(_M, pool + (b + i) * 4)[0]:
            return 0
        if _ui(_M, pool + (a + i) * 4)[0] == 0:
            return 1
        i += 1
    return 0

def id_bucket(off):
    return (off * 31 ^ off >> 4) & 4095

def pool_eq_lit(a, c0, c1, c2, c3, c4, c5, c6, c7):
    if _ui(_M, pool + a * 4)[0] != c0:
        return 0
    if c0 == 0:
        return 1
    if _ui(_M, pool + (a + 1) * 4)[0] != c1:
        return 0
    if c1 == 0:
        return 1
    if _ui(_M, pool + (a + 2) * 4)[0] != c2:
        return 0
    if c2 == 0:
        return 1
    if _ui(_M, pool + (a + 3) * 4)[0] != c3:
        return 0
    if c3 == 0:
        return 1
    if _ui(_M, pool + (a + 4) * 4)[0] != c4:
        return 0
    if c4 == 0:
        return 1
    if _ui(_M, pool + (a + 5) * 4)[0] != c5:
        return 0
    if c5 == 0:
        return 1
    if _ui(_M, pool + (a + 6) * 4)[0] != c6:
        return 0
    if c6 == 0:
        return 1
    if _ui(_M, pool + (a + 7) * 4)[0] != c7:
        return 0
    if c7 == 0:
        return 1
    if _ui(_M, pool + (a + 8) * 4)[0] != 0:
        return 0
    return 1

def c_kw_tok(start):
    c = _ui(_M, pool + start * 4)[0]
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
    c0 = _ui(_M, pool + start * 4)[0]
    i = _ui(_M, id_hhead + h * 4)[0]
    while i >= 0:
        if 1 if (1 if _ui(_M, id_len + i * 4)[0] == len and _ui(_M, pool + _ui(_M, id_off + i * 4)[0] * 4)[0] == c0 else 0) and pool_eq(_ui(_M, id_off + i * 4)[0], start) else 0:
            pool_len = start
            return i
        i = _ui(_M, id_hnext + i * 4)[0]
    if n_id >= id_cap:
        id_cap = id_cap * 2
        id_hnext = grow_i32(id_hnext, n_id, id_cap)
        id_off = grow_i32(id_off, n_id, id_cap)
        id_len = grow_i32(id_len, n_id, id_cap)
        id_tok = grow_i32(id_tok, n_id, id_cap)
        id_mac = grow_i32(id_mac, n_id, id_cap)
    idx = ((n_id := n_id + 1) - 1)
    _pi(_M, id_off + idx * 4, start)
    _pi(_M, id_len + idx * 4, len)
    _pi(_M, id_tok + idx * 4, c_kw_tok(start))
    _pi(_M, id_mac + idx * 4, -1)
    _pi(_M, id_hnext + idx * 4, _ui(_M, id_hhead + h * 4)[0])
    _pi(_M, id_hhead + h * 4, idx)
    return idx

def intern_existing(off):
    global id_hnext, id_off, id_len, id_tok, id_mac, n_id, id_cap
    h = 0
    k = 0
    while _ui(_M, pool + (off + k) * 4)[0] != 0:
        h = h * 31 + _ui(_M, pool + (off + k) * 4)[0] & 4095
        k += 1
    c0 = _ui(_M, pool + off * 4)[0]
    i = _ui(_M, id_hhead + h * 4)[0]
    while i >= 0:
        if 1 if (1 if _ui(_M, id_len + i * 4)[0] == k and _ui(_M, pool + _ui(_M, id_off + i * 4)[0] * 4)[0] == c0 else 0) and pool_eq(_ui(_M, id_off + i * 4)[0], off) else 0:
            return i
        i = _ui(_M, id_hnext + i * 4)[0]
    if n_id >= id_cap:
        id_cap = id_cap * 2
        id_hnext = grow_i32(id_hnext, n_id, id_cap)
        id_off = grow_i32(id_off, n_id, id_cap)
        id_len = grow_i32(id_len, n_id, id_cap)
        id_tok = grow_i32(id_tok, n_id, id_cap)
        id_mac = grow_i32(id_mac, n_id, id_cap)
    idx = ((n_id := n_id + 1) - 1)
    _pi(_M, id_off + idx * 4, off)
    _pi(_M, id_len + idx * 4, k)
    _pi(_M, id_tok + idx * 4, c_kw_tok(off))
    _pi(_M, id_mac + idx * 4, -1)
    _pi(_M, id_hnext + idx * 4, _ui(_M, id_hhead + h * 4)[0])
    _pi(_M, id_hhead + h * 4, idx)
    return idx

def ech(c):
    global ebuf, epos, ebuf_cap
    if epos >= ebuf_cap:
        ebuf_cap = ebuf_cap * 2
        ebuf = grow_i32(ebuf, epos, ebuf_cap)
    _pi(_M, ebuf + epos * 4, c)
    epos += 1

def eend():
    ech(0)

def ecopy(off):
    global ebuf, epos, ebuf_cap
    i = 0
    while _ui(_M, ebuf + (off + i) * 4)[0] != 0:
        if epos >= ebuf_cap:
            ebuf_cap = ebuf_cap * 2
            ebuf = grow_i32(ebuf, epos, ebuf_cap)
        _pi(_M, ebuf + ((epos := epos + 1) - 1) * 4, _ui(_M, ebuf + (off + i) * 4)[0])
        i += 1

def epool(off):
    global ebuf, epos, ebuf_cap
    i = 0
    while _ui(_M, pool + (off + i) * 4)[0] != 0:
        if epos >= ebuf_cap:
            ebuf_cap = ebuf_cap * 2
            ebuf = grow_i32(ebuf, epos, ebuf_cap)
        _pi(_M, ebuf + ((epos := epos + 1) - 1) * 4, _ui(_M, pool + (off + i) * 4)[0])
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
    while _ui(_M, ebuf + (off + i) * 4)[0] != 0:
        o_ch(_ui(_M, ebuf + (off + i) * 4)[0])
        i += 1

def print_pool(off):
    i = 0
    while _ui(_M, pool + (off + i) * 4)[0] != 0:
        o_ch(_ui(_M, pool + (off + i) * 4)[0])
        i += 1

def is_py_kw(off):
    c = _ui(_M, pool + off * 4)[0]
    if c == 95:
        return 1
    if c == 118:
        return _ui(_M, pool + (off + 1) * 4)[0] == 95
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
        if pool_eq(_ui(_M, ext_name + i * 4)[0], name_off):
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
    if 1 if n_lmap == 0 or _ui(_M, lmap_c + (n_lmap - 1) * 4)[0] != c_ln else 0:
        if n_lmap >= lmap_cap:
            lmap_cap = lmap_cap * 2
            lmap_py = grow_i32(lmap_py, n_lmap, lmap_cap)
            lmap_c = grow_i32(lmap_c, n_lmap, lmap_cap)
        _pi(_M, lmap_py + n_lmap * 4, out_line + 1)
        _pi(_M, lmap_c + n_lmap * 4, c_ln)
        n_lmap += 1

def err_str(off):
    i = off
    while _ui(_M, pool + i * 4)[0] != 0:
        _fprintf(stderr, "%c", _ui(_M, pool + i * 4)[0])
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
        if pool_eq(_ui(_M, arr + i * 4)[0], name_off):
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
        _pi(_M, eu_read + ((n_eu_read := n_eu_read + 1) - 1) * 4, name_off)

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
        _pi(_M, eu_mod + ((n_eu_mod := n_eu_mod + 1) - 1) * 4, name_off)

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
    _pi(_M, ext_name + n_ext * 4, name_off)
    _pi(_M, ext_mod + n_ext * 4, mod_off)
    _pi(_M, ext_ptr + n_ext * 4, is_ptr)
    _pi(_M, ext_bt + n_ext * 4, bt)
    n_ext += 1

def ensure_mod_import(mod_off):
    global n_imp
    i = 0
    while i < n_imp:
        if pool_eq(_ui(_M, imp_mod + i * 4)[0], mod_off):
            return
        i += 1
    if n_imp >= 64:
        err_loc()
        _fprintf(stderr, "too many imported modules (limit 64)\n")
        _exit(1)
    _pi(_M, imp_mod + n_imp * 4, mod_off)
    n_imp += 1
    o_str(_str(b"import "))
    print_pool(mod_off)
    nl()

def e_raw_py_ident(off):
    if is_py_kw(off):
        ech(118)
        ech(95)
    elif _ui(_M, pool + off * 4)[0] == 95:
        _fprintf(stderr, "internal compiler error: unescaped user identifier\n")
        _exit(1)
    epool(off)

def e_py_ident(off):
    li = find_loc(off)
    if inl_sp > 0:
        if 1 if li >= 0 and _ui(_M, loc_py + li * 4)[0] < 0 else 0:
            e_s6(103, 108, 111, 98, 97, 108)
            e_s6(115, 40, 41, 91, 39, 0)
            e_raw_py_ident(off)
            ech(39)
            ech(93)
            return
        if find_glb(off) < 0:
            ei = find_ext(off)
            if ei >= 0:
                epool(_ui(_M, ext_mod + ei * 4)[0])
                ech(46)
        e_raw_py_ident(off)
        return
    if li >= 0:
        if _ui(_M, loc_py + li * 4)[0] >= 0:
            epool(_ui(_M, loc_py + li * 4)[0])
            return
        e_raw_py_ident(off)
        return
    if find_glb(off) < 0:
        _L1_ei = find_ext(off)
        if _L1_ei >= 0:
            epool(_ui(_M, ext_mod + _L1_ei * 4)[0])
            ech(46)
    e_raw_py_ident(off)

def print_py_ident(off):
    li = find_loc(off)
    if li >= 0:
        if _ui(_M, loc_py + li * 4)[0] >= 0:
            print_pool(_ui(_M, loc_py + li * 4)[0])
            return
        if is_py_kw(off):
            o_str(_str(b"v_"))
        print_pool(off)
        return
    if find_glb(off) < 0:
        ei = find_ext(off)
        if ei >= 0:
            print_pool(_ui(_M, ext_mod + ei * 4)[0])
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
        c = _ui(_M, str_buf + i * 4)[0] & 255
        if 1 if c == 0 or c >= 128 else 0:
            return 0
        i += 1
    return 1

def e_py_str_body():
    ech(34)
    i = 0
    while i < str_len:
        c = _ui(_M, str_buf + i * 4)[0] & 255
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
    return _ui(_M, pool + p * 4)[0] if cur_in_pool else _ui(_M, src + p * 4)[0]

def parse_esc():
    global src_pos
    c = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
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
        while 1 if (1 if (1 if k < 2 and src_pos < src_len else 0) and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) >= 48 else 0) and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) <= 55 else 0:
            v = v * 8 + ((_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) - 48)
            src_pos += 1
            k += 1
        return v & 255
    if c == 120:
        _L1_v = 0
        while 1 if src_pos < src_len and is_hex(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) else 0:
            _L1_v = _L1_v * 16 + hex_val(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0])
            src_pos += 1
        return _L1_v & 255
    return c

def find_mac(name_off):
    i = 0
    while i < n_mac:
        if pool_eq(_ui(_M, mac_name + i * 4)[0], name_off):
            return i
        i += 1
    return -1

def is_mac_def(name_off):
    i = find_mac(name_off)
    if 1 if i >= 0 and _ui(_M, mac_def + i * 4)[0] else 0:
        return 1
    return 0

def def_mac_text(name_off, body_off, body_len):
    global mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap
    i = find_mac(name_off)
    if i >= 0:
        _pi(_M, mac_body + i * 4, body_off)
        _pi(_M, mac_blen + i * 4, body_len)
        _pi(_M, mac_def + i * 4, 1)
        return
    if n_mac >= mac_cap:
        mac_cap = mac_cap * 2
        mac_name = grow_i32(mac_name, n_mac, mac_cap)
        mac_body = grow_i32(mac_body, n_mac, mac_cap)
        mac_blen = grow_i32(mac_blen, n_mac, mac_cap)
        mac_def = grow_i32(mac_def, n_mac, mac_cap)
        mac_busy = grow_i32(mac_busy, n_mac, mac_cap)
    mid = intern_existing(name_off)
    _pi(_M, id_mac + mid * 4, n_mac)
    _pi(_M, mac_name + n_mac * 4, _ui(_M, id_off + mid * 4)[0])
    _pi(_M, mac_body + n_mac * 4, body_off)
    _pi(_M, mac_blen + n_mac * 4, body_len)
    _pi(_M, mac_def + n_mac * 4, 1)
    _pi(_M, mac_busy + n_mac * 4, 0)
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
        _pi(_M, mac_def + i * 4, 0)

def pp_skip_hspace():
    global src_pos
    while 1 if src_pos < src_len and (1 if _ui(_M, src + src_pos * 4)[0] == 32 or _ui(_M, src + src_pos * 4)[0] == 9 else 0) else 0:
        src_pos += 1

def pp_skip_line():
    global src_pos, src_line
    while 1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] != 10 else 0:
        src_pos += 1
    if src_pos < src_len:
        src_line += 1
        src_pos += 1

def pp_read_ident():
    global src_pos
    start = pool_len
    while 1 if src_pos < src_len and (1 if is_alpha(_ui(_M, src + src_pos * 4)[0]) or is_digit(_ui(_M, src + src_pos * 4)[0]) else 0) else 0:
        pool_push(_ui(_M, src + src_pos * 4)[0])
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
        c = _ui(_M, src + src_pos * 4)[0]
        if 1 if c == 32 or c == 9 else 0:
            src_pos += 1
            continue
        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 10 else 0:
            src_pos += 2
            src_line += 1
            continue
        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 13 else 0) and _ui(_M, src + (src_pos + 2) * 4)[0] == 10 else 0:
            src_pos += 3
            src_line += 1
            continue
        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if _ui(_M, src + src_pos * 4)[0] == 42 and _ui(_M, src + (src_pos + 1) * 4)[0] == 47 else 0) else 1) else 0:
                if _ui(_M, src + src_pos * 4)[0] == 10:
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
    c = _ui(_M, src + src_pos * 4)[0]
    if 1 if c == 10 or c == 13 else 0:
        return 1
    if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 47 else 0:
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
    c = _ui(_M, src + src_pos * 4)[0]
    if c == 40:
        src_pos += 1
        v = pp_e_tern()
        if pp_err:
            return 0
        pp_skip_hws()
        if 1 if pp_at_eol() or _ui(_M, src + src_pos * 4)[0] != 41 else 0:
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
        if _ui(_M, src + src_pos * 4)[0] == 92:
            src_pos += 1
            if pp_at_eol():
                pp_fail(_str(b"unterminated escape in character literal"))
                return 0
            _L1_v = parse_esc()
        else:
            _L1_v = _ui(_M, src + src_pos * 4)[0]
            src_pos += 1
        if 1 if src_pos >= src_len or _ui(_M, src + src_pos * 4)[0] != 39 else 0:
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
        if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if _ui(_M, src + (src_pos + 1) * 4)[0] == 120 or _ui(_M, src + (src_pos + 1) * 4)[0] == 88 else 0) else 0:
            is_hex_lit = 1
            src_pos += 2
            if 1 if src_pos >= src_len or (0 if is_hex(_ui(_M, src + src_pos * 4)[0]) else 1) else 0:
                pp_fail(_str(b"invalid hex literal in preprocessor expression"))
                return 0
            while 1 if src_pos < src_len and is_hex(_ui(_M, src + src_pos * 4)[0]) else 0:
                d = hex_val(_ui(_M, src + src_pos * 4)[0])
                _L2_v = _i32(_u32(_L2_v) << 4 | _u32(d))
                src_pos += 1
            if _u32(_L2_v) >= 0x80000000:
                hi_bit = 1
        elif c == 48:
            is_hex_lit = 1
            while 1 if (1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] >= 48 else 0) and _ui(_M, src + src_pos * 4)[0] <= 55 else 0:
                _L3_d = _ui(_M, src + src_pos * 4)[0] - 48
                _L2_v = _i32(_u32(_L2_v) << 3 | _u32(_L3_d))
                src_pos += 1
            if 1 if src_pos < src_len and (1 if _ui(_M, src + src_pos * 4)[0] == 56 or _ui(_M, src + src_pos * 4)[0] == 57 else 0) else 0:
                pp_fail(_str(b"invalid octal literal in preprocessor expression"))
                return 0
            if _u32(_L2_v) >= 0x80000000:
                hi_bit = 1
        else:
            while 1 if src_pos < src_len and is_digit(_ui(_M, src + src_pos * 4)[0]) else 0:
                _L4_d = _ui(_M, src + src_pos * 4)[0] - 48
                _L2_v = _i32(_u32(_L2_v) * 10 + _u32(_L4_d))
                src_pos += 1
        u_cnt = 0
        l_cnt = 0
        while 1 if src_pos < src_len and (1 if (1 if (1 if _ui(_M, src + src_pos * 4)[0] == 117 or _ui(_M, src + src_pos * 4)[0] == 85 else 0) or _ui(_M, src + src_pos * 4)[0] == 108 else 0) or _ui(_M, src + src_pos * 4)[0] == 76 else 0) else 0:
            if 1 if _ui(_M, src + src_pos * 4)[0] == 117 or _ui(_M, src + src_pos * 4)[0] == 85 else 0:
                u_cnt += 1
            else:
                l_cnt += 1
            src_pos += 1
        if 1 if u_cnt > 1 or l_cnt > 2 else 0:
            pp_fail(_str(b"unsupported integer literal suffix in preprocessor expression"))
            return 0
        if 1 if src_pos < src_len and (1 if (1 if is_alpha(_ui(_M, src + src_pos * 4)[0]) or is_digit(_ui(_M, src + src_pos * 4)[0]) else 0) or _ui(_M, src + src_pos * 4)[0] == 46 else 0) else 0:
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
            if 1 if (0 if pp_at_eol() else 1) and _ui(_M, src + src_pos * 4)[0] == 40 else 0:
                has_p = 1
                src_pos += 1
                pp_skip_hws()
            if 1 if pp_at_eol() or (0 if is_alpha(_ui(_M, src + src_pos * 4)[0]) else 1) else 0:
                pp_fail(_str(b"expected macro name after 'defined'"))
                return 0
            mid = pp_read_ident()
            res = is_mac_def(mid)
            pool_len = spl
            if has_p:
                pp_skip_hws()
                if 1 if pp_at_eol() or _ui(_M, src + src_pos * 4)[0] != 41 else 0:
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
    c = _ui(_M, src + src_pos * 4)[0]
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
        c = _ui(_M, src + src_pos * 4)[0]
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
        c = _ui(_M, src + src_pos * 4)[0]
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
        c = _ui(_M, src + src_pos * 4)[0]
        c2 = _ui(_M, src + (src_pos + 1) * 4)[0] if src_pos + 1 < src_len else 0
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
        c = _ui(_M, src + src_pos * 4)[0]
        c2 = _ui(_M, src + (src_pos + 1) * 4)[0] if src_pos + 1 < src_len else 0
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
        c = _ui(_M, src + src_pos * 4)[0]
        c2 = _ui(_M, src + (src_pos + 1) * 4)[0] if src_pos + 1 < src_len else 0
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
        c = _ui(_M, src + src_pos * 4)[0]
        c2 = _ui(_M, src + (src_pos + 1) * 4)[0] if src_pos + 1 < src_len else 0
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
        if _ui(_M, src + src_pos * 4)[0] == 94:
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
        c = _ui(_M, src + src_pos * 4)[0]
        c2 = _ui(_M, src + (src_pos + 1) * 4)[0] if src_pos + 1 < src_len else 0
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
        c = _ui(_M, src + src_pos * 4)[0]
        c2 = _ui(_M, src + (src_pos + 1) * 4)[0] if src_pos + 1 < src_len else 0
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
        c = _ui(_M, src + src_pos * 4)[0]
        c2 = _ui(_M, src + (src_pos + 1) * 4)[0] if src_pos + 1 < src_len else 0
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
    if 1 if (0 if pp_at_eol() else 1) and _ui(_M, src + src_pos * 4)[0] == 63 else 0:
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
        if 1 if pp_at_eol() or _ui(_M, src + src_pos * 4)[0] != 58 else 0:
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
    _pi(_M, if_exp_buf + ((if_exp_len := if_exp_len + 1) - 1) * 4, ch)

def pp_expand_buf(is_pool, buf, start, end):
    global pool_len
    i = start
    while i < end:
        c = _ui(_M, pool + i * 4)[0] if is_pool else _ui(_M, buf + i * 4)[0]
        if 1 if c == 39 or c == 34 else 0:
            q = c
            if_exp_push(c)
            i += 1
            while i < end:
                ch = _ui(_M, pool + i * 4)[0] if is_pool else _ui(_M, buf + i * 4)[0]
                i += 1
                if_exp_push(ch)
                if 1 if ch == 92 and i < end else 0:
                    ch2 = _ui(_M, pool + i * 4)[0] if is_pool else _ui(_M, buf + i * 4)[0]
                    i += 1
                    if_exp_push(ch2)
                elif ch == q:
                    break
            continue
        if is_alpha(c):
            spl = pool_len
            v_is = i
            while i < end:
                _L1_ch = _ui(_M, pool + i * 4)[0] if is_pool else _ui(_M, buf + i * 4)[0]
                if 1 if (0 if is_alpha(_L1_ch) else 1) and (0 if is_digit(_L1_ch) else 1) else 0:
                    break
                pool_push(_L1_ch)
                i += 1
            pool_push(0)
            if pool_eq_lit(spl, 100, 101, 102, 105, 110, 101, 100, 0):
                pool_len = spl
                k = v_is
                while k < i:
                    if_exp_push(_ui(_M, pool + k * 4)[0] if is_pool else _ui(_M, buf + k * 4)[0])
                    k += 1
                while i < end:
                    _L2_ch = _ui(_M, pool + i * 4)[0] if is_pool else _ui(_M, buf + i * 4)[0]
                    if 1 if _L2_ch != 32 and _L2_ch != 9 else 0:
                        break
                    if_exp_push(_L2_ch)
                    i += 1
                if 1 if i < end and (_ui(_M, pool + i * 4)[0] if is_pool else _ui(_M, buf + i * 4)[0]) == 40 else 0:
                    if_exp_push(40)
                    i += 1
                    while i < end:
                        _L3_ch = _ui(_M, pool + i * 4)[0] if is_pool else _ui(_M, buf + i * 4)[0]
                        if 1 if _L3_ch != 32 and _L3_ch != 9 else 0:
                            break
                        if_exp_push(_L3_ch)
                        i += 1
                while i < end:
                    _L4_ch = _ui(_M, pool + i * 4)[0] if is_pool else _ui(_M, buf + i * 4)[0]
                    if 1 if (0 if is_alpha(_L4_ch) else 1) and (0 if is_digit(_L4_ch) else 1) else 0:
                        break
                    if_exp_push(_L4_ch)
                    i += 1
                continue
            midx = find_mac(spl)
            pool_len = spl
            if 1 if (1 if midx >= 0 and _ui(_M, mac_def + midx * 4)[0] else 0) and (0 if _ui(_M, mac_busy + midx * 4)[0] else 1) else 0:
                _pi(_M, mac_busy + midx * 4, 1)
                if if_exp_len > 0:
                    if_exp_push(32)
                pp_expand_buf(1, buf, _ui(_M, mac_body + midx * 4)[0], _ui(_M, mac_body + midx * 4)[0] + _ui(_M, mac_blen + midx * 4)[0])
                if_exp_push(32)
                _pi(_M, mac_busy + midx * 4, 0)
            else:
                _L5_k = v_is
                while _L5_k < i:
                    if_exp_push(_ui(_M, pool + _L5_k * 4)[0] if is_pool else _ui(_M, buf + _L5_k * 4)[0])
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
        c = _ui(_M, src + src_pos * 4)[0]
        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 10 else 0:
            src_pos += 2
            src_line += 1
            continue
        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 13 else 0) and _ui(_M, src + (src_pos + 2) * 4)[0] == 10 else 0:
            src_pos += 3
            src_line += 1
            continue
        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 42 else 0:
            src_pos += 2
            while 1 if src_pos + 1 < src_len and (0 if (1 if _ui(_M, src + src_pos * 4)[0] == 42 and _ui(_M, src + (src_pos + 1) * 4)[0] == 47 else 0) else 1) else 0:
                if _ui(_M, src + src_pos * 4)[0] == 10:
                    src_line += 1
                src_pos += 1
            if src_pos + 1 < src_len:
                src_pos += 2
                if rlen >= rcap:
                    rcap = rcap * 2
                    if_raw = grow_i32(if_raw, rlen, rcap)
                _pi(_M, if_raw + ((rlen := rlen + 1) - 1) * 4, 32)
            else:
                src_pos = src_len
                pp_fail(_str(b"unterminated comment in #if"))
            continue
        if 1 if c == 39 or c == 34 else 0:
            q = c
            if rlen >= rcap:
                rcap = rcap * 2
                if_raw = grow_i32(if_raw, rlen, rcap)
            _pi(_M, if_raw + ((rlen := rlen + 1) - 1) * 4, c)
            src_pos += 1
            while 1 if (1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] != 10 else 0) and _ui(_M, src + src_pos * 4)[0] != 13 else 0:
                ch = _ui(_M, src + ((src_pos := src_pos + 1) - 1) * 4)[0]
                if rlen >= rcap:
                    rcap = rcap * 2
                    if_raw = grow_i32(if_raw, rlen, rcap)
                _pi(_M, if_raw + ((rlen := rlen + 1) - 1) * 4, ch)
                if 1 if (1 if ch == 92 and src_pos < src_len else 0) and _ui(_M, src + src_pos * 4)[0] != 10 else 0:
                    if rlen >= rcap:
                        rcap = rcap * 2
                        if_raw = grow_i32(if_raw, rlen, rcap)
                    _pi(_M, if_raw + ((rlen := rlen + 1) - 1) * 4, _ui(_M, src + ((src_pos := src_pos + 1) - 1) * 4)[0])
                elif ch == q:
                    break
            continue
        if rlen >= rcap:
            rcap = rcap * 2
            if_raw = grow_i32(if_raw, rlen, rcap)
        _pi(_M, if_raw + ((rlen := rlen + 1) - 1) * 4, c)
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
        if _ui(_M, pool + (a + i) * 4)[0] != _Vb[0][b + i] & 255:
            return 0
        i += 1
    return 1 if _ui(_M, pool + (a + i) * 4)[0] == 0 else 0

def add_td_cstr(nm, bt):
    noff = pool_len
    i = 0
    while _Vb[0][nm + i] != 0:
        pool_push(_Vb[0][nm + i] & 255)
        i += 1
    pool_push(0)
    add_td(_ui(_M, id_off + intern_existing(noff) * 4)[0], bt, 0)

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
    cur_act = 1 if pp_sp == 0 or _ui(_M, pp_active + (pp_sp - 1) * 4)[0] else 0
    if pool_eq_lit(dir, 105, 102, 100, 101, 102, 0, 0, 0):
        pp_skip_hspace()
        id = pp_read_ident()
        a = 1 if (1 if cur_act and is_mac_def(id) else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        _pi(_M, pp_active + pp_sp * 4, a)
        _pi(_M, pp_taken + pp_sp * 4, a)
        pp_sp += 1
    elif pool_eq_lit(dir, 105, 102, 110, 100, 101, 102, 0, 0):
        pp_skip_hspace()
        _L1_id = pp_read_ident()
        _L2_a = 1 if (1 if cur_act and (0 if is_mac_def(_L1_id) else 1) else 0) else 0
        if pp_sp >= 64:
            err_loc()
            _fprintf(stderr, "#if nesting too deep (limit 64)\n")
            _exit(1)
        _pi(_M, pp_active + pp_sp * 4, _L2_a)
        _pi(_M, pp_taken + pp_sp * 4, _L2_a)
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
        _pi(_M, pp_active + pp_sp * 4, _L3_a)
        _pi(_M, pp_taken + pp_sp * 4, _L3_a)
        pp_sp += 1
    elif pool_eq_lit(dir, 101, 108, 105, 102, 0, 0, 0, 0):
        if pp_sp > 0:
            parent = _ui(_M, pp_active + (pp_sp - 2) * 4)[0] if pp_sp > 1 else 1
            if 1 if parent and (0 if _ui(_M, pp_taken + (pp_sp - 1) * 4)[0] else 1) else 0:
                _L4_cond = pp_eval_if()
                _pi(_M, pp_active + (pp_sp - 1) * 4, 1 if _L4_cond else 0)
                if _L4_cond:
                    _pi(_M, pp_taken + (pp_sp - 1) * 4, 1)
            else:
                _pi(_M, pp_active + (pp_sp - 1) * 4, 0)
    elif pool_eq_lit(dir, 101, 108, 115, 101, 0, 0, 0, 0):
        if pp_sp > 0:
            _L5_parent = _ui(_M, pp_active + (pp_sp - 2) * 4)[0] if pp_sp > 1 else 1
            _pi(_M, pp_active + (pp_sp - 1) * 4, 1 if (1 if _L5_parent and (0 if _ui(_M, pp_taken + (pp_sp - 1) * 4)[0] else 1) else 0) else 0)
            _pi(_M, pp_taken + (pp_sp - 1) * 4, 1)
    elif pool_eq_lit(dir, 101, 110, 100, 105, 102, 0, 0, 0):
        if pp_sp > 0:
            pp_sp -= 1
    elif pool_eq_lit(dir, 100, 101, 102, 105, 110, 101, 0, 0):
        if cur_act:
            pp_skip_hspace()
            if 1 if pp_at_eol() or (0 if is_alpha(_ui(_M, src + src_pos * 4)[0]) else 1) else 0:
                err_loc()
                _fprintf(stderr, "expected macro name after '#define'\n")
                err_count += 1
            else:
                _L6_id = pp_read_ident()
                if 1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] == 40 else 0:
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
                        c = _ui(_M, src + src_pos * 4)[0]
                        if 1 if (1 if c == 92 and src_pos + 1 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 10 else 0:
                            src_pos += 2
                            src_line += 1
                            continue
                        if 1 if (1 if (1 if c == 92 and src_pos + 2 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 13 else 0) and _ui(_M, src + (src_pos + 2) * 4)[0] == 10 else 0:
                            src_pos += 3
                            src_line += 1
                            continue
                        if 1 if (1 if c == 47 and src_pos + 1 < src_len else 0) and _ui(_M, src + (src_pos + 1) * 4)[0] == 42 else 0:
                            src_pos += 2
                            while 1 if src_pos + 1 < src_len and (0 if (1 if _ui(_M, src + src_pos * 4)[0] == 42 and _ui(_M, src + (src_pos + 1) * 4)[0] == 47 else 0) else 1) else 0:
                                if _ui(_M, src + src_pos * 4)[0] == 10:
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
                            while 1 if (1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] != 10 else 0) and _ui(_M, src + src_pos * 4)[0] != 13 else 0:
                                ch = _ui(_M, src + ((src_pos := src_pos + 1) - 1) * 4)[0]
                                pool_push(ch)
                                if 1 if (1 if ch == 92 and src_pos < src_len else 0) and _ui(_M, src + src_pos * 4)[0] != 10 else 0:
                                    pool_push(_ui(_M, src + ((src_pos := src_pos + 1) - 1) * 4)[0])
                                elif ch == q:
                                    break
                            continue
                        pool_push(c)
                        src_pos += 1
                    while 1 if pool_len > bs and (1 if _ui(_M, pool + (pool_len - 1) * 4)[0] == 32 or _ui(_M, pool + (pool_len - 1) * 4)[0] == 9 else 0) else 0:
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
            if 1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] == 34 else 0:
                src_pos += 1
                fname = _malloc(256)
                fl = 0
                while 1 if (1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] != 34 else 0) and fl < 250 else 0:
                    _M[fname + fl] = _ui(_M, src + src_pos * 4)[0] & 255
                    fl += 1
                    src_pos += 1
                _M[fname + fl] = 0
                inc_line = src_line
                if 1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] == 34 else 0:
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
                while _ui(_M, pool + (cur_file + k) * 4)[0] != 0:
                    if 1 if _ui(_M, pool + (cur_file + k) * 4)[0] == 47 or _ui(_M, pool + (cur_file + k) * 4)[0] == 92 else 0:
                        last_sl = k
                    k += 1
                if 1 if last_sl >= 0 and _M[fname + 0] != 47 else 0:
                    pl = 0
                    k = 0
                    while 1 if k <= last_sl and pl < 250 else 0:
                        _M[pbuf + ((pl := pl + 1) - 1)] = _ui(_M, pool + (cur_file + k) * 4)[0] & 255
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
                    d = _ui(_M, inc_dirs + ii * 4)[0]
                    while 1 if _ui(_M, pool + d * 4)[0] != 0 and _L8_pl < 250 else 0:
                        _M[pbuf + ((_L8_pl := _L8_pl + 1) - 1)] = _ui(_M, pool + ((d := d + 1) - 1) * 4)[0] & 255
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
                    _pi(_M, hbuf + hlen * 4, _L9_ch)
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
            elif 1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] == 60 else 0:
                src_pos += 1
                hstart = pool_len
                while 1 if (1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] != 62 else 0) and _ui(_M, src + src_pos * 4)[0] != 10 else 0:
                    pool_push(_ui(_M, src + src_pos * 4)[0])
                    src_pos += 1
                pool_push(0)
                if 1 if src_pos < src_len and _ui(_M, src + src_pos * 4)[0] == 62 else 0:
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
    if 1 if _ui(_M, pool + a * 4)[0] != 95 or _ui(_M, pool + (a + 1) * 4)[0] != 95 else 0:
        return 0
    if 1 if (1 if _ui(_M, pool + (a + 2) * 4)[0] != 98 or _ui(_M, pool + (a + 3) * 4)[0] != 105 else 0) or _ui(_M, pool + (a + 4) * 4)[0] != 116 else 0:
        return 0
    if 1 if (1 if _ui(_M, pool + (a + 5) * 4)[0] != 119 or _ui(_M, pool + (a + 6) * 4)[0] != 105 else 0) or _ui(_M, pool + (a + 7) * 4)[0] != 100 else 0:
        return 0
    if 1 if (1 if _ui(_M, pool + (a + 8) * 4)[0] != 116 or _ui(_M, pool + (a + 9) * 4)[0] != 104 else 0) or _ui(_M, pool + (a + 10) * 4)[0] != 0 else 0:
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
    tok = _ui(_M, ft_tok + idx * 4)[0]
    src_line = _ui(_M, ft_line + idx * 4)[0]
    if tok == 2:
        off = _ui(_M, ft_id + idx * 4)[0]
        str_len = _ui(_M, ft_num + idx * 4)[0]
        while str_cap < str_len:
            str_cap = str_cap * 2
            str_buf = grow_i32(str_buf, 0, str_cap)
        k = 0
        while k < str_len:
            _pi(_M, str_buf + k * 4, _ui(_M, ft_sbuf + (off + k) * 4)[0])
            k += 1
        tok_num = 0
        tok_id = 0
        tok_is_uns = 0
        tok_num_str = -1
    else:
        tok_num = _ui(_M, ft_num + idx * 4)[0]
        tok_id = _ui(_M, ft_id + idx * 4)[0]
        tok_is_uns = _ui(_M, ft_uns + idx * 4)[0]
        tok_num_str = _ui(_M, ft_nstr + idx * 4)[0]

def inl_load(idx):
    global src_line, tok, tok_num, tok_id, tok_is_uns, tok_num_str
    tok = _ui(_M, inl_tok + idx * 4)[0]
    tok_num = _ui(_M, inl_num + idx * 4)[0]
    tok_id = _ui(_M, inl_id + idx * 4)[0]
    tok_is_uns = _ui(_M, inl_uns + idx * 4)[0]
    tok_num_str = _ui(_M, inl_nstr + idx * 4)[0]
    src_line = _ui(_M, inl_line + idx * 4)[0]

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
        return _ui(_M, inl_pos_st + (inl_sp - 1) * 4)[0]
    return ft_pos

def cur_tok_end():
    if inl_sp > 0:
        return _ui(_M, inl_end_st + (inl_sp - 1) * 4)[0]
    return n_ft

def tok_at(p):
    if inl_sp > 0:
        return _ui(_M, inl_tok + p * 4)[0]
    return _ui(_M, ft_tok + p * 4)[0]

def tok_restore(pos):
    if inl_sp > 0:
        _pi(_M, inl_pos_st + (inl_sp - 1) * 4, pos)
        inl_load(pos - 1)
    else:
        ft_restore(pos)

def is_assign_op(t):
    return 1 if (1 if (1 if t == 61 or (1 if t >= 30 and t <= 36 else 0) else 0) or (1 if t >= 141 and t <= 143 else 0) else 0) else 0

def next_tok():
    global src_pos, src_len, src_line, pool, pool_len, pool_cap, str_len, tok, tok_num, tok_id, tok_is_uns, tok_num_str, cur_in_pool, cur_mac, in_sp, ft_pos, err_count
    if inl_sp > 0:
        ip = _ui(_M, inl_pos_st + (inl_sp - 1) * 4)[0]
        if ip < _ui(_M, inl_end_st + (inl_sp - 1) * 4)[0]:
            inl_load(ip)
            _pi(_M, inl_pos_st + (inl_sp - 1) * 4, ip + 1)
        else:
            tok = 59
        return
    if ft_mode:
        if ft_pos < n_ft:
            fi = ((ft_pos := ft_pos + 1) - 1)
            tok = _ui(_M, ft_tok + fi * 4)[0]
            src_line = _ui(_M, ft_line + fi * 4)[0]
            if tok != 2:
                tok_num = _ui(_M, ft_num + fi * 4)[0]
                tok_id = _ui(_M, ft_id + fi * 4)[0]
                tok_is_uns = _ui(_M, ft_uns + fi * 4)[0]
                tok_num_str = _ui(_M, ft_nstr + fi * 4)[0]
                return
            ft_load(fi)
        else:
            tok = 0
        return
    while 1:
        while 1:
            while src_pos < src_len:
                wc = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
                if _ui(_M, ch_cls + (wc & 255) * 4)[0] != 1:
                    break
                if 1 if wc == 10 and in_sp == 0 else 0:
                    src_line += 1
                src_pos += 1
            if src_pos >= src_len:
                if in_sp > 0:
                    _pi(_M, mac_busy + cur_mac * 4, 0)
                    in_sp -= 1
                    cur_in_pool = _ui(_M, in_is_pool + in_sp * 4)[0]
                    src_pos = _ui(_M, in_pos + in_sp * 4)[0]
                    src_len = _ui(_M, in_end + in_sp * 4)[0]
                    cur_mac = _ui(_M, in_mac + in_sp * 4)[0]
                    continue
                tok = 0
                return
            if 1 if in_sp == 0 and _ui(_M, src + src_pos * 4)[0] == 35 else 0:
                handle_pp()
                continue
            if 1 if (1 if in_sp == 0 and pp_sp > 0 else 0) and (0 if _ui(_M, pp_active + (pp_sp - 1) * 4)[0] else 1) else 0:
                pp_skip_line()
                continue
            if 1 if (1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 47 and src_pos + 1 < src_len else 0) and ((_ia0 := src_pos + 1), _ui(_M, pool + _ia0 * 4)[0] if cur_in_pool else _ui(_M, src + _ia0 * 4)[0])[-1] == 47 else 0:
                while 1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) != 10 else 0:
                    src_pos += 1
                continue
            if 1 if (1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 47 and src_pos + 1 < src_len else 0) and ((_ia1 := src_pos + 1), _ui(_M, pool + _ia1 * 4)[0] if cur_in_pool else _ui(_M, src + _ia1 * 4)[0])[-1] == 42 else 0:
                src_pos += 2
                while 1 if src_pos + 1 < src_len and (0 if (1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 42 and ((_ia2 := src_pos + 1), _ui(_M, pool + _ia2 * 4)[0] if cur_in_pool else _ui(_M, src + _ia2 * 4)[0])[-1] == 47 else 0) else 1) else 0:
                    if 1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 10 and in_sp == 0 else 0:
                        src_line += 1
                    src_pos += 1
                if src_pos + 1 < src_len:
                    src_pos += 2
                continue
            break
        c = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
        if 1 if _ui(_M, ch_cls + (c & 255) * 4)[0] == 2 or (1 if (1 if c == 46 and src_pos + 1 < src_len else 0) and _ui(_M, ch_cls + (((_ia3 := src_pos + 1), _ui(_M, pool + _ia3 * 4)[0] if cur_in_pool else _ui(_M, src + _ia3 * 4)[0])[-1] & 255) * 4)[0] == 2 else 0) else 0:
            v = 0
            nstart = pool_len
            is_fp_lit = 0
            if c == 46:
                is_fp_lit = 1
            elif 0 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia4 := src_pos + 1), _ui(_M, pool + _ia4 * 4)[0] if cur_in_pool else _ui(_M, src + _ia4 * 4)[0])[-1] == 120 or ((_ia5 := src_pos + 1), _ui(_M, pool + _ia5 * 4)[0] if cur_in_pool else _ui(_M, src + _ia5 * 4)[0])[-1] == 88 else 0) else 0) else 1:
                sp = src_pos
                while 1 if sp < src_len and _ui(_M, ch_cls + ((_ui(_M, pool + sp * 4)[0] if cur_in_pool else _ui(_M, src + sp * 4)[0]) & 255) * 4)[0] == 2 else 0:
                    sp += 1
                if 1 if sp < src_len and (1 if (1 if (_ui(_M, pool + sp * 4)[0] if cur_in_pool else _ui(_M, src + sp * 4)[0]) == 46 or (_ui(_M, pool + sp * 4)[0] if cur_in_pool else _ui(_M, src + sp * 4)[0]) == 101 else 0) or (_ui(_M, pool + sp * 4)[0] if cur_in_pool else _ui(_M, src + sp * 4)[0]) == 69 else 0) else 0:
                    is_fp_lit = 1
            if is_fp_lit:
                while 1 if src_pos < src_len and _ui(_M, ch_cls + ((_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) & 255) * 4)[0] == 2 else 0:
                    pool_push(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0])
                    src_pos += 1
                if 1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 46 else 0:
                    pool_push(46)
                    src_pos += 1
                    while 1 if src_pos < src_len and _ui(_M, ch_cls + ((_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) & 255) * 4)[0] == 2 else 0:
                        pool_push(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0])
                        src_pos += 1
                if 1 if src_pos < src_len and (1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 101 or (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 69 else 0) else 0:
                    pool_push(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0])
                    src_pos += 1
                    if 1 if src_pos < src_len and (1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 43 or (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 45 else 0) else 0:
                        pool_push(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0])
                        src_pos += 1
                    while 1 if src_pos < src_len and _ui(_M, ch_cls + ((_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) & 255) * 4)[0] == 2 else 0:
                        pool_push(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0])
                        src_pos += 1
                pool_push(0)
                is_f_suf = 0
                if src_pos < src_len:
                    fc = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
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
            if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia6 := src_pos + 1), _ui(_M, pool + _ia6 * 4)[0] if cur_in_pool else _ui(_M, src + _ia6 * 4)[0])[-1] == 120 or ((_ia7 := src_pos + 1), _ui(_M, pool + _ia7 * 4)[0] if cur_in_pool else _ui(_M, src + _ia7 * 4)[0])[-1] == 88 else 0) else 0:
                is_hex_oct = 1
                pool_push(48)
                pool_push(120)
                src_pos += 2
                while 1 if src_pos < src_len and is_hex(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) else 0:
                    hd = hex_val(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0])
                    pool_push(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0])
                    if v < 134217728:
                        v = v * 16 + hd
                    else:
                        v_v_ovf = 1
                    if hi64 >= 0x10000000:
                        ovf64 = 1
                    hi64 = _u32(hi64 << 4 | lo64 >> 28)
                    lo64 = _u32(lo64 << 4 | _u32(hd))
                    src_pos += 1
            elif 1 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and ((_ia8 := src_pos + 1), _ui(_M, pool + _ia8 * 4)[0] if cur_in_pool else _ui(_M, src + _ia8 * 4)[0])[-1] >= 48 else 0) and ((_ia9 := src_pos + 1), _ui(_M, pool + _ia9 * 4)[0] if cur_in_pool else _ui(_M, src + _ia9 * 4)[0])[-1] <= 55 else 0:
                is_hex_oct = 1
                pool_push(48)
                pool_push(111)
                src_pos += 1
                while 1 if (1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) >= 48 else 0) and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) <= 55 else 0:
                    od = (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) - 48
                    pool_push(_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0])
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
                    dc = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
                    if _ui(_M, ch_cls + (dc & 255) * 4)[0] != 2:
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
                sc = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
                if 1 if sc == 117 or sc == 85 else 0:
                    is_u = 1
                    src_pos += 1
                elif 1 if sc == 108 or sc == 76 else 0:
                    l_cnt += 1
                    src_pos += 1
                elif 1 if (1 if (1 if sc == 119 or sc == 87 else 0) and src_pos + 1 < src_len else 0) and (1 if ((_ia10 := src_pos + 1), _ui(_M, pool + _ia10 * 4)[0] if cur_in_pool else _ui(_M, src + _ia10 * 4)[0])[-1] == 98 or ((_ia11 := src_pos + 1), _ui(_M, pool + _ia11 * 4)[0] if cur_in_pool else _ui(_M, src + _ia11 * 4)[0])[-1] == 66 else 0) else 0:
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
            if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 92:
                src_pos += 1
                _L1_v = parse_esc()
            else:
                _L1_v = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
                src_pos += 1
            if 1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 39 else 0:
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
                while 1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) != 34 else 0:
                    ch = 0
                    if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 92:
                        if 1 if src_pos + 1 < src_len and ((_ia12 := src_pos + 1), _ui(_M, pool + _ia12 * 4)[0] if cur_in_pool else _ui(_M, src + _ia12 * 4)[0])[-1] == 10 else 0:
                            src_pos += 2
                            if in_sp == 0:
                                src_line += 1
                            continue
                        if 1 if (1 if src_pos + 2 < src_len and ((_ia13 := src_pos + 1), _ui(_M, pool + _ia13 * 4)[0] if cur_in_pool else _ui(_M, src + _ia13 * 4)[0])[-1] == 13 else 0) and ((_ia14 := src_pos + 2), _ui(_M, pool + _ia14 * 4)[0] if cur_in_pool else _ui(_M, src + _ia14 * 4)[0])[-1] == 10 else 0:
                            src_pos += 3
                            if in_sp == 0:
                                src_line += 1
                            continue
                        src_pos += 1
                        ch = parse_esc()
                    else:
                        ch = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
                        if 1 if ch == 10 and in_sp == 0 else 0:
                            src_line += 1
                        src_pos += 1
                    str_push(ch)
                if 1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 34 else 0:
                    src_pos += 1
                while 1:
                    while src_pos < src_len:
                        _L2_wc = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
                        if _ui(_M, ch_cls + (_L2_wc & 255) * 4)[0] != 1:
                            break
                        if 1 if _L2_wc == 10 and in_sp == 0 else 0:
                            src_line += 1
                        src_pos += 1
                    if 1 if src_pos >= src_len and in_sp > 0 else 0:
                        _pi(_M, mac_busy + cur_mac * 4, 0)
                        in_sp -= 1
                        cur_in_pool = _ui(_M, in_is_pool + in_sp * 4)[0]
                        src_pos = _ui(_M, in_pos + in_sp * 4)[0]
                        src_len = _ui(_M, in_end + in_sp * 4)[0]
                        cur_mac = _ui(_M, in_mac + in_sp * 4)[0]
                        continue
                    if 1 if (1 if src_pos + 1 < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 47 else 0) and ((_ia15 := src_pos + 1), _ui(_M, pool + _ia15 * 4)[0] if cur_in_pool else _ui(_M, src + _ia15 * 4)[0])[-1] == 47 else 0:
                        while 1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) != 10 else 0:
                            src_pos += 1
                        continue
                    if 1 if (1 if src_pos + 1 < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 47 else 0) and ((_ia16 := src_pos + 1), _ui(_M, pool + _ia16 * 4)[0] if cur_in_pool else _ui(_M, src + _ia16 * 4)[0])[-1] == 42 else 0:
                        src_pos += 2
                        while 1 if src_pos + 1 < src_len and (0 if (1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 42 and ((_ia17 := src_pos + 1), _ui(_M, pool + _ia17 * 4)[0] if cur_in_pool else _ui(_M, src + _ia17 * 4)[0])[-1] == 47 else 0) else 1) else 0:
                            if 1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 10 and in_sp == 0 else 0:
                                src_line += 1
                            src_pos += 1
                        if src_pos + 1 < src_len:
                            src_pos += 2
                        continue
                    break
                if 1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 34 else 0:
                    src_pos += 1
                    continue
                if 1 if (1 if src_pos < src_len and _ui(_M, ch_cls + ((_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) & 255) * 4)[0] == 3 else 0) and in_sp < 32 else 0:
                    sp0 = src_pos
                    st0 = pool_len
                    h0 = 0
                    while src_pos < src_len:
                        mch = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
                        if _ui(_M, ch_cls + (mch & 255) * 4)[0] < 2:
                            break
                        pool_push(mch)
                        h0 = h0 * 31 + mch & 4095
                        src_pos += 1
                    ml0 = pool_len - st0
                    pool_push(0)
                    ii = _ui(_M, id_hhead + h0 * 4)[0]
                    mfound = -1
                    while ii >= 0:
                        if 1 if (1 if _ui(_M, id_len + ii * 4)[0] == ml0 and _ui(_M, pool + _ui(_M, id_off + ii * 4)[0] * 4)[0] == _ui(_M, pool + st0 * 4)[0] else 0) and pool_eq(_ui(_M, id_off + ii * 4)[0], st0) else 0:
                            midx = _ui(_M, id_mac + ii * 4)[0]
                            if 1 if (1 if midx >= 0 and _ui(_M, mac_def + midx * 4)[0] else 0) and (0 if _ui(_M, mac_busy + midx * 4)[0] else 1) else 0:
                                bp = _ui(_M, mac_body + midx * 4)[0]
                                be = bp + _ui(_M, mac_blen + midx * 4)[0]
                                while 1 if bp < be and (1 if _ui(_M, pool + bp * 4)[0] == 32 or _ui(_M, pool + bp * 4)[0] == 9 else 0) else 0:
                                    bp += 1
                                if 1 if bp < be and _ui(_M, pool + bp * 4)[0] == 34 else 0:
                                    mfound = midx
                                    break
                            break
                        ii = _ui(_M, id_hnext + ii * 4)[0]
                    pool_len = st0
                    if mfound >= 0:
                        _pi(_M, in_is_pool + in_sp * 4, cur_in_pool)
                        _pi(_M, in_pos + in_sp * 4, src_pos)
                        _pi(_M, in_end + in_sp * 4, src_len)
                        _pi(_M, in_mac + in_sp * 4, cur_mac)
                        in_sp += 1
                        _pi(_M, mac_busy + mfound * 4, 1)
                        cur_in_pool = 1
                        src_pos = _ui(_M, mac_body + mfound * 4)[0]
                        src_len = src_pos + _ui(_M, mac_blen + mfound * 4)[0]
                        cur_mac = mfound
                        while 1 if src_pos < src_len and (1 if _ui(_M, pool + src_pos * 4)[0] == 32 or _ui(_M, pool + src_pos * 4)[0] == 9 else 0) else 0:
                            src_pos += 1
                        src_pos += 1
                        continue
                    src_pos = sp0
                break
            tok = 2
            return
        if _ui(_M, ch_cls + (c & 255) * 4)[0] == 3:
            start = pool_len
            h = 0
            while src_pos < src_len:
                _L3_ch = _ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]
                if _ui(_M, ch_cls + (_L3_ch & 255) * 4)[0] < 2:
                    break
                if pool_len >= pool_cap:
                    pool_cap = pool_cap * 2
                    pool = grow_i32(pool, pool_len, pool_cap)
                _pi(_M, pool + ((pool_len := pool_len + 1) - 1) * 4, _L3_ch)
                h = h * 31 + _L3_ch & 4095
                src_pos += 1
            ilen = pool_len - start
            if 1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 34 else 0:
                if 1 if (1 if ilen == 1 and (1 if (1 if c == 85 or c == 117 else 0) or c == 76 else 0) else 0) or (1 if (1 if ilen == 2 and c == 117 else 0) and _ui(_M, pool + (start + 1) * 4)[0] == 56 else 0) else 0:
                    pool_len = start
                    err_loc()
                    _fprintf(stderr, "wide/UTF string literal prefix is not supported\n")
                    err_count += 1
                    src_pos += 1
                    while 1 if src_pos < src_len and (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) != 34 else 0:
                        if 1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 92 and src_pos + 1 < src_len else 0:
                            src_pos += 2
                        else:
                            if 1 if (_ui(_M, pool + src_pos * 4)[0] if cur_in_pool else _ui(_M, src + src_pos * 4)[0]) == 10 and in_sp == 0 else 0:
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
            _pi(_M, pool + ((pool_len := pool_len + 1) - 1) * 4, 0)
            id = intern_id(start, h, ilen)
            ioff = _ui(_M, id_off + id * 4)[0]
            _L4_midx = _ui(_M, id_mac + id * 4)[0]
            if 1 if (1 if _L4_midx >= 0 and _ui(_M, mac_def + _L4_midx * 4)[0] else 0) and (0 if _ui(_M, mac_busy + _L4_midx * 4)[0] else 1) else 0:
                if in_sp >= 32:
                    err_loc()
                    _fprintf(stderr, "macro expansion nesting too deep\n")
                    err_count += 1
                    tok = 0
                    return
                _pi(_M, in_is_pool + in_sp * 4, cur_in_pool)
                _pi(_M, in_pos + in_sp * 4, src_pos)
                _pi(_M, in_end + in_sp * 4, src_len)
                _pi(_M, in_mac + in_sp * 4, cur_mac)
                in_sp += 1
                _pi(_M, mac_busy + _L4_midx * 4, 1)
                cur_in_pool = 1
                src_pos = _ui(_M, mac_body + _L4_midx * 4)[0]
                src_len = _ui(_M, mac_body + _L4_midx * 4)[0] + _ui(_M, mac_blen + _L4_midx * 4)[0]
                cur_mac = _L4_midx
                continue
            tok_id = ioff
            tok = _ui(_M, id_tok + id * 4)[0]
            return
        c2 = 0
        if src_pos + 1 < src_len:
            c2 = ((_ia18 := src_pos + 1), _ui(_M, pool + _ia18 * 4)[0] if cur_in_pool else _ui(_M, src + _ia18 * 4)[0])[-1]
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
            c3 = ((_ia19 := src_pos + 2), _ui(_M, pool + _ia19 * 4)[0] if cur_in_pool else _ui(_M, src + _ia19 * 4)[0])[-1]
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
        if _ui(_M, td_name + i * 4)[0] == name_off:
            return -1 if _ui(_M, td_bt + i * 4)[0] < 0 else i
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
    _pi(_M, td_name + n_td * 4, name_off)
    _pi(_M, td_bt + n_td * 4, bt)
    _pi(_M, td_ptr + n_td * 4, ptr)
    _pi(_M, td_dim + n_td * 4, 0)
    _pi(_M, td_pta + n_td * 4, 0)
    n_td += 1

def dim_new(len, next_id):
    global dim_len, dim_stride, dim_next, n_dim, dim_cap
    if n_dim >= dim_cap:
        dim_cap = dim_cap * 2
        dim_len = grow_i32(dim_len, n_dim, dim_cap)
        dim_stride = grow_i32(dim_stride, n_dim, dim_cap)
        dim_next = grow_i32(dim_next, n_dim, dim_cap)
    id = ((n_dim := n_dim + 1) - 1)
    _pi(_M, dim_len + id * 4, len)
    _pi(_M, dim_stride + id * 4, _ui(_M, dim_len + next_id * 4)[0] * _ui(_M, dim_stride + next_id * 4)[0] if next_id > 0 else 1)
    _pi(_M, dim_next + id * 4, next_id)
    return id

def dim_total(d):
    if d <= 0:
        return 1
    return _ui(_M, dim_len + d * 4)[0] * _ui(_M, dim_stride + d * 4)[0]

def dim_build(dims, start_i, nd):
    d = 0
    i = nd - 1
    while i >= start_i:
        d = dim_new(_ui(_M, dims + i * 4)[0], d)
        i -= 1
    return d

def ptr_elem_stride(d, pta):
    if d <= 0:
        return 1
    if pta != 0:
        return dim_total(d)
    return _ui(_M, dim_stride + d * 4)[0]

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
    _pi(_M, iv_buf + ((iv_len := iv_len + 1) - 1) * 4, v)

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
    base_var
    ech(95)
    ech(117)
    ech(100 if ch == 70 else ch)
    e_s4(40, 95, 77, 44)
    ech(32)
    e_addr_add(base_e, base_prec, idx_e, idx_prec, step)
    e_s4(41, 91, 48, 93)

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
        if pool_eq(_ui(_M, f32_lit_off + i * 4)[0], lit_off):
            return i
        i += 1
    if n_f32_lit >= f32_lit_cap:
        f32_lit_cap = f32_lit_cap * 2
        f32_lit_off = grow_i32(f32_lit_off, n_f32_lit, f32_lit_cap)
    idx = ((n_f32_lit := n_f32_lit + 1) - 1)
    _pi(_M, f32_lit_off + idx * 4, lit_off)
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
    if _ui(_M, f32_lit_off + idx * 4)[0] != start:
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
    base_var
    o_ch(95)
    o_ch(112)
    o_ch(100 if wch == 70 else wch)
    o_str(_str(b"(_M, "))
    o_addr_add(base_e, base_prec, idx_e, idx_prec, step)
    o_str(_str(b", "))
    if need_mask64:
        o_ch(40)
    if dpk != 0:
        rhs = e_mat(rhs, rprec, rbt, rdir)
        print_ebuf(rhs)
    else:
        o_conv_to(rhs, rprec, rbt, rdir, rhr, rlo, rhi, ptr_bt(pk))
    if need_mask64:
        o_str(_str(b") & 18446744073709551615"))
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
            td_res_bt = _ui(_M, td_bt + tdi * 4)[0]
            last_td_ptr = _ui(_M, td_ptr + tdi * 4)[0]
            last_td_dim = _ui(_M, td_dim + tdi * 4)[0]
            last_td_pta = _ui(_M, td_pta + tdi * 4)[0]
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
        if _ui(_M, loc_name + i * 4)[0] == name_off:
            return i
        i -= 1
    return -1

def find_glb(name_off):
    i = _ui(_M, glb_hhead + id_bucket(name_off) * 4)[0]
    while i >= 0:
        if _ui(_M, glb_name + i * 4)[0] == name_off:
            return i
        i = _ui(_M, glb_hnext + i * 4)[0]
    return -1

def is_seen_loc(name_off):
    i = 0
    while i < n_seen_loc:
        if _ui(_M, seen_loc + i * 4)[0] == name_off:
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
    _pi(_M, seen_loc + ((n_seen_loc := n_seen_loc + 1) - 1) * 4, name_off)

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
        while _ui(_M, pool + (name_off + k) * 4)[0] != 0:
            ch = _ui(_M, pool + (name_off + k) * 4)[0]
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
        while _ui(_M, pool + (name_off + k) * 4)[0] != 0:
            ch = _ui(_M, pool + (name_off + k) * 4)[0]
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
    while _ui(_M, pool + (off + i) * 4)[0] != 0:
        sl_ch(_ui(_M, pool + (off + i) * 4)[0])
        i += 1

def sl_ebuf(off):
    i = 0
    while _ui(_M, ebuf + (off + i) * 4)[0] != 0:
        sl_ch(_ui(_M, ebuf + (off + i) * 4)[0])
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
    _pi(_M, loc_name + n_loc * 4, name_off)
    _pi(_M, loc_ptr + n_loc * 4, is_ptr)
    _pi(_M, loc_bt + n_loc * 4, bt)
    _pi(_M, loc_arr + n_loc * 4, arr_n)
    _pi(_M, loc_parr + n_loc * 4, 0)
    _pi(_M, loc_dim + n_loc * 4, 0)
    _pi(_M, loc_pta + n_loc * 4, 0)
    _pi(_M, loc_esc + n_loc * 4, is_esc)
    _pi(_M, loc_py + n_loc * 4, py_off)
    if 1 if is_ptr == 0 and bt_has_safe_rng(bt) else 0:
        _pi(_M, loc_has_rng + n_loc * 4, 1)
        _pi(_M, loc_rlo + n_loc * 4, bt_rng_lo(bt))
        _pi(_M, loc_rhi + n_loc * 4, bt_rng_hi(bt))
    else:
        _pi(_M, loc_has_rng + n_loc * 4, 0)
        _pi(_M, loc_rlo + n_loc * 4, 0)
        _pi(_M, loc_rhi + n_loc * 4, 0)
    n_loc += 1
    if find_td(name_off) >= 0:
        add_td(name_off, -1, 0)

def add_loc(name_off, is_ptr, bt, arr_n, is_esc):
    add_loc_ex(name_off, is_ptr, bt, arr_n, is_esc, 0)

def is_esc_name(name_off):
    i = 0
    while i < n_esc:
        if _ui(_M, esc_name + i * 4)[0] == name_off:
            return 1
        i += 1
    return 0

def is_gesc_name(name_off):
    i = 0
    while i < n_gesc:
        if _ui(_M, gesc_name + i * 4)[0] == name_off:
            return 1
        i += 1
    return 0

def prescan_addr_of():
    global pool_len, gesc_name, n_gesc, gesc_cap
    p = 0
    prev_c = 0
    while p < src_len:
        c = _ui(_M, src + p * 4)[0] & 255
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _ui(_M, src + (p + 1) * 4)[0] & 255 == 47 else 0:
            p = p + 2
            while 1 if p < src_len and _ui(_M, src + p * 4)[0] & 255 != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _ui(_M, src + (p + 1) * 4)[0] & 255 == 42 else 0:
            p = p + 2
            while 1 if p + 1 < src_len and (0 if (1 if _ui(_M, src + p * 4)[0] & 255 == 42 and _ui(_M, src + (p + 1) * 4)[0] & 255 == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p = p + 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and _ui(_M, src + p * 4)[0] & 255 != q else 0:
                if 1 if _ui(_M, src + p * 4)[0] & 255 == 92 and p + 1 < src_len else 0:
                    p = p + 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            prev_c = q
            continue
        if c == 38:
            nc = _ui(_M, src + (p + 1) * 4)[0] & 255 if p + 1 < src_len else 0
            is_un = 1 if (1 if (1 if (1 if (1 if nc != 38 and nc != 61 else 0) and (0 if is_alpha(prev_c) else 1) else 0) and (0 if is_digit(prev_c) else 1) else 0) and prev_c != 41 else 0) and prev_c != 93 else 0
            if is_un:
                _L1_q = p + 1
                while 1 if _L1_q < src_len and (1 if (1 if (1 if _ui(_M, src + _L1_q * 4)[0] & 255 == 32 or _ui(_M, src + _L1_q * 4)[0] & 255 == 9 else 0) or _ui(_M, src + _L1_q * 4)[0] & 255 == 10 else 0) or _ui(_M, src + _L1_q * 4)[0] & 255 == 13 else 0) else 0:
                    _L1_q += 1
                if 1 if _L1_q < src_len and is_alpha(_ui(_M, src + _L1_q * 4)[0] & 255) else 0:
                    start = pool_len
                    h = 0
                    ilen = 0
                    while 1 if _L1_q < src_len and (1 if is_alpha(_ui(_M, src + _L1_q * 4)[0] & 255) or is_digit(_ui(_M, src + _L1_q * 4)[0] & 255) else 0) else 0:
                        ch = _ui(_M, src + _L1_q * 4)[0] & 255
                        pool_push(ch)
                        h = h * 31 + ch & 4095
                        ilen += 1
                        _L1_q += 1
                    pool_push(0)
                    r = _L1_q
                    while 1 if r < src_len and (1 if _ui(_M, src + r * 4)[0] & 255 == 32 or _ui(_M, src + r * 4)[0] & 255 == 9 else 0) else 0:
                        r += 1
                    if 1 if r >= src_len or _ui(_M, src + r * 4)[0] & 255 != 91 else 0:
                        idx_v = intern_id(start, h, ilen)
                        id_off_v = _ui(_M, id_off + idx_v * 4)[0]
                        if 0 if is_gesc_name(id_off_v) else 1:
                            if n_gesc >= gesc_cap:
                                gesc_cap = gesc_cap * 2
                                gesc_name = grow_i32(gesc_name, n_gesc, gesc_cap)
                            _pi(_M, gesc_name + ((n_gesc := n_gesc + 1) - 1) * 4, id_off_v)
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
            return _ui(_M, loc_esc + idx * 4)[0]
    g = find_glb(name_off)
    if g >= 0:
        return _ui(_M, glb_esc + g * 4)[0]
    return 0

def get_sym_bt(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ui(_M, loc_bt + idx * 4)[0]
    idx = find_glb(name_off)
    if idx >= 0:
        return _ui(_M, glb_bt + idx * 4)[0]
    idx = find_ext(name_off)
    if idx >= 0:
        return _ui(_M, ext_bt + idx * 4)[0]
    return 1

def get_sym_arr(name_off):
    idx = find_loc(name_off)
    if idx >= 0:
        return _ui(_M, loc_arr + idx * 4)[0]
    idx = find_glb(name_off)
    if idx >= 0:
        return _ui(_M, glb_arr + idx * 4)[0]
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
        _pi(_M, ft_tok + n_ft * 4, tok)
        _pi(_M, ft_line + n_ft * 4, src_line)
        if tok == 2:
            while ft_slen + str_len > ft_scap:
                ft_scap = ft_scap * 2
                ft_sbuf = grow_i32(ft_sbuf, ft_slen, ft_scap)
            _pi(_M, ft_id + n_ft * 4, ft_slen)
            _pi(_M, ft_num + n_ft * 4, str_len)
            _pi(_M, ft_uns + n_ft * 4, 0)
            _pi(_M, ft_nstr + n_ft * 4, -1)
            k = 0
            while k < str_len:
                _pi(_M, ft_sbuf + ((ft_slen := ft_slen + 1) - 1) * 4, _ui(_M, str_buf + ((k := k + 1) - 1) * 4)[0])
        else:
            _pi(_M, ft_num + n_ft * 4, tok_num)
            _pi(_M, ft_id + n_ft * 4, tok_id)
            _pi(_M, ft_uns + n_ft * 4, tok_is_uns)
            _pi(_M, ft_nstr + n_ft * 4, tok_num_str)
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
        _pi(_M, glb_written + gi * 4, 0)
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
        t = _ui(_M, ft_tok + k * 4)[0]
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
            if 1 if (1 if t == 139 and k < k_end else 0) and _ui(_M, ft_tok + k * 4)[0] == 40 else 0:
                pd = 1
                k += 1
                while 1 if k < k_end and pd > 0 else 0:
                    if _ui(_M, ft_tok + k * 4)[0] == 40:
                        pd += 1
                    elif _ui(_M, ft_tok + k * 4)[0] == 41:
                        pd -= 1
                    k += 1
            continue
        if t == 38:
            is_u = 0 if (1 if (1 if (1 if prev_t == 3 or prev_t == 1 else 0) or prev_t == 41 else 0) or prev_t == 93 else 0) else 1
            if 1 if (1 if is_u and k + 1 < k_end else 0) and _ui(_M, ft_tok + (k + 1) * 4)[0] == 3 else 0:
                id_s = _ui(_M, ft_id + (k + 1) * 4)[0]
                if 1 if k + 2 >= k_end or _ui(_M, ft_tok + (k + 2) * 4)[0] != 91 else 0:
                    if 0 if is_esc_name(id_s) else 1:
                        if n_esc >= esc_cap:
                            esc_cap = esc_cap * 2
                            esc_name = grow_i32(esc_name, n_esc, esc_cap)
                        _pi(_M, esc_name + ((n_esc := n_esc + 1) - 1) * 4, id_s)
                        fn_has_stack = 1
                prev_t = 3
                k += 2
                continue
            prev_t = 38
            k += 1
            continue
        if t == 3:
            _L1_id_s = _ui(_M, ft_id + k * 4)[0]
            if 1 if (1 if (1 if (0 if in_decl_stmt else 1) and paren_d == 0 else 0) and (1 if (1 if prev_t == 123 or prev_t == 59 else 0) or prev_t == 125 else 0) else 0) and find_td(_L1_id_s) >= 0 else 0:
                in_decl_stmt = 1
                in_decl_init = 0
                prev_t = 3
                k += 1
                continue
            if 1 if (1 if in_decl_stmt and (0 if in_decl_init else 1) else 0) and (1 if paren_d == 0 or (1 if paren_d == 1 and prev_t == 42 else 0) else 0) else 0:
                if 1 if (1 if paren_d == 1 or k + 1 >= k_end else 0) or (1 if _ui(_M, ft_tok + (k + 1) * 4)[0] != 41 and _ui(_M, ft_tok + (k + 1) * 4)[0] != 40 else 0) else 0:
                    if n_floc >= floc_cap:
                        floc_cap = floc_cap * 2
                        floc = grow_i32(floc, n_floc, floc_cap)
                    _pi(_M, floc + ((n_floc := n_floc + 1) - 1) * 4, _L1_id_s)
            else:
                gidx = find_glb(_L1_id_s)
                if 1 if gidx >= 0 and _ui(_M, glb_arr + gidx * 4)[0] == 0 else 0:
                    is_fl = 0
                    fi = 0
                    while fi < n_floc:
                        if _ui(_M, floc + fi * 4)[0] == _L1_id_s:
                            is_fl = 1
                            break
                        fi += 1
                    if 0 if is_fl else 1:
                        wr = 1 if (1 if prev_t == 28 or prev_t == 29 else 0) else 0
                        if 1 if (0 if wr else 1) and k + 1 < k_end else 0:
                            nt = _ui(_M, ft_tok + (k + 1) * 4)[0]
                            if 1 if (1 if nt == 61 or (1 if nt >= 28 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                                wr = 1
                        if wr:
                            _pi(_M, glb_written + gidx * 4, 1)
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    _free(floc)

def is_nn_loc(name_off):
    i = 0
    while i < n_nn_loc:
        if _ui(_M, nn_loc_name + i * 4)[0] == name_off:
            return 1
        i += 1
    return 0

def is_nonneg_atom_tok(q, p_end):
    np = 0
    while 1 if q < p_end and _ui(_M, ft_tok + q * 4)[0] == 40 else 0:
        np += 1
        q += 1
    if 1 if (1 if q >= p_end or _ui(_M, ft_tok + q * 4)[0] != 1 else 0) or _ui(_M, ft_num + q * 4)[0] < 0 else 0:
        return 0
    q += 1
    while np > 0:
        if 1 if q >= p_end or _ui(_M, ft_tok + q * 4)[0] != 41 else 0:
            return 0
        q += 1
        np -= 1
    if 1 if q < p_end and (1 if (1 if _ui(_M, ft_tok + q * 4)[0] == 59 or _ui(_M, ft_tok + q * 4)[0] == 44 else 0) or _ui(_M, ft_tok + q * 4)[0] == 41 else 0) else 0:
        return 1
    return 0

def is_nonneg_rhs_tok(q, p_end, vname):
    if is_nonneg_atom_tok(q, p_end):
        return 1
    if 1 if (1 if q < p_end and _ui(_M, ft_tok + q * 4)[0] == 3 else 0) and _ui(_M, ft_id + q * 4)[0] == vname else 0:
        if 1 if q + 1 < p_end and _ui(_M, ft_tok + (q + 1) * 4)[0] == 43 else 0:
            return is_nonneg_atom_tok(q + 2, p_end)
    return 0

def is_ssa_loc(name_off):
    i = 0
    while i < n_ssa_loc:
        if _ui(_M, ssa_loc_name + i * 4)[0] == name_off:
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
        t = _ui(_M, ft_tok + k * 4)[0]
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
                if 1 if (1 if k + 1 < k_end and _ui(_M, ft_tok + (k + 1) * 4)[0] != 41 else 0) and _ui(_M, ft_tok + (k + 1) * 4)[0] != 42 else 0:
                    in_int_decl = 1
                in_ssa_decl = 1
            else:
                in_int_decl = 0
                if t != 11:
                    in_ssa_decl = 1
            prev_t = t
            k += 1
            if 1 if (1 if t == 139 and k < k_end else 0) and _ui(_M, ft_tok + k * 4)[0] == 40 else 0:
                pd = 1
                k += 1
                while 1 if k < k_end and pd > 0 else 0:
                    if _ui(_M, ft_tok + k * 4)[0] == 40:
                        pd += 1
                    elif _ui(_M, ft_tok + k * 4)[0] == 41:
                        pd -= 1
                    k += 1
            continue
        if t == 3:
            id = _ui(_M, ft_id + k * 4)[0]
            hb = id_bucket(id) & 255
            ci = _ui(_M, hhead + hb * 4)[0]
            while ci >= 0:
                if _ui(_M, nm + ci * 4)[0] == id:
                    break
                ci = _ui(_M, hnext + ci * 4)[0]
            is_p = 0
            if 1 if in_int_decl or in_ssa_decl else 0:
                pi = 0
                while pi < nparams:
                    if _ui(_M, pnames + pi * 4)[0] == id:
                        is_p = 1
                        break
                    pi += 1
            nt = _ui(_M, ft_tok + (k + 1) * 4)[0] if k + 1 < k_end else 0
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
                        _pi(_M, nm + ci * 4, id)
                        _pi(_M, hnext + ci * 4, _ui(_M, hhead + hb * 4)[0])
                        _pi(_M, hhead + hb * 4, ci)
                        _pi(_M, nn_seen + ci * 4, 1)
                        _pi(_M, cok + ci * 4, ok_init)
                        _pi(_M, ssa_seen + ci * 4, 0)
                        _pi(_M, wcnt + ci * 4, 0)
                        _pi(_M, wpos + ci * 4, -1)
                        _pi(_M, wstmt + ci * 4, -1)
                        _pi(_M, fpos + ci * 4, -1)
                        _pi(_M, bad + ci * 4, 0)
                    elif 0 if _ui(_M, nn_seen + ci * 4)[0] else 1:
                        _pi(_M, nn_seen + ci * 4, 1)
                        _pi(_M, cok + ci * 4, ok_init)
                    else:
                        if 0 if ok_init else 1:
                            _pi(_M, cok + ci * 4, 0)
                else:
                    if 1 if ci >= 0 and _ui(_M, nn_seen + ci * 4)[0] else 0:
                        _pi(_M, cok + ci * 4, 0)
                if nt == 61:
                    in_int_decl = 0
            elif 1 if (1 if ci >= 0 and _ui(_M, nn_seen + ci * 4)[0] else 0) and _ui(_M, cok + ci * 4)[0] else 0:
                if prev_t == 29:
                    _pi(_M, cok + ci * 4, 0)
                elif nt == 29:
                    _pi(_M, cok + ci * 4, 0)
                elif nt == 28:
                    pass
                elif nt == 30:
                    if 0 if is_nonneg_atom_tok(k + 2, k_end) else 1:
                        _pi(_M, cok + ci * 4, 0)
                elif nt == 61:
                    if 0 if is_nonneg_rhs_tok(k + 2, k_end, id) else 1:
                        _pi(_M, cok + ci * 4, 0)
                elif 1 if (1 if nt >= 31 and nt <= 36 else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                    _pi(_M, cok + ci * 4, 0)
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
                    _pi(_M, nm + ci * 4, id)
                    _pi(_M, hnext + ci * 4, _ui(_M, hhead + hb * 4)[0])
                    _pi(_M, hhead + hb * 4, ci)
                    _pi(_M, nn_seen + ci * 4, 0)
                    _pi(_M, cok + ci * 4, 0)
                    _pi(_M, ssa_seen + ci * 4, 1)
                    _pi(_M, wcnt + ci * 4, 0)
                    _pi(_M, wpos + ci * 4, -1)
                    _pi(_M, wstmt + ci * 4, -1)
                    _pi(_M, fpos + ci * 4, -1)
                    _pi(_M, bad + ci * 4, 0)
                elif 0 if _ui(_M, ssa_seen + ci * 4)[0] else 1:
                    _pi(_M, ssa_seen + ci * 4, 1)
                else:
                    _pi(_M, bad + ci * 4, 1)
                if nt == 61:
                    _minc(_ri, _wi, wcnt + ci * 4, 1)
                    _pi(_M, wpos + ci * 4, k)
                    _pi(_M, wstmt + ci * 4, stmt_id)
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
            elif 1 if ci >= 0 and _ui(_M, ssa_seen + ci * 4)[0] else 0:
                if 1 if prev_t == 28 or prev_t == 29 else 0:
                    _pi(_M, bad + ci * 4, 1)
                elif nt == 61:
                    _minc(_ri, _wi, wcnt + ci * 4, 1)
                    if _ui(_M, wcnt + ci * 4)[0] == 1:
                        _pi(_M, wpos + ci * 4, k)
                        _pi(_M, wstmt + ci * 4, stmt_id)
                    else:
                        _pi(_M, bad + ci * 4, 1)
                elif 1 if (1 if (1 if nt == 28 or nt == 29 else 0) or (1 if nt >= 30 and nt <= 36 else 0) else 0) or (1 if nt >= 141 and nt <= 143 else 0) else 0:
                    _pi(_M, bad + ci * 4, 1)
                else:
                    if _ui(_M, fpos + ci * 4)[0] < 0:
                        _pi(_M, fpos + ci * 4, k)
                    if 1 if (1 if _ui(_M, wpos + ci * 4)[0] >= 0 and k > _ui(_M, wpos + ci * 4)[0] else 0) and _ui(_M, wstmt + ci * 4)[0] == stmt_id else 0:
                        _pi(_M, bad + ci * 4, 1)
            prev_t = 3
            k += 1
            continue
        prev_t = t
        k += 1
    i = 0
    while i < nc:
        if 1 if (1 if _ui(_M, nn_seen + i * 4)[0] and _ui(_M, cok + i * 4)[0] else 0) and (0 if is_esc_name(_ui(_M, nm + i * 4)[0]) else 1) else 0:
            if n_nn_loc >= nn_loc_cap:
                nn_loc_cap = nn_loc_cap * 2
                nn_loc_name = grow_i32(nn_loc_name, n_nn_loc, nn_loc_cap)
            _pi(_M, nn_loc_name + ((n_nn_loc := n_nn_loc + 1) - 1) * 4, _ui(_M, nm + i * 4)[0])
        if 1 if (1 if (1 if _ui(_M, ssa_seen + i * 4)[0] and (0 if _ui(_M, bad + i * 4)[0] else 1) else 0) and _ui(_M, wcnt + i * 4)[0] == 1 else 0) and (1 if _ui(_M, fpos + i * 4)[0] < 0 or _ui(_M, fpos + i * 4)[0] > _ui(_M, wpos + i * 4)[0] else 0) else 0:
            if n_ssa_loc >= ssa_loc_cap:
                ssa_loc_cap = ssa_loc_cap * 2
                ssa_loc_name = grow_i32(ssa_loc_name, n_ssa_loc, ssa_loc_cap)
            _pi(_M, ssa_loc_name + ((n_ssa_loc := n_ssa_loc + 1) - 1) * 4, _ui(_M, nm + i * 4)[0])
        i += 1
    i = 0
    while i < nc:
        _pi(_M, hhead + (id_bucket(_ui(_M, nm + i * 4)[0]) & 255) * 4, -1)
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
    i = _ui(_M, fn_hhead + id_bucket(name_off) * 4)[0]
    r = -1
    while i >= 0:
        if _ui(_M, fn_name + i * 4)[0] == name_off:
            r = i
        i = _ui(_M, fn_hnext + i * 4)[0]
    return r

def reg_fn(name_off, ret_kind, ret_bt, def_kind, is_stat, dline):
    global fn_hnext, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, n_fn, fn_cap, err_count, fn_out_s, fn_out_e, fn_live
    i = find_fn(name_off)
    if i >= 0:
        _pi(_M, fn_ret + i * 4, ret_kind)
        _pi(_M, fn_ret_bt + i * 4, ret_bt)
        if def_kind == 1:
            if _ui(_M, fn_def + i * 4)[0] == 1:
                err_str(cur_file)
                _fprintf(stderr, ":%d: error: redefinition of '", dline)
                err_str(name_off)
                _fprintf(stderr, "'\n")
                err_str(_ui(_M, fn_file + i * 4)[0])
                _fprintf(stderr, ":%d: note: previous definition is here\n", _ui(_M, fn_line + i * 4)[0])
                err_count += 1
            else:
                _pi(_M, fn_def + i * 4, 1)
                _pi(_M, fn_file + i * 4, cur_file)
                _pi(_M, fn_line + i * 4, dline)
                _pi(_M, fn_stat + i * 4, is_stat)
        elif 1 if def_kind == 2 and _ui(_M, fn_def + i * 4)[0] == 0 else 0:
            _pi(_M, fn_def + i * 4, 2)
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
                _pi(_M, fn_out_s + ci * 4, -1)
                _pi(_M, fn_out_e + ci * 4, -1)
                _pi(_M, fn_live + ci * 4, 0)
                ci += 1
    _pi(_M, fn_name + n_fn * 4, name_off)
    fh = id_bucket(name_off)
    _pi(_M, fn_hnext + n_fn * 4, _ui(_M, fn_hhead + fh * 4)[0])
    _pi(_M, fn_hhead + fh * 4, n_fn)
    _pi(_M, fn_ret + n_fn * 4, ret_kind)
    _pi(_M, fn_ret_bt + n_fn * 4, ret_bt)
    _pi(_M, fn_def + n_fn * 4, def_kind)
    _pi(_M, fn_file + n_fn * 4, cur_file)
    _pi(_M, fn_line + n_fn * 4, dline)
    _pi(_M, fn_stat + n_fn * 4, is_stat)
    _pi(_M, fn_called + n_fn * 4, 0)
    _pi(_M, fn_cfile + n_fn * 4, cur_file)
    _pi(_M, fn_cline + n_fn * 4, dline)
    _pi(_M, fn_is_inl + n_fn * 4, 0)
    _pi(_M, fn_inl_pos + n_fn * 4, 0)
    _pi(_M, fn_inl_end + n_fn * 4, 0)
    _pi(_M, fn_inl_np + n_fn * 4, 0)
    _pi(_M, fn_inl_pbase + n_fn * 4, 0)
    _pi(_M, fn_inl_busy + n_fn * 4, 0)
    _pi(_M, fn_has_rng + n_fn * 4, 0)
    _pi(_M, fn_rlo + n_fn * 4, 0)
    _pi(_M, fn_rhi + n_fn * 4, 0)
    _pi(_M, fn_is_empty + n_fn * 4, 0)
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _ui(_M, pool + name_off * 4)[0] == 95 and _ui(_M, pool + (name_off + 1) * 4)[0] == 95 else 0) and _ui(_M, pool + (name_off + 2) * 4)[0] == 102 else 0) and _ui(_M, pool + (name_off + 3) * 4)[0] == 111 else 0) and _ui(_M, pool + (name_off + 4) * 4)[0] == 112 else 0) and _ui(_M, pool + (name_off + 5) * 4)[0] == 101 else 0) and _ui(_M, pool + (name_off + 6) * 4)[0] == 110 else 0) and _ui(_M, pool + (name_off + 7) * 4)[0] == 95 else 0) and _ui(_M, pool + (name_off + 8) * 4)[0] == 114 else 0) and _ui(_M, pool + (name_off + 9) * 4)[0] == 0 else 0:
        return 7
    i = find_fn(name_off)
    if i >= 0:
        return _ui(_M, fn_ret + i * 4)[0]
    return 0

def get_fn_ret_bt(name_off):
    i = find_fn(name_off)
    if i >= 0:
        return _ui(_M, fn_ret_bt + i * 4)[0]
    return 1

def is_sym_ptr(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ui(_M, loc_ptr + idx * 4)[0]
    idx = find_glb(name_off)
    if idx >= 0:
        return _ui(_M, glb_ptr + idx * 4)[0]
    idx = find_ext(name_off)
    if idx >= 0:
        return _ui(_M, ext_ptr + idx * 4)[0]
    return 0

def is_sym_parr(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ui(_M, loc_parr + idx * 4)[0]
    idx = find_glb(name_off)
    if idx >= 0:
        return _ui(_M, glb_parr + idx * 4)[0]
    return 0

def get_sym_dim(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ui(_M, loc_dim + idx * 4)[0]
    idx = find_glb(name_off)
    if idx >= 0:
        return _ui(_M, glb_dim + idx * 4)[0]
    return 0

def get_sym_pta(name_off):
    idx = 0
    if inl_sp == 0:
        idx = find_loc(name_off)
        if idx >= 0:
            return _ui(_M, loc_pta + idx * 4)[0]
    idx = find_glb(name_off)
    if idx >= 0:
        return _ui(_M, glb_pta + idx * 4)[0]
    return 0

def math_fn_ret(name_off):
    c = _ui(_M, pool + name_off * 4)[0]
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _ui(_M, pool + name_off * 4)[0] == 95 and _ui(_M, pool + (name_off + 1) * 4)[0] == 95 else 0) and _ui(_M, pool + (name_off + 2) * 4)[0] == 102 else 0) and _ui(_M, pool + (name_off + 3) * 4)[0] == 111 else 0) and _ui(_M, pool + (name_off + 4) * 4)[0] == 112 else 0) and _ui(_M, pool + (name_off + 5) * 4)[0] == 101 else 0) and _ui(_M, pool + (name_off + 6) * 4)[0] == 110 else 0) and _ui(_M, pool + (name_off + 7) * 4)[0] == 95 else 0) and _ui(_M, pool + (name_off + 8) * 4)[0] == 114 else 0) and _ui(_M, pool + (name_off + 9) * 4)[0] == 0 else 0:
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
            if 1 if bdim > 0 and (1 if bpta != 0 or _ui(_M, dim_next + bdim * 4)[0] > 0 else 0) else 0:
                step = ptr_elem_bytes(base_p, bdim, bpta)
                nxt = epos
                e_addr_add(base, base_prec, sub, ix_prec, step)
                eend()
                _L1_cur = nxt
                ip = base_p
                idim = bdim if bpta else _ui(_M, dim_next + bdim * 4)[0]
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
            if 1 if _L39_bdim > 0 and (1 if _L40_bpta != 0 or _ui(_M, dim_next + _L39_bdim * 4)[0] > 0 else 0) else 0:
                _L43_step = ptr_elem_bytes(_L37_base_p, _L39_bdim, _L40_bpta)
                _L44_nxt = epos
                e_addr_add(_L36_base, _L38_base_prec, _L41_sub, _L42_ix_prec, _L43_step)
                eend()
                _L18_cur = _L44_nxt
                _L19_ip = _L37_base_p
                _L20_idim = _L39_bdim if _L40_bpta else _ui(_M, dim_next + _L39_bdim * 4)[0]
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
        if 1 if (1 if tok == 40 and inc_stdint else 0) and (1 if _ui(_M, pool + name * 4)[0] == 73 or _ui(_M, pool + name * 4)[0] == 85 else 0) else 0:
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
                        if 1 if (1 if inl_sp == 0 and ft_pos < n_ft else 0) and (1 if _ui(_M, ft_tok + ft_pos * 4)[0] == 44 or _ui(_M, ft_tok + ft_pos * 4)[0] == 41 else 0) else 0:
                            ps = epos
                            e_py_str_body()
                            eend()
                            _pi(_M, ca_e + (abase + nargs) * 4, ps)
                            _pi(_M, ca_prec + (abase + nargs) * 4, 100)
                            _pi(_M, ca_bt + (abase + nargs) * 4, 2)
                            _pi(_M, ca_ptr + (abase + nargs) * 4, 2)
                            _pi(_M, ca_c + (abase + nargs) * 4, 0)
                            _pi(_M, ca_cv + (abase + nargs) * 4, 0)
                            _pi(_M, ca_hr + (abase + nargs) * 4, 0)
                            _pi(_M, ca_rlo + (abase + nargs) * 4, 0)
                            _pi(_M, ca_rhi + (abase + nargs) * 4, 0)
                            _pi(_M, ca_nn + (abase + nargs) * 4, 0)
                            _pi(_M, ca_var + (abase + nargs) * 4, 0)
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
                    _pi(_M, ca_e + (abase + nargs) * 4, ae_arg)
                    _pi(_M, ca_prec + (abase + nargs) * 4, expr_prec)
                    _pi(_M, ca_bt + (abase + nargs) * 4, expr_bt)
                    _pi(_M, ca_ptr + (abase + nargs) * 4, expr_is_ptr)
                    _pi(_M, ca_c + (abase + nargs) * 4, expr_is_const)
                    _pi(_M, ca_cv + (abase + nargs) * 4, expr_cval)
                    _pi(_M, ca_hr + (abase + nargs) * 4, expr_has_rng)
                    _pi(_M, ca_rlo + (abase + nargs) * 4, expr_lo)
                    _pi(_M, ca_rhi + (abase + nargs) * 4, expr_hi)
                    _pi(_M, ca_nn + (abase + nargs) * 4, expr_nonneg)
                    _pi(_M, ca_var + (abase + nargs) * 4, expr_is_var)
                    nargs += 1
                    if tok == 44:
                        next_tok()
                        continue
                    break
            expect(41)
            if 1 if (0 if in_sizeof else 1) and (0 if is_bitwidth(name) else 1) else 0:
                fidx = find_fn(name)
                if 1 if fidx >= 0 and (0 if _ui(_M, fn_called + fidx * 4)[0] else 1) else 0:
                    _pi(_M, fn_called + fidx * 4, 1)
                    _pi(_M, fn_cfile + fidx * 4, cur_file)
                    _pi(_M, fn_cline + fidx * 4, call_line)
                if 1 if (1 if opt_compact and fidx >= 0 else 0) and cur_fn_idx >= 0 else 0:
                    if n_cg >= cg_cap:
                        cg_cap = cg_cap * 2
                        cg_from = grow_i32(cg_from, n_cg, cg_cap)
                        cg_to = grow_i32(cg_to, n_cg, cg_cap)
                    _pi(_M, cg_from + n_cg * 4, cur_fn_idx)
                    _pi(_M, cg_to + n_cg * 4, fidx)
                    n_cg += 1
                if 1 if opt_pedantic and eu_has(eu_calls, prev_calls, name) else 0:
                    warn_loc()
                    _fprintf(stderr, "unsequenced side effects: '")
                    err_str(name)
                    _fprintf(stderr, "' called twice; evaluation order is unspecified in C\n")
                if n_eu_calls < 120:
                    _pi(_M, eu_calls + ((n_eu_calls := n_eu_calls + 1) - 1) * 4, name)
            if 1 if is_bitwidth(name) and nargs == 1 else 0:
                _L51_s = epos
                ech(40)
                ecopy_p(_ui(_M, ca_e + (abase + 0) * 4)[0], _ui(_M, ca_prec + (abase + 0) * 4)[0], 8)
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
            if 1 if (1 if (1 if (1 if (1 if (1 if (0 if opt_no_inline else 1) and (0 if in_sizeof else 1) else 0) and inl_fi >= 0 else 0) and _ui(_M, fn_is_inl + inl_fi * 4)[0] else 0) and (0 if _ui(_M, fn_inl_busy + inl_fi * 4)[0] else 1) else 0) and nargs == _ui(_M, fn_inl_np + inl_fi * 4)[0] else 0) and inl_sp < 16 else 0:
                pbase = _ui(_M, fn_inl_pbase + inl_fi * 4)[0]
                ipos = _ui(_M, fn_inl_pos + inl_fi * 4)[0]
                iend = _ui(_M, fn_inl_end + inl_fi * 4)[0]
                sbase = sub_len
                bind_names = _malloc(32 * 4)
                bind_exprs = _malloc(32 * 4)
                nbind = 0
                k = 0
                while k < nargs:
                    pn = _ui(_M, inl_pname + (pbase + k) * 4)[0]
                    pp = _ui(_M, inl_pptr + (pbase + k) * 4)[0]
                    pb = _ui(_M, inl_pbt + (pbase + k) * 4)[0]
                    pdim_k = _ui(_M, inl_pdim + (pbase + k) * 4)[0]
                    ppta_k = _ui(_M, inl_ppta + (pbase + k) * 4)[0]
                    uses = 0
                    ti = ipos
                    while ti < iend:
                        if 1 if _ui(_M, inl_tok + ti * 4)[0] == 3 and pool_eq(_ui(_M, inl_id + ti * 4)[0], pn) else 0:
                            uses += 1
                        ti += 1
                    need_pconv = 1 if (1 if (1 if (1 if (1 if pp == 0 and pb != 1 else 0) and pb != 7 else 0) and needs_conv(_ui(_M, ca_bt + (abase + k) * 4)[0], pb) else 0) and (0 if (1 if _ui(_M, ca_hr + (abase + k) * 4)[0] and rng_fits_bt(_ui(_M, ca_rlo + (abase + k) * 4)[0], _ui(_M, ca_rhi + (abase + k) * 4)[0], pb) else 0) else 1) else 0) else 0
                    ae = _ui(_M, ca_e + (abase + k) * 4)[0]
                    _L52_aprec = _ui(_M, ca_prec + (abase + k) * 4)[0]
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
                        bt_t = _ui(_M, inl_tok + ti * 4)[0]
                        if 1 if (1 if bt_t == 63 or bt_t == 24 else 0) or bt_t == 25 else 0:
                            body_br = 1
                        if 1 if (1 if (1 if (1 if (1 if bt_t == 61 or bt_t == 40 else 0) or bt_t == 28 else 0) or bt_t == 29 else 0) or (1 if bt_t >= 30 and bt_t <= 35 else 0) else 0) or (1 if bt_t >= 141 and bt_t <= 143 else 0) else 0:
                            body_impure = 1
                        ti += 1
                    can_direct = 0
                    if 1 if (1 if _ui(_M, ca_c + (abase + k) * 4)[0] and (0 if need_pconv else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if _ui(_M, ca_var + (abase + k) * 4)[0] and (0 if need_pconv else 1) else 0) and (0 if body_impure else 1) else 0) and uses >= 1 else 0:
                        can_direct = 1
                    elif 1 if (1 if (1 if (0 if need_pconv else 1) and uses == 1 else 0) and nargs == 1 else 0) and (1 if _ui(_M, ca_var + (abase + k) * 4)[0] or (0 if body_br else 1) else 0) else 0:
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
                    _pi(_M, sub_name + sub_len * 4, pn)
                    _pi(_M, sub_first + sub_len * 4, -1)
                    if can_direct:
                        _pi(_M, sub_ebuf + sub_len * 4, ae)
                        _pi(_M, sub_prec + sub_len * 4, _L52_aprec)
                        _pi(_M, sub_c + sub_len * 4, _ui(_M, ca_c + (abase + k) * 4)[0])
                        _pi(_M, sub_cv + sub_len * 4, _ui(_M, ca_cv + (abase + k) * 4)[0])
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
                        _pi(_M, sub_first + sub_len * 4, fe)
                        _pi(_M, sub_ebuf + sub_len * 4, tname)
                        _pi(_M, sub_prec + sub_len * 4, 100)
                        _pi(_M, sub_c + sub_len * 4, 0)
                        _pi(_M, sub_cv + sub_len * 4, 0)
                    else:
                        _L53_tname = epos
                        e_s4(95, 105, 97, 0)
                        e_int(((inl_uid := inl_uid + 1) - 1))
                        eend()
                        _pi(_M, bind_names + nbind * 4, _L53_tname)
                        _pi(_M, bind_exprs + nbind * 4, ae)
                        nbind += 1
                        _pi(_M, sub_ebuf + sub_len * 4, _L53_tname)
                        _pi(_M, sub_prec + sub_len * 4, 100)
                        _pi(_M, sub_c + sub_len * 4, 0)
                        _pi(_M, sub_cv + sub_len * 4, 0)
                    _pi(_M, sub_bt + sub_len * 4, 1 if pp else pb)
                    _pi(_M, sub_ptr + sub_len * 4, pp)
                    _pi(_M, sub_dim + sub_len * 4, pdim_k)
                    _pi(_M, sub_pta + sub_len * 4, ppta_k)
                    _pi(_M, sub_nn + sub_len * 4, 1 if (1 if pp == 0 and (1 if bt_is_uns(pb) or (1 if (0 if need_pconv else 1) and _ui(_M, ca_nn + (abase + k) * 4)[0] else 0) else 0) else 0) else 0)
                    if 1 if (1 if pp == 0 and (0 if need_pconv else 1) else 0) and _ui(_M, ca_hr + (abase + k) * 4)[0] else 0:
                        _pi(_M, sub_hr + sub_len * 4, 1)
                        _pi(_M, sub_rlo + sub_len * 4, _ui(_M, ca_rlo + (abase + k) * 4)[0])
                        _pi(_M, sub_rhi + sub_len * 4, _ui(_M, ca_rhi + (abase + k) * 4)[0])
                    elif 1 if pp == 0 and bt_has_safe_rng(pb) else 0:
                        _pi(_M, sub_hr + sub_len * 4, 1)
                        _pi(_M, sub_rlo + sub_len * 4, bt_rng_lo(pb))
                        _pi(_M, sub_rhi + sub_len * 4, bt_rng_hi(pb))
                    else:
                        _pi(_M, sub_hr + sub_len * 4, 0)
                        _pi(_M, sub_rlo + sub_len * 4, 0)
                        _pi(_M, sub_rhi + sub_len * 4, 0)
                    sub_len += 1
                    k += 1
                sv_tok = tok
                sv_num = tok_num
                sv_id = tok_id
                sv_uns = tok_is_uns
                sv_nstr = tok_num_str
                _L54_sv_line = src_line
                _pi(_M, fn_inl_busy + inl_fi * 4, 1)
                _pi(_M, inl_pos_st + inl_sp * 4, ipos)
                _pi(_M, inl_end_st + inl_sp * 4, iend)
                _pi(_M, inl_sbase_st + inl_sp * 4, sbase)
                _pi(_M, inl_np_st + inl_sp * 4, nargs)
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
                _pi(_M, fn_inl_busy + inl_fi * 4, 0)
                sub_len = sbase
                tok = sv_tok
                tok_num = sv_num
                tok_id = sv_id
                tok_is_uns = sv_uns
                tok_num_str = sv_nstr
                src_line = _L54_sv_line
                rptr = _ui(_M, fn_ret + inl_fi * 4)[0]
                rbt = 1 if rptr else _ui(_M, fn_ret_bt + inl_fi * 4)[0]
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
                        ecopy(_ui(_M, bind_names + bi * 4)[0])
                        e_s4(32, 58, 61, 32)
                        ecopy(_ui(_M, bind_exprs + bi * 4)[0])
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
                    ecopy(_ui(_M, ca_e + abase * 4)[0])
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
                elif 1 if (1 if inl_sp > 0 and find_loc(name) >= 0 else 0) and _ui(_M, loc_py + find_loc(name) * 4)[0] < 0 else 0:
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
                    if 1 if mret != 0 and _ui(_M, ca_bt + (abase + i) * 4)[0] != 9 else 0:
                        e_s6(95, 102, 108, 111, 97, 116)
                        e_s4(95, 116, 40, 0)
                        ecopy(_ui(_M, ca_e + (abase + i) * 4)[0])
                        ech(41)
                    else:
                        ecopy(_ui(_M, ca_e + (abase + i) * 4)[0])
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
            if 1 if (1 if (0 if expr_is_ptr else 1) and rfi >= 0 else 0) and _ui(_M, fn_has_rng + rfi * 4)[0] else 0:
                expr_has_rng = 1
                expr_lo = _ui(_M, fn_rlo + rfi * 4)[0]
                expr_hi = _ui(_M, fn_rhi + rfi * 4)[0]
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
                if 1 if _L78_bdim > 0 and (1 if _L79_bpta != 0 or _ui(_M, dim_next + _L78_bdim * 4)[0] > 0 else 0) else 0:
                    _L82_step = ptr_elem_bytes(_L76_base_p, _L78_bdim, _L79_bpta)
                    _L83_nxt = epos
                    e_addr_add(_L75_base, _L77_base_prec, _L80_sub, _L81_ix_prec, _L82_step)
                    eend()
                    _L57_cur = _L83_nxt
                    _L58_ip = _L76_base_p
                    _L59_idim = _L78_bdim if _L79_bpta else _ui(_M, dim_next + _L78_bdim * 4)[0]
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
                sb = _ui(_M, inl_sbase_st + (inl_sp - 1) * 4)[0]
                snp = _ui(_M, inl_np_st + (inl_sp - 1) * 4)[0]
                si = 0
                while si < snp:
                    if _ui(_M, sub_name + (sb + si) * 4)[0] == name:
                        sk = sb + si
                        apk = _ui(_M, sub_ptr + sk * 4)[0]
                        adim = _ui(_M, sub_dim + sk * 4)[0]
                        apta = _ui(_M, sub_pta + sk * 4)[0]
                        cur_prec = _ui(_M, sub_prec + sk * 4)[0]
                        if _ui(_M, sub_first + sk * 4)[0] >= 0:
                            _L89_cur = _ui(_M, sub_first + sk * 4)[0]
                            _pi(_M, sub_first + sk * 4, -1)
                        else:
                            _L89_cur = _ui(_M, sub_ebuf + sk * 4)[0]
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
                if 1 if adim > 0 and (1 if apta != 0 or _ui(_M, dim_next + adim * 4)[0] > 0 else 0) else 0:
                    _L99_step = ptr_elem_bytes(apk, adim, apta)
                    _L100_nxt = epos
                    e_addr_add(_L95_base, _L96_base_prec, _L97_sub, _L98_ix_prec, _L99_step)
                    eend()
                    _L89_cur = _L100_nxt
                    cur_prec = 10
                    cur_var = 0
                    cur_aligned = base_al
                    adim = adim if apta else _ui(_M, dim_next + adim * 4)[0]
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
            _L105_sb = _ui(_M, inl_sbase_st + (inl_sp - 1) * 4)[0]
            _L106_snp = _ui(_M, inl_np_st + (inl_sp - 1) * 4)[0]
            _L107_si = 0
            while _L107_si < _L106_snp:
                if _ui(_M, sub_name + (_L105_sb + _L107_si) * 4)[0] == name:
                    _L108_k = _L105_sb + _L107_si
                    expr_is_ptr = _ui(_M, sub_ptr + _L108_k * 4)[0]
                    expr_dim = _ui(_M, sub_dim + _L108_k * 4)[0]
                    expr_pta = _ui(_M, sub_pta + _L108_k * 4)[0]
                    expr_bt = _ui(_M, sub_bt + _L108_k * 4)[0]
                    expr_sz = 8 if expr_is_ptr else bt_size(expr_bt)
                    expr_prec = _ui(_M, sub_prec + _L108_k * 4)[0]
                    expr_nonneg = _ui(_M, sub_nn + _L108_k * 4)[0]
                    expr_is_const = _ui(_M, sub_c + _L108_k * 4)[0]
                    expr_cval = _ui(_M, sub_cv + _L108_k * 4)[0]
                    expr_has_rng = _ui(_M, sub_hr + _L108_k * 4)[0]
                    expr_lo = _ui(_M, sub_rlo + _L108_k * 4)[0]
                    expr_hi = _ui(_M, sub_rhi + _L108_k * 4)[0]
                    expr_dirty = 0
                    expr_dmul = 0
                    expr_is_var = 0
                    if _ui(_M, sub_first + _L108_k * 4)[0] >= 0:
                        _L109_fe = _ui(_M, sub_first + _L108_k * 4)[0]
                        _pi(_M, sub_first + _L108_k * 4, -1)
                        return _L109_fe
                    return _ui(_M, sub_ebuf + _L108_k * 4)[0]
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
        if 1 if (1 if spk == 0 and v_v_li >= 0 else 0) and _ui(_M, loc_has_rng + v_v_li * 4)[0] else 0:
            expr_has_rng = 1
            expr_lo = _ui(_M, loc_rlo + v_v_li * 4)[0]
            expr_hi = _ui(_M, loc_rhi + v_v_li * 4)[0]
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
                            if 1 if adim > 0 and (1 if apta != 0 or _ui(_M, dim_next + adim * 4)[0] > 0 else 0) else 0:
                                step = ptr_elem_bytes(apk, adim, apta)
                                nxt = epos
                                e_addr_add(_L6_cur, cur_prec, idx, idx_prec, step)
                                eend()
                                _L6_cur = nxt
                                cur_prec = 10
                                adim = adim if apta else _ui(_M, dim_next + adim * 4)[0]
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
                                    adim = _ui(_M, dim_next + adim * 4)[0]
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
                    if 1 if (1 if g_i >= 0 and _ui(_M, glb_arr + g_i * 4)[0] == 0 else 0) and (0 if _ui(_M, glb_esc + g_i * 4)[0] else 1) else 0:
                        err_loc()
                        _fprintf(stderr, "address of global scalar '")
                        err_str(name)
                        _fprintf(stderr, "' is not supported\n")
                        err_count += 1
                    elif 1 if g_i < 0 and find_ext(name) >= 0 else 0:
                        e_i = find_ext(name)
                        if _ui(_M, ext_ptr + e_i * 4)[0] == 0:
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
            if 1 if _L35_adim > 0 and (1 if _L36_apta != 0 or _ui(_M, dim_next + _L35_adim * 4)[0] > 0 else 0) else 0:
                ndim = _L35_adim if _L36_apta else _ui(_M, dim_next + _L35_adim * 4)[0]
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
                        if 1 if _L46_adim > 0 and (1 if _L47_apta != 0 or _ui(_M, dim_next + _L46_adim * 4)[0] > 0 else 0) else 0:
                            _L53_step = ptr_elem_bytes(_L45_apk, _L46_adim, _L47_apta)
                            _L54_nxt = epos
                            e_addr_add(_L48_cur, _L49_cur_prec, _L51_idx, _L52_idx_prec, _L53_step)
                            eend()
                            _L48_cur = _L54_nxt
                            _L49_cur_prec = 10
                            _L46_adim = _L46_adim if _L47_apta else _ui(_M, dim_next + _L46_adim * 4)[0]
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
                ldim = _ui(_M, dim_next + ldim * 4)[0]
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
                ldim = _ui(_M, dim_next + rdim * 4)[0]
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
                        if 1 if bdim > 0 and (1 if bpta != 0 or _ui(_M, dim_next + bdim * 4)[0] > 0 else 0) else 0:
                            _L22_step = ptr_elem_bytes(_L20_bpk, bdim, bpta)
                            nxt = epos
                            e_addr_add(cur, cur_prec, idx, idx_prec, _L22_step)
                            eend()
                            cur = nxt
                            cur_prec = 10
                            bdim = bdim if bpta else _ui(_M, dim_next + bdim * 4)[0]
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
                _pi(_M, eu_mod + ((n_eu_mod := n_eu_mod + 1) - 1) * 4, name)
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
                        if 1 if adim > 0 and (1 if apta != 0 or _ui(_M, dim_next + adim * 4)[0] > 0 else 0) else 0:
                            _L70_step = ptr_elem_bytes(apk, adim, apta)
                            _L71_nxt = epos
                            e_addr_add(base_e, base_prec, _L64_idx, _L68_idx_prec, _L70_step)
                            eend()
                            base_e = _L71_nxt
                            base_prec = 10
                            base_var = 0
                            adim = adim if apta else _ui(_M, dim_next + adim * 4)[0]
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
    _pi(_M, ce + ((n := n + 1) - 1) * 4, a)
    while tok == 44:
        next_tok()
        eu_reset()
        b = parse_assign()
        b = e_mat_cur(b)
        if n >= cap:
            cap = cap * 2
            ce = grow_i32(ce, n, cap)
        _pi(_M, ce + ((n := n + 1) - 1) * 4, b)
    s = epos
    ech(40)
    i = 0
    while i < n:
        if i > 0:
            ech(44)
            ech(32)
        ecopy(_ui(_M, ce + i * 4)[0])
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
                if _ui(_M, ft_tok + p * 4)[0] == 91:
                    depth += 1
                elif _ui(_M, ft_tok + p * 4)[0] == 93:
                    depth -= 1
                p += 1
            if 1 if p < n_ft and _ui(_M, ft_tok + p * 4)[0] == 61 else 0:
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
                if 1 if (1 if efi >= 0 and _ui(_M, fn_def + efi * 4)[0] == 1 else 0) and _ui(_M, fn_is_empty + efi * 4)[0] else 0:
                    is_emp_call = 1
            if is_emp_call:
                p_scan = ft_pos
                pd = 1
                while 1 if p_scan < n_ft and pd > 0 else 0:
                    if _ui(_M, ft_tok + p_scan * 4)[0] == 40:
                        pd += 1
                    elif _ui(_M, ft_tok + p_scan * 4)[0] == 41:
                        pd -= 1
                    p_scan += 1
                if 1 if p_scan < n_ft and (1 if (1 if _ui(_M, ft_tok + p_scan * 4)[0] == 59 or _ui(_M, ft_tok + p_scan * 4)[0] == 41 else 0) or _ui(_M, ft_tok + p_scan * 4)[0] == 44 else 0) else 0:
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
                                qt = _ui(_M, ft_tok + qi * 4)[0]
                                if 1 if (1 if (1 if (1 if qt == 61 or qt == 28 else 0) or qt == 29 else 0) or (1 if qt >= 30 and qt <= 36 else 0) else 0) or (1 if qt >= 141 and qt <= 143 else 0) else 0:
                                    has_se = 1
                                    break
                                if 1 if (1 if qt == 3 and qi + 1 < a_end else 0) and _ui(_M, ft_tok + (qi + 1) * 4)[0] == 40 else 0:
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
                            _pi(_M, loc_has_rng + s_li * 4, 1)
                            _pi(_M, loc_rlo + s_li * 4, _L18_rlo if _L18_rlo < 0 else 0)
                            _pi(_M, loc_rhi + s_li * 4, _L19_rhi if _L19_rhi > 0 else 0)
                        elif bt_has_safe_rng(lbt):
                            _pi(_M, loc_has_rng + s_li * 4, 1)
                            _pi(_M, loc_rlo + s_li * 4, bt_rng_lo(lbt))
                            _pi(_M, loc_rhi + s_li * 4, bt_rng_hi(lbt))
                        else:
                            _pi(_M, loc_has_rng + s_li * 4, 0)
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
                    if _ui(_M, ft_tok + _L40_p * 4)[0] == 91:
                        _L41_depth += 1
                    elif _ui(_M, ft_tok + _L40_p * 4)[0] == 93:
                        _L41_depth -= 1
                    _L40_p += 1
                n_br += 1
                if 1 if _L40_p < n_ft and _ui(_M, ft_tok + _L40_p * 4)[0] == 91 else 0:
                    _L40_p += 1
                    continue
                break
            if 1 if _L40_p < n_ft and _ui(_M, ft_tok + _L40_p * 4)[0] == 61 else 0:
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
                        if 1 if adim > 0 and (1 if apta != 0 or _ui(_M, dim_next + adim * 4)[0] > 0 else 0) else 0:
                            _L43_step = ptr_elem_bytes(apk, adim, apta)
                            nxt = epos
                            e_addr_add(cur, cur_prec, idx, idx_prec, _L43_step)
                            eend()
                            cur = nxt
                            cur_prec = 10
                            cur_var = 0
                            adim = adim if apta else _ui(_M, dim_next + adim * 4)[0]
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
        stride = stride * _ui(_M, dims + di * 4)[0]
        di += 1
    cur_len = _ui(_M, dims + lvl * 4)[0]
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
        elif 1 if (1 if (1 if (1 if tok == 2 and parr_pk == 0 else 0) and lvl + 1 < ndims else 0) and _ui(_M, dims + (ndims - 1) * 4)[0] > 0 else 0) and bt_bits(bt) == 8 else 0:
            row_n = _ui(_M, dims + (ndims - 1) * 4)[0]
            si = 0
            while 1 if si < str_len and si < row_n else 0:
                cv = _ui(_M, str_buf + si * 4)[0] & 255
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
                _pi(_M, td_dim + (n_td - 1) * 4, dim_build(dims, 0, ndims))
                _pi(_M, td_pta + (n_td - 1) * 4, is_pta)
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
            _pi(_M, loc_parr + (n_loc - 1) * 4, 0)
            _pi(_M, loc_dim + (n_loc - 1) * 4, sym_dim)
            _pi(_M, loc_pta + (n_loc - 1) * 4, sym_pta)
            emitted_any = 1
            elem_sz = 8 if elem_is_ptr else bt_size(bt)
            wr_ch = 113 if elem_is_ptr else bt_rw_ch(0, bt)
            if is_stat:
                py_off = make_static_ident(name)
                _pi(_M, loc_py + (n_loc - 1) * 4, py_off)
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
                                _pi(_M, loc_arr + (n_loc - 1) * 4, arr_n)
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
                                cv = _ui(_M, str_buf + si * 4)[0] & 255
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
                                    _pi(_M, loc_dim + (n_loc - 1) * 4, sym_dim)
                                else:
                                    arr_n = iv_len if iv_len > 0 else 1
                                _pi(_M, loc_arr + (n_loc - 1) * 4, arr_n)
                            sl_str(_str(b" = _galloc("))
                            sl_int(arr_n * elem_sz)
                            sl_str(_str(b")\n"))
                            _L1_si = 0
                            while 1 if _L1_si < iv_len and _L1_si < arr_n else 0:
                                if _ui(_M, iv_buf + _L1_si * 4)[0] >= 0:
                                    sl_str(_str(b"_w"))
                                    sl_ch(wr_ch)
                                    sl_ch(40)
                                    sl_pool(py_off)
                                    if _L1_si > 0:
                                        sl_str(_str(b" + "))
                                        sl_int(_L1_si * elem_sz)
                                    sl_str(_str(b", "))
                                    sl_ebuf(_ui(_M, iv_buf + _L1_si * 4)[0])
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
                                if _ui(_M, ft_tok + qi * 4)[0] == 3:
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
                            _pi(_M, loc_arr + (n_loc - 1) * 4, arr_n)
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
                            _L4_cv = _ui(_M, str_buf + _L3_si * 4)[0] & 255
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
                                _pi(_M, loc_dim + (n_loc - 1) * 4, sym_dim)
                            else:
                                arr_n = iv_len if iv_len > 0 else 1
                            _pi(_M, loc_arr + (n_loc - 1) * 4, arr_n)
                        o_str(_str(b" = _salloc("))
                        o_int(arr_n * elem_sz)
                        if 0 if opt_no_asan else 1:
                            o_str(_str(b", _stk)"))
                        else:
                            o_ch(41)
                        nl()
                        _L7_si = 0
                        while 1 if _L7_si < iv_len and _L7_si < arr_n else 0:
                            if _ui(_M, iv_buf + _L7_si * 4)[0] >= 0:
                                emit_indent()
                                o_str(_str(b"_w"))
                                o_ch(wr_ch)
                                o_ch(40)
                                print_py_ident(name)
                                if _L7_si > 0:
                                    o_str(_str(b" + "))
                                    o_int(_L7_si * elem_sz)
                                o_str(_str(b", "))
                                print_ebuf(_ui(_M, iv_buf + _L7_si * 4)[0])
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
                            _pi(_M, loc_has_rng + s_li * 4, 1)
                            _pi(_M, loc_rlo + s_li * 4, _L19_ilo)
                            _pi(_M, loc_rhi + s_li * 4, _L20_ihi)
                        elif bt_has_safe_rng(bt):
                            _pi(_M, loc_has_rng + s_li * 4, 1)
                            _pi(_M, loc_rlo + s_li * 4, bt_rng_lo(bt))
                            _pi(_M, loc_rhi + s_li * 4, bt_rng_hi(bt))
                        else:
                            _pi(_M, loc_has_rng + s_li * 4, 0)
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
        t = _ui(_M, ft_tok + p * 4)[0]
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
            if _ui(_M, ft_tok + p * 4)[0] == 123:
                depth += 1
            elif _ui(_M, ft_tok + p * 4)[0] == 125:
                depth -= 1
            p += 1
        return p if depth == 0 else -1
    if 1 if (1 if (1 if (1 if first_tok == 12 or first_tok == 14 else 0) or first_tok == 15 else 0) or first_tok == 19 else 0) or first_tok == 144 else 0:
        return -1
    p = start_p
    pdepth = 0
    while p < n_ft:
        t = _ui(_M, ft_tok + p * 4)[0]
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
        t = _ui(_M, ft_tok + p * 4)[0]
        if t == 38:
            is_u = 0 if (1 if (1 if (1 if prev_t == 3 or prev_t == 1 else 0) or prev_t == 41 else 0) or prev_t == 93 else 0) else 1
            if 1 if (1 if is_u and p + 1 < p_end else 0) and _ui(_M, ft_tok + (p + 1) * 4)[0] == 3 else 0:
                id_s = _ui(_M, ft_id + (p + 1) * 4)[0]
                if 1 if pool_eq(id_s, v1) or (1 if v2 >= 0 and pool_eq(id_s, v2) else 0) else 0:
                    return 1
                prev_t = 3
                p += 2
                continue
            prev_t = 38
            p += 1
            continue
        if t == 3:
            _L1_id_s = _ui(_M, ft_id + p * 4)[0]
            if 1 if pool_eq(_L1_id_s, v1) or (1 if v2 >= 0 and pool_eq(_L1_id_s, v2) else 0) else 0:
                if 1 if prev_t == 28 or prev_t == 29 else 0:
                    return 1
                if p + 1 < p_end:
                    nt = _ui(_M, ft_tok + (p + 1) * 4)[0]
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
        t = _ui(_M, ft_tok + p * 4)[0]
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
            if 1 if p + 1 < p_end and _ui(_M, ft_tok + (p + 1) * 4)[0] == 40 else 0:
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
            if pool_eq(_ui(_M, ft_id + p * 4)[0], vname):
                if 1 if (1 if (1 if depth == 0 and uncond else 0) and p + 1 < p_end else 0) and _ui(_M, ft_tok + (p + 1) * 4)[0] == 61 else 0:
                    r = p + 2
                    rhs_ok = 1
                    while 1 if r < p_end and _ui(_M, ft_tok + r * 4)[0] != 59 else 0:
                        if 1 if _ui(_M, ft_tok + r * 4)[0] == 3 and pool_eq(_ui(_M, ft_id + r * 4)[0], vname) else 0:
                            rhs_ok = 0
                            break
                        if 1 if _ui(_M, ft_tok + r * 4)[0] == 123 or _ui(_M, ft_tok + r * 4)[0] == 125 else 0:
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
            while _ui(_M, ebuf + (cond_off + clen) * 4)[0] != 0:
                clen += 1
        cond_save = _malloc((clen + 1) * 4)
        if has_cond:
            ci = 0
            while ci < clen:
                _pi(_M, cond_save + ci * 4, _ui(_M, ebuf + (cond_off + ci) * 4)[0])
                ci += 1
            _pi(_M, cond_save + clen * 4, 0)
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
                    o_ch(_ui(_M, cond_save + k * 4)[0])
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
                    o_ch(_ui(_M, cond_save + _L3_k * 4)[0])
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
                    o_ch(_ui(_M, cond_save + _L5_k * 4)[0])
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
                _pi(_M, cvals + ((ncvals := ncvals + 1) - 1) * 4, cv)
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
        _pi(_M, sw_st + sw_sp * 4, sid)
        _pi(_M, sw_has_c + sw_sp * 4, has_sw_cont)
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
                        _pi(_M, g_vals + ((g_n := g_n + 1) - 1) * 4, _L12_cv)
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
                            if _ui(_M, g_vals + gi * 4)[0] == _ui(_M, cvals + oi * 4)[0]:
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
                                    if _ui(_M, g_vals + _L14_gi * 4)[0] == _ui(_M, cvals + oi * 4)[0]:
                                        _L13_in_grp = 1
                                        break
                                    _L14_gi += 1
                                if 0 if _L13_in_grp else 1:
                                    o_int(_ui(_M, cvals + oi * 4)[0])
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
                                    if _ui(_M, g_vals + _L16_gi * 4)[0] == _ui(_M, cvals + oi * 4)[0]:
                                        _L15_in_grp = 1
                                        break
                                    _L16_gi += 1
                                if 0 if _L15_in_grp else 1:
                                    if 0 if first_o else 1:
                                        o_str(_str(b", "))
                                    o_int(_ui(_M, cvals + oi * 4)[0])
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
                        o_int(_ui(_M, g_vals + 0 * 4)[0])
                        o_ch(58)
                    else:
                        o_str(_str(b" in ("))
                        _L17_gi = 0
                        while _L17_gi < g_n:
                            if _L17_gi > 0:
                                o_str(_str(b", "))
                            o_int(_ui(_M, g_vals + _L17_gi * 4)[0])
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
                    o_int(_ui(_M, sw_st + (sw_sp - 2) * 4)[0])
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
            o_int(_ui(_M, sw_st + (sw_sp - 1) * 4)[0])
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
            if pool_eq(_ui(_M, glb_name + i * 4)[0], _ui(_M, pnames + j * 4)[0]):
                shadowed = 1
            j += 1
        if 1 if (1 if (0 if shadowed else 1) and _ui(_M, glb_written + i * 4)[0] else 0) and (0 if _ui(_M, glb_esc + i * 4)[0] else 1) else 0:
            if 0 if any else 1:
                emit_indent()
                o_str(_str(b"global "))
                any = 1
            else:
                o_str(_str(b", "))
            print_py_ident(_ui(_M, glb_name + i * 4)[0])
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
                            _pi(_M, pnames + nparams * 4, pid)
                            _pi(_M, pptr + nparams * 4, pp)
                            _pi(_M, pbt_arr + nparams * 4, pbt)
                            _pi(_M, pdim + nparams * 4, d_id)
                            _pi(_M, ppta + nparams * 4, d_pta)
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
                            if _ui(_M, pnames + pi * 4)[0] == knm:
                                _pi(_M, pptr + pi * 4, kpp)
                                _pi(_M, pbt_arr + pi * 4, kbt)
                                _pi(_M, pdim + pi * 4, kd_id)
                                _pi(_M, ppta + pi * 4, kd_pta)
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
                                _pi(_M, glb_name + n_glb * 4, m_name)
                                gh = id_bucket(m_name)
                                _pi(_M, glb_hnext + n_glb * 4, _ui(_M, glb_hhead + gh * 4)[0])
                                _pi(_M, glb_hhead + gh * 4, n_glb)
                                _pi(_M, glb_ptr + n_glb * 4, m_ptr)
                                _pi(_M, glb_bt + n_glb * 4, bt)
                                _pi(_M, glb_arr + n_glb * 4, m_arr)
                                _pi(_M, glb_parr + n_glb * 4, 0)
                                _pi(_M, glb_dim + n_glb * 4, 0)
                                _pi(_M, glb_pta + n_glb * 4, 0)
                                _pi(_M, glb_file + n_glb * 4, cur_file)
                                _pi(_M, glb_line + n_glb * 4, decl_line)
                                _pi(_M, glb_stat + n_glb * 4, is_stat)
                                m_gesc = 1 if (1 if (1 if m_arr == 0 and bt != 7 else 0) and is_gesc_name(m_name) else 0) else 0
                                _pi(_M, glb_esc + n_glb * 4, m_gesc)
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
                    _pi(_M, fn_out_s + this_fi * 4, out_len)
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
                        if _ui(_M, ft_tok + ei * 4)[0] != 59:
                            is_emp = 0
                            break
                        ei += 1
                    _pi(_M, fn_is_empty + this_fi * 4, is_emp)
                    pti = 0
                    while pti < nparams:
                        if find_td(_ui(_M, pnames + pti * 4)[0]) >= 0:
                            add_td(_ui(_M, pnames + pti * 4)[0], -1, 0)
                        pti += 1
                    scan_fn_body()
                    n_td = saved_fn_td
                    scan_fn_nonneg_ssa(pnames, nparams)
                    if 1 if (1 if (1 if (1 if (1 if (1 if is_inl and (0 if fn_has_stack else 1) else 0) and n_ft >= 4 else 0) and _ui(_M, ft_tok + 0 * 4)[0] == 123 else 0) and _ui(_M, ft_tok + 1 * 4)[0] == 16 else 0) and _ui(_M, ft_tok + (n_ft - 2) * 4)[0] == 59 else 0) and _ui(_M, ft_tok + (n_ft - 1) * 4)[0] == 125 else 0:
                        ok_inl = 1
                        gi = 0
                        while gi < n_glb:
                            if _ui(_M, glb_written + gi * 4)[0]:
                                ok_inl = 0
                                break
                            gi += 1
                        ti = 2
                        while 1 if ok_inl and ti < n_ft - 2 else 0:
                            if 1 if (1 if _ui(_M, ft_tok + ti * 4)[0] == 59 or _ui(_M, ft_tok + ti * 4)[0] == 2 else 0) or _ui(_M, ft_tok + ti * 4)[0] == 136 else 0:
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
                                _pi(_M, inl_tok + inl_len * 4, _ui(_M, ft_tok + ti * 4)[0])
                                _pi(_M, inl_num + inl_len * 4, _ui(_M, ft_num + ti * 4)[0])
                                _pi(_M, inl_id + inl_len * 4, _ui(_M, ft_id + ti * 4)[0])
                                _pi(_M, inl_uns + inl_len * 4, _ui(_M, ft_uns + ti * 4)[0])
                                _pi(_M, inl_nstr + inl_len * 4, _ui(_M, ft_nstr + ti * 4)[0])
                                _pi(_M, inl_line + inl_len * 4, _ui(_M, ft_line + ti * 4)[0])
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
                                _pi(_M, inl_pname + inl_plen * 4, _ui(_M, pnames + _L2_pi * 4)[0])
                                _pi(_M, inl_pptr + inl_plen * 4, _ui(_M, pptr + _L2_pi * 4)[0])
                                _pi(_M, inl_pbt + inl_plen * 4, _ui(_M, pbt_arr + _L2_pi * 4)[0])
                                _pi(_M, inl_pdim + inl_plen * 4, _ui(_M, pdim + _L2_pi * 4)[0])
                                _pi(_M, inl_ppta + inl_plen * 4, _ui(_M, ppta + _L2_pi * 4)[0])
                                inl_plen += 1
                                _L2_pi += 1
                            _pi(_M, fn_is_inl + this_fi * 4, 1)
                            _pi(_M, fn_inl_pos + this_fi * 4, ip_start)
                            _pi(_M, fn_inl_end + this_fi * 4, inl_len - 1)
                            _pi(_M, fn_inl_np + this_fi * 4, nparams)
                            _pi(_M, fn_inl_pbase + this_fi * 4, pb_start)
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
                    print_py_ident(_ui(_M, pnames + i * 4)[0])
                    pesc = 1 if is_esc_name(_ui(_M, pnames + i * 4)[0]) else 0
                    add_loc_ex(_ui(_M, pnames + i * 4)[0], _ui(_M, pptr + i * 4)[0], _ui(_M, pbt_arr + i * 4)[0], 0, pesc, 1)
                    _pi(_M, loc_dim + (n_loc - 1) * 4, _ui(_M, pdim + i * 4)[0])
                    _pi(_M, loc_pta + (n_loc - 1) * 4, _ui(_M, ppta + i * 4)[0])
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
                    if 1 if (1 if _ui(_M, pptr + i * 4)[0] == 0 and _ui(_M, pbt_arr + i * 4)[0] != 1 else 0) and _ui(_M, pbt_arr + i * 4)[0] != 7 else 0:
                        pb = _ui(_M, pbt_arr + i * 4)[0]
                        pn = bt_bits(pb)
                        emit_indent()
                        print_py_ident(_ui(_M, pnames + i * 4)[0])
                        o_str(_str(b" = "))
                        if pb == 8:
                            o_str(_str(b"_float_t(") if opt_float_eval_double else _str(b"_f32("))
                            print_py_ident(_ui(_M, pnames + i * 4)[0])
                            o_ch(41)
                        elif pb == 9:
                            o_str(_str(b"_float_t("))
                            print_py_ident(_ui(_M, pnames + i * 4)[0])
                            o_ch(41)
                        elif bt_is_uns(pb):
                            print_py_ident(_ui(_M, pnames + i * 4)[0])
                            o_str(_str(b" & "))
                            o_mask(pn)
                        elif pn == 8:
                            o_str(_str(b"_i8("))
                            print_py_ident(_ui(_M, pnames + i * 4)[0])
                            o_ch(41)
                        else:
                            o_ch(40)
                            print_py_ident(_ui(_M, pnames + i * 4)[0])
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
                        if is_esc_name(_ui(_M, pnames + i * 4)[0]):
                            emit_indent()
                            print_py_ident(_ui(_M, pnames + i * 4)[0])
                            o_str(_str(b" = _slot("))
                            if _ui(_M, pptr + i * 4)[0] != 0:
                                o_str(_str(b"'q'"))
                            else:
                                print_fmt_tok(_ui(_M, pbt_arr + i * 4)[0])
                            o_str(_str(b", "))
                            print_py_ident(_ui(_M, pnames + i * 4)[0])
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
                    _pi(_M, fn_has_rng + this_fi * 4, 1)
                    _pi(_M, fn_rlo + this_fi * 4, cur_fn_rlo)
                    _pi(_M, fn_rhi + this_fi * 4, cur_fn_rhi)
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
                    _pi(_M, fn_out_e + this_fi * 4, out_len)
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
                            err_str(_ui(_M, glb_file + gidx * 4)[0])
                            _fprintf(stderr, ":%d: note: previous definition is here\n", _ui(_M, glb_line + gidx * 4)[0])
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
                            _pi(_M, glb_name + n_glb * 4, name)
                            _L4_gh = id_bucket(name)
                            _pi(_M, glb_hnext + n_glb * 4, _ui(_M, glb_hhead + _L4_gh * 4)[0])
                            _pi(_M, glb_hhead + _L4_gh * 4, n_glb)
                            _pi(_M, glb_ptr + n_glb * 4, is_ptr)
                            _pi(_M, glb_bt + n_glb * 4, bt)
                            _pi(_M, glb_arr + n_glb * 4, arr_n)
                            _pi(_M, glb_parr + n_glb * 4, 0)
                            _pi(_M, glb_dim + n_glb * 4, sym_dim)
                            _pi(_M, glb_pta + n_glb * 4, sym_pta)
                            _pi(_M, glb_file + n_glb * 4, cur_file)
                            _pi(_M, glb_line + n_glb * 4, decl_line)
                            _pi(_M, glb_stat + n_glb * 4, is_stat)
                            is_gesc = 1 if (1 if (1 if arr_n == 0 and bt != 7 else 0) and is_gesc_name(name) else 0) else 0
                            _pi(_M, glb_esc + n_glb * 4, is_gesc)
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
                                        cv = _ui(_M, str_buf + _L5_si * 4)[0] & 255
                                        if 1 if (1 if (0 if bt_is_uns(bt) else 1) and bt_bits(bt) == 8 else 0) and cv >= 128 else 0:
                                            cv = cv - 256
                                        o_int(cv)
                                        o_ch(41)
                                        nl()
                                        _L5_si += 1
                                elif g_has_iv:
                                    _L6_si = 0
                                    while 1 if _L6_si < iv_len and _L6_si < arr_n else 0:
                                        if _ui(_M, iv_buf + _L6_si * 4)[0] >= 0:
                                            o_str(_str(b"_w"))
                                            o_ch(g_wch)
                                            o_ch(40)
                                            print_py_ident(name)
                                            if _L6_si > 0:
                                                o_str(_str(b" + "))
                                                o_int(_L6_si * g_esz)
                                            o_str(_str(b", "))
                                            print_ebuf(_ui(_M, iv_buf + _L6_si * 4)[0])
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
                print_pool(_ui(_M, f32_lit_off + fi_lit * 4)[0])
                o_ch(41)
                nl()
                fi_lit += 1
    finally:
        _SP[0] = _sp0

def prescan_is_fp_id(s_off, len):
    if 1 if (1 if (1 if (1 if (1 if len == 5 and _ui(_M, src + s_off * 4)[0] == 102 else 0) and _ui(_M, src + (s_off + 1) * 4)[0] == 108 else 0) and _ui(_M, src + (s_off + 2) * 4)[0] == 111 else 0) and _ui(_M, src + (s_off + 3) * 4)[0] == 97 else 0) and _ui(_M, src + (s_off + 4) * 4)[0] == 116 else 0:
        return 2
    if 1 if (1 if (1 if (1 if (1 if (1 if len == 6 and _ui(_M, src + s_off * 4)[0] == 100 else 0) and _ui(_M, src + (s_off + 1) * 4)[0] == 111 else 0) and _ui(_M, src + (s_off + 2) * 4)[0] == 117 else 0) and _ui(_M, src + (s_off + 3) * 4)[0] == 98 else 0) and _ui(_M, src + (s_off + 4) * 4)[0] == 108 else 0) and _ui(_M, src + (s_off + 5) * 4)[0] == 101 else 0:
        return 1
    if len == 3:
        c0 = _ui(_M, src + s_off * 4)[0]
        c1 = _ui(_M, src + (s_off + 1) * 4)[0]
        c2 = _ui(_M, src + (s_off + 2) * 4)[0]
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if c0 == 115 and c1 == 105 else 0) and c2 == 110 else 0) or (1 if (1 if c0 == 99 and c1 == 111 else 0) and c2 == 115 else 0) else 0) or (1 if (1 if c0 == 116 and c1 == 97 else 0) and c2 == 110 else 0) else 0) or (1 if (1 if c0 == 101 and c1 == 120 else 0) and c2 == 112 else 0) else 0) or (1 if (1 if c0 == 108 and c1 == 111 else 0) and c2 == 103 else 0) else 0) or (1 if (1 if c0 == 112 and c1 == 111 else 0) and c2 == 119 else 0) else 0:
            return 1
    elif len == 4:
        _L1_c0 = _ui(_M, src + s_off * 4)[0]
        _L2_c1 = _ui(_M, src + (s_off + 1) * 4)[0]
        _L3_c2 = _ui(_M, src + (s_off + 2) * 4)[0]
        c3 = _ui(_M, src + (s_off + 3) * 4)[0]
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _L1_c0 == 115 and _L2_c1 == 113 else 0) and _L3_c2 == 114 else 0) and c3 == 116 else 0) or (1 if (1 if (1 if _L1_c0 == 115 and _L2_c1 == 105 else 0) and _L3_c2 == 110 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 99 and _L2_c1 == 111 else 0) and _L3_c2 == 115 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 116 and _L2_c1 == 97 else 0) and _L3_c2 == 110 else 0) and c3 == 104 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 115 else 0) and _L3_c2 == 105 else 0) and c3 == 110 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 99 else 0) and _L3_c2 == 111 else 0) and c3 == 115 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 97 and _L2_c1 == 116 else 0) and _L3_c2 == 97 else 0) and c3 == 110 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 99 and _L2_c1 == 101 else 0) and _L3_c2 == 105 else 0) and c3 == 108 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 102 and _L2_c1 == 97 else 0) and _L3_c2 == 98 else 0) and c3 == 115 else 0) else 0) or (1 if (1 if (1 if _L1_c0 == 102 and _L2_c1 == 109 else 0) and _L3_c2 == 111 else 0) and c3 == 100 else 0) else 0:
            return 1
    elif len == 5:
        _L4_c0 = _ui(_M, src + s_off * 4)[0]
        _L5_c1 = _ui(_M, src + (s_off + 1) * 4)[0]
        _L6_c2 = _ui(_M, src + (s_off + 2) * 4)[0]
        _L7_c3 = _ui(_M, src + (s_off + 3) * 4)[0]
        c4 = _ui(_M, src + (s_off + 4) * 4)[0]
        if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _L4_c0 == 97 and _L5_c1 == 116 else 0) and _L6_c2 == 97 else 0) and _L7_c3 == 110 else 0) and c4 == 50 else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 108 and _L5_c1 == 111 else 0) and _L6_c2 == 103 else 0) and _L7_c3 == 49 else 0) and c4 == 48 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 102 and _L5_c1 == 108 else 0) and _L6_c2 == 111 else 0) and _L7_c3 == 111 else 0) and c4 == 114 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 105 and _L5_c1 == 115 else 0) and _L6_c2 == 110 else 0) and _L7_c3 == 97 else 0) and c4 == 110 else 0) else 0) or (1 if (1 if (1 if (1 if _L4_c0 == 105 and _L5_c1 == 115 else 0) and _L6_c2 == 105 else 0) and _L7_c3 == 110 else 0) and c4 == 102 else 0) else 0:
            return 1
    return 0

def prescan_is_heap_id(st, ln):
    if 1 if (1 if (1 if (1 if ln == 4 and _ui(_M, src + st * 4)[0] == 102 else 0) and _ui(_M, src + (st + 1) * 4)[0] == 114 else 0) and _ui(_M, src + (st + 2) * 4)[0] == 101 else 0) and _ui(_M, src + (st + 3) * 4)[0] == 101 else 0:
        return 1
    if 1 if (1 if (1 if (1 if (1 if (1 if ln == 6 and _ui(_M, src + st * 4)[0] == 109 else 0) and _ui(_M, src + (st + 1) * 4)[0] == 97 else 0) and _ui(_M, src + (st + 2) * 4)[0] == 108 else 0) and _ui(_M, src + (st + 3) * 4)[0] == 108 else 0) and _ui(_M, src + (st + 4) * 4)[0] == 111 else 0) and _ui(_M, src + (st + 5) * 4)[0] == 99 else 0:
        return 1
    if 1 if (1 if (1 if (1 if (1 if (1 if ln == 6 and _ui(_M, src + st * 4)[0] == 99 else 0) and _ui(_M, src + (st + 1) * 4)[0] == 97 else 0) and _ui(_M, src + (st + 2) * 4)[0] == 108 else 0) and _ui(_M, src + (st + 3) * 4)[0] == 108 else 0) and _ui(_M, src + (st + 4) * 4)[0] == 111 else 0) and _ui(_M, src + (st + 5) * 4)[0] == 99 else 0:
        return 1
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if ln == 7 and _ui(_M, src + st * 4)[0] == 114 else 0) and _ui(_M, src + (st + 1) * 4)[0] == 101 else 0) and _ui(_M, src + (st + 2) * 4)[0] == 97 else 0) and _ui(_M, src + (st + 3) * 4)[0] == 108 else 0) and _ui(_M, src + (st + 4) * 4)[0] == 108 else 0) and _ui(_M, src + (st + 5) * 4)[0] == 111 else 0) and _ui(_M, src + (st + 6) * 4)[0] == 99 else 0:
        return 1
    return 0

def prescan_float_usage():
    global has_float, has_fp, has_heap
    p = src_pos
    while p < src_len:
        c = _ui(_M, src + p * 4)[0]
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _ui(_M, src + (p + 1) * 4)[0] == 47 else 0:
            while 1 if p < src_len and _ui(_M, src + p * 4)[0] != 10 else 0:
                p += 1
            continue
        if 1 if (1 if c == 47 and p + 1 < src_len else 0) and _ui(_M, src + (p + 1) * 4)[0] == 42 else 0:
            p += 2
            while 1 if p + 1 < src_len and (0 if (1 if _ui(_M, src + p * 4)[0] == 42 and _ui(_M, src + (p + 1) * 4)[0] == 47 else 0) else 1) else 0:
                p += 1
            if p + 1 < src_len:
                p += 2
            continue
        if 1 if c == 34 or c == 39 else 0:
            q = c
            p += 1
            while 1 if p < src_len and _ui(_M, src + p * 4)[0] != q else 0:
                if 1 if _ui(_M, src + p * 4)[0] == 92 and p + 1 < src_len else 0:
                    p += 2
                else:
                    p += 1
            if p < src_len:
                p += 1
            continue
        if _ui(_M, ch_cls + (c & 255) * 4)[0] == 3:
            st = p
            while 1 if p < src_len and _ui(_M, ch_cls + (_ui(_M, src + p * 4)[0] & 255) * 4)[0] >= 2 else 0:
                p += 1
            r = prescan_is_fp_id(st, p - st)
            if r == 2:
                has_float = 1
                has_fp = 1
            elif r == 1:
                has_fp = 1
            if prescan_is_heap_id(st, p - st):
                has_heap = 1
            if 1 if (1 if (1 if (1 if (1 if (1 if (1 if p - st == 7 and _ui(_M, src + st * 4)[0] == 105 else 0) and _ui(_M, src + (st + 1) * 4)[0] == 110 else 0) and _ui(_M, src + (st + 2) * 4)[0] == 99 else 0) and _ui(_M, src + (st + 3) * 4)[0] == 108 else 0) and _ui(_M, src + (st + 4) * 4)[0] == 117 else 0) and _ui(_M, src + (st + 5) * 4)[0] == 100 else 0) and _ui(_M, src + (st + 6) * 4)[0] == 101 else 0:
                _L1_q = p
                while 1 if _L1_q < src_len and (1 if _ui(_M, src + _L1_q * 4)[0] == 32 or _ui(_M, src + _L1_q * 4)[0] == 9 else 0) else 0:
                    _L1_q += 1
                if 1 if _L1_q < src_len and _ui(_M, src + _L1_q * 4)[0] == 34 else 0:
                    has_heap = 1
            continue
        if 1 if _ui(_M, ch_cls + (c & 255) * 4)[0] == 2 or (1 if (1 if c == 46 and p + 1 < src_len else 0) and _ui(_M, ch_cls + (_ui(_M, src + (p + 1) * 4)[0] & 255) * 4)[0] == 2 else 0) else 0:
            if 1 if (1 if c == 48 and p + 1 < src_len else 0) and (1 if _ui(_M, src + (p + 1) * 4)[0] == 120 or _ui(_M, src + (p + 1) * 4)[0] == 88 else 0) else 0:
                p += 2
                while 1 if p < src_len and is_hex(_ui(_M, src + p * 4)[0]) else 0:
                    p += 1
                continue
            while 1 if p < src_len and _ui(_M, ch_cls + (_ui(_M, src + p * 4)[0] & 255) * 4)[0] == 2 else 0:
                p += 1
            fp = 0
            if 1 if p < src_len and _ui(_M, src + p * 4)[0] == 46 else 0:
                fp = 1
                p += 1
                while 1 if p < src_len and _ui(_M, ch_cls + (_ui(_M, src + p * 4)[0] & 255) * 4)[0] == 2 else 0:
                    p += 1
            if 1 if p < src_len and (1 if _ui(_M, src + p * 4)[0] == 101 or _ui(_M, src + p * 4)[0] == 69 else 0) else 0:
                fp = 1
                p += 1
                if 1 if p < src_len and (1 if _ui(_M, src + p * 4)[0] == 43 or _ui(_M, src + p * 4)[0] == 45 else 0) else 0:
                    p += 1
                while 1 if p < src_len and _ui(_M, ch_cls + (_ui(_M, src + p * 4)[0] & 255) * 4)[0] == 2 else 0:
                    p += 1
            if fp:
                has_fp = 1
                if 1 if p < src_len and (1 if _ui(_M, src + p * 4)[0] == 102 or _ui(_M, src + p * 4)[0] == 70 else 0) else 0:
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
        _printf("def _rf(p): return _uf(_M, p)[0]\n")
        _printf("def _wf(p, v): _pf(_M, p, v); return _uf(_M, p)[0]\n")
        _printf("def _rF(p): return _ud(_M, p)[0]\n")
        _printf("def _wF(p, v): _pd(_M, p, v); return _float_t(v)\n")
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
        _printf("    for lst, f in ((_Vb,'b'),(_VB,'B'),(_Vh,'h'),(_VH,'H'),(_Vi,'i'),(_VI,'I'),(_Vq,'q'),(_VQ,'Q'),(_Vf,'f'),(_Vd,'d')):\n")
        _printf("        lst.clear()\n")
        _printf("        cv = base.cast(f)\n")
        _printf("        _VCS.append(cv)\n")
        _printf("        lst.append(cv)\n\n")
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
        _printf("                need8 = (need + 7) & ~7\n")
        _printf("                if eff - (need8 - cur) < _MEM_RES:\n")
        _printf("                    return 0\n")
        _printf("                nl = need8\n")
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
        _printf("def _rh(p): return _uh(_M, p)[0]\n")
        _printf("def _wh(p, v): _pH(_M, p, v & 65535); return v\n")
        _printf("def _rH(p): return _uH(_M, p)[0]\n")
        _printf("def _wH(p, v): _pH(_M, p, v & 65535); return v\n")
        _printf("def _ri(p): return _ui(_M, p)[0]\n")
        _printf("def _wi(p, v): _pI(_M, p, v & 4294967295); return v\n")
        _printf("def _rI(p): return _uI(_M, p)[0]\n")
        _printf("def _wI(p, v): _pI(_M, p, v & 4294967295); return v\n")
        _printf("def _rq(p): return _uq(_M, p)[0]\n")
        _printf("def _wq(p, v): _pQ(_M, p, v & 18446744073709551615); return v\n")
        _printf("def _rQ(p): return _uQ(_M, p)[0]\n")
        _printf("def _wQ(p, v): _pQ(_M, p, v & 18446744073709551615); return v\n\n")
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
        _pi(_M, dead_to + p * 4, -1)
        p += 1
    i = n_fn - 1
    while i >= 0:
        if 1 if _ui(_M, fn_out_s + i * 4)[0] >= 0 and (0 if _ui(_M, fn_live + i * 4)[0] else 1) else 0:
            p = _ui(_M, fn_out_s + i * 4)[0]
            while 1 if p < _ui(_M, fn_out_e + i * 4)[0] and p < out_len else 0:
                _pi(_M, dead_to + p * 4, _ui(_M, fn_out_e + i * 4)[0])
                p += 1
        i -= 1
    dead_ready = 1

def is_pos_dead(pos):
    if 0 if dead_ready else 1:
        build_dead_to()
    if 1 if pos < 0 or pos > out_len else 0:
        return -1
    return _ui(_M, dead_to + pos * 4)[0]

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
        _pi(_M, fn_live + i * 4, 0)
        i += 1
    i = 0
    while i < n_fn:
        if out_mode == 1:
            if 1 if _ui(_M, fn_def + i * 4)[0] == 1 and (0 if _ui(_M, fn_stat + i * 4)[0] else 1) else 0:
                _pi(_M, fn_live + i * 4, 1)
        else:
            if 1 if _ui(_M, fn_def + i * 4)[0] == 1 and pool_eq_lit(_ui(_M, fn_name + i * 4)[0], 109, 97, 105, 110, 0, 0, 0, 0) else 0:
                _pi(_M, fn_live + i * 4, 1)
        i += 1
    changed = 1
    while changed:
        changed = 0
        e = 0
        while e < n_cg:
            a = _ui(_M, cg_from + e * 4)[0]
            b = _ui(_M, cg_to + e * 4)[0]
            if 1 if _ui(_M, fn_live + a * 4)[0] and (0 if _ui(_M, fn_live + b * 4)[0] else 1) else 0:
                _pi(_M, fn_live + b * 4, 1)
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
        _printf("def _build_views():\n base=_memoryview(_M);_VBASE[0]=base\n for lst,f in ((_Vb,'b'),(_VB,'B'),(_Vh,'h'),(_VH,'H'),(_Vi,'i'),(_VI,'I'),(_Vq,'q'),(_VQ,'Q'),(_Vf,'f'),(_Vd,'d')):\n  lst.clear();cv=base.cast(f);_VCS.append(cv);lst.append(cv)\n_build_views()\n")
        _printf("def _mem_avail():\n p=_os.environ.get('OTCC_MEMINFO','/proc/meminfo')\n if not p:return -1\n try:\n  with _open(p,'r') as f:\n   for l in f:\n    if l.startswith('MemAvailable:'):return _int(l.split()[1])*1024\n except (_OSError,_ValueError,_IndexError):pass\n return -1\n")
        _printf("def _grow(nd):\n global _MEM_RES\n if _MEM_MAX and nd>_MEM_MAX:return 0\n c=_len(_M)\n if nd<=c:return 1\n g=c+(c>>1);nl=(nd if nd>g else g);nl=(nl+65535)&~65535\n if _MEM_MAX and nl>_MEM_MAX:nl=_MEM_MAX\n if not _MEM_NO[0]:\n  av=_mem_avail()\n  if av<0:_MEM_NO[0]=1\n  else:\n   if _MEM_AV0[0]==-2:_MEM_AV0[0]=av\n   if _MEM_RES<0:r=av//10;_MEM_RES=r if r>33554432 else 33554432\n   ef=av-(c-65536) if ('OTCC_MEMINFO' in _os.environ and av==_MEM_AV0[0]) else av\n   if ef-(nl-c)<_MEM_RES:\n    nd8=(nd+7)&~7\n    if ef-(nd8-c)<_MEM_RES:return 0\n    nl=nd8\n _rel_views();r=nl-c\n while r>=262144:_M.extend(_Z256);r-=262144\n if r:_M.extend(_bytes(r))\n _build_views();return 1\n")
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
        _printf("def _rh(p):return _uh(_M,p)[0]\n")
        _printf("def _wh(p,v):_pH(_M,p,v&65535);return v\n")
        _printf("def _rH(p):return _uH(_M,p)[0]\n")
        _printf("def _wH(p,v):_pH(_M,p,v&65535);return v\n")
        _printf("def _ri(p):return _ui(_M,p)[0]\n")
        _printf("def _wi(p,v):_pI(_M,p,v&4294967295);return v\n")
        _printf("def _rI(p):return _uI(_M,p)[0]\n")
        _printf("def _wI(p,v):_pI(_M,p,v&4294967295);return v\n")
        _printf("def _rq(p):return _uq(_M,p)[0]\n")
        _printf("def _wq(p,v):_pQ(_M,p,v&18446744073709551615);return v\n")
        _printf("def _rQ(p):return _uQ(_M,p)[0]\n")
        _printf("def _wQ(p,v):_pQ(_M,p,v&18446744073709551615);return v\n")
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
    if 1 if (1 if (1 if argc >= 2 and _Vb[0][_uq(_M, argv + 1 * 8)[0] + 0] == 45 else 0) and _Vb[0][_uq(_M, argv + 1 * 8)[0] + 1] == 45 else 0) and _Vb[0][_uq(_M, argv + 1 * 8)[0] + 2] == 101 else 0:
        ei = 2
        has_heap = 1
        while ei < argc:
            if 1 if (1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ei * 8)[0] + 1] == 45 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 2] == 110 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ei * 8)[0] + 1] == 45 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 2] == 97 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 3] == 115 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 4] == 97 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 5] == 110 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 6] == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ei * 8)[0] + 1] == 102 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 2] == 115 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 3] == 97 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 4] == 110 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 5] == 105 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 6] == 116 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 7] == 105 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 8] == 122 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 9] == 101 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 10] == 61 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 11] == 97 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ei * 8)[0] + 1] == 45 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 2] == 104 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 3] == 101 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 4] == 97 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 5] == 112 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 6] == 61 else 0:
                hv = 0
                hk = 7
                while 1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + hk] >= 48 and _Vb[0][_uq(_M, argv + ei * 8)[0] + hk] <= 57 else 0:
                    hv = hv * 10 + (_Vb[0][_uq(_M, argv + ei * 8)[0] + hk] - 48)
                    hk += 1
                if 1 if hv >= 1 and _Vb[0][_uq(_M, argv + ei * 8)[0] + hk] == 0 else 0:
                    opt_heap_mb = hv
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ei * 8)[0] + 1] == 45 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 2] == 115 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 3] == 116 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 4] == 97 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 5] == 99 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 6] == 107 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 7] == 61 else 0:
                sv = 0
                sk = 8
                while 1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + sk] >= 48 and _Vb[0][_uq(_M, argv + ei * 8)[0] + sk] <= 57 else 0:
                    sv = sv * 10 + (_Vb[0][_uq(_M, argv + ei * 8)[0] + sk] - 48)
                    sk += 1
                if 1 if sv >= 1 and _Vb[0][_uq(_M, argv + ei * 8)[0] + sk] == 0 else 0:
                    opt_stack_mb = sv
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ei * 8)[0] + 1] == 45 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 2] == 109 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 3] == 101 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 4] == 109 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 5] == 45 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 6] == 114 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 7] == 101 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 8] == 115 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 9] == 101 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 10] == 114 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 11] == 118 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 12] == 101 else 0) and _Vb[0][_uq(_M, argv + ei * 8)[0] + 13] == 61 else 0:
                rv = 0
                rk = 14
                if 1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + rk] >= 48 and _Vb[0][_uq(_M, argv + ei * 8)[0] + rk] <= 57 else 0:
                    while 1 if _Vb[0][_uq(_M, argv + ei * 8)[0] + rk] >= 48 and _Vb[0][_uq(_M, argv + ei * 8)[0] + rk] <= 57 else 0:
                        rv = rv * 10 + (_Vb[0][_uq(_M, argv + ei * 8)[0] + rk] - 48)
                        rk += 1
                    if _Vb[0][_uq(_M, argv + ei * 8)[0] + rk] == 0:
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
        _pi(_M, glb_hhead + hi * 4, -1)
        _pi(_M, fn_hhead + hi * 4, -1)
        _pi(_M, id_hhead + hi * 4, -1)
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
        _pi(_M, scan_hhead + _L1_hi * 4, -1)
        _L1_hi += 1
    ch_cls = _malloc(256 * 4)
    ci = 0
    while ci < 256:
        if 1 if (1 if (1 if ci == 32 or ci == 9 else 0) or ci == 10 else 0) or ci == 13 else 0:
            _pi(_M, ch_cls + ci * 4, 1)
        elif 1 if ci >= 48 and ci <= 57 else 0:
            _pi(_M, ch_cls + ci * 4, 2)
        elif 1 if (1 if (1 if ci >= 97 and ci <= 122 else 0) or (1 if ci >= 65 and ci <= 90 else 0) else 0) or ci == 95 else 0:
            _pi(_M, ch_cls + ci * 4, 3)
        else:
            _pi(_M, ch_cls + ci * 4, 0)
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
    _pi(_M, dim_len + 0 * 4, 0)
    _pi(_M, dim_stride + 0 * 4, 1)
    _pi(_M, dim_next + 0 * 4, 0)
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
        if 1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 1] == 45 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 0 else 0:
            run_argv_idx = ai + 1
            break
        if 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 1] == 45 else 0:
            if 1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 104 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 108 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 112 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 0 else 0:
                print_otcc_help()
                return 0
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 118 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 114 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 115 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 105 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 111 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 8] == 110 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 9] == 0 else 0:
                _printf("otcc_py 9.10 (ABI: any-cpython-any-f64)\n")
                return 0
            elif 1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 114 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 117 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 110 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 0 else 0:
                opt_run = 1
            elif 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 109 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 111 else 0:
                out_mode = 1
                if ai + 1 < argc:
                    ai += 1
                    arg_mod_idx = ai
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 109 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 109 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 45 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 114 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 8] == 115 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 9] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 10] == 114 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 11] == 118 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 12] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 13] == 61 else 0:
                _L2_rv = 0
                _L3_rk = 14
                if 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + _L3_rk] < 48 or _Vb[0][_uq(_M, argv + ai * 8)[0] + _L3_rk] > 57 else 0:
                    _fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", _uq(_M, argv + ai * 8)[0])
                    return 2
                while 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + _L3_rk] >= 48 and _Vb[0][_uq(_M, argv + ai * 8)[0] + _L3_rk] <= 57 else 0:
                    _L2_rv = _L2_rv * 10 + (_Vb[0][_uq(_M, argv + ai * 8)[0] + _L3_rk] - 48)
                    _L3_rk += 1
                if _Vb[0][_uq(_M, argv + ai * 8)[0] + _L3_rk] != 0:
                    _fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", _uq(_M, argv + ai * 8)[0])
                    return 2
                opt_mem_reserve_mb = _L2_rv
            elif 1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 117 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 115 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 45 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 108 else 0:
                opt_use_libpy = 1
            elif _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 117:
                out_mode = 2
            elif 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 115 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 114 else 0:
                if ai + 1 < argc:
                    ai += 1
                    arg_src_idx = ai
            elif 1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 115 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 116 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 114 else 0:
                opt_strip = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 115 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 116 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 110 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 100 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 8] == 108 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 9] == 111 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 10] == 110 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 11] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 12] == 0 else 0:
                pass
            elif 1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 116 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 114 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 112 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 0 else 0:
                opt_trap = 1
            elif _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 87:
                opt_werror = 1
            elif _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 112:
                opt_pedantic = 1
            elif _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 108:
                opt_linebuf = 1
            elif 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 99 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 111 else 0:
                opt_compact = 1
            elif 1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 97 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 115 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 110 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 110 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 111 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 45 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 97 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 110 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 111 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 45 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 105 else 0:
                opt_no_inline = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 102 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 108 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 111 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 116 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 45 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 8] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 9] == 118 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 10] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 11] == 108 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 12] == 61 else 0:
                if 1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 13] == 100 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 14] == 111 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 15] == 117 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 16] == 98 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 17] == 108 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 18] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 19] == 0 else 0:
                    opt_float_eval_double = 1
                elif 1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 13] == 102 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 14] == 108 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 15] == 111 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 16] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 17] == 116 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 18] == 0 else 0:
                    opt_float_eval_double = 0
                else:
                    _fprintf(stderr, "error: invalid --float-eval value '%s' (expected float or double)\n", _uq(_M, argv + ai * 8)[0])
                    return 2
            elif 1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 104 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 112 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 61 else 0:
                _L4_hv = 0
                _L5_hk = 7
                if 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + _L5_hk] < 48 or _Vb[0][_uq(_M, argv + ai * 8)[0] + _L5_hk] > 57 else 0:
                    _fprintf(stderr, "error: invalid --heap value '%s'\n", _uq(_M, argv + ai * 8)[0])
                    return 2
                while 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + _L5_hk] >= 48 and _Vb[0][_uq(_M, argv + ai * 8)[0] + _L5_hk] <= 57 else 0:
                    _L4_hv = _L4_hv * 10 + (_Vb[0][_uq(_M, argv + ai * 8)[0] + _L5_hk] - 48)
                    _L5_hk += 1
                if 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + _L5_hk] != 0 or _L4_hv < 1 else 0:
                    _fprintf(stderr, "error: --heap must be >= 1\n")
                    return 2
                opt_heap_mb = _L4_hv
            elif 1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 115 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 116 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 99 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 107 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 61 else 0:
                _L6_sv = 0
                _L7_sk = 8
                if 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + _L7_sk] < 48 or _Vb[0][_uq(_M, argv + ai * 8)[0] + _L7_sk] > 57 else 0:
                    _fprintf(stderr, "error: invalid --stack value '%s'\n", _uq(_M, argv + ai * 8)[0])
                    return 2
                while 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + _L7_sk] >= 48 and _Vb[0][_uq(_M, argv + ai * 8)[0] + _L7_sk] <= 57 else 0:
                    _L6_sv = _L6_sv * 10 + (_Vb[0][_uq(_M, argv + ai * 8)[0] + _L7_sk] - 48)
                    _L7_sk += 1
                if 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + _L7_sk] != 0 or _L6_sv < 1 else 0:
                    _fprintf(stderr, "error: --stack must be >= 1\n")
                    return 2
                opt_stack_mb = _L6_sv
            elif 1 if (1 if (1 if (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 105 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 110 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 100 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 110 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 116 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 8] == 61 else 0:
                iv = 0
                k = 9
                if 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + k] < 48 or _Vb[0][_uq(_M, argv + ai * 8)[0] + k] > 57 else 0:
                    _fprintf(stderr, "error: invalid --indent value '%s'\n", _uq(_M, argv + ai * 8)[0])
                    return 2
                while 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + k] >= 48 and _Vb[0][_uq(_M, argv + ai * 8)[0] + k] <= 57 else 0:
                    iv = iv * 10 + (_Vb[0][_uq(_M, argv + ai * 8)[0] + k] - 48)
                    k += 1
                if 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + k] != 0 or iv < 1 else 0:
                    _fprintf(stderr, "error: --indent must be >= 1\n")
                    return 2
                opt_indent = iv
            else:
                _fprintf(stderr, "otcc_py: error: unknown option '%s' (try --help)\n", _uq(_M, argv + ai * 8)[0])
                return 2
        elif 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 1] == 0 else 0:
            n_files += 1
            if n_files > 1:
                _fprintf(stderr, "otcc_py: error: multiple input files are not yet supported\n")
                return 1
            arg_file_idx = -1
        elif 1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 0] == 45 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 1] != 0 else 0:
            opt = _Vb[0][_uq(_M, argv + ai * 8)[0] + 1]
            if 1 if opt == 104 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 0 else 0:
                print_otcc_help()
                return 0
            elif 1 if opt == 99 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 0 else 0:
                out_mode = 1
            elif 1 if opt == 69 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 0 else 0:
                _fprintf(stderr, "otcc_py: error: -E (preprocess-only) is not supported in single-pass otcc_py\n")
                return 1
            elif opt == 111:
                if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 0:
                    if ai + 1 >= argc:
                        _fprintf(stderr, "otcc_py: error: missing argument after '-o' (try --help)\n")
                        return 2
                    ai += 1
                    arg_out_idx = ai
                    arg_out_off = 0
                else:
                    arg_out_idx = ai
                    arg_out_off = 2
            elif 1 if opt == 79 and (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 0 or (1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 48 or _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 49 else 0) or _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 50 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 0 else 0) else 0) else 0:
                pass
            elif 1 if (1 if (1 if (1 if opt == 87 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 108 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 108 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 0 else 0:
                pass
            elif 1 if (1 if (1 if (1 if (1 if (1 if opt == 87 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 114 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 114 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 111 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 114 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 0 else 0:
                opt_werror = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if opt == 102 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 116 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 114 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 112 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 118 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 0 else 0:
                opt_trap = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if opt == 102 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 115 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 110 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 105 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 116 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 105 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 8] == 122 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 9] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 10] == 61 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 11] == 97 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 12] == 100 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 13] == 100 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 14] == 114 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 15] == 101 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 16] == 115 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 17] == 115 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 18] == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if (1 if (1 if opt == 109 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 108 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 111 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 110 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 103 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 6] == 61 else 0:
                if 1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 54 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 8] == 52 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 9] == 0 else 0:
                    pass
                elif 1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 7] == 51 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 8] == 50 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 9] == 0 else 0:
                    _fprintf(stderr, "otcc_py: error: -mlong=32 is not supported in otcc_py (LP64 only)\n")
                    return 1
                else:
                    _fprintf(stderr, "otcc_py: error: invalid -mlong value '%s' (expected 32 or 64)\n", _uq(_M, argv + ai * 8)[0])
                    return 2
            elif 1 if (1 if opt == 68 or opt == 85 else 0) or opt == 73 else 0:
                arg_i = ai
                off = 2
                if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 0:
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
                    while _Vb[0][_uq(_M, argv + arg_i * 8)[0] + off] != 0:
                        pool_push(_Vb[0][_uq(_M, argv + arg_i * 8)[0] + ((off := off + 1) - 1)] & 255)
                    pool_push(0)
                    _pi(_M, inc_dirs + ((n_inc := n_inc + 1) - 1) * 4, ds)
                elif opt == 85:
                    ns = pool_len
                    while _Vb[0][_uq(_M, argv + arg_i * 8)[0] + off] != 0:
                        pool_push(_Vb[0][_uq(_M, argv + arg_i * 8)[0] + ((off := off + 1) - 1)])
                    pool_push(0)
                    undef_mac(ns)
                else:
                    _L8_ns = pool_len
                    nlen = 0
                    bad_name = 0
                    while 1 if _Vb[0][_uq(_M, argv + arg_i * 8)[0] + off] != 0 and _Vb[0][_uq(_M, argv + arg_i * 8)[0] + off] != 61 else 0:
                        ch = _Vb[0][_uq(_M, argv + arg_i * 8)[0] + off] & 255
                        if 1 if nlen == 0 and (0 if is_alpha(ch) else 1) else 0:
                            bad_name = 1
                        if 1 if (1 if nlen > 0 and (0 if is_alpha(ch) else 1) else 0) and (0 if is_digit(ch) else 1) else 0:
                            bad_name = 1
                        pool_push(ch)
                        nlen += 1
                        off += 1
                    pool_push(0)
                    if 1 if nlen == 0 or bad_name else 0:
                        _fprintf(stderr, "error: invalid -D macro name '%s'\n", _uq(_M, argv + arg_i * 8)[0])
                        return 1
                    bs = pool_len
                    bl = 0
                    if _Vb[0][_uq(_M, argv + arg_i * 8)[0] + off] == 61:
                        off += 1
                        while _Vb[0][_uq(_M, argv + arg_i * 8)[0] + off] != 0:
                            pool_push(_Vb[0][_uq(_M, argv + arg_i * 8)[0] + off] & 255)
                            bl += 1
                            off += 1
                    else:
                        pool_push(49)
                        bl = 1
                    pool_push(0)
                    def_mac_text(_L8_ns, bs, bl)
            else:
                _fprintf(stderr, "otcc_py: error: unknown option '%s' (try --help)\n", _uq(_M, argv + ai * 8)[0])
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
        while _Vb[0][_uq(_M, argv + arg_mod_idx * 8)[0] + _L9_k] != 0:
            pool_push(_Vb[0][_uq(_M, argv + arg_mod_idx * 8)[0] + ((_L9_k := _L9_k + 1) - 1)])
        pool_push(0)
    elif 1 if out_mode == 1 and arg_file_idx >= 0 else 0:
        self_mod = pool_len
        _L10_k = 0
        last_sl = -1
        last_dot = -1
        while _Vb[0][_uq(_M, argv + arg_file_idx * 8)[0] + _L10_k] != 0:
            if _Vb[0][_uq(_M, argv + arg_file_idx * 8)[0] + _L10_k] == 47:
                last_sl = _L10_k
            _L10_k += 1
        start = last_sl + 1
        j = start
        while j < _L10_k:
            if _Vb[0][_uq(_M, argv + arg_file_idx * 8)[0] + j] == 46:
                last_dot = j
            j += 1
        end = last_dot if last_dot > start else _L10_k
        j = start
        while j < end:
            pool_push(_Vb[0][_uq(_M, argv + arg_file_idx * 8)[0] + ((j := j + 1) - 1)])
        pool_push(0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        _L11_k = 0
        while _Vb[0][_uq(_M, argv + arg_src_idx * 8)[0] + _L11_k] != 0:
            pool_push(_Vb[0][_uq(_M, argv + arg_src_idx * 8)[0] + ((_L11_k := _L11_k + 1) - 1)])
        pool_push(0)
    elif arg_file_idx >= 0:
        _L12_k = 0
        while _Vb[0][_uq(_M, argv + arg_file_idx * 8)[0] + _L12_k] != 0:
            pool_push(_Vb[0][_uq(_M, argv + arg_file_idx * 8)[0] + ((_L12_k := _L12_k + 1) - 1)])
        pool_push(0)
    elif self_mod >= 0:
        _L13_k = self_mod
        while _ui(_M, pool + _L13_k * 4)[0] != 0:
            pool_push(_ui(_M, pool + ((_L13_k := _L13_k + 1) - 1) * 4)[0])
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
        fp = ___fopen_r(_uq(_M, argv + arg_file_idx * 8)[0])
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
            _pi(_M, src + ((src_len := src_len + 1) - 1) * 4, _L14_ch)
        ___fclose(fp)
    else:
        while 1:
            _L15_ch = _getchar()
            if _L15_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            _pi(_M, src + ((src_len := src_len + 1) - 1) * 4, _L15_ch)
    src_pos = 0
    src_line = 1
    if 1 if (1 if (1 if src_len >= 3 and _ui(_M, src + 0 * 4)[0] == 239 else 0) and _ui(_M, src + 1 * 4)[0] == 187 else 0) and _ui(_M, src + 2 * 4)[0] == 191 else 0:
        src_pos = 3
    if opt_run:
        if 0 if ___run_bg() else 1:
            _fprintf(stderr, "otcc_py: error: cannot create temporary file for --run\n")
            return 1
    elif arg_out_idx >= 0:
        if 0 if ___out_to(_uq(_M, argv + arg_out_idx * 8)[0] + arg_out_off) else 1:
            _fprintf(stderr, "otcc_py: error: cannot open output file '%s'\n", _uq(_M, argv + arg_out_idx * 8)[0] + arg_out_off)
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
            _pi(_M, fn_out_s + _L16_ci * 4, -1)
            _pi(_M, fn_out_e + _L16_ci * 4, -1)
            _pi(_M, fn_live + _L16_ci * 4, 0)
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
        if 1 if _ui(_M, fn_def + fi * 4)[0] == 0 and _ui(_M, fn_called + fi * 4)[0] else 0:
            err_str(_ui(_M, fn_cfile + fi * 4)[0])
            _fprintf(stderr, ":%d: error: undefined reference to '", _ui(_M, fn_cline + fi * 4)[0])
            err_str(_ui(_M, fn_name + fi * 4)[0])
            _fprintf(stderr, "'\n")
            err_count += 1
        fi += 1
    if 1 if (1 if out_mode == 0 or out_mode == 2 else 0) and err_count == 0 else 0:
        has_main = 0
        fi = 0
        while fi < n_fn:
            if 1 if _ui(_M, fn_def + fi * 4)[0] == 1 and pool_eq_lit(_ui(_M, fn_name + fi * 4)[0], 109, 97, 105, 110, 0, 0, 0, 0) else 0:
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
                    if 1 if _ui(_M, fn_def + fi * 4)[0] == 1 and (0 if _ui(_M, fn_stat + fi * 4)[0] else 1) else 0:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, fn_name + fi * 4)[0])
                        _putchar(39)
                        first_ex = 0
                    fi += 1
                gi = 0
                while gi < n_glb:
                    if 0 if _ui(_M, glb_stat + gi * 4)[0] else 1:
                        if 0 if first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, glb_name + gi * 4)[0])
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
                    _printf("(%d,%d)", _ui(_M, lmap_py + li * 4)[0], _ui(_M, lmap_c + li * 4)[0])
                    li += 1
                _printf("]\n")
            if out_mode == 1:
                _printf("_EXPORTS = _frozenset([")
                _L17_first_ex = 1
                fi = 0
                while fi < n_fn:
                    if 1 if _ui(_M, fn_def + fi * 4)[0] == 1 and (0 if _ui(_M, fn_stat + fi * 4)[0] else 1) else 0:
                        if 0 if _L17_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, fn_name + fi * 4)[0])
                        _putchar(39)
                        _L17_first_ex = 0
                    fi += 1
                _L18_gi = 0
                while _L18_gi < n_glb:
                    if 0 if _ui(_M, glb_stat + _L18_gi * 4)[0] else 1:
                        if 0 if _L17_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, glb_name + _L18_gi * 4)[0])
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

_LMAP = [(309,430),(310,431),(311,432),(312,433),(313,435),(314,436),(316,437),(317,438),(319,441),(320,442),(321,443),(322,444),(323,446),(324,447),(326,448),(327,449),(329,452),(331,453),(332,454),(333,455),(334,457),(336,460),(338,461),(339,462),(340,463),(341,465),(343,468),(345,469),(346,470),(347,471),(348,473),(350,477),(351,478),(353,479),(354,480),(355,481),(357,482),(359,483),(360,485),(362,488),(363,489),(365,492),(366,493),(368,494),(370,495),(372,496),(374,497),(376,498),(378,499),(380,500),(382,501),(384,502),(386,503),(388,504),(390,505),(392,506),(394,507),(396,508),(398,509),(400,510),(402,513),(403,514),(404,515),(405,516),(407,517),(409,518),(411,519),(412,521),(413,522),(415,523),(417,524),(418,526),(419,527),(421,528),(423,529),(425,530),(427,531),(428,533),(429,534),(431,535),(433,536),(435,537),(436,539),(437,540),(439,541),(441,542),(443,543),(445,544),(447,545),(448,547),(452,548),(456,549),(457,550),(459,551),(461,552),(462,554),(466,555),(470,556),(474,557),(478,558),(482,559),(486,560),(488,563),(490,564),(491,565),(492,566),(493,567),(494,568),(495,569),(496,571),(497,573),(498,574),(499,575),(500,576),(501,577),(502,578),(503,579),(504,581),(505,582),(506,583),(507,584),(508,585),(509,586),(510,587),(511,588),(513,591),(515,592),(516,593),(517,594),(518,595),(519,596),(520,598),(521,599),(522,600),(523,601),(525,602),(526,604),(527,605),(528,606),(529,607),(530,608),(531,609),(532,610),(533,612),(534,613),(535,614),(536,615),(537,616),(538,617),(539,618),(540,619),(542,622),(544,623),(545,624),(546,625),(547,627),(548,628),(550,631),(551,632),(553,635),(555,636),(556,637),(557,638),(560,639),(561,640),(563,644),(565,645),(566,646),(567,647),(570,648),(571,649),(573,653),(574,654),(575,655),(576,656),(577,657),(582,658),(587,659),(588,661),(589,663),(591,664),(593,667),(594,668),(595,669),(598,672),(599,673),(600,674),(602,675),(604,676),(607,679),(608,680),(609,681),(611,682),(613,683),(615,684),(617,685),(620,688),(622,689),(623,690),(624,691),(625,692),(626,694),(627,695),(629,697),(631,701),(632,702),(633,703),(634,704),(635,705),(637,709),(638,710),(639,711),(640,712),(643,713),(644,715),(646,716),(648,719),(649,720),(650,721),(651,722),(652,723),(654,727),(655,728),(656,729),(657,730),(658,731),(660,735),(661,736),(662,739),(664,740),(666,741),(668,742),(670,743),(672,744),(674,745),(676,746),(678,747),(680,748),(682,749),(684,750),(686,751),(688,752),(690,753),(692,754),(694,755),(696,756),(698,757),(700,758),(702,759),(704,766),(705,767),(706,768),(707,769),(709,770),(710,772),(712,775),(714,776),(715,777),(718,779),(719,780),(721,784),(723,785),(724,786),(725,787),(726,788),(727,789),(728,791),(729,792),(730,793),(732,797),(733,798),(734,799),(735,800),(736,801),(738,805),(739,806),(740,807),(742,810),(744,811),(745,812),(746,813),(747,814),(749,816),(751,820),(753,821),(754,822),(755,823),(757,826),(758,827),(759,828),(760,829),(762,830),(763,832),(765,835),(767,836),(769,837),(770,838),(771,839),(772,840),(773,841),(774,843),(775,844),(777,848),(779,849),(781,850),(782,851),(783,852),(784,853),(785,854),(786,856),(787,857),(789,861),(790,862),(792,863),(794,864),(796,865),(800,866),(802,867),(804,868),(806,869),(808,870),(810,871),(812,872),(814,873),(816,874),(818,875),(820,876),(822,877),(824,878),(826,879),(828,880),(830,881),(832,882),(834,883),(836,884),(838,885),(840,886),(842,887),(844,888),(846,889),(848,890),(850,891),(853,892),(855,895),(857,896),(859,897),(860,898),(861,899),(862,900),(863,901),(864,902),(865,904),(866,905),(867,906),(868,907),(869,908),(871,911),(873,912),(874,913),(875,914),(877,915),(878,917),(879,918),(880,919),(881,920),(882,922),(883,923),(884,924),(885,925),(886,926),(888,929),(889,930),(890,931),(891,932),(892,933),(893,934),(894,935),(895,937),(897,940),(898,941),(899,942),(900,943),(901,944),(902,945),(903,946),(904,947),(906,948),(907,950),(908,951),(909,952),(910,953),(911,954),(912,957),(913,958),(914,960),(915,961),(916,962),(917,963),(918,965),(919,966),(920,968),(921,969),(922,970),(923,971),(924,972),(925,975),(927,978),(928,979),(929,980),(930,981),(931,982),(932,983),(933,985),(935,986),(936,987),(937,989),(938,990),(939,991),(940,992),(941,993),(942,996),(944,997),(946,1000),(947,1001),(948,1002),(949,1003),(950,1004),(951,1005),(953,1009),(954,1010),(955,1011),(956,1012),(957,1013),(959,1015),(961,1019),(962,1020),(963,1021),(964,1022),(965,1023),(967,1024),(968,1026),(970,1029),(971,1030),(972,1031),(973,1032),(974,1033),(975,1034),(978,1035),(981,1036),(984,1037),(987,1038),(990,1039),(991,1040),(992,1041),(993,1042),(995,1043),(996,1044),(998,1046),(999,1048),(1000,1050),(1002,1053),(1003,1054),(1004,1055),(1005,1056),(1007,1060),(1008,1061),(1010,1062),(1012,1063),(1014,1064),(1016,1067),(1017,1068),(1019,1069),(1021,1072),(1022,1073),(1024,1074),(1026,1075),(1028,1076),(1030,1079),(1031,1080),(1033,1081),(1035,1082),(1037,1085),(1038,1086),(1040,1089),(1042,1090),(1043,1091),(1044,1092),(1046,1093),(1048,1094),(1050,1095),(1052,1096),(1054,1097),(1056,1098),(1058,1099),(1059,1100),(1060,1101),(1061,1102),(1062,1103),(1063,1104),(1064,1105),(1065,1107),(1066,1109),(1067,1110),(1068,1111),(1069,1112),(1070,1113),(1071,1115),(1072,1117),(1074,1121),(1075,1122),(1076,1123),(1077,1124),(1079,1125),(1080,1127),(1082,1130),(1083,1131),(1084,1132),(1086,1133),(1088,1136),(1090,1137),(1091,1138),(1092,1139),(1093,1140),(1094,1141),(1095,1142),(1096,1144),(1097,1145),(1098,1146),(1099,1147),(1100,1148),(1101,1149),(1102,1150),(1103,1152),(1104,1153),(1105,1154),(1106,1155),(1107,1156),(1108,1157),(1109,1158),(1110,1159),(1112,1162),(1113,1163),(1114,1164),(1115,1165),(1118,1166),(1119,1167),(1120,1168),(1121,1169),(1124,1170),(1125,1171),(1127,1174),(1128,1175),(1129,1176),(1132,1179),(1134,1180),(1137,1183),(1139,1184),(1141,1185),(1142,1186),(1143,1187),(1145,1191),(1147,1192),(1148,1193),(1149,1194),(1150,1195),(1151,1197),(1152,1198),(1154,1201),(1156,1202),(1158,1203),(1159,1204),(1160,1205),(1161,1206),(1162,1207),(1164,1211),(1166,1212),(1167,1213),(1168,1214),(1169,1215),(1170,1216),(1171,1218),(1172,1219),(1173,1220),(1174,1221),(1175,1223),(1176,1224),(1177,1225),(1178,1226),(1179,1228),(1180,1229),(1181,1230),(1182,1231),(1184,1232),(1185,1234),(1186,1235),(1188,1237),(1189,1238),(1190,1239),(1191,1241),(1192,1243),(1194,1247),(1195,1248),(1197,1249),(1198,1250),(1200,1251),(1202,1252),(1204,1257),(1206,1258),(1207,1259),(1209,1260),(1210,1261),(1211,1262),(1212,1264),(1213,1265),(1214,1266),(1215,1267),(1216,1268),(1218,1269),(1219,1270),(1220,1271),(1221,1272),(1222,1274),(1223,1275),(1224,1277),(1225,1278),(1226,1279),(1227,1280),(1228,1281),(1229,1283),(1230,1284),(1231,1285),(1232,1286),(1233,1287),(1234,1288),(1235,1290),(1237,1292),(1238,1293),(1239,1295),(1240,1296),(1241,1297),(1242,1299),(1243,1300),(1245,1301),(1246,1302),(1247,1304),(1248,1305),(1249,1306),(1250,1307),(1251,1308),(1252,1309),(1253,1310),(1254,1311),(1255,1312),(1256,1313),(1257,1315),(1258,1316),(1259,1317),(1260,1318),(1261,1320),(1263,1321),(1264,1322),(1265,1323),(1266,1324),(1267,1325),(1268,1326),(1269,1328),(1270,1329),(1271,1330),(1272,1332),(1275,1334),(1276,1335),(1277,1336),(1278,1337),(1279,1340),(1280,1341),(1281,1342),(1282,1343),(1285,1344),(1286,1345),(1287,1347),(1288,1348),(1289,1349),(1290,1351),(1291,1352),(1292,1353),(1293,1355),(1294,1356),(1295,1358),(1296,1359),(1297,1360),(1298,1361),(1299,1362),(1300,1363),(1301,1364),(1302,1365),(1303,1366),(1304,1367),(1305,1368),(1306,1370),(1307,1371),(1308,1372),(1309,1374),(1310,1375),(1311,1376),(1312,1377),(1313,1378),(1314,1379),(1315,1380),(1316,1381),(1317,1383),(1318,1385),(1319,1386),(1320,1388),(1321,1389),(1322,1390),(1323,1392),(1324,1393),(1326,1396),(1328,1397),(1329,1398),(1331,1399),(1332,1400),(1333,1401),(1334,1403),(1335,1404),(1336,1405),(1337,1406),(1338,1407),(1340,1408),(1341,1410),(1344,1411),(1347,1412),(1352,1413),(1354,1416),(1356,1417),(1357,1418),(1358,1419),(1359,1420),(1360,1421),(1362,1422),(1363,1423),(1364,1424),(1365,1425),(1366,1426),(1367,1427),(1369,1428),(1370,1429),(1371,1430),(1374,1431),(1376,1433),(1377,1434),(1378,1435),(1379,1436),(1380,1438),(1381,1439),(1382,1440),(1383,1441),(1384,1442),(1386,1444),(1387,1447),(1389,1449),(1390,1452),(1391,1453),(1393,1456),(1395,1457),(1396,1458),(1397,1459),(1398,1460),(1399,1461),(1401,1462),(1402,1463),(1403,1464),(1404,1465),(1405,1466),(1406,1467),(1408,1468),(1409,1469),(1410,1470),(1412,1472),(1413,1474),(1415,1476),(1416,1479),(1417,1480),(1419,1483),(1421,1484),(1422,1485),(1423,1486),(1424,1487),(1425,1488),(1427,1489),(1428,1490),(1429,1491),(1430,1492),(1431,1493),(1432,1494),(1434,1495),(1437,1496),(1438,1497),(1439,1498),(1440,1499),(1441,1500),(1443,1501),(1446,1502),(1448,1504),(1449,1507),(1450,1508),(1452,1511),(1454,1512),(1455,1513),(1456,1514),(1457,1515),(1458,1516),(1460,1517),(1461,1518),(1462,1519),(1463,1520),(1466,1521),(1469,1522),(1472,1523),(1476,1524),(1477,1525),(1478,1526),(1479,1527),(1480,1528),(1482,1529),(1484,1530),(1487,1531),(1489,1533),(1491,1534),(1493,1535),(1496,1536),(1497,1538),(1498,1540),(1499,1541),(1501,1544),(1503,1545),(1504,1546),(1505,1547),(1506,1548),(1507,1549),(1509,1550),(1510,1551),(1511,1552),(1512,1553),(1513,1554),(1514,1555),(1515,1556),(1516,1557),(1517,1558),(1518,1559),(1519,1560),(1520,1561),(1522,1563),(1523,1566),(1524,1567),(1526,1570),(1528,1571),(1529,1572),(1530,1573),(1531,1574),(1532,1575),(1534,1576),(1535,1577),(1536,1578),(1537,1579),(1538,1580),(1539,1581),(1540,1582),(1542,1584),(1543,1587),(1544,1588),(1546,1591),(1548,1592),(1549,1593),(1550,1594),(1551,1595),(1552,1596),(1554,1597),(1555,1598),(1556,1599),(1557,1600),(1558,1601),(1560,1603),(1561,1606),(1562,1607),(1564,1610),(1566,1611),(1567,1612),(1568,1613),(1569,1614),(1570,1615),(1572,1616),(1573,1617),(1574,1618),(1575,1619),(1576,1620),(1577,1621),(1578,1622),(1580,1624),(1581,1627),(1582,1628),(1584,1631),(1586,1632),(1587,1633),(1588,1634),(1589,1635),(1590,1636),(1592,1637),(1593,1638),(1594,1639),(1595,1640),(1596,1641),(1597,1642),(1599,1643),(1600,1644),(1601,1645),(1602,1646),(1604,1648),(1605,1651),(1606,1652),(1608,1655),(1610,1656),(1611,1657),(1612,1658),(1613,1659),(1614,1660),(1616,1661),(1617,1662),(1618,1663),(1619,1664),(1620,1665),(1621,1666),(1623,1667),(1624,1668),(1625,1669),(1626,1670),(1628,1672),(1629,1675),(1630,1676),(1632,1679),(1634,1680),(1635,1681),(1636,1682),(1638,1683),(1639,1684),(1640,1685),(1641,1686),(1642,1687),(1644,1688),(1645,1689),(1646,1690),(1647,1691),(1649,1692),(1650,1693),(1651,1694),(1652,1695),(1653,1697),(1654,1698),(1656,1699),(1657,1700),(1658,1701),(1659,1702),(1660,1703),(1661,1705),(1662,1706),(1664,1709),(1666,1710),(1667,1711),(1668,1712),(1669,1714),(1671,1717),(1673,1718),(1674,1719),(1675,1720),(1676,1721),(1677,1722),(1678,1723),(1679,1724),(1680,1725),(1681,1726),(1682,1727),(1683,1728),(1684,1729),(1685,1730),(1686,1731),(1687,1732),(1688,1733),(1689,1734),(1690,1737),(1691,1739),(1692,1740),(1693,1741),(1694,1742),(1695,1743),(1696,1744),(1698,1745),(1699,1746),(1700,1748),(1701,1749),(1702,1750),(1703,1751),(1704,1752),(1707,1753),(1708,1754),(1709,1755),(1711,1756),(1712,1757),(1713,1759),(1714,1760),(1715,1761),(1716,1762),(1717,1763),(1718,1764),(1720,1765),(1721,1766),(1722,1769),(1723,1770),(1724,1771),(1726,1772),(1727,1773),(1728,1775),(1729,1777),(1730,1778),(1731,1779),(1732,1780),(1733,1781),(1735,1782),(1736,1783),(1737,1784),(1739,1786),(1740,1787),(1743,1789),(1744,1791),(1745,1792),(1747,1796),(1749,1797),(1750,1798),(1751,1799),(1752,1800),(1753,1801),(1754,1802),(1755,1803),(1756,1804),(1757,1805),(1758,1806),(1761,1808),(1762,1809),(1765,1811),(1766,1812),(1767,1813),(1768,1814),(1770,1815),(1771,1817),(1772,1818),(1773,1819),(1776,1820),(1778,1822),(1779,1823),(1780,1825),(1781,1827),(1782,1828),(1783,1829),(1786,1830),(1788,1831),(1789,1832),(1790,1833),(1793,1834),(1794,1835),(1795,1836),(1798,1837),(1799,1838),(1800,1839),(1801,1842),(1802,1844),(1805,1845),(1806,1846),(1807,1848),(1808,1849),(1809,1850),(1810,1851),(1811,1852),(1812,1854),(1816,1855),(1820,1856),(1821,1857),(1822,1858),(1823,1859),(1824,1860),(1825,1861),(1826,1862),(1827,1863),(1828,1864),(1829,1865),(1830,1869),(1834,1870),(1835,1871),(1836,1872),(1837,1873),(1839,1878),(1840,1879),(1841,1880),(1842,1881),(1844,1882),(1845,1884),(1847,1887),(1848,1888),(1849,1889),(1850,1890),(1853,1891),(1854,1892),(1856,1895),(1858,1896),(1860,1897),(1861,1898),(1863,1899),(1865,1900),(1867,1901),(1869,1902),(1871,1903),(1873,1904),(1875,1905),(1877,1906),(1879,1907),(1881,1908),(1883,1909),(1885,1910),(1886,1911),(1887,1912),(1888,1913),(1889,1915),(1890,1916),(1891,1917),(1892,1918),(1893,1919),(1894,1920),(1895,1921),(1896,1922),(1897,1923),(1898,1924),(1899,1925),(1900,1926),(1901,1928),(1902,1929),(1903,1930),(1904,1931),(1905,1932),(1906,1933),(1907,1934),(1908,1935),(1909,1936),(1910,1937),(1911,1938),(1912,1939),(1913,1941),(1914,1942),(1915,1943),(1916,1944),(1917,1945),(1918,1946),(1919,1947),(1920,1948),(1921,1949),(1922,1950),(1923,1951),(1924,1952),(1925,1954),(1926,1955),(1927,1956),(1928,1957),(1929,1958),(1930,1959),(1931,1960),(1933,1963),(1934,1964),(1935,1965),(1939,1966),(1940,1967),(1943,1968),(1944,1969),(1945,1970),(1946,1971),(1947,1972),(1950,1973),(1951,1974),(1952,1975),(1953,1976),(1954,1977),(1956,1980),(1958,1981),(1959,1982),(1961,1983),(1962,1984),(1963,1985),(1964,1986),(1965,1987),(1966,1988),(1967,1989),(1968,1990),(1969,1991),(1970,1992),(1971,1993),(1972,1994),(1973,1995),(1974,1996),(1975,1997),(1976,1998),(1977,1999),(1978,2000),(1979,2001),(1980,2002),(1982,2006),(1984,2007),(1985,2008),(1986,2009),(1987,2010),(1988,2011),(1989,2012),(1990,2013),(1991,2014),(1992,2015),(1993,2016),(1994,2017),(1995,2018),(1996,2020),(1997,2021),(1998,2022),(1999,2023),(2000,2024),(2001,2025),(2002,2026),(2003,2027),(2004,2028),(2005,2029),(2006,2030),(2007,2032),(2008,2033),(2009,2034),(2010,2035),(2011,2036),(2012,2037),(2014,2038),(2015,2039),(2016,2040),(2017,2041),(2018,2042),(2019,2044),(2020,2045),(2021,2046),(2022,2047),(2023,2048),(2024,2049),(2025,2050),(2026,2051),(2027,2052),(2028,2053),(2031,2055),(2032,2058),(2033,2059),(2034,2060),(2035,2061),(2036,2062),(2037,2064),(2038,2065),(2040,2066),(2041,2067),(2042,2068),(2043,2069),(2044,2070),(2045,2071),(2046,2072),(2048,2074),(2049,2075),(2050,2076),(2051,2077),(2052,2078),(2053,2079),(2054,2080),(2056,2082),(2057,2083),(2058,2084),(2059,2085),(2060,2086),(2061,2087),(2062,2088),(2063,2089),(2066,2091),(2067,2092),(2070,2094),(2071,2095),(2072,2096),(2073,2097),(2075,2098),(2076,2100),(2080,2101),(2082,2102),(2083,2104),(2084,2105),(2085,2106),(2087,2107),(2088,2108),(2089,2109),(2090,2110),(2091,2111),(2092,2112),(2093,2113),(2094,2116),(2095,2118),(2096,2119),(2097,2121),(2099,2122),(2100,2123),(2101,2124),(2103,2128),(2104,2129),(2105,2130),(2106,2131),(2107,2132),(2108,2134),(2109,2135),(2110,2136),(2111,2137),(2112,2138),(2113,2139),(2114,2140),(2115,2141),(2116,2142),(2117,2143),(2118,2144),(2119,2146),(2120,2147),(2121,2148),(2123,2149),(2124,2152),(2125,2153),(2126,2154),(2127,2155),(2129,2156),(2130,2158),(2131,2159),(2132,2160),(2133,2161),(2134,2162),(2135,2164),(2136,2166),(2137,2167),(2138,2168),(2139,2169),(2140,2170),(2141,2172),(2142,2175),(2143,2176),(2144,2177),(2145,2178),(2146,2179),(2147,2180),(2149,2181),(2150,2183),(2151,2184),(2152,2185),(2153,2186),(2156,2187),(2157,2188),(2159,2189),(2160,2190),(2161,2192),(2162,2193),(2163,2195),(2164,2196),(2165,2197),(2166,2198),(2167,2199),(2169,2200),(2171,2201),(2172,2202),(2174,2203),(2175,2204),(2176,2205),(2177,2207),(2178,2208),(2179,2209),(2180,2210),(2181,2211),(2182,2212),(2183,2213),(2184,2214),(2185,2216),(2186,2217),(2187,2218),(2188,2219),(2189,2220),(2190,2221),(2192,2222),(2193,2223),(2194,2224),(2195,2226),(2196,2227),(2197,2229),(2198,2230),(2202,2231),(2205,2232),(2207,2233),(2209,2234),(2213,2235),(2215,2236),(2216,2237),(2217,2238),(2218,2239),(2222,2240),(2225,2241),(2227,2242),(2229,2243),(2230,2244),(2231,2245),(2232,2246),(2233,2247),(2234,2248),(2235,2249),(2236,2250),(2237,2252),(2238,2253),(2240,2254),(2241,2255),(2242,2256),(2243,2257),(2244,2258),(2245,2260),(2246,2264),(2248,2267),(2249,2268),(2251,2269),(2253,2270),(2255,2271),(2257,2272),(2259,2275),(2260,2276),(2262,2277),(2264,2278),(2266,2279),(2268,2280),(2270,2283),(2272,2284),(2273,2285),(2278,2286),(2279,2288),(2280,2289),(2281,2290),(2282,2291),(2283,2292),(2284,2293),(2285,2294),(2286,2295),(2287,2297),(2288,2298),(2291,2299),(2292,2300),(2293,2301),(2294,2302),(2296,2304),(2297,2305),(2298,2306),(2299,2307),(2301,2311),(2303,2312),(2304,2313),(2305,2314),(2306,2315),(2307,2316),(2308,2317),(2310,2320),(2312,2321),(2313,2322),(2316,2323),(2322,2326),(2323,2327),(2325,2328),(2327,2331),(2328,2332),(2330,2333),(2332,2336),(2333,2337),(2335,2338),(2337,2341),(2338,2342),(2339,2343),(2340,2344),(2342,2346),(2344,2350),(2345,2351),(2347,2354),(2349,2355),(2350,2356),(2351,2357),(2352,2358),(2353,2359),(2355,2361),(2356,2363),(2357,2365),(2358,2366),(2359,2367),(2360,2368),(2361,2369),(2362,2370),(2363,2371),(2364,2372),(2365,2373),(2366,2374),(2367,2375),(2368,2377),(2370,2379),(2371,2381),(2372,2383),(2373,2384),(2374,2385),(2375,2386),(2376,2387),(2378,2388),(2380,2389),(2381,2391),(2382,2392),(2383,2393),(2384,2394),(2385,2395),(2386,2396),(2387,2397),(2388,2398),(2389,2399),(2390,2401),(2391,2402),(2392,2404),(2393,2405),(2394,2406),(2395,2408),(2396,2409),(2397,2410),(2398,2412),(2399,2413),(2401,2414),(2402,2416),(2403,2417),(2404,2418),(2405,2419),(2407,2420),(2408,2422),(2410,2423),(2411,2425),(2412,2428),(2413,2431),(2414,2432),(2415,2433),(2416,2434),(2417,2435),(2418,2436),(2419,2437),(2420,2438),(2421,2439),(2423,2440),(2425,2442),(2426,2443),(2427,2444),(2428,2445),(2429,2447),(2430,2448),(2431,2449),(2432,2450),(2433,2451),(2434,2452),(2435,2455),(2436,2456),(2437,2457),(2438,2458),(2439,2459),(2440,2460),(2441,2462),(2442,2463),(2443,2464),(2444,2467),(2445,2468),(2446,2469),(2447,2470),(2448,2471),(2451,2472),(2453,2474),(2454,2475),(2455,2476),(2456,2477),(2457,2478),(2458,2480),(2459,2481),(2460,2482),(2461,2483),(2462,2484),(2463,2485),(2464,2486),(2465,2487),(2466,2488),(2467,2489),(2468,2490),(2469,2491),(2470,2492),(2471,2493),(2474,2494),(2475,2495),(2477,2496),(2478,2497),(2479,2498),(2480,2500),(2481,2501),(2482,2502),(2483,2503),(2484,2504),(2485,2505),(2486,2506),(2487,2507),(2488,2508),(2491,2509),(2492,2510),(2494,2511),(2495,2512),(2496,2513),(2498,2516),(2499,2517),(2500,2518),(2502,2519),(2503,2520),(2504,2521),(2507,2522),(2508,2523),(2509,2524),(2510,2525),(2511,2526),(2513,2527),(2514,2528),(2515,2529),(2516,2532),(2518,2533),(2519,2534),(2520,2535),(2521,2536),(2522,2537),(2523,2538),(2524,2539),(2527,2540),(2530,2541),(2531,2542),(2534,2543),(2535,2545),(2536,2546),(2537,2547),(2538,2548),(2539,2550),(2540,2551),(2541,2552),(2542,2553),(2543,2554),(2544,2555),(2546,2557),(2547,2558),(2550,2559),(2554,2560),(2557,2561),(2559,2563),(2561,2565),(2562,2566),(2563,2567),(2564,2568),(2565,2569),(2568,2570),(2569,2571),(2570,2572),(2571,2573),(2572,2574),(2574,2575),(2576,2576),(2579,2577),(2581,2579),(2583,2580),(2586,2581),(2587,2584),(2588,2585),(2589,2589),(2590,2590),(2591,2591),(2592,2592),(2593,2593),(2594,2594),(2596,2596),(2597,2597),(2598,2599),(2600,2600),(2602,2601),(2603,2602),(2604,2603),(2605,2604),(2606,2605),(2607,2609),(2608,2610),(2609,2611),(2610,2612),(2611,2613),(2612,2614),(2613,2615),(2614,2616),(2615,2617),(2616,2618),(2618,2619),(2619,2621),(2620,2622),(2621,2623),(2623,2624),(2624,2626),(2625,2627),(2627,2629),(2628,2630),(2630,2631),(2631,2633),(2632,2635),(2634,2636),(2635,2637),(2636,2638),(2637,2639),(2639,2640),(2641,2641),(2642,2643),(2643,2644),(2644,2645),(2645,2646),(2646,2647),(2647,2648),(2648,2649),(2649,2650),(2650,2652),(2651,2653),(2653,2654),(2654,2656),(2655,2657),(2656,2658),(2657,2659),(2659,2660),(2660,2662),(2662,2663),(2663,2665),(2664,2667),(2665,2668),(2666,2669),(2667,2671),(2668,2672),(2669,2673),(2670,2674),(2671,2675),(2672,2676),(2673,2677),(2675,2678),(2676,2679),(2677,2680),(2678,2682),(2679,2683),(2680,2684),(2681,2685),(2682,2686),(2683,2687),(2684,2688),(2685,2689),(2686,2690),(2687,2691),(2688,2692),(2690,2693),(2693,2695),(2694,2697),(2695,2699),(2696,2700),(2697,2701),(2698,2702),(2699,2703),(2700,2704),(2701,2705),(2702,2706),(2703,2707),(2704,2708),(2705,2709),(2706,2710),(2707,2711),(2709,2712),(2710,2713),(2711,2715),(2712,2717),(2713,2719),(2714,2720),(2715,2724),(2716,2725),(2717,2726),(2718,2727),(2719,2728),(2720,2729),(2722,2730),(2725,2731),(2726,2732),(2727,2733),(2728,2735),(2729,2736),(2730,2737),(2731,2738),(2732,2739),(2733,2740),(2734,2741),(2735,2742),(2736,2743),(2737,2744),(2740,2745),(2743,2747),(2745,2748),(2746,2749),(2747,2750),(2748,2753),(2751,2754),(2752,2755),(2753,2756),(2754,2759),(2755,2760),(2756,2761),(2757,2762),(2758,2763),(2759,2764),(2760,2765),(2761,2766),(2762,2768),(2763,2769),(2764,2770),(2765,2771),(2766,2772),(2767,2773),(2768,2774),(2769,2775),(2770,2776),(2771,2777),(2772,2778),(2773,2781),(2774,2782),(2775,2783),(2776,2787),(2777,2788),(2779,2789),(2783,2790),(2787,2791),(2791,2792),(2795,2793),(2799,2794),(2803,2795),(2804,2796),(2806,2797),(2810,2798),(2814,2799),(2818,2800),(2822,2801),(2826,2802),(2830,2803),(2834,2804),(2838,2805),(2842,2806),(2846,2807),(2850,2808),(2854,2809),(2858,2810),(2862,2812),(2863,2813),(2864,2814),(2866,2818),(2867,2819),(2868,2820),(2869,2821),(2870,2822),(2871,2823),(2872,2824),(2873,2825),(2874,2826),(2875,2828),(2877,2834),(2878,2835),(2879,2836),(2880,2837),(2882,2838),(2883,2840),(2885,2843),(2887,2844),(2888,2845),(2889,2846),(2890,2847),(2891,2848),(2892,2849),(2893,2850),(2894,2852),(2895,2853),(2896,2854),(2897,2855),(2898,2856),(2899,2857),(2901,2860),(2903,2861),(2904,2862),(2905,2863),(2906,2864),(2907,2865),(2908,2867),(2909,2868),(2910,2869),(2911,2870),(2912,2871),(2914,2874),(2915,2875),(2917,2876),(2919,2879),(2920,2880),(2921,2881),(2922,2882),(2923,2883),(2924,2884),(2925,2886),(2927,2889),(2928,2890),(2930,2891),(2932,2892),(2934,2895),(2935,2896),(2936,2897),(2938,2899),(2939,2900),(2940,2901),(2942,2905),(2943,2906),(2944,2907),(2949,2908),(2951,2910),(2956,2911),(2957,2912),(2958,2913),(2960,2917),(2962,2918),(2963,2919),(2964,2920),(2965,2922),(2967,2925),(2968,2926),(2970,2927),(2972,2928),(2974,2929),(2976,2930),(2978,2933),(2979,2934),(2981,2935),(2983,2936),(2985,2939),(2986,2940),(2988,2943),(2989,2944),(2991,2947),(2992,2948),(2994,2949),(2996,2950),(2998,2953),(2999,2954),(3001,2955),(3003,2956),(3005,2957),(3007,2958),(3009,2959),(3011,2960),(3013,2963),(3014,2964),(3016,2965),(3018,2966),(3019,2967),(3021,2968),(3023,2969),(3025,2970),(3027,2971),(3029,2974),(3030,2975),(3032,2978),(3033,2979),(3035,2982),(3036,2983),(3038,2986),(3039,2987),(3041,2990),(3042,2991),(3044,2994),(3045,2995),(3046,2996),(3047,2997),(3048,2998),(3049,3000),(3051,3003),(3052,3004),(3054,3005),(3055,3006),(3057,3007),(3059,3008),(3061,3009),(3063,3010),(3065,3011),(3067,3012),(3069,3013),(3070,3014),(3071,3015),(3072,3016),(3074,3017),(3076,3018),(3078,3019),(3079,3021),(3081,3024),(3082,3025),(3083,3026),(3084,3027),(3085,3029),(3086,3030),(3087,3031),(3089,3034),(3090,3035),(3091,3036),(3092,3037),(3093,3039),(3098,3040),(3099,3041),(3100,3042),(3102,3045),(3103,3046),(3105,3047),(3107,3048),(3109,3049),(3111,3052),(3112,3053),(3114,3054),(3116,3055),(3118,3056),(3120,3059),(3121,3060),(3123,3061),(3126,3062),(3128,3065),(3129,3066),(3131,3067),(3134,3068),(3136,3071),(3137,3072),(3138,3073),(3144,3074),(3145,3076),(3146,3077),(3151,3078),(3152,3080),(3153,3081),(3157,3082),(3158,3084),(3161,3085),(3165,3088),(3166,3089),(3167,3090),(3168,3091),(3169,3092),(3174,3093),(3175,3095),(3176,3096),(3180,3097),(3181,3100),(3185,3101),(3186,3102),(3188,3105),(3189,3106),(3190,3107),(3191,3108),(3195,3109),(3196,3110),(3197,3111),(3198,3113),(3199,3114),(3202,3115),(3203,3116),(3204,3117),(3205,3119),(3206,3120),(3208,3121),(3209,3122),(3210,3123),(3211,3125),(3212,3126),(3213,3127),(3214,3128),(3215,3129),(3217,3130),(3218,3131),(3222,3133),(3226,3134),(3228,3136),(3229,3137),(3230,3139),(3231,3140),(3233,3141),(3235,3142),(3239,3143),(3240,3145),(3241,3146),(3246,3147),(3247,3148),(3249,3151),(3250,3152),(3251,3153),(3255,3154),(3256,3155),(3258,3156),(3259,3157),(3261,3160),(3263,3161),(3264,3162),(3265,3163),(3267,3164),(3268,3166),(3269,3167),(3270,3168),(3271,3170),(3272,3171),(3273,3172),(3275,3175),(3277,3176),(3278,3177),(3279,3178),(3282,3179),(3283,3180),(3284,3181),(3286,3182),(3288,3185),(3289,3186),(3290,3187),(3291,3188),(3292,3190),(3293,3191),(3294,3192),(3298,3194),(3303,3198),(3304,3199),(3306,3202),(3307,3203),(3309,3207),(3310,3208),(3312,3209),(3314,3210),(3316,3214),(3317,3215),(3319,3216),(3321,3217),(3322,3218),(3323,3219),(3325,3220),(3326,3221),(3327,3222),(3328,3223),(3329,3224),(3330,3225),(3331,3226),(3333,3227),(3335,3228),(3336,3230),(3337,3231),(3338,3232),(3339,3233),(3340,3234),(3341,3235),(3342,3236),(3344,3237),(3346,3239),(3348,3242),(3349,3243),(3351,3244),(3353,3245),(3354,3246),(3355,3247),(3356,3248),(3357,3249),(3358,3250),(3360,3251),(3361,3253),(3363,3254),(3365,3255),(3367,3259),(3368,3260),(3370,3263),(3371,3264),(3373,3265),(3375,3268),(3376,3269),(3378,3270),(3379,3271),(3381,3272),(3383,3275),(3384,3276),(3385,3277),(3386,3278),(3388,3279),(3390,3280),(3391,3282),(3393,3283),(3395,3286),(3396,3287),(3398,3288),(3399,3289),(3400,3290),(3402,3291),(3404,3292),(3405,3294),(3407,3295),(3408,3296),(3410,3299),(3411,3300),(3413,3301),(3415,3302),(3417,3305),(3418,3306),(3420,3307),(3422,3308),(3424,3311),(3425,3312),(3427,3313),(3429,3314),(3431,3317),(3432,3318),(3434,3319),(3436,3322),(3437,3323),(3438,3324),(3440,3325),(3442,3326),(3444,3329),(3446,3330),(3447,3331),(3448,3332),(3449,3333),(3451,3335),(3452,3336),(3453,3337),(3455,3341),(3456,3342),(3457,3343),(3458,3344),(3459,3345),(3460,3346),(3461,3347),(3462,3348),(3463,3350),(3465,3354),(3466,3355),(3467,3356),(3468,3357),(3469,3358),(3470,3359),(3471,3360),(3472,3361),(3473,3363),(3475,3367),(3476,3368),(3481,3369),(3484,3370),(3486,3371),(3487,3372),(3488,3373),(3490,3375),(3491,3376),(3492,3377),(3494,3381),(3495,3382),(3498,3383),(3501,3384),(3502,3385),(3503,3386),(3504,3387),(3506,3389),(3507,3390),(3508,3391),(3510,3395),(3511,3396),(3516,3397),(3519,3398),(3521,3399),(3522,3400),(3523,3401),(3525,3403),(3526,3404),(3527,3405),(3529,3409),(3530,3410),(3533,3411),(3536,3412),(3537,3413),(3538,3414),(3539,3415),(3541,3417),(3542,3418),(3543,3419),(3545,3424),(3547,3425),(3548,3426),(3549,3427),(3550,3428),(3554,3429),(3555,3430),(3556,3431),(3562,3432),(3564,3434),(3565,3435),(3566,3436),(3567,3437),(3569,3440),(3570,3441),(3574,3442),(3575,3443),(3576,3444),(3579,3445),(3580,3446),(3581,3447),(3586,3448),(3590,3449),(3592,3451),(3593,3452),(3594,3453),(3595,3454),(3596,3455),(3597,3456),(3598,3457),(3599,3458),(3600,3459),(3602,3464),(3603,3465),(3604,3466),(3605,3467),(3606,3468),(3609,3469),(3610,3470),(3616,3472),(3621,3473),(3622,3474),(3625,3477),(3626,3478),(3629,3479),(3630,3480),(3633,3481),(3634,3482),(3642,3484),(3643,3485),(3648,3486),(3649,3487),(3651,3488),(3653,3489),(3656,3495),(3658,3496),(3659,3497),(3660,3498),(3661,3500),(3662,3501),(3663,3502),(3664,3503),(3666,3506),(3668,3507),(3670,3508),(3671,3509),(3672,3510),(3673,3511),(3675,3512),(3677,3513),(3679,3517),(3681,3518),(3682,3519),(3683,3520),(3684,3522),(3685,3523),(3688,3524),(3691,3525),(3692,3526),(3694,3527),(3695,3528),(3698,3529),(3699,3530),(3701,3531),(3704,3532),(3705,3533),(3706,3535),(3707,3536),(3709,3537),(3712,3538),(3713,3539),(3714,3541),(3715,3542),(3716,3543),(3719,3544),(3720,3545),(3722,3546),(3725,3547),(3726,3548),(3727,3550),(3728,3551),(3733,3552),(3736,3553),(3737,3554),(3738,3555),(3743,3557),(3744,3559),(3745,3560),(3746,3561),(3747,3563),(3748,3564),(3750,3565),(3751,3566),(3752,3567),(3753,3568),(3754,3569),(3755,3571),(3756,3572),(3757,3573),(3758,3574),(3763,3575),(3764,3577),(3765,3578),(3766,3579),(3767,3580),(3768,3581),(3769,3583),(3770,3584),(3772,3587),(3773,3588),(3774,3589),(3777,3590),(3778,3591),(3779,3593),(3780,3594),(3781,3595),(3782,3596),(3783,3598),(3784,3599),(3786,3600),(3787,3601),(3788,3602),(3789,3604),(3790,3605),(3791,3606),(3796,3607),(3797,3609),(3798,3610),(3800,3612),(3802,3616),(3803,3617),(3804,3618),(3805,3619),(3809,3620),(3810,3621),(3811,3622),(3815,3623),(3816,3624),(3817,3625),(3818,3627),(3819,3628),(3822,3629),(3823,3630),(3824,3631),(3825,3632),(3829,3633),(3830,3634),(3831,3636),(3832,3637),(3833,3638),(3834,3639),(3835,3640),(3836,3641),(3837,3642),(3839,3643),(3840,3644),(3845,3645),(3846,3646),(3848,3647),(3849,3648),(3850,3649),(3855,3650),(3856,3651),(3859,3652),(3864,3653),(3866,3655),(3868,3656),(3870,3658),(3871,3659),(3873,3660),(3877,3661),(3878,3662),(3880,3663),(3881,3665),(3882,3666),(3886,3667),(3887,3668),(3888,3669),(3890,3670),(3894,3671),(3895,3672),(3897,3673),(3899,3677),(3901,3678),(3902,3679),(3903,3680),(3904,3681),(3905,3682),(3906,3683),(3907,3684),(3908,3685),(3909,3687),(3910,3688),(3911,3689),(3912,3690),(3915,3691),(3916,3692),(3921,3693),(3926,3694),(3929,3695),(3931,3696),(3933,3697),(3934,3698),(3937,3699),(3940,3700),(3942,3701),(3947,3702),(3948,3703),(3949,3705),(3950,3706),(3952,3707),(3953,3708),(3954,3709),(3955,3710),(3959,3711),(3961,3712),(3962,3713),(3967,3714),(3972,3715),(3975,3716),(3977,3717),(3978,3718),(3979,3719),(3980,3720),(3983,3721),(3985,3722),(3988,3723),(3993,3724),(3994,3725),(3995,3727),(3996,3728),(3997,3729),(3998,3730),(3999,3731),(4002,3732),(4003,3733),(4005,3734),(4010,3735),(4015,3736),(4018,3737),(4023,3738),(4027,3739),(4028,3740),(4031,3741),(4032,3742),(4034,3743),(4039,3744),(4044,3745),(4047,3746),(4052,3747),(4056,3748),(4057,3749),(4060,3750),(4061,3751),(4063,3752),(4068,3753),(4073,3754),(4076,3755),(4081,3756),(4084,3757),(4089,3759),(4092,3760),(4093,3761),(4098,3762),(4103,3763),(4106,3764),(4111,3765),(4112,3767),(4113,3768),(4114,3769),(4116,3770),(4117,3771),(4118,3772),(4119,3773),(4120,3774),(4121,3775),(4123,3776),(4124,3777),(4125,3778),(4127,3783),(4129,3784),(4130,3785),(4131,3786),(4132,3787),(4133,3788),(4134,3789),(4135,3790),(4136,3791),(4137,3792),(4138,3793),(4139,3794),(4140,3795),(4141,3797),(4142,3798),(4143,3799),(4144,3800),(4145,3801),(4148,3802),(4149,3804),(4150,3805),(4156,3806),(4157,3808),(4158,3809),(4159,3810),(4160,3811),(4161,3812),(4164,3813),(4165,3814),(4166,3815),(4167,3816),(4168,3817),(4169,3818),(4175,3820),(4184,3821),(4186,3822),(4187,3823),(4190,3824),(4193,3825),(4195,3826),(4200,3827),(4201,3828),(4202,3831),(4203,3832),(4205,3833),(4206,3834),(4207,3835),(4208,3836),(4209,3838),(4210,3839),(4212,3840),(4214,3841),(4215,3842),(4216,3843),(4217,3844),(4229,3845),(4241,3846),(4253,3847),(4254,3848),(4255,3849),(4263,3851),(4271,3854),(4272,3855),(4273,3856),(4274,3857),(4275,3858),(4281,3860),(4290,3861),(4292,3862),(4293,3863),(4296,3864),(4298,3865),(4301,3866),(4306,3867),(4307,3868),(4308,3871),(4309,3872),(4310,3873),(4311,3874),(4312,3875),(4316,3876),(4317,3877),(4320,3878),(4324,3879),(4327,3881),(4331,3883),(4332,3884),(4333,3885),(4337,3886),(4338,3887),(4341,3888),(4345,3889),(4348,3891),(4352,3893),(4353,3894),(4354,3895),(4358,3896),(4359,3897),(4362,3898),(4366,3899),(4369,3901),(4373,3903),(4374,3904),(4380,3905),(4386,3906),(4392,3907),(4393,3908),(4394,3909),(4400,3910),(4401,3911),(4402,3912),(4403,3913),(4412,3914),(4413,3915),(4414,3916),(4418,3917),(4419,3918),(4423,3919),(4427,3920),(4430,3922),(4434,3924),(4435,3925),(4436,3926),(4445,3927),(4446,3928),(4447,3929),(4451,3930),(4452,3931),(4456,3932),(4460,3933),(4463,3935),(4467,3937),(4468,3938),(4472,3939),(4473,3940),(4478,3942),(4482,3944),(4483,3946),(4484,3947),(4485,3948),(4487,3949),(4488,3950),(4490,3953),(4491,3954),(4492,3955),(4493,3956),(4494,3957),(4495,3960),(4496,3961),(4497,3962),(4503,3964),(4512,3965),(4513,3966),(4514,3968),(4515,3969),(4516,3970),(4518,3971),(4519,3972),(4520,3973),(4521,3974),(4522,3975),(4523,3976),(4525,3977),(4526,3978),(4527,3979),(4529,3982),(4531,3983),(4532,3984),(4533,3985),(4534,3986),(4535,3987),(4536,3988),(4537,3989),(4538,3990),(4539,3991),(4540,3992),(4541,3993),(4542,3994),(4543,3995),(4544,3996),(4545,3997),(4546,3998),(4547,3999),(4548,4000),(4549,4001),(4550,4002),(4551,4003),(4552,4005),(4555,4006),(4557,4007),(4559,4008),(4561,4009),(4564,4010),(4567,4011),(4570,4012),(4575,4013),(4579,4014),(4582,4015),(4583,4016),(4584,4017),(4585,4018),(4586,4019),(4587,4020),(4588,4021),(4589,4022),(4590,4024),(4591,4026),(4593,4027),(4594,4028),(4595,4029),(4596,4030),(4597,4032),(4598,4033),(4599,4034),(4600,4035),(4601,4036),(4602,4037),(4603,4038),(4604,4039),(4605,4040),(4606,4041),(4607,4042),(4608,4043),(4609,4044),(4610,4045),(4611,4046),(4612,4047),(4613,4049),(4614,4051),(4616,4052),(4618,4053),(4620,4054),(4622,4055),(4624,4056),(4626,4057),(4628,4060),(4629,4061),(4634,4064),(4635,4065),(4640,4066),(4645,4067),(4646,4068),(4647,4069),(4651,4070),(4655,4071),(4661,4072),(4665,4075),(4666,4076),(4669,4077),(4672,4078),(4673,4079),(4674,4080),(4676,4081),(4678,4082),(4681,4083),(4683,4087),(4684,4088),(4685,4089),(4686,4090),(4688,4091),(4689,4093),(4691,4096),(4692,4097),(4693,4098),(4694,4099),(4696,4100),(4697,4102),(4699,4105),(4700,4106),(4701,4107),(4702,4108),(4704,4109),(4705,4111),(4707,4114),(4709,4115),(4711,4116),(4712,4117),(4713,4118),(4714,4120),(4716,4123),(4720,4124),(4721,4125),(4722,4126),(4723,4127),(4724,4128),(4725,4129),(4726,4130),(4727,4131),(4730,4132),(4733,4133),(4734,4134),(4735,4135),(4736,4136),(4737,4137),(4738,4138),(4739,4140),(4740,4141),(4744,4144),(4748,4145),(4749,4146),(4750,4147),(4751,4148),(4752,4149),(4753,4150),(4754,4151),(4755,4152),(4758,4153),(4761,4154),(4762,4155),(4763,4156),(4764,4157),(4765,4158),(4766,4159),(4767,4161),(4768,4162),(4772,4165),(4774,4166),(4775,4167),(4776,4168),(4777,4170),(4779,4173),(4780,4174),(4781,4175),(4785,4178),(4788,4179),(4791,4180),(4794,4181),(4796,4182),(4799,4183),(4805,4186),(4806,4187),(4807,4188),(4811,4191),(4812,4192),(4813,4193),(4817,4196),(4818,4197),(4821,4198),(4824,4199),(4825,4200),(4826,4201),(4828,4202),(4830,4203),(4833,4204),(4835,4207),(4837,4208),(4838,4209),(4839,4210),(4840,4211),(4842,4212),(4844,4213),(4846,4214),(4848,4215),(4850,4217),(4851,4218),(4852,4219),(4853,4220),(4854,4221),(4855,4222),(4856,4223),(4857,4224),(4858,4225),(4859,4226),(4860,4227),(4861,4228),(4862,4229),(4863,4230),(4864,4231),(4865,4233),(4866,4234),(4867,4235),(4868,4236),(4869,4237),(4870,4238),(4871,4239),(4872,4240),(4873,4241),(4874,4242),(4875,4243),(4876,4244),(4877,4245),(4879,4247),(4880,4248),(4881,4249),(4882,4251),(4883,4252),(4886,4255),(4887,4256),(4889,4259),(4890,4260),(4891,4261),(4892,4262),(4894,4263),(4895,4265),(4897,4268),(4898,4269),(4899,4270),(4900,4271),(4902,4272),(4903,4274),(4905,4277),(4907,4278),(4908,4279),(4909,4280),(4910,4281),(4911,4282),(4912,4283),(4913,4284),(4915,4285),(4916,4287),(4917,4288),(4918,4289),(4920,4290),(4922,4291),(4923,4293),(4924,4294),(4925,4295),(4926,4296),(4927,4297),(4930,4298),(4931,4300),(4933,4301),(4934,4302),(4935,4304),(4936,4305),(4937,4306),(4938,4307),(4939,4308),(4940,4309),(4942,4310),(4943,4311),(4944,4312),(4945,4313),(4946,4314),(4947,4315),(4948,4316),(4949,4317),(4950,4318),(4951,4319),(4952,4321),(4953,4322),(4954,4323),(4956,4324),(4957,4325),(4958,4326),(4959,4327),(4960,4328),(4961,4329),(4962,4330),(4963,4332),(4965,4335),(4966,4337),(4967,4338),(4968,4339),(4969,4342),(4973,4343),(4974,4344),(4975,4345),(4976,4347),(4978,4348),(4980,4352),(4981,4353),(4982,4354),(4983,4355),(4985,4357),(4986,4358),(4988,4359),(4990,4362),(4991,4363),(4992,4364),(4993,4365),(4994,4366),(4996,4368),(4997,4369),(4999,4370),(5000,4371),(5002,4372),(5004,4375),(5005,4376),(5006,4377),(5008,4378),(5009,4379),(5011,4380),(5013,4383),(5015,4384),(5016,4385),(5017,4386),(5018,4387),(5019,4388),(5020,4389),(5021,4390),(5022,4391),(5023,4392),(5024,4393),(5025,4394),(5026,4395),(5027,4397),(5028,4398),(5029,4399),(5030,4400),(5031,4401),(5032,4402),(5033,4404),(5034,4405),(5035,4406),(5036,4407),(5037,4408),(5038,4409),(5039,4410),(5041,4413),(5042,4414),(5043,4415),(5044,4416),(5045,4418),(5046,4419),(5048,4420),(5049,4421),(5050,4422),(5052,4424),(5053,4426),(5055,4429),(5057,4430),(5058,4431),(5059,4432),(5060,4433),(5061,4434),(5064,4435),(5065,4436),(5066,4437),(5067,4438),(5068,4439),(5069,4440),(5070,4441),(5071,4442),(5072,4443),(5073,4444),(5074,4445),(5075,4446),(5076,4447),(5077,4448),(5078,4449),(5079,4450),(5080,4451),(5081,4452),(5082,4453),(5083,4455),(5084,4456),(5085,4457),(5086,4458),(5087,4459),(5088,4461),(5089,4462),(5091,4463),(5092,4464),(5093,4465),(5094,4467),(5095,4468),(5097,4469),(5098,4470),(5099,4471),(5100,4473),(5101,4474),(5103,4475),(5104,4476),(5105,4477),(5106,4479),(5107,4480),(5108,4481),(5109,4482),(5110,4484),(5111,4485),(5112,4486),(5113,4488),(5114,4489),(5115,4490),(5116,4492),(5117,4493),(5119,4494),(5122,4495),(5123,4496),(5124,4497),(5125,4498),(5127,4499),(5128,4500),(5130,4501),(5132,4502),(5133,4505),(5134,4507),(5135,4508),(5136,4509),(5137,4510),(5138,4511),(5139,4512),(5140,4513),(5141,4514),(5142,4515),(5143,4517),(5144,4518),(5145,4521),(5146,4522),(5147,4523),(5148,4525),(5149,4526),(5150,4527),(5151,4529),(5152,4530),(5153,4531),(5154,4532),(5155,4533),(5156,4534),(5157,4535),(5158,4536),(5159,4538),(5160,4539),(5161,4540),(5162,4541),(5163,4542),(5164,4544),(5166,4547),(5167,4548),(5168,4549),(5169,4550),(5170,4551),(5171,4552),(5174,4553),(5175,4555),(5176,4556),(5177,4557),(5178,4558),(5179,4559),(5181,4561),(5183,4565),(5184,4566),(5185,4567),(5186,4569),(5187,4570),(5188,4572),(5190,4575),(5191,4576),(5192,4577),(5193,4578),(5195,4579),(5196,4581),(5198,4585),(5199,4586),(5200,4587),(5203,4588),(5205,4589),(5206,4590),(5207,4591),(5209,4592),(5211,4594),(5213,4595),(5215,4599),(5216,4600),(5218,4601),(5219,4602),(5220,4603),(5221,4606),(5223,4609),(5224,4610),(5225,4611),(5226,4612),(5228,4613),(5229,4615),(5231,4621),(5233,4622),(5234,4623),(5235,4624),(5236,4625),(5237,4626),(5238,4627),(5239,4628),(5240,4629),(5241,4630),(5242,4631),(5243,4632),(5244,4633),(5245,4634),(5246,4635),(5247,4636),(5248,4638),(5249,4639),(5250,4640),(5251,4641),(5252,4642),(5253,4643),(5254,4644),(5255,4645),(5256,4646),(5257,4647),(5258,4648),(5259,4649),(5260,4650),(5261,4651),(5262,4652),(5263,4653),(5264,4654),(5265,4656),(5266,4657),(5267,4658),(5268,4659),(5269,4660),(5270,4662),(5271,4663),(5272,4664),(5273,4665),(5274,4666),(5275,4668),(5276,4669),(5277,4670),(5278,4671),(5279,4672),(5280,4673),(5281,4674),(5282,4675),(5283,4676),(5284,4677),(5286,4678),(5288,4680),(5289,4681),(5291,4683),(5292,4684),(5293,4685),(5294,4686),(5296,4687),(5297,4688),(5299,4689),(5301,4690),(5302,4693),(5303,4695),(5304,4696),(5305,4697),(5306,4698),(5307,4699),(5308,4700),(5310,4701),(5311,4703),(5312,4704),(5313,4705),(5314,4706),(5319,4708),(5320,4711),(5321,4712),(5322,4713),(5323,4714),(5325,4715),(5326,4716),(5327,4717),(5328,4718),(5329,4719),(5330,4720),(5331,4721),(5332,4722),(5333,4723),(5334,4724),(5335,4725),(5336,4726),(5337,4727),(5338,4729),(5339,4730),(5340,4731),(5342,4732),(5344,4733),(5350,4734),(5351,4735),(5354,4737),(5357,4740),(5359,4742),(5361,4743),(5362,4744),(5364,4745),(5366,4746),(5368,4747),(5371,4748),(5374,4749),(5376,4753),(5377,4754),(5378,4755),(5379,4756),(5380,4757),(5381,4758),(5382,4759),(5383,4760),(5384,4761),(5385,4762),(5386,4763),(5387,4764),(5388,4765),(5389,4766),(5390,4768),(5391,4769),(5392,4770),(5394,4771),(5396,4772),(5402,4773),(5403,4774),(5405,4776),(5406,4778),(5407,4779),(5410,4780),(5411,4781),(5412,4782),(5413,4783),(5414,4785),(5415,4786),(5416,4787),(5417,4788),(5418,4790),(5419,4791),(5420,4792),(5421,4793),(5422,4794),(5423,4795),(5424,4796),(5425,4797),(5426,4798),(5427,4799),(5431,4800),(5432,4801),(5433,4802),(5435,4804),(5437,4805),(5439,4809),(5440,4810),(5441,4811),(5442,4813),(5443,4814),(5444,4817),(5445,4818),(5446,4819),(5447,4820),(5448,4821),(5449,4822),(5450,4824),(5451,4826),(5452,4827),(5453,4828),(5454,4829),(5455,4831),(5456,4833),(5457,4835),(5458,4836),(5461,4837),(5465,4838),(5472,4841),(5473,4842),(5474,4843),(5475,4844),(5476,4845),(5478,4846),(5479,4848),(5481,4851),(5483,4852),(5484,4853),(5485,4854),(5486,4855),(5487,4856),(5488,4857),(5489,4858),(5490,4859),(5491,4860),(5492,4861),(5493,4862),(5494,4863),(5495,4864),(5497,4866),(5498,4867),(5499,4868),(5500,4869),(5501,4871),(5502,4872),(5503,4874),(5504,4876),(5505,4877),(5506,4878),(5507,4879),(5508,4880),(5509,4881),(5510,4882),(5511,4883),(5512,4884),(5513,4885),(5514,4886),(5515,4887),(5516,4888),(5517,4889),(5518,4890),(5519,4891),(5520,4892),(5521,4893),(5522,4894),(5523,4895),(5524,4896),(5525,4897),(5526,4898),(5527,4899),(5528,4900),(5529,4901),(5530,4902),(5531,4903),(5532,4904),(5533,4905),(5538,4908),(5539,4909),(5542,4910),(5543,4911),(5544,4912),(5545,4913),(5546,4914),(5547,4915),(5548,4916),(5549,4917),(5550,4918),(5551,4919),(5552,4920),(5553,4921),(5554,4922),(5555,4923),(5556,4924),(5557,4925),(5558,4926),(5559,4927),(5560,4928),(5561,4929),(5562,4930),(5564,4933),(5565,4934),(5567,4935),(5569,4936),(5571,4937),(5573,4938),(5575,4939),(5577,4940),(5579,4941),(5580,4942),(5582,4943),(5584,4946),(5585,4947),(5586,4948),(5588,4949),(5590,4952),(5591,4953),(5592,4954),(5593,4955),(5594,4956),(5596,4958),(5597,4959),(5599,4960),(5600,4961),(5602,4962),(5604,4965),(5605,4966),(5606,4967),(5607,4968),(5608,4969),(5610,4971),(5611,4972),(5613,4973),(5615,4976),(5616,4977),(5617,4978),(5618,4979),(5619,4980),(5621,4982),(5622,4983),(5624,4984),(5626,4987),(5627,4988),(5628,4989),(5629,4990),(5630,4991),(5632,4993),(5633,4994),(5635,4995),(5637,4998),(5638,4999),(5639,5000),(5640,5001),(5642,5002),(5644,5003),(5646,5004),(5647,5006),(5648,5007),(5650,5008),(5652,5009),(5654,5010),(5655,5012),(5656,5013),(5658,5014),(5660,5015),(5661,5017),(5662,5018),(5664,5019),(5666,5020),(5668,5021),(5670,5022),(5671,5024),(5672,5025),(5674,5026),(5675,5028),(5676,5029),(5678,5030),(5680,5031),(5681,5033),(5682,5034),(5684,5035),(5685,5037),(5686,5038),(5688,5039),(5690,5040),(5692,5041),(5693,5043),(5694,5044),(5696,5045),(5698,5046),(5699,5048),(5701,5051),(5702,5052),(5704,5053),(5706,5054),(5708,5055),(5710,5056),(5712,5057),(5714,5058),(5716,5059),(5718,5060),(5720,5061),(5722,5062),(5724,5063),(5726,5064),(5728,5065),(5730,5066),(5732,5067),(5734,5068),(5736,5069),(5738,5070),(5740,5071),(5742,5072),(5744,5073),(5746,5074),(5748,5081),(5750,5082),(5751,5083),(5752,5084),(5753,5085),(5754,5086),(5755,5087),(5756,5088),(5757,5089),(5759,5091),(5760,5093),(5761,5094),(5762,5095),(5765,5096),(5766,5097),(5767,5098),(5768,5099),(5769,5100),(5771,5101),(5774,5102),(5776,5103),(5777,5104),(5778,5106),(5779,5107),(5780,5108),(5783,5109),(5784,5110),(5785,5111),(5786,5112),(5788,5113),(5789,5114),(5790,5115),(5791,5116),(5792,5117),(5793,5118),(5794,5119),(5797,5120),(5801,5121),(5802,5122),(5803,5123),(5804,5124),(5805,5125),(5806,5126),(5807,5127),(5809,5128),(5810,5129),(5811,5130),(5814,5131),(5816,5132),(5818,5133),(5819,5134),(5822,5135),(5824,5136),(5826,5138),(5827,5139),(5828,5140),(5829,5141),(5830,5142),(5831,5143),(5832,5144),(5833,5145),(5834,5146),(5835,5147),(5836,5148),(5837,5149),(5844,5150),(5845,5152),(5846,5153),(5847,5154),(5848,5155),(5849,5157),(5850,5158),(5851,5159),(5852,5160),(5853,5161),(5854,5162),(5855,5163),(5856,5164),(5857,5165),(5860,5166),(5861,5167),(5862,5168),(5867,5169),(5872,5171),(5873,5172),(5876,5173),(5877,5174),(5878,5175),(5883,5176),(5886,5177),(5887,5180),(5888,5181),(5890,5182),(5891,5183),(5892,5184),(5893,5185),(5894,5186),(5895,5187),(5896,5188),(5898,5189),(5901,5190),(5902,5191),(5903,5193),(5904,5194),(5905,5195),(5906,5196),(5907,5197),(5908,5198),(5909,5199),(5910,5200),(5911,5201),(5912,5202),(5915,5203),(5916,5204),(5917,5205),(5918,5206),(5919,5207),(5920,5208),(5921,5209),(5922,5210),(5923,5211),(5924,5212),(5925,5213),(5926,5214),(5927,5215),(5928,5216),(5929,5217),(5930,5218),(5931,5219),(5932,5220),(5937,5221),(5940,5222),(5941,5223),(5942,5225),(5943,5226),(5945,5227),(5946,5228),(5949,5229),(5952,5230),(5953,5231),(5954,5232),(5955,5233),(5956,5234),(5957,5236),(5958,5237),(5959,5238),(5960,5239),(5961,5240),(5962,5241),(5963,5242),(5964,5243),(5965,5244),(5966,5245),(5967,5246),(5968,5247),(5969,5248),(5970,5249),(5971,5252),(5972,5253),(5973,5255),(5974,5256),(5975,5257),(5977,5258),(5978,5259),(5980,5260),(5983,5261),(5985,5262),(5986,5263),(5987,5264),(5988,5265),(5989,5266),(5990,5267),(5991,5268),(5992,5269),(5993,5270),(5994,5271),(5995,5272),(5997,5273),(5998,5274),(5999,5275),(6002,5276),(6004,5277),(6006,5278),(6007,5279),(6010,5280),(6012,5281),(6014,5283),(6015,5284),(6016,5285),(6017,5286),(6018,5287),(6019,5288),(6020,5289),(6021,5290),(6022,5291),(6023,5292),(6024,5293),(6025,5294),(6034,5295),(6035,5297),(6036,5298),(6037,5299),(6038,5300),(6039,5302),(6040,5303),(6041,5304),(6042,5305),(6043,5306),(6044,5307),(6045,5308),(6046,5309),(6047,5310),(6052,5311),(6053,5312),(6054,5313),(6059,5314),(6064,5316),(6065,5317),(6068,5318),(6069,5319),(6070,5320),(6075,5321),(6078,5322),(6079,5325),(6080,5326),(6082,5327),(6083,5328),(6085,5329),(6088,5330),(6090,5331),(6091,5332),(6092,5333),(6093,5334),(6094,5335),(6095,5337),(6096,5338),(6097,5339),(6098,5342),(6099,5343),(6100,5344),(6102,5345),(6104,5346),(6106,5347),(6108,5348),(6109,5349),(6110,5350),(6111,5351),(6112,5352),(6113,5353),(6116,5354),(6117,5355),(6118,5356),(6121,5358),(6124,5359),(6127,5362),(6128,5363),(6129,5364),(6131,5365),(6134,5366),(6135,5367),(6136,5368),(6137,5369),(6138,5370),(6139,5371),(6142,5373),(6143,5374),(6146,5375),(6149,5376),(6150,5377),(6151,5379),(6154,5380),(6156,5381),(6158,5382),(6160,5383),(6161,5384),(6162,5385),(6163,5386),(6164,5390),(6165,5391),(6166,5392),(6167,5393),(6168,5394),(6169,5395),(6170,5396),(6171,5397),(6172,5398),(6173,5399),(6174,5400),(6175,5401),(6176,5402),(6177,5403),(6178,5404),(6179,5405),(6180,5406),(6181,5407),(6182,5409),(6183,5410),(6184,5411),(6185,5412),(6186,5413),(6187,5414),(6188,5415),(6189,5416),(6190,5417),(6191,5418),(6192,5419),(6193,5420),(6194,5421),(6195,5422),(6197,5423),(6199,5424),(6202,5425),(6204,5426),(6205,5427),(6206,5428),(6209,5429),(6210,5432),(6211,5433),(6212,5434),(6213,5435),(6214,5437),(6215,5438),(6216,5439),(6217,5440),(6218,5441),(6219,5442),(6220,5443),(6221,5444),(6222,5445),(6223,5446),(6224,5447),(6225,5448),(6226,5449),(6227,5450),(6228,5451),(6231,5452),(6232,5455),(6233,5456),(6234,5457),(6235,5458),(6236,5459),(6237,5460),(6238,5461),(6239,5463),(6240,5464),(6241,5465),(6242,5466),(6243,5467),(6244,5469),(6245,5470),(6246,5471),(6247,5473),(6248,5474),(6249,5475),(6250,5476),(6251,5477),(6252,5479),(6254,5481),(6255,5482),(6256,5483),(6257,5484),(6258,5485),(6259,5486),(6260,5487),(6261,5488),(6262,5489),(6263,5490),(6264,5491),(6265,5492),(6266,5493),(6268,5494),(6272,5495),(6275,5496),(6276,5497),(6277,5498),(6278,5499),(6279,5500),(6280,5503),(6281,5504),(6282,5505),(6283,5506),(6284,5507),(6285,5508),(6286,5509),(6287,5510),(6288,5511),(6289,5512),(6290,5513),(6291,5514),(6292,5515),(6293,5516),(6294,5517),(6295,5518),(6296,5519),(6297,5520),(6298,5521),(6299,5522),(6301,5523),(6302,5525),(6303,5526),(6304,5527),(6305,5528),(6306,5529),(6307,5530),(6308,5531),(6309,5532),(6310,5533),(6311,5535),(6312,5536),(6313,5537),(6314,5538),(6315,5539),(6316,5540),(6318,5541),(6320,5542),(6321,5544),(6322,5545),(6324,5546),(6326,5547),(6328,5549),(6329,5550),(6330,5551),(6331,5552),(6332,5553),(6333,5554),(6334,5555),(6335,5556),(6336,5557),(6337,5558),(6338,5559),(6339,5560),(6340,5561),(6341,5562),(6342,5563),(6343,5564),(6344,5566),(6345,5567),(6346,5568),(6347,5569),(6348,5570),(6349,5571),(6350,5572),(6351,5573),(6352,5574),(6353,5575),(6354,5576),(6355,5577),(6356,5578),(6357,5579),(6362,5580),(6363,5581),(6364,5582),(6365,5583),(6366,5584),(6367,5585),(6369,5587),(6370,5588),(6371,5589),(6372,5590),(6373,5591),(6374,5592),(6375,5593),(6376,5594),(6377,5595),(6378,5596),(6379,5597),(6380,5599),(6381,5600),(6382,5601),(6383,5602),(6384,5603),(6385,5604),(6386,5605),(6389,5606),(6390,5607),(6394,5609),(6397,5611),(6398,5612),(6399,5616),(6402,5617),(6405,5618),(6406,5619),(6407,5620),(6408,5621),(6409,5622),(6410,5623),(6411,5624),(6412,5625),(6413,5626),(6414,5627),(6415,5628),(6416,5629),(6417,5630),(6418,5631),(6421,5632),(6422,5633),(6423,5634),(6424,5635),(6425,5636),(6428,5637),(6431,5639),(6432,5640),(6433,5641),(6434,5642),(6435,5643),(6436,5644),(6437,5645),(6438,5646),(6439,5647),(6444,5648),(6445,5651),(6446,5652),(6447,5653),(6448,5654),(6449,5655),(6450,5656),(6451,5657),(6452,5658),(6457,5659),(6458,5661),(6459,5662),(6460,5663),(6461,5664),(6462,5666),(6464,5667),(6465,5668),(6466,5669),(6468,5670),(6469,5671),(6470,5672),(6471,5673),(6472,5674),(6474,5675),(6476,5676),(6477,5677),(6478,5678),(6479,5679),(6480,5680),(6481,5683),(6482,5684),(6483,5685),(6484,5686),(6485,5687),(6486,5688),(6487,5689),(6488,5690),(6491,5691),(6493,5692),(6495,5694),(6497,5695),(6498,5696),(6499,5697),(6500,5698),(6501,5699),(6502,5700),(6503,5701),(6504,5702),(6507,5704),(6508,5706),(6509,5707),(6510,5708),(6511,5709),(6514,5710),(6515,5711),(6517,5712),(6520,5714),(6521,5716),(6522,5718),(6523,5719),(6526,5720),(6527,5722),(6528,5724),(6529,5725),(6530,5726),(6531,5727),(6533,5728),(6534,5729),(6535,5730),(6536,5731),(6538,5732),(6539,5733),(6540,5734),(6543,5735),(6544,5736),(6546,5738),(6549,5740),(6550,5741),(6551,5742),(6552,5743),(6553,5747),(6554,5748),(6555,5749),(6556,5750),(6557,5751),(6558,5752),(6559,5753),(6560,5754),(6561,5755),(6562,5756),(6563,5757),(6564,5758),(6565,5759),(6566,5760),(6568,5761),(6569,5762),(6570,5763),(6571,5764),(6572,5765),(6575,5766),(6576,5767),(6579,5768),(6580,5769),(6583,5770),(6587,5771),(6591,5773),(6592,5774),(6593,5775),(6594,5776),(6595,5777),(6600,5778),(6602,5779),(6603,5780),(6605,5781),(6606,5782),(6609,5783),(6610,5784),(6611,5785),(6612,5786),(6613,5787),(6614,5788),(6619,5789),(6621,5790),(6622,5791),(6624,5792),(6627,5793),(6628,5794),(6631,5795),(6632,5796),(6633,5797),(6635,5798),(6636,5799),(6637,5800),(6639,5801),(6640,5802),(6641,5803),(6643,5804),(6646,5805),(6647,5806),(6649,5807),(6650,5808),(6653,5809),(6654,5810),(6656,5811),(6657,5812),(6659,5813),(6660,5814),(6661,5815),(6665,5816),(6666,5817),(6667,5818),(6670,5819),(6671,5820),(6675,5821),(6677,5822),(6680,5823),(6682,5825),(6684,5826),(6685,5827),(6686,5828),(6687,5829),(6690,5830),(6691,5831),(6694,5832),(6695,5834),(6696,5835),(6697,5836),(6701,5838),(6702,5839),(6703,5840),(6704,5841),(6705,5842),(6706,5843),(6708,5844),(6709,5845),(6710,5846),(6713,5847),(6715,5848),(6717,5849),(6718,5850),(6721,5851),(6723,5852),(6725,5854),(6726,5855),(6727,5856),(6728,5857),(6729,5858),(6730,5859),(6731,5860),(6732,5861),(6733,5862),(6734,5863),(6735,5864),(6736,5865),(6741,5866),(6742,5868),(6743,5869),(6744,5870),(6745,5871),(6746,5873),(6747,5874),(6748,5875),(6749,5876),(6750,5877),(6751,5878),(6752,5879),(6753,5880),(6754,5881),(6755,5882),(6756,5883),(6757,5884),(6762,5885),(6767,5887),(6768,5888),(6771,5889),(6772,5890),(6773,5891),(6778,5892),(6781,5893),(6782,5896),(6783,5897),(6785,5898),(6786,5899),(6787,5900),(6788,5901),(6789,5902),(6790,5903),(6792,5904),(6795,5905),(6796,5906),(6797,5910),(6798,5911),(6799,5912),(6800,5913),(6801,5914),(6802,5915),(6803,5916),(6804,5917),(6805,5918),(6806,5919),(6807,5920),(6808,5921),(6809,5922),(6810,5923),(6811,5924),(6812,5925),(6813,5926),(6814,5927),(6818,5928),(6819,5929),(6820,5931),(6821,5934),(6822,5935),(6823,5936),(6824,5937),(6825,5938),(6826,5939),(6827,5940),(6829,5942),(6830,5943),(6831,5944),(6833,5946),(6834,5947),(6835,5949),(6836,5950),(6837,5951),(6838,5952),(6839,5953),(6840,5954),(6841,5955),(6842,5956),(6844,5957),(6845,5958),(6846,5959),(6847,5960),(6848,5961),(6849,5962),(6850,5963),(6851,5964),(6852,5965),(6853,5966),(6854,5967),(6855,5968),(6857,5969),(6859,5970),(6861,5971),(6862,5972),(6864,5974),(6865,5975),(6866,5976),(6867,5977),(6868,5978),(6869,5979),(6873,5980),(6874,5981),(6875,5982),(6876,5985),(6877,5986),(6878,5987),(6879,5988),(6880,5990),(6881,5991),(6882,5992),(6883,5993),(6884,5994),(6888,5995),(6889,5996),(6890,5997),(6891,5998),(6893,5999),(6895,6001),(6896,6002),(6897,6003),(6899,6006),(6900,6007),(6901,6008),(6903,6009),(6904,6010),(6905,6011),(6906,6012),(6907,6013),(6908,6014),(6910,6015),(6913,6016),(6914,6017),(6915,6019),(6916,6020),(6917,6021),(6919,6022),(6920,6023),(6921,6024),(6922,6025),(6923,6026),(6924,6027),(6926,6028),(6929,6029),(6930,6030),(6931,6032),(6932,6033),(6934,6034),(6935,6035),(6936,6036),(6937,6037),(6938,6038),(6939,6039),(6941,6040),(6942,6041),(6943,6042),(6944,6046),(6945,6047),(6946,6048),(6947,6049),(6948,6050),(6949,6051),(6950,6052),(6951,6053),(6952,6054),(6954,6055),(6955,6056),(6956,6057),(6957,6058),(6958,6059),(6959,6060),(6960,6061),(6963,6062),(6965,6063),(6966,6064),(6967,6065),(6968,6066),(6969,6067),(6970,6069),(6971,6071),(6972,6076),(6973,6077),(6974,6078),(6975,6079),(6976,6080),(6977,6081),(6978,6082),(6979,6083),(6981,6085),(6982,6087),(6983,6088),(6984,6089),(6985,6090),(6986,6091),(6987,6092),(6989,6093),(6990,6094),(6992,6095),(6995,6096),(6996,6097),(6997,6098),(6998,6099),(7000,6100),(7001,6101),(7002,6102),(7005,6103),(7006,6104),(7008,6106),(7011,6108),(7012,6109),(7013,6110),(7014,6113),(7015,6114),(7016,6115),(7017,6116),(7018,6117),(7019,6118),(7021,6121),(7025,6122),(7026,6123),(7027,6124),(7028,6125),(7029,6126),(7030,6127),(7033,6128),(7037,6129),(7038,6130),(7039,6131),(7040,6132),(7042,6133),(7043,6134),(7048,6135),(7049,6136),(7050,6137),(7056,6138),(7057,6140),(7058,6141),(7059,6142),(7060,6143),(7062,6144),(7063,6146),(7064,6147),(7066,6148),(7068,6149),(7071,6150),(7073,6152),(7076,6153),(7083,6154),(7084,6155),(7085,6156),(7086,6157),(7087,6158),(7088,6159),(7090,6162),(7091,6163),(7092,6164),(7093,6165),(7094,6166),(7095,6167),(7096,6169),(7097,6170),(7098,6171),(7099,6172),(7100,6173),(7102,6174),(7103,6175),(7105,6176),(7108,6177),(7110,6178),(7111,6179),(7112,6180),(7113,6181),(7114,6182),(7115,6184),(7116,6185),(7117,6186),(7118,6187),(7119,6188),(7120,6189),(7121,6190),(7122,6191),(7123,6192),(7128,6193),(7129,6194),(7130,6195),(7136,6196),(7137,6197),(7139,6198),(7140,6199),(7141,6200),(7142,6201),(7144,6202),(7145,6203),(7147,6205),(7149,6207),(7150,6208),(7151,6209),(7152,6210),(7153,6211),(7154,6212),(7155,6213),(7157,6214),(7160,6215),(7161,6216),(7162,6217),(7163,6218),(7164,6219),(7165,6220),(7167,6221),(7168,6222),(7171,6223),(7174,6224),(7175,6225),(7176,6226),(7177,6227),(7178,6228),(7179,6230),(7180,6231),(7181,6232),(7184,6233),(7186,6235),(7187,6236),(7188,6237),(7189,6238),(7191,6239),(7192,6240),(7193,6241),(7195,6242),(7198,6243),(7199,6244),(7200,6245),(7201,6246),(7202,6247),(7203,6249),(7204,6250),(7205,6251),(7207,6252),(7208,6253),(7209,6254),(7210,6255),(7211,6256),(7216,6257),(7217,6260),(7218,6261),(7219,6262),(7221,6263),(7223,6265),(7224,6266),(7225,6267),(7226,6268),(7228,6270),(7229,6272),(7230,6273),(7231,6274),(7233,6275),(7234,6276),(7235,6277),(7237,6278),(7238,6279),(7242,6281),(7243,6283),(7244,6284),(7245,6285),(7246,6286),(7247,6287),(7249,6289),(7250,6290),(7256,6291),(7259,6292),(7262,6293),(7263,6294),(7264,6297),(7265,6298),(7267,6300),(7268,6301),(7269,6302),(7270,6305),(7271,6306),(7272,6307),(7273,6308),(7274,6309),(7275,6310),(7276,6311),(7277,6312),(7279,6313),(7280,6314),(7281,6315),(7282,6316),(7283,6317),(7284,6318),(7285,6319),(7287,6321),(7288,6323),(7289,6324),(7290,6325),(7291,6326),(7292,6327),(7293,6328),(7294,6329),(7295,6330),(7296,6331),(7297,6332),(7298,6333),(7299,6334),(7300,6335),(7301,6336),(7303,6337),(7304,6338),(7306,6340),(7307,6341),(7308,6342),(7309,6343),(7310,6344),(7311,6345),(7312,6346),(7313,6347),(7315,6348),(7316,6349),(7319,6352),(7320,6353),(7321,6354),(7322,6355),(7323,6356),(7325,6357),(7326,6358),(7329,6359),(7330,6363),(7331,6364),(7332,6365),(7333,6366),(7337,6367),(7340,6368),(7341,6369),(7342,6370),(7343,6371),(7344,6372),(7345,6374),(7346,6375),(7347,6376),(7348,6377),(7349,6378),(7350,6379),(7351,6380),(7352,6381),(7353,6382),(7354,6383),(7355,6384),(7356,6385),(7357,6386),(7358,6387),(7359,6388),(7360,6389),(7361,6393),(7362,6394),(7363,6395),(7364,6396),(7365,6397),(7366,6398),(7367,6399),(7368,6400),(7369,6401),(7370,6402),(7371,6403),(7375,6404),(7378,6406),(7379,6407),(7381,6409),(7385,6410),(7388,6411),(7389,6412),(7390,6413),(7391,6414),(7392,6415),(7393,6417),(7394,6418),(7395,6419),(7396,6420),(7397,6421),(7401,6422),(7404,6423),(7405,6425),(7406,6426),(7407,6427),(7408,6429),(7409,6430),(7410,6431),(7411,6432),(7412,6433),(7413,6434),(7414,6435),(7415,6436),(7417,6437),(7420,6438),(7421,6439),(7422,6440),(7423,6442),(7425,6443),(7426,6444),(7428,6445),(7431,6446),(7432,6447),(7439,6448),(7446,6449),(7447,6450),(7449,6451),(7454,6452),(7458,6454),(7459,6455),(7460,6456),(7461,6457),(7463,6458),(7468,6459),(7471,6461),(7472,6462),(7473,6463),(7475,6464),(7476,6465),(7477,6466),(7478,6467),(7479,6468),(7480,6469),(7481,6470),(7482,6472),(7483,6473),(7484,6474),(7485,6475),(7486,6476),(7487,6477),(7488,6479),(7489,6480),(7490,6481),(7491,6482),(7492,6483),(7493,6484),(7494,6485),(7495,6486),(7496,6487),(7497,6488),(7498,6489),(7499,6490),(7500,6491),(7502,6492),(7503,6493),(7504,6494),(7505,6495),(7506,6496),(7507,6497),(7510,6498),(7512,6499),(7513,6500),(7514,6502),(7515,6503),(7516,6504),(7517,6505),(7518,6506),(7519,6507),(7520,6508),(7521,6509),(7522,6510),(7523,6511),(7524,6512),(7525,6513),(7526,6514),(7527,6515),(7529,6516),(7530,6517),(7531,6518),(7532,6519),(7533,6520),(7534,6521),(7535,6522),(7538,6523),(7539,6524),(7540,6526),(7541,6527),(7542,6528),(7543,6529),(7544,6530),(7545,6531),(7546,6532),(7547,6533),(7548,6534),(7549,6535),(7550,6536),(7551,6537),(7552,6538),(7553,6539),(7554,6540),(7555,6541),(7556,6542),(7557,6543),(7558,6544),(7559,6545),(7561,6546),(7564,6547),(7565,6548),(7566,6550),(7567,6551),(7568,6552),(7569,6553),(7570,6554),(7571,6555),(7572,6556),(7574,6557),(7575,6558),(7576,6559),(7577,6560),(7578,6561),(7579,6562),(7581,6563),(7584,6564),(7585,6565),(7586,6567),(7587,6568),(7588,6569),(7590,6570),(7591,6571),(7592,6572),(7593,6573),(7594,6574),(7595,6575),(7597,6576),(7598,6577),(7599,6578),(7600,6580),(7601,6581),(7602,6582),(7603,6584),(7604,6585),(7605,6586),(7606,6587),(7607,6588),(7608,6590),(7609,6591),(7610,6592),(7611,6593),(7612,6594),(7613,6595),(7614,6596),(7615,6597),(7616,6600),(7617,6601),(7618,6602),(7619,6603),(7620,6604),(7621,6605),(7622,6606),(7623,6607),(7624,6608),(7625,6609),(7628,6610),(7629,6613),(7632,6615),(7633,6616),(7634,6617),(7635,6619),(7636,6620),(7637,6621),(7638,6622),(7639,6623),(7640,6624),(7641,6625),(7642,6626),(7643,6627),(7645,6629),(7646,6631),(7647,6632),(7648,6633),(7649,6634),(7650,6635),(7651,6636),(7652,6637),(7653,6638),(7654,6639),(7655,6640),(7656,6641),(7657,6642),(7658,6643),(7659,6644),(7661,6645),(7662,6646),(7663,6647),(7664,6649),(7665,6650),(7666,6651),(7667,6652),(7668,6653),(7669,6654),(7670,6655),(7671,6656),(7673,6657),(7674,6658),(7676,6659),(7677,6661),(7678,6664),(7679,6665),(7680,6666),(7681,6667),(7682,6668),(7683,6669),(7684,6670),(7685,6671),(7686,6672),(7689,6673),(7690,6674),(7691,6675),(7692,6676),(7693,6677),(7694,6678),(7695,6679),(7696,6680),(7699,6681),(7700,6682),(7701,6683),(7702,6684),(7703,6685),(7704,6686),(7705,6687),(7706,6688),(7708,6689),(7711,6690),(7712,6691),(7714,6692),(7715,6693),(7716,6694),(7717,6695),(7718,6696),(7719,6697),(7722,6698),(7723,6699),(7726,6700),(7727,6701),(7728,6702),(7730,6703),(7731,6704),(7732,6705),(7733,6706),(7734,6707),(7735,6708),(7739,6709),(7740,6710),(7741,6711),(7744,6712),(7745,6713),(7749,6714),(7752,6716),(7753,6717),(7754,6718),(7755,6719),(7756,6720),(7759,6721),(7760,6722),(7761,6724),(7762,6725),(7763,6726),(7765,6727),(7766,6728),(7767,6729),(7768,6730),(7769,6731),(7770,6732),(7772,6733),(7778,6734),(7779,6735),(7780,6737),(7784,6741),(7786,6742),(7787,6743),(7789,6744),(7790,6745),(7791,6746),(7792,6747),(7793,6749),(7794,6751),(7795,6752),(7796,6753),(7797,6754),(7798,6756),(7799,6757),(7801,6760),(7803,6761),(7804,6762),(7805,6763),(7807,6764),(7808,6765),(7809,6766),(7810,6767),(7811,6768),(7813,6769),(7816,6770),(7818,6771),(7819,6772),(7821,6773),(7822,6774),(7823,6775),(7824,6776),(7825,6777),(7826,6778),(7827,6779),(7829,6780),(7832,6781),(7834,6782),(7835,6783),(7836,6784),(7838,6785),(7840,6786),(7841,6787),(7842,6788),(7843,6789),(7845,6790),(7848,6791),(7851,6793),(7854,6794),(7856,6797),(7857,6798),(7858,6799),(7863,6800),(7865,6802),(7867,6803),(7872,6804),(7873,6807),(7874,6808),(7878,6809),(7886,6810),(7887,6811),(7888,6813),(7889,6814),(7890,6817),(7891,6818),(7893,6819),(7894,6820),(7898,6821),(7904,6823),(7905,6824),(7909,6825),(7916,6828),(7917,6829),(7921,6830),(7927,6832),(7928,6833),(7932,6834),(7938,6839),(7941,6840),(7942,6841),(7943,6842),(7945,6843),(7947,6844),(7954,6845),(7961,6846),(7963,6848),(7964,6849),(7965,6850),(7968,6851),(7969,6852),(7973,6855),(7974,6856),(7975,6857),(7976,6858),(7977,6859),(7978,6860),(7981,6864),(7982,6865),(7984,6866),(7985,6867),(7986,6868),(7989,6869),(7990,6870),(7991,6871),(7994,6873),(7997,6875),(7998,6876),(8002,6877),(8003,6878),(8006,6879),(8010,6880),(8013,6882),(8016,6883),(8017,6885),(8018,6886),(8019,6887),(8023,6888),(8024,6890),(8025,6891),(8028,6892),(8029,6893),(8031,6894),(8034,6895),(8035,6896),(8036,6897),(8037,6898),(8041,6899),(8042,6901),(8044,6903),(8045,6904),(8048,6905),(8049,6906),(8051,6907),(8054,6908),(8055,6909),(8056,6910),(8057,6912),(8058,6913),(8059,6914),(8060,6915),(8061,6916),(8062,6917),(8065,6918),(8067,6919),(8068,6920),(8070,6921),(8071,6923),(8072,6924),(8074,6925),(8075,6926),(8076,6927),(8077,6928),(8078,6929),(8080,6930),(8083,6931),(8085,6932),(8087,6935),(8089,6936),(8090,6937),(8091,6938),(8093,6939),(8094,6940),(8095,6941),(8096,6942),(8097,6943),(8099,6944),(8102,6945),(8104,6946),(8105,6947),(8106,6948),(8107,6949),(8108,6950),(8109,6951),(8111,6952),(8112,6953),(8113,6954),(8114,6955),(8117,6956),(8119,6957),(8120,6958),(8124,6959),(8125,6960),(8126,6961),(8127,6962),(8128,6963),(8129,6964),(8132,6965),(8134,6967),(8135,6968),(8136,6970),(8137,6971),(8138,6972),(8139,6973),(8140,6974),(8141,6976),(8142,6977),(8143,6978),(8144,6979),(8145,6980),(8147,6981),(8152,6982),(8153,6983),(8157,6984),(8158,6985),(8159,6986),(8160,6987),(8161,6988),(8162,6989),(8163,6990),(8164,6991),(8165,6992),(8166,6993),(8167,6994),(8169,6996),(8171,6998),(8172,6999),(8173,7000),(8174,7001),(8175,7002),(8177,7003),(8182,7004),(8183,7005),(8184,7006),(8185,7007),(8186,7008),(8187,7009),(8188,7010),(8196,7011),(8197,7012),(8198,7013),(8201,7014),(8203,7016),(8204,7017),(8207,7018),(8211,7019),(8212,7021),(8213,7022),(8214,7023),(8217,7024),(8218,7025),(8219,7026),(8220,7027),(8222,7028),(8228,7030),(8229,7031),(8230,7032),(8232,7033),(8234,7034),(8235,7035),(8236,7036),(8238,7037),(8243,7038),(8246,7040),(8251,7041),(8252,7043),(8253,7044),(8259,7045),(8267,7046),(8268,7047),(8269,7049),(8270,7050),(8271,7051),(8273,7052),(8274,7053),(8278,7054),(8284,7056),(8285,7057),(8289,7058),(8295,7060),(8298,7061),(8299,7062),(8300,7063),(8303,7064),(8304,7065),(8307,7068),(8308,7069),(8310,7070),(8311,7071),(8316,7072),(8317,7073),(8318,7074),(8321,7076),(8324,7078),(8325,7079),(8329,7080),(8330,7081),(8335,7082),(8339,7083),(8342,7085),(8347,7086),(8348,7088),(8349,7089),(8350,7090),(8353,7091),(8354,7092),(8355,7093),(8358,7094),(8360,7095),(8361,7096),(8363,7097),(8364,7100),(8365,7101),(8367,7102),(8368,7103),(8369,7104),(8370,7105),(8371,7106),(8373,7107),(8376,7108),(8378,7109),(8380,7112),(8382,7113),(8383,7114),(8384,7115),(8386,7116),(8387,7117),(8388,7118),(8389,7119),(8390,7120),(8392,7121),(8395,7122),(8397,7123),(8398,7124),(8400,7125),(8401,7126),(8402,7127),(8403,7129),(8404,7130),(8405,7131),(8407,7132),(8408,7133),(8409,7134),(8410,7136),(8411,7137),(8412,7138),(8416,7139),(8422,7141),(8425,7142),(8426,7143),(8427,7144),(8428,7145),(8432,7148),(8435,7151),(8436,7152),(8438,7153),(8439,7154),(8440,7155),(8441,7156),(8444,7157),(8445,7158),(8452,7160),(8455,7161),(8456,7162),(8465,7165),(8468,7166),(8469,7167),(8477,7169),(8478,7170),(8483,7172),(8484,7173),(8487,7174),(8488,7175),(8489,7176),(8490,7177),(8491,7178),(8495,7179),(8498,7180),(8499,7181),(8502,7184),(8503,7185),(8504,7186),(8505,7187),(8506,7188),(8507,7189),(8510,7190),(8512,7191),(8513,7192),(8515,7193),(8516,7195),(8517,7196),(8519,7197),(8520,7198),(8521,7199),(8522,7200),(8523,7201),(8525,7202),(8528,7203),(8530,7204),(8532,7207),(8534,7208),(8535,7209),(8536,7210),(8538,7211),(8539,7212),(8540,7213),(8541,7214),(8542,7215),(8544,7216),(8547,7217),(8549,7218),(8550,7219),(8552,7220),(8553,7221),(8554,7222),(8555,7223),(8556,7224),(8557,7225),(8558,7226),(8559,7227),(8560,7229),(8565,7230),(8569,7231),(8570,7232),(8571,7233),(8573,7234),(8575,7235),(8578,7236),(8579,7237),(8584,7238),(8585,7239),(8590,7240),(8598,7241),(8599,7243),(8600,7244),(8601,7245),(8603,7246),(8605,7247),(8606,7248),(8607,7249),(8608,7250),(8610,7251),(8612,7252),(8615,7253),(8616,7254),(8617,7255),(8618,7256),(8620,7257),(8621,7258),(8626,7259),(8634,7260),(8635,7262),(8636,7263),(8637,7264),(8638,7265),(8639,7266),(8640,7267),(8641,7268),(8642,7269),(8643,7272),(8644,7273),(8645,7274),(8646,7275),(8647,7276),(8649,7278),(8650,7280),(8652,7281),(8654,7282),(8657,7283),(8658,7284),(8659,7285),(8660,7286),(8661,7287),(8663,7289),(8664,7291),(8665,7292),(8666,7293),(8667,7294),(8668,7295),(8669,7296),(8670,7297),(8673,7298),(8678,7300),(8679,7301),(8681,7302),(8682,7303),(8683,7304),(8684,7305),(8685,7306),(8687,7307),(8690,7308),(8692,7309),(8695,7310),(8697,7313),(8699,7314),(8700,7315),(8701,7316),(8703,7317),(8704,7318),(8705,7319),(8706,7320),(8707,7321),(8709,7322),(8712,7323),(8714,7324),(8715,7325),(8717,7326),(8718,7327),(8719,7328),(8720,7329),(8721,7330),(8722,7331),(8723,7332),(8724,7333),(8729,7334),(8733,7335),(8734,7336),(8735,7337),(8737,7338),(8739,7339),(8740,7340),(8741,7341),(8742,7342),(8745,7343),(8746,7344),(8747,7345),(8748,7346),(8750,7347),(8751,7348),(8756,7349),(8764,7350),(8765,7352),(8766,7353),(8767,7354),(8768,7355),(8769,7356),(8770,7357),(8771,7358),(8772,7359),(8773,7362),(8774,7363),(8775,7364),(8776,7365),(8777,7366),(8779,7368),(8780,7370),(8783,7371),(8784,7372),(8785,7373),(8786,7374),(8787,7375),(8789,7377),(8790,7379),(8791,7380),(8792,7381),(8793,7382),(8794,7383),(8795,7384),(8796,7385),(8799,7386),(8804,7388),(8805,7389),(8807,7390),(8808,7391),(8809,7392),(8810,7393),(8811,7394),(8813,7395),(8816,7396),(8818,7397),(8821,7398),(8823,7401),(8825,7402),(8826,7403),(8827,7404),(8829,7405),(8830,7406),(8831,7407),(8832,7408),(8833,7409),(8835,7410),(8838,7411),(8840,7412),(8841,7413),(8843,7414),(8844,7415),(8845,7416),(8846,7417),(8847,7418),(8848,7419),(8850,7420),(8853,7421),(8855,7422),(8856,7423),(8857,7425),(8858,7426),(8859,7427),(8862,7428),(8863,7429),(8867,7431),(8868,7432),(8872,7434),(8873,7435),(8876,7436),(8877,7437),(8878,7438),(8881,7439),(8882,7440),(8883,7441),(8886,7442),(8888,7443),(8889,7444),(8894,7445),(8895,7446),(8901,7448),(8902,7449),(8903,7450),(8904,7451),(8905,7452),(8908,7453),(8909,7454),(8912,7455),(8913,7456),(8916,7457),(8917,7458),(8920,7462),(8921,7463),(8922,7464),(8923,7465),(8924,7466),(8925,7467),(8928,7468),(8930,7469),(8931,7470),(8933,7471),(8934,7473),(8935,7474),(8937,7475),(8938,7476),(8939,7477),(8940,7478),(8941,7479),(8943,7480),(8946,7481),(8948,7482),(8950,7485),(8952,7486),(8953,7487),(8954,7488),(8956,7489),(8957,7490),(8958,7491),(8959,7492),(8960,7493),(8962,7494),(8965,7495),(8967,7496),(8968,7497),(8970,7498),(8971,7499),(8972,7500),(8973,7501),(8974,7502),(8975,7503),(8978,7504),(8980,7505),(8981,7506),(8982,7507),(8985,7508),(8986,7509),(8990,7511),(8991,7512),(8995,7514),(8996,7515),(8999,7516),(9000,7517),(9001,7518),(9004,7519),(9005,7520),(9006,7521),(9007,7522),(9008,7523),(9011,7524),(9012,7525),(9013,7526),(9014,7527),(9017,7528),(9018,7529),(9021,7532),(9022,7533),(9023,7534),(9024,7535),(9025,7536),(9026,7537),(9029,7538),(9031,7539),(9032,7540),(9034,7541),(9035,7543),(9036,7544),(9038,7545),(9039,7546),(9040,7547),(9041,7548),(9042,7549),(9044,7550),(9047,7551),(9049,7552),(9051,7555),(9053,7556),(9054,7557),(9055,7558),(9057,7559),(9058,7560),(9059,7561),(9060,7562),(9061,7563),(9063,7564),(9066,7565),(9068,7566),(9069,7567),(9071,7568),(9072,7569),(9073,7570),(9074,7571),(9075,7572),(9076,7573),(9079,7574),(9081,7575),(9082,7576),(9083,7577),(9086,7578),(9087,7579),(9091,7581),(9092,7582),(9096,7584),(9097,7585),(9100,7586),(9101,7587),(9102,7588),(9105,7589),(9106,7590),(9107,7591),(9108,7592),(9109,7593),(9112,7594),(9113,7595),(9114,7596),(9115,7597),(9118,7598),(9119,7599),(9122,7602),(9123,7603),(9124,7604),(9125,7605),(9126,7606),(9127,7607),(9130,7608),(9132,7609),(9133,7610),(9135,7611),(9136,7613),(9137,7614),(9139,7615),(9140,7616),(9141,7617),(9142,7618),(9143,7619),(9145,7620),(9148,7621),(9150,7622),(9152,7625),(9154,7626),(9155,7627),(9156,7628),(9158,7629),(9159,7630),(9160,7631),(9161,7632),(9162,7633),(9164,7634),(9167,7635),(9169,7636),(9170,7637),(9172,7638),(9177,7639),(9178,7640),(9179,7641),(9180,7642),(9181,7643),(9182,7644),(9183,7645),(9184,7646),(9185,7647),(9186,7648),(9187,7649),(9188,7650),(9189,7651),(9190,7652),(9191,7653),(9192,7654),(9193,7655),(9194,7656),(9195,7657),(9198,7658),(9203,7659),(9204,7661),(9205,7662),(9207,7663),(9208,7664),(9209,7665),(9210,7666),(9211,7667),(9213,7668),(9216,7669),(9218,7670),(9220,7673),(9222,7674),(9223,7675),(9224,7676),(9226,7677),(9227,7678),(9228,7679),(9229,7680),(9230,7681),(9232,7682),(9235,7683),(9237,7684),(9238,7685),(9240,7686),(9245,7687),(9246,7688),(9247,7689),(9248,7690),(9249,7691),(9250,7692),(9251,7693),(9252,7694),(9253,7695),(9254,7696),(9255,7697),(9256,7698),(9257,7699),(9258,7700),(9259,7701),(9260,7702),(9261,7703),(9262,7704),(9263,7705),(9266,7706),(9271,7707),(9272,7709),(9273,7710),(9275,7711),(9276,7712),(9277,7713),(9278,7714),(9279,7715),(9281,7716),(9284,7717),(9286,7718),(9288,7721),(9290,7722),(9291,7723),(9292,7724),(9294,7725),(9295,7726),(9296,7727),(9297,7728),(9298,7729),(9300,7730),(9303,7731),(9305,7732),(9306,7733),(9311,7734),(9312,7735),(9313,7736),(9314,7737),(9315,7738),(9316,7739),(9318,7740),(9319,7741),(9320,7742),(9321,7743),(9324,7744),(9325,7745),(9326,7746),(9327,7747),(9328,7748),(9329,7749),(9331,7750),(9332,7751),(9333,7752),(9334,7753),(9337,7754),(9338,7755),(9341,7757),(9342,7758),(9343,7759),(9344,7760),(9346,7761),(9348,7763),(9349,7764),(9352,7765),(9353,7766),(9354,7767),(9355,7768),(9356,7769),(9359,7770),(9360,7771),(9361,7772),(9362,7773),(9364,7774),(9365,7775),(9366,7776),(9367,7777),(9369,7778),(9370,7779),(9371,7780),(9372,7781),(9373,7782),(9374,7783),(9376,7785),(9379,7787),(9380,7788),(9381,7789),(9382,7790),(9383,7792),(9384,7793),(9386,7794),(9387,7795),(9388,7796),(9389,7797),(9390,7798),(9392,7799),(9395,7800),(9397,7801),(9399,7804),(9401,7805),(9402,7806),(9403,7807),(9404,7808),(9405,7809),(9406,7810),(9407,7811),(9408,7812),(9409,7813),(9410,7814),(9411,7815),(9412,7816),(9414,7817),(9417,7818),(9418,7819),(9419,7820),(9421,7821),(9422,7823),(9423,7824),(9424,7825),(9425,7826),(9426,7827),(9427,7828),(9428,7829),(9429,7830),(9431,7831),(9434,7832),(9438,7833),(9442,7834),(9443,7836),(9444,7837),(9446,7838),(9447,7839),(9448,7840),(9449,7841),(9450,7842),(9451,7843),(9454,7844),(9455,7845),(9456,7846),(9457,7848),(9458,7849),(9459,7851),(9460,7852),(9461,7853),(9462,7854),(9463,7855),(9466,7856),(9467,7857),(9468,7858),(9469,7859),(9470,7860),(9471,7861),(9472,7862),(9473,7863),(9474,7864),(9476,7865),(9478,7866),(9479,7868),(9480,7869),(9481,7870),(9482,7871),(9483,7872),(9484,7873),(9485,7874),(9486,7875),(9487,7876),(9488,7877),(9489,7878),(9491,7879),(9494,7880),(9495,7881),(9496,7882),(9498,7883),(9505,7884),(9506,7886),(9507,7887),(9508,7888),(9509,7889),(9510,7890),(9511,7891),(9512,7892),(9513,7893),(9514,7894),(9515,7895),(9516,7896),(9517,7897),(9519,7898),(9522,7899),(9526,7900),(9530,7901),(9531,7903),(9532,7904),(9534,7905),(9535,7906),(9536,7907),(9537,7908),(9538,7909),(9539,7910),(9542,7911),(9543,7912),(9544,7913),(9545,7916),(9546,7917),(9547,7919),(9548,7920),(9549,7921),(9550,7922),(9551,7923),(9552,7924),(9553,7925),(9554,7926),(9556,7927),(9558,7928),(9559,7930),(9560,7931),(9561,7932),(9562,7933),(9563,7934),(9564,7935),(9565,7936),(9567,7937),(9569,7938),(9570,7940),(9571,7942),(9572,7943),(9573,7944),(9574,7945),(9575,7946),(9579,7947),(9580,7948),(9585,7949),(9587,7950),(9588,7951),(9589,7952),(9590,7953),(9591,7954),(9592,7955),(9595,7956),(9596,7957),(9597,7958),(9598,7959),(9600,7960),(9605,7961),(9607,7963),(9608,7964),(9609,7965),(9610,7966),(9611,7967),(9612,7968),(9613,7969),(9615,7970),(9618,7972),(9619,7973),(9620,7974),(9621,7975),(9622,7976),(9623,7977),(9624,7978),(9625,7979),(9627,7980),(9629,7983),(9631,7985),(9632,7987),(9633,7988),(9634,7989),(9635,7990),(9637,7991),(9640,7992),(9641,7993),(9642,7994),(9644,7995),(9651,7996),(9652,7998),(9653,7999),(9654,8000),(9655,8001),(9656,8002),(9657,8003),(9658,8004),(9659,8005),(9660,8006),(9661,8007),(9662,8008),(9663,8009),(9665,8010),(9668,8011),(9672,8012),(9676,8013),(9677,8015),(9678,8016),(9680,8017),(9681,8018),(9682,8019),(9683,8020),(9684,8021),(9685,8022),(9688,8023),(9689,8024),(9690,8025),(9691,8028),(9692,8029),(9693,8031),(9694,8032),(9695,8033),(9696,8034),(9697,8037),(9698,8038),(9699,8039),(9700,8040),(9701,8041),(9702,8042),(9703,8043),(9704,8044),(9705,8045),(9706,8047),(9708,8048),(9709,8049),(9710,8050),(9713,8051),(9714,8052),(9718,8053),(9719,8054),(9720,8055),(9721,8056),(9722,8057),(9723,8058),(9724,8059),(9725,8060),(9726,8061),(9727,8062),(9728,8063),(9729,8064),(9730,8065),(9731,8066),(9733,8068),(9735,8071),(9736,8072),(9739,8073),(9740,8074),(9741,8075),(9742,8076),(9743,8077),(9745,8078),(9747,8079),(9749,8080),(9750,8081),(9762,8082),(9774,8083),(9787,8085),(9788,8086),(9796,8088),(9804,8091),(9805,8092),(9806,8093),(9807,8094),(9808,8095),(9809,8096),(9812,8097),(9813,8098),(9814,8099),(9815,8100),(9816,8101),(9818,8102),(9821,8103),(9822,8104),(9823,8105),(9824,8106),(9825,8107),(9826,8108),(9827,8109),(9831,8110),(9832,8111),(9836,8112),(9840,8113),(9841,8114),(9842,8115),(9846,8116),(9847,8117),(9851,8118),(9855,8119),(9857,8121),(9861,8122),(9862,8123),(9863,8124),(9870,8126),(9871,8127),(9873,8128),(9876,8129),(9877,8130),(9878,8132),(9882,8133),(9883,8135),(9884,8136),(9885,8137),(9886,8138),(9887,8139),(9889,8141),(9890,8143),(9891,8144),(9892,8145),(9893,8146),(9896,8147),(9897,8148),(9905,8149),(9906,8150),(9907,8151),(9911,8153),(9913,8156),(9915,8157),(9920,8158),(9925,8159),(9930,8160),(9938,8161),(9946,8162),(9951,8163),(9956,8164),(9961,8165),(9967,8166),(9971,8167),(9972,8168),(9973,8169),(9974,8170),(9975,8171),(9977,8173),(9978,8177),(9979,8178),(9980,8179),(9984,8180),(9985,8181),(9987,8182),(9988,8183),(9990,8185),(9991,8186),(9992,8187),(9993,8188),(9994,8189),(9995,8191),(9996,8192),(9997,8193),(9999,8194),(10000,8195),(10001,8196),(10002,8197),(10003,8198),(10006,8199),(10012,8200),(10013,8201),(10014,8205),(10015,8206),(10016,8207),(10017,8208),(10018,8209),(10019,8210),(10020,8211),(10021,8212),(10023,8213),(10025,8214),(10026,8216),(10027,8217),(10030,8218),(10031,8220),(10032,8221),(10033,8222),(10034,8223),(10035,8224),(10036,8225),(10037,8226),(10040,8227),(10041,8228),(10042,8229),(10045,8230),(10047,8231),(10048,8232),(10049,8233),(10050,8234),(10051,8235),(10052,8236),(10055,8237),(10056,8238),(10057,8239),(10058,8240),(10060,8241),(10063,8242),(10065,8243),(10068,8245),(10069,8246),(10070,8247),(10071,8248),(10072,8249),(10073,8250),(10074,8251),(10077,8252),(10078,8253),(10080,8255),(10081,8256),(10082,8257),(10083,8258),(10084,8259),(10085,8260),(10086,8261),(10087,8262),(10090,8263),(10092,8266),(10094,8268),(10095,8270),(10096,8271),(10097,8272),(10098,8273),(10100,8274),(10103,8275),(10104,8276),(10105,8277),(10107,8278),(10114,8279),(10115,8281),(10116,8282),(10117,8283),(10118,8284),(10119,8285),(10120,8286),(10121,8287),(10122,8288),(10123,8289),(10124,8290),(10125,8291),(10126,8292),(10128,8293),(10131,8294),(10135,8295),(10139,8296),(10140,8298),(10141,8299),(10143,8300),(10144,8301),(10145,8302),(10146,8303),(10147,8304),(10148,8305),(10151,8306),(10152,8307),(10153,8308),(10154,8313),(10155,8315),(10157,8318),(10159,8319),(10160,8320),(10162,8321),(10163,8322),(10164,8323),(10165,8324),(10166,8325),(10167,8326),(10168,8327),(10169,8328),(10170,8329),(10171,8330),(10172,8331),(10175,8332),(10176,8334),(10177,8335),(10178,8336),(10179,8337),(10180,8338),(10183,8339),(10184,8340),(10185,8342),(10186,8343),(10187,8344),(10188,8345),(10189,8346),(10190,8347),(10192,8348),(10193,8349),(10195,8353),(10197,8354),(10198,8355),(10199,8356),(10200,8357),(10201,8358),(10202,8359),(10203,8360),(10204,8361),(10205,8362),(10206,8363),(10207,8364),(10208,8365),(10210,8366),(10213,8367),(10214,8368),(10215,8369),(10216,8370),(10217,8372),(10218,8373),(10219,8375),(10220,8376),(10221,8377),(10222,8378),(10223,8379),(10226,8380),(10227,8381),(10228,8382),(10229,8383),(10230,8384),(10231,8385),(10232,8386),(10233,8387),(10235,8388),(10237,8389),(10238,8391),(10239,8392),(10240,8393),(10241,8394),(10242,8395),(10243,8396),(10244,8397),(10245,8398),(10246,8399),(10247,8400),(10249,8401),(10252,8402),(10253,8403),(10254,8404),(10255,8405),(10256,8406),(10260,8407),(10261,8408),(10262,8409),(10266,8410),(10267,8411),(10268,8412),(10269,8415),(10270,8416),(10271,8418),(10272,8419),(10273,8420),(10274,8421),(10275,8424),(10276,8425),(10277,8426),(10280,8428),(10281,8429),(10283,8431),(10284,8432),(10285,8433),(10286,8434),(10287,8435),(10289,8436),(10291,8437),(10292,8439),(10293,8440),(10294,8441),(10295,8442),(10296,8443),(10297,8444),(10298,8445),(10299,8446),(10300,8447),(10301,8448),(10302,8449),(10303,8450),(10304,8451),(10307,8452),(10310,8453),(10311,8455),(10312,8456),(10314,8457),(10315,8458),(10316,8459),(10317,8461),(10320,8462),(10321,8465),(10322,8466),(10324,8467),(10325,8473),(10326,8474),(10327,8475),(10328,8476),(10329,8477),(10330,8478),(10331,8479),(10332,8480),(10333,8481),(10334,8482),(10335,8483),(10336,8484),(10337,8485),(10338,8486),(10339,8487),(10343,8488),(10345,8489),(10346,8490),(10347,8491),(10350,8492),(10354,8493),(10355,8494),(10356,8495),(10361,8496),(10365,8497),(10366,8498),(10367,8499),(10372,8500),(10376,8501),(10377,8502),(10381,8503),(10386,8504),(10390,8505),(10393,8506),(10395,8508),(10400,8509),(10404,8511),(10405,8512),(10406,8514),(10407,8515),(10408,8516),(10409,8517),(10413,8518),(10414,8519),(10415,8520),(10416,8521),(10417,8522),(10420,8523),(10421,8524),(10422,8525),(10423,8526),(10424,8527),(10426,8528),(10427,8529),(10430,8530),(10431,8531),(10433,8532),(10434,8533),(10437,8534),(10438,8535),(10439,8536),(10442,8537),(10443,8538),(10446,8539),(10448,8541),(10451,8542),(10452,8544),(10453,8549),(10454,8550),(10455,8551),(10456,8552),(10457,8553),(10458,8554),(10459,8555),(10460,8556),(10461,8557),(10462,8559),(10464,8560),(10467,8561),(10468,8562),(10472,8563),(10473,8564),(10474,8565),(10475,8566),(10476,8567),(10477,8568),(10478,8569),(10479,8570),(10480,8571),(10481,8572),(10482,8573),(10483,8574),(10487,8575),(10489,8576),(10490,8577),(10493,8578),(10496,8580),(10497,8581),(10503,8582),(10504,8583),(10505,8584),(10506,8585),(10508,8586),(10510,8587),(10512,8588),(10513,8589),(10525,8590),(10537,8591),(10550,8593),(10551,8594),(10559,8596),(10567,8599),(10568,8600),(10569,8601),(10570,8602),(10571,8603),(10574,8604),(10575,8605),(10576,8606),(10578,8607),(10580,8608),(10585,8609),(10587,8611),(10589,8612),(10594,8613),(10599,8614),(10604,8615),(10612,8616),(10620,8617),(10625,8618),(10630,8619),(10635,8620),(10641,8621),(10645,8622),(10646,8623),(10647,8624),(10651,8625),(10656,8626),(10657,8627),(10663,8628),(10667,8629),(10670,8630),(10674,8631),(10675,8632),(10679,8633),(10685,8634),(10686,8635),(10688,8637),(10689,8641),(10690,8642),(10691,8644),(10692,8645),(10693,8646),(10694,8647),(10695,8648),(10696,8649),(10697,8650),(10698,8651),(10699,8652),(10700,8653),(10701,8654),(10702,8655),(10703,8656),(10704,8657),(10705,8658),(10707,8660),(10709,8664),(10710,8665),(10712,8668),(10713,8669),(10714,8670),(10715,8671),(10716,8672),(10717,8673),(10719,8674),(10721,8675),(10723,8676),(10724,8677),(10736,8678),(10748,8679),(10761,8681),(10762,8682),(10770,8684),(10778,8687),(10779,8688),(10780,8689),(10781,8691),(10782,8692),(10786,8693),(10798,8694),(10814,8695),(10827,8696),(10829,8698),(10830,8699),(10834,8700),(10846,8701),(10862,8702),(10875,8703),(10877,8705),(10878,8706),(10890,8707),(10906,8708),(10919,8709),(10921,8711),(10922,8712),(10930,8713),(10931,8714),(10935,8715),(10940,8716),(10941,8717),(10944,8719),(10946,8722),(10947,8723),(10955,8724),(10959,8725),(10961,8727),(10962,8728),(10970,8729),(10982,8730),(10994,8731),(11011,8732),(11013,8734),(11014,8735),(11022,8736),(11034,8737),(11051,8738),(11053,8740),(11054,8741),(11071,8742),(11073,8744),(11074,8745),(11086,8746),(11103,8747),(11106,8750),(11118,8751),(11135,8752),(11137,8754),(11138,8758),(11139,8759),(11140,8760),(11141,8761),(11142,8762),(11143,8763),(11144,8764),(11146,8765),(11148,8766),(11149,8768),(11150,8769),(11153,8770),(11154,8772),(11155,8773),(11156,8774),(11157,8775),(11158,8776),(11159,8777),(11160,8778),(11161,8779),(11162,8780),(11165,8782),(11166,8783),(11167,8784),(11169,8786),(11170,8787),(11171,8788),(11173,8789),(11174,8790),(11175,8791),(11176,8792),(11177,8793),(11178,8794),(11181,8795),(11182,8796),(11183,8797),(11184,8798),(11185,8799),(11187,8800),(11191,8801),(11193,8802),(11196,8804),(11197,8805),(11198,8806),(11199,8807),(11200,8808),(11201,8809),(11202,8810),(11205,8811),(11206,8812),(11208,8814),(11209,8815),(11210,8816),(11211,8817),(11212,8818),(11216,8819),(11218,8822),(11220,8824),(11221,8826),(11222,8827),(11223,8828),(11225,8829),(11228,8830),(11229,8831),(11230,8832),(11231,8833),(11232,8834),(11233,8839),(11234,8842),(11235,8843),(11236,8844),(11238,8847),(11240,8848),(11241,8849),(11242,8850),(11243,8851),(11244,8852),(11245,8853),(11246,8854),(11247,8855),(11248,8856),(11250,8858),(11251,8859),(11252,8861),(11253,8862),(11254,8863),(11255,8864),(11256,8865),(11257,8866),(11258,8868),(11259,8870),(11260,8871),(11261,8872),(11262,8873),(11263,8874),(11265,8876),(11267,8884),(11268,8885),(11269,8886),(11270,8887),(11271,8888),(11272,8889),(11273,8891),(11275,8892),(11276,8893),(11277,8894),(11279,8897),(11280,8898),(11283,8899),(11286,8900),(11289,8901),(11292,8902),(11294,8905),(11295,8906),(11296,8907),(11297,8908),(11299,8909),(11300,8910),(11302,8911),(11304,8913),(11306,8916),(11307,8917),(11308,8918),(11309,8919),(11311,8920),(11312,8921),(11313,8923),(11315,8926),(11316,8927),(11317,8928),(11318,8929),(11320,8930),(11321,8931),(11322,8933),(11324,8936),(11325,8937),(11326,8938),(11327,8939),(11329,8940),(11330,8941),(11332,8942),(11335,8943),(11336,8945),(11338,8949),(11339,8950),(11340,8951),(11341,8952),(11344,8953),(11345,8954),(11346,8955),(11347,8956),(11348,8957),(11349,8958),(11350,8959),(11351,8960),(11353,8962),(11354,8963),(11355,8964),(11356,8965),(11359,8966),(11360,8967),(11361,8969),(11362,8971),(11363,8972),(11364,8973),(11365,8974),(11366,8975),(11367,8976),(11369,8977),(11372,8978),(11373,8979),(11374,8981),(11377,8982),(11379,8984),(11380,8985),(11383,8986),(11384,8987),(11385,8989),(11390,8990),(11391,8992),(11392,8993),(11393,8994),(11396,8998),(11399,8999),(11400,9000),(11401,9001),(11402,9002),(11403,9003),(11404,9004),(11405,9005),(11410,9006),(11411,9007),(11412,9008),(11413,9009),(11419,9010),(11421,9011),(11422,9012),(11423,9013),(11425,9015),(11427,9016),(11428,9017),(11429,9019),(11430,9020),(11431,9021),(11432,9022),(11433,9023),(11434,9024),(11436,9025),(11437,9026),(11439,9028),(11441,9029),(11442,9030),(11443,9031),(11444,9032),(11445,9034),(11448,9035),(11449,9037),(11453,9040),(11454,9041),(11455,9042),(11456,9043),(11457,9044),(11459,9045),(11461,9046),(11463,9050),(11467,9051),(11468,9052),(11469,9053),(11470,9054),(11471,9055),(11472,9056),(11473,9057),(11474,9058),(11475,9059),(11476,9060),(11477,9061),(11482,9062),(11483,9063),(11484,9064),(11485,9065),(11491,9066),(11493,9067),(11494,9068),(11495,9069),(11497,9071),(11499,9072),(11500,9073),(11501,9075),(11502,9076),(11503,9077),(11504,9078),(11505,9079),(11508,9080),(11509,9082),(11510,9083),(11511,9084),(11512,9085),(11513,9086),(11514,9087),(11515,9088),(11519,9089),(11520,9090),(11521,9091),(11523,9093),(11524,9094),(11525,9095),(11526,9096),(11527,9097),(11528,9098),(11529,9099),(11530,9100),(11531,9101),(11532,9102),(11533,9103),(11534,9104),(11536,9105),(11537,9106),(11538,9107),(11540,9108),(11541,9109),(11542,9110),(11543,9111),(11544,9113),(11545,9114),(11546,9115),(11548,9117),(11549,9118),(11550,9119),(11551,9120),(11552,9121),(11553,9122),(11554,9123),(11555,9124),(11556,9125),(11557,9126),(11558,9127),(11559,9128),(11560,9129),(11561,9130),(11562,9131),(11563,9132),(11564,9133),(11565,9134),(11566,9135),(11567,9136),(11568,9137),(11569,9138),(11570,9139),(11571,9140),(11573,9141),(11575,9142),(11578,9143),(11579,9144),(11580,9145),(11584,9146),(11587,9147),(11588,9148),(11589,9149),(11591,9150),(11593,9151),(11594,9153),(11595,9154),(11596,9155),(11597,9156),(11598,9157),(11599,9158),(11600,9159),(11602,9160),(11605,9161),(11606,9162),(11608,9163),(11609,9164),(11610,9165),(11612,9167),(11613,9169),(11614,9171),(11617,9172),(11618,9173),(11619,9174),(11620,9175),(11624,9176),(11627,9177),(11630,9179),(11632,9183),(11634,9184),(11638,9187),(11639,9188),(11640,9189),(11641,9190),(11642,9191),(11643,9192),(11644,9193),(11645,9194),(11647,9195),(11650,9196),(11651,9197),(11652,9198),(11653,9199),(11654,9200),(11655,9201),(11658,9202),(11659,9205),(11660,9206),(11661,9207),(11662,9208),(11663,9209),(11664,9210),(11665,9212),(11666,9213),(11668,9215),(11669,9218),(11670,9219),(11671,9220),(11675,9221),(11676,9222),(11679,9223),(11680,9224),(11681,9225),(11682,9226),(11686,9228),(11688,9229),(11691,9230),(11692,9233),(11693,9234),(11696,9235),(11697,9237),(11698,9238),(11699,9239),(11700,9240),(11701,9241),(11702,9242),(11703,9243),(11704,9244),(11705,9245),(11707,9246),(11709,9247),(11711,9248),(11714,9249),(11715,9250),(11716,9251),(11717,9252),(11718,9253),(11723,9254),(11726,9255),(11727,9256),(11728,9257),(11730,9258),(11733,9259),(11734,9261),(11735,9262),(11736,9263),(11737,9264),(11738,9265),(11739,9266),(11740,9267),(11742,9268),(11745,9269),(11746,9270),(11748,9271),(11749,9272),(11750,9273),(11752,9275),(11753,9277),(11754,9279),(11756,9280),(11759,9281),(11760,9282),(11761,9283),(11762,9284),(11763,9285),(11764,9286),(11769,9287),(11772,9288),(11776,9290),(11778,9294),(11780,9295),(11782,9296),(11785,9297),(11786,9298),(11787,9300),(11788,9301),(11789,9302),(11790,9303),(11791,9304),(11793,9305),(11796,9306),(11797,9307),(11798,9308),(11802,9309),(11803,9310),(11806,9311),(11808,9312),(11811,9313),(11812,9314),(11814,9316),(11815,9317),(11819,9318),(11822,9319),(11823,9320),(11824,9322),(11825,9323),(11826,9324),(11827,9325),(11828,9326),(11830,9327),(11833,9328),(11834,9329),(11835,9330),(11836,9331),(11837,9332),(11838,9333),(11839,9334),(11840,9335),(11841,9336),(11844,9337),(11845,9338),(11849,9340),(11851,9344),(11852,9345),(11853,9346),(11854,9347),(11856,9350),(11859,9351),(11862,9352),(11863,9353),(11864,9355),(11865,9356),(11868,9357),(11869,9359),(11871,9360),(11875,9363),(11877,9364),(11878,9365),(11879,9366),(11880,9367),(11881,9368),(11882,9369),(11883,9370),(11886,9371),(11887,9372),(11890,9373),(11893,9374),(11894,9375),(11896,9377),(11897,9378),(11898,9379),(11899,9380),(11900,9382),(11901,9383),(11902,9384),(11903,9385),(11905,9388),(11906,9389),(11908,9390),(11910,9391),(11911,9392),(11912,9393),(11913,9394),(11914,9395),(11916,9396),(11918,9397),(11920,9398),(11921,9400),(11923,9403),(11924,9404),(11925,9405),(11926,9406),(11927,9407),(11928,9408),(11930,9409),(11932,9410),(11933,9412),(11934,9414),(11936,9415),(11937,9416),(11938,9417),(11939,9418),(11940,9419),(11942,9420),(11944,9421),(11946,9422),(11948,9423),(11949,9425),(11951,9428),(11952,9429),(11953,9430),(11954,9431),(11955,9432),(11956,9433),(11957,9434),(11958,9435),(11959,9436),(11960,9437),(11962,9438),(11963,9439),(11964,9440),(11965,9442),(11966,9443),(11967,9444),(11968,9446),(11969,9447),(11970,9448),(11971,9449),(11973,9450),(11974,9451),(11975,9452),(11977,9455),(11978,9456),(11979,9457),(11980,9459),(11981,9460),(11982,9462),(11984,9465),(11985,9466),(11986,9467),(11987,9468),(11988,9469),(11989,9470),(11990,9471),(11991,9472),(11997,9473),(12003,9474),(12007,9475),(12008,9476),(12009,9477),(12010,9478),(12011,9479),(12012,9481),(12013,9482),(12014,9483),(12015,9485),(12016,9486),(12017,9487),(12018,9488),(12019,9489),(12020,9491),(12021,9492),(12022,9493),(12023,9494),(12024,9495),(12025,9496),(12026,9497),(12029,9498),(12032,9499),(12033,9501),(12035,9503),(12036,9505),(12039,9507),(12040,9509),(12042,9512),(12043,9513),(12045,9514),(12046,9515),(12047,9516),(12048,9517),(12050,9518),(12052,9519),(12054,9523),(12055,9524),(12056,9525),(12057,9526),(12058,9527),(12059,9528),(12061,9529),(12063,9530),(12064,9532),(12065,9534),(12068,9535),(12069,9536),(12072,9537),(12075,9538),(12076,9540),(12077,9541),(12080,9542),(12081,9544),(12082,9545),(12084,9546),(12087,9547),(12089,9548),(12090,9550),(12092,9551),(12095,9554),(12097,9555),(12098,9556),(12099,9557),(12100,9558),(12101,9559),(12102,9560),(12105,9562),(12106,9563),(12107,9564),(12108,9565),(12109,9566),(12111,9567),(12113,9572),(12115,9573),(12116,9574),(12117,9575),(12120,9576),(12123,9577),(12124,9579),(12125,9580),(12126,9581),(12127,9582),(12128,9583),(12129,9584),(12130,9585),(12131,9586),(12132,9587),(12133,9588),(12134,9589),(12136,9590),(12137,9591),(12138,9592),(12139,9593),(12140,9594),(12141,9595),(12142,9596),(12143,9597),(12144,9598),(12145,9599),(12146,9600),(12147,9601),(12148,9602),(12149,9603),(12150,9604),(12151,9605),(12152,9606),(12153,9607),(12154,9608),(12156,9609),(12157,9610),(12158,9611),(12159,9612),(12161,9614),(12162,9615),(12164,9616),(12165,9617),(12166,9618),(12167,9619),(12168,9622),(12169,9625),(12170,9626),(12171,9627),(12172,9628),(12173,9629),(12174,9630),(12175,9631),(12176,9632),(12177,9633),(12178,9634),(12179,9635),(12181,9636),(12182,9637),(12183,9638),(12185,9639),(12186,9640),(12187,9641),(12188,9642),(12189,9643),(12190,9644),(12191,9645),(12192,9646),(12193,9647),(12194,9650),(12195,9651),(12196,9652),(12197,9653),(12198,9654),(12199,9655),(12200,9658),(12201,9659),(12202,9660),(12203,9661),(12204,9662),(12207,9663),(12208,9664),(12209,9665),(12210,9666),(12211,9667),(12214,9669),(12216,9671),(12218,9672),(12219,9673),(12223,9674),(12226,9675),(12227,9676),(12230,9677),(12235,9678),(12236,9680),(12240,9681),(12244,9682),(12248,9683),(12251,9684),(12252,9685),(12255,9686),(12260,9687),(12261,9689),(12265,9690),(12266,9691),(12267,9692),(12268,9693),(12272,9694),(12273,9695),(12274,9696),(12276,9697),(12277,9698),(12278,9699),(12282,9700),(12283,9701),(12284,9702),(12288,9703),(12292,9704),(12297,9705),(12299,9706),(12300,9708),(12304,9709),(12305,9710),(12306,9711),(12308,9712),(12310,9713),(12311,9714),(12313,9715),(12315,9718),(12316,9719),(12318,9720),(12319,9721),(12320,9722),(12321,9723),(12322,9724),(12323,9725),(12324,9726),(12327,9727),(12329,9729),(12332,9730),(12333,9731),(12334,9732),(12337,9733),(12338,9735),(12340,9736),(12341,9737),(12343,9738),(12344,9739),(12345,9740),(12346,9741),(12347,9742),(12348,9743),(12349,9744),(12350,9745),(12351,9746),(12352,9747),(12353,9748),(12354,9750),(12355,9752),(12356,9753),(12357,9754),(12358,9755),(12359,9756),(12360,9757),(12362,9759),(12363,9762),(12364,9763),(12365,9764),(12366,9765),(12367,9766),(12368,9767),(12369,9768),(12370,9769),(12371,9771),(12372,9774),(12373,9775),(12374,9776),(12376,9778),(12377,9779),(12378,9780),(12379,9781),(12382,9782),(12383,9784),(12384,9787),(12385,9788),(12386,9789),(12387,9790),(12388,9791),(12389,9792),(12391,9793),(12393,9794),(12394,9796),(12395,9798),(12396,9799),(12397,9800),(12398,9801),(12399,9802),(12400,9803),(12404,9804),(12405,9805),(12407,9806),(12408,9807),(12409,9808),(12413,9809),(12414,9810),(12415,9811),(12419,9812),(12420,9813),(12421,9814),(12423,9815),(12424,9817),(12425,9818),(12426,9819),(12427,9820),(12428,9821),(12429,9822),(12430,9823),(12431,9824),(12432,9825),(12433,9826),(12434,9827),(12435,9828),(12436,9829),(12439,9830),(12441,9832),(12442,9833),(12444,9834),(12445,9835),(12446,9836),(12447,9837),(12448,9838),(12449,9839),(12450,9840),(12451,9841),(12452,9842),(12453,9843),(12454,9844),(12455,9845),(12456,9846),(12457,9847),(12460,9848),(12463,9850),(12465,9852),(12466,9853),(12468,9854),(12469,9855),(12470,9856),(12471,9857),(12472,9858),(12473,9859),(12474,9860),(12475,9862),(12476,9863),(12477,9864),(12478,9865),(12479,9866),(12480,9867),(12481,9868),(12483,9870),(12484,9871),(12485,9872),(12486,9873),(12487,9874),(12488,9875),(12491,9876),(12494,9878),(12496,9880),(12497,9881),(12499,9882),(12500,9883),(12501,9884),(12502,9885),(12503,9886),(12504,9887),(12505,9888),(12506,9889),(12507,9891),(12508,9892),(12509,9893),(12510,9894),(12511,9897),(12512,9898),(12513,9899),(12514,9900),(12515,9901),(12516,9902),(12517,9903),(12520,9905),(12521,9906),(12523,9907),(12526,9908),(12527,9909),(12528,9910),(12529,9911),(12530,9912),(12531,9914),(12534,9915),(12535,9916),(12538,9917),(12539,9918),(12542,9920),(12543,9921),(12548,9922),(12553,9924),(12555,9927),(12556,9928),(12557,9929),(12558,9931),(12559,9933),(12560,9934),(12561,9937),(12562,9938),(12563,9939),(12564,9940),(12565,9941),(12566,9942),(12567,9943),(12568,9944),(12569,9945),(12570,9946),(12571,9947),(12572,9948),(12573,9949),(12574,9950),(12575,9951),(12576,9952),(12577,9953),(12581,9954),(12582,9955),(12585,9956),(12586,9957),(12588,9958),(12589,9959),(12590,9960),(12591,9961),(12595,9962),(12596,9963),(12598,9964),(12599,9965),(12600,9966),(12601,9967),(12602,9968),(12603,9969),(12604,9970),(12605,9971),(12606,9972),(12607,9973),(12608,9976),(12609,9977),(12610,9978),(12611,9979),(12612,9982),(12613,9983),(12614,9984),(12615,9985),(12616,9986),(12617,9987),(12618,9988),(12619,9989),(12620,9990),(12621,9991),(12622,9992),(12623,9993),(12626,9994),(12628,9995),(12629,9996),(12630,9997),(12631,9998),(12632,10001),(12633,10002),(12634,10003),(12635,10004),(12636,10005),(12637,10006),(12638,10007),(12639,10008),(12640,10009),(12641,10010),(12642,10011),(12643,10012),(12646,10013),(12647,10014),(12648,10016),(12649,10017),(12650,10018),(12651,10019),(12652,10021),(12653,10022),(12654,10023),(12655,10024),(12656,10026),(12657,10027),(12658,10028),(12659,10029),(12660,10030),(12661,10031),(12662,10032),(12663,10033),(12664,10034),(12667,10035),(12669,10036),(12670,10038),(12671,10039),(12672,10041),(12673,10043),(12674,10044),(12675,10045),(12676,10046),(12677,10047),(12678,10048),(12681,10049),(12682,10050),(12683,10051),(12684,10052),(12685,10054),(12686,10056),(12687,10057),(12688,10059),(12692,10060),(12697,10061),(12699,10062),(12700,10064),(12701,10066),(12702,10067),(12703,10068),(12704,10069),(12705,10070),(12706,10071),(12710,10072),(12711,10073),(12712,10074),(12713,10077),(12714,10078),(12717,10079),(12720,10080),(12723,10082),(12724,10085),(12725,10086),(12726,10087),(12730,10088),(12731,10089),(12732,10090),(12736,10092),(12737,10093),(12739,10094),(12740,10095),(12741,10096),(12742,10097),(12743,10098),(12744,10099),(12745,10100),(12746,10101),(12747,10102),(12748,10103),(12749,10104),(12750,10105),(12751,10106),(12752,10107),(12755,10108),(12757,10110),(12758,10111),(12759,10112),(12760,10115),(12761,10116),(12762,10117),(12763,10119),(12764,10120),(12765,10121),(12766,10122),(12767,10123),(12768,10124),(12773,10125),(12775,10126),(12776,10128),(12777,10129),(12779,10131),(12780,10132),(12784,10133),(12786,10134),(12787,10135),(12788,10136),(12789,10137),(12790,10138),(12791,10139),(12792,10140),(12797,10141),(12800,10142),(12801,10144),(12803,10146),(12804,10147),(12805,10148),(12806,10149),(12807,10150),(12808,10151),(12809,10152),(12814,10153),(12815,10154),(12817,10155),(12818,10156),(12819,10158),(12820,10160),(12822,10164),(12823,10165),(12827,10166),(12829,10167),(12830,10168),(12834,10170),(12835,10171),(12836,10172),(12837,10173),(12839,10174),(12840,10175),(12841,10177),(12842,10180),(12843,10181),(12844,10182),(12845,10183),(12846,10184),(12850,10185),(12851,10186),(12854,10187),(12855,10188),(12858,10189),(12861,10190),(12862,10192),(12863,10193),(12864,10195),(12865,10196),(12867,10197),(12868,10198),(12869,10199),(12870,10200),(12873,10201),(12874,10202),(12878,10204),(12879,10206),(12880,10209),(12881,10210),(12882,10211),(12883,10212),(12884,10213),(12885,10214),(12886,10215),(12887,10216),(12888,10219),(12889,10220),(12890,10221),(12891,10222),(12892,10223),(12893,10224),(12895,10225),(12896,10228),(12897,10229),(12898,10230),(12899,10231),(12900,10232),(12901,10233),(12902,10234),(12907,10236),(12909,10238),(12910,10241),(12911,10242),(12913,10246),(12914,10247),(12915,10248),(12916,10249),(12917,10250),(12918,10251),(12919,10252),(12920,10253),(12922,10254),(12923,10256),(12924,10257),(12925,10258),(12926,10259),(12927,10260),(12929,10262),(12930,10264),(12931,10266),(12932,10268),(12935,10271),(12939,10272),(12940,10273),(12943,10274),(12944,10275),(12945,10276),(12946,10278),(12947,10279),(12948,10280),(12949,10281),(12950,10282),(12952,10283),(12954,10284),(12956,10285),(12957,10287),(12958,10288),(12959,10289),(12960,10290),(12961,10291),(12962,10292),(12963,10293),(12964,10295),(12965,10296),(12967,10298),(12968,10299),(12969,10300),(12970,10301),(12971,10302),(12972,10304),(12973,10305),(12974,10306),(12975,10307),(12980,10308),(12981,10309),(12982,10310),(12983,10311),(12989,10312),(12991,10313),(12992,10314),(12993,10315),(12995,10317),(12997,10318),(12998,10319),(12999,10322),(13000,10323),(13001,10324),(13002,10325),(13003,10326),(13004,10327),(13005,10328),(13006,10329),(13007,10330),(13008,10331),(13009,10332),(13010,10333),(13011,10334),(13012,10335),(13013,10336),(13014,10337),(13015,10338),(13016,10339),(13017,10340),(13018,10342),(13023,10343),(13024,10344),(13025,10345),(13026,10346),(13032,10347),(13035,10348),(13036,10349),(13037,10350),(13038,10351),(13039,10353),(13040,10354),(13041,10355),(13042,10356),(13043,10357),(13044,10358),(13046,10359),(13047,10360),(13049,10362),(13051,10363),(13052,10364),(13053,10365),(13054,10366),(13055,10367),(13056,10368),(13057,10369),(13058,10370),(13059,10371),(13060,10373),(13061,10374),(13062,10375),(13063,10376),(13064,10377),(13065,10379),(13066,10380),(13067,10381),(13068,10382),(13069,10383),(13070,10384),(13071,10386),(13074,10387),(13075,10390),(13076,10393),(13077,10394),(13078,10395),(13079,10396),(13080,10397),(13081,10398),(13082,10399),(13083,10400),(13084,10401),(13089,10402),(13090,10403),(13091,10404),(13092,10405),(13098,10406),(13100,10407),(13101,10408),(13102,10409),(13104,10411),(13106,10412),(13107,10413),(13108,10415),(13109,10416),(13110,10417),(13111,10418),(13112,10419),(13113,10420),(13115,10421),(13116,10422),(13118,10424),(13120,10425),(13121,10426),(13122,10427),(13123,10428),(13124,10429),(13125,10430),(13126,10431),(13127,10432),(13128,10434),(13129,10435),(13130,10436),(13131,10437),(13132,10438),(13133,10439),(13134,10440),(13135,10441),(13136,10442),(13137,10444),(13138,10446),(13141,10447),(13142,10449),(13143,10453),(13144,10454),(13145,10455),(13146,10456),(13147,10457),(13148,10458),(13149,10459),(13150,10460),(13151,10461),(13152,10462),(13153,10463),(13154,10464),(13155,10465),(13156,10466),(13159,10467),(13161,10469),(13162,10471),(13163,10472),(13164,10473),(13165,10474),(13166,10475),(13167,10476),(13169,10477),(13170,10478),(13171,10479),(13176,10480),(13178,10481),(13179,10482),(13180,10483),(13181,10484),(13182,10485),(13183,10486),(13184,10487),(13185,10488),(13186,10489),(13189,10490),(13192,10491),(13197,10493),(13199,10496),(13202,10497),(13203,10498),(13204,10499),(13207,10500),(13208,10501),(13209,10502),(13211,10503),(13212,10505),(13214,10506),(13215,10507),(13216,10508),(13217,10509),(13218,10510),(13219,10511),(13220,10512),(13221,10513),(13222,10514),(13223,10515),(13224,10516),(13225,10517),(13226,10518),(13227,10519),(13228,10520),(13229,10521),(13230,10523),(13231,10524),(13234,10525),(13238,10526),(13240,10527),(13243,10528),(13244,10529),(13245,10530),(13246,10531),(13247,10532),(13248,10533),(13249,10534),(13253,10535),(13254,10536),(13262,10538),(13264,10542),(13267,10543),(13268,10545),(13269,10546),(13270,10549),(13271,10550),(13272,10551),(13273,10552),(13274,10553),(13276,10554),(13278,10555),(13279,10556),(13280,10557),(13281,10558),(13282,10559),(13283,10560),(13284,10561),(13287,10562),(13290,10563),(13291,10564),(13292,10565),(13293,10566),(13296,10567),(13299,10569),(13300,10570),(13301,10571),(13302,10572),(13305,10573),(13306,10575),(13307,10577),(13308,10578),(13309,10579),(13311,10580),(13312,10582),(13313,10583),(13314,10584),(13315,10586),(13316,10587),(13317,10588),(13318,10589),(13323,10590),(13324,10591),(13325,10592),(13327,10593),(13328,10595),(13329,10596),(13330,10597),(13331,10598),(13332,10599),(13333,10600),(13334,10601),(13335,10602),(13336,10603),(13337,10604),(13338,10605),(13339,10606),(13340,10608),(13341,10609),(13342,10610),(13343,10611),(13344,10612),(13345,10613),(13346,10614),(13347,10615),(13348,10617),(13349,10618),(13350,10619),(13351,10620),(13352,10621),(13353,10622),(13354,10623),(13355,10624),(13356,10625),(13357,10626),(13358,10628),(13359,10629),(13360,10630),(13361,10631),(13362,10632),(13363,10633),(13364,10634),(13365,10636),(13366,10637),(13367,10638),(13368,10639),(13369,10640),(13370,10643),(13371,10644),(13372,10645),(13373,10646),(13375,10648),(13379,10650),(13380,10651),(13381,10652),(13382,10653),(13383,10654),(13384,10655),(13385,10656),(13386,10657),(13388,10658),(13389,10659),(13390,10660),(13391,10661),(13392,10662),(13393,10663),(13394,10665),(13396,10666),(13397,10667),(13398,10668),(13399,10669),(13400,10670),(13401,10671),(13404,10672),(13407,10673),(13408,10674),(13409,10675),(13412,10676),(13415,10677),(13416,10679),(13417,10680),(13418,10681),(13419,10682),(13420,10683),(13421,10684),(13422,10685),(13423,10686),(13424,10687),(13425,10688),(13426,10689),(13427,10690),(13428,10691),(13429,10692),(13430,10693),(13431,10694),(13432,10695),(13433,10696),(13434,10697),(13435,10698),(13436,10699),(13437,10700),(13438,10701),(13439,10702),(13441,10704),(13442,10705),(13443,10706),(13444,10707),(13445,10708),(13446,10709),(13447,10710),(13448,10711),(13449,10713),(13450,10715),(13451,10717),(13452,10718),(13453,10719),(13454,10720),(13455,10721),(13456,10722),(13457,10723),(13458,10724),(13462,10725),(13463,10726),(13464,10727),(13468,10728),(13470,10730),(13471,10733),(13472,10734),(13473,10735),(13474,10736),(13475,10737),(13476,10738),(13480,10739),(13481,10740),(13482,10741),(13483,10742),(13484,10743),(13485,10744),(13486,10746),(13487,10747),(13488,10748),(13491,10749),(13494,10751),(13495,10752),(13496,10753),(13497,10754),(13499,10755),(13500,10756),(13503,10757),(13504,10758),(13505,10759),(13506,10760),(13507,10761),(13509,10762),(13510,10763),(13513,10764),(13514,10766),(13515,10767),(13516,10768),(13517,10769),(13518,10770),(13521,10771),(13522,10772),(13523,10774),(13525,10775),(13527,10778),(13528,10779),(13529,10780),(13530,10781),(13531,10782),(13532,10783),(13533,10784),(13538,10785),(13539,10786),(13540,10787),(13546,10788),(13548,10789),(13549,10790),(13550,10791),(13552,10793),(13554,10794),(13555,10795),(13556,10798),(13557,10799),(13558,10800),(13559,10801),(13560,10802),(13561,10803),(13562,10804),(13563,10805),(13566,10806),(13569,10807),(13574,10809),(13575,10811),(13578,10812),(13579,10814),(13580,10815),(13581,10816),(13582,10817),(13583,10818),(13584,10819),(13585,10820),(13589,10821),(13590,10822),(13591,10823),(13593,10825),(13594,10826),(13595,10827),(13596,10828),(13597,10829),(13598,10830),(13599,10831),(13600,10832),(13601,10833),(13602,10834),(13603,10835),(13604,10836),(13606,10837),(13607,10838),(13608,10839),(13610,10840),(13611,10841),(13612,10842),(13613,10843),(13614,10845),(13615,10846),(13616,10847),(13618,10849),(13619,10850),(13620,10851),(13623,10852),(13627,10853),(13629,10854),(13630,10855),(13631,10856),(13632,10857),(13633,10858),(13634,10859),(13635,10860),(13636,10861),(13637,10862),(13638,10863),(13639,10864),(13641,10865),(13644,10866),(13645,10867),(13647,10868),(13648,10869),(13650,10871),(13651,10874),(13652,10875),(13653,10876),(13654,10877),(13656,10878),(13658,10880),(13659,10881),(13660,10882),(13661,10883),(13664,10884),(13665,10887),(13667,10888),(13668,10889),(13669,10890),(13670,10891),(13671,10892),(13672,10893),(13673,10894),(13674,10895),(13675,10896),(13678,10897),(13679,10898),(13680,10899),(13681,10900),(13682,10901),(13683,10902),(13684,10903),(13685,10904),(13686,10905),(13687,10906),(13688,10907),(13689,10908),(13691,10910),(13692,10911),(13693,10912),(13694,10913),(13695,10914),(13696,10915),(13697,10916),(13698,10917),(13699,10918),(13700,10919),(13701,10920),(13702,10921),(13703,10922),(13704,10923),(13705,10924),(13706,10926),(13707,10927),(13710,10928),(13711,10929),(13712,10930),(13713,10931),(13714,10932),(13715,10933),(13716,10934),(13717,10935),(13718,10936),(13719,10937),(13720,10938),(13721,10939),(13722,10940),(13723,10941),(13724,10942),(13725,10943),(13726,10944),(13730,10945),(13731,10946),(13732,10947),(13733,10948),(13737,10949),(13740,10950),(13741,10951),(13742,10952),(13744,10953),(13747,10954),(13748,10956),(13749,10957),(13750,10958),(13751,10959),(13752,10960),(13756,10961),(13759,10962),(13763,10964),(13764,10967),(13765,10968),(13766,10969),(13770,10970),(13771,10971),(13772,10972),(13773,10973),(13774,10974),(13776,10976),(13777,10977),(13778,10979),(13781,10981),(13782,10982),(13783,10983),(13785,10984),(13788,10985),(13789,10986),(13790,10987),(13792,10989),(13793,10990),(13794,10992),(13795,10996),(13798,10997),(13799,10999),(13800,11002),(13801,11003),(13802,11004),(13803,11005),(13806,11006),(13807,11007),(13809,11008),(13813,11014),(13814,11015),(13816,11016),(13818,11017),(13819,11018),(13822,11019),(13823,11021),(13824,11022),(13825,11023),(13829,11024),(13830,11033),(13831,11034),(13832,11035),(13837,11036),(13838,11040),(13839,11042),(13841,11045),(13842,11046),(13844,11047),(13846,11048),(13848,11049),(13850,11050),(13852,11053),(13854,11054),(13855,11055),(13856,11056),(13857,11057),(13858,11058),(13860,11059),(13861,11061),(13862,11062),(13863,11063),(13865,11064),(13867,11065),(13868,11067),(13869,11068),(13871,11069),(13872,11070),(13875,11071),(13876,11073),(13878,11074),(13879,11076),(13880,11077),(13881,11078),(13883,11079),(13884,11080),(13887,11081),(13889,11082),(13891,11083),(13892,11084),(13893,11085),(13895,11086),(13897,11088),(13898,11090),(13899,11091),(13900,11092),(13901,11093),(13903,11094),(13904,11096),(13906,11097),(13907,11098),(13908,11099),(13910,11100),(13912,11102),(13913,11103),(13915,11104),(13917,11105),(13919,11107),(13920,11108),(13921,11109),(13924,11111),(13925,11113),(13927,11119),(13928,11120),(13930,11121),(13931,11122),(13932,11123),(13933,11124),(13934,11125),(13935,11126),(13936,11127),(13937,11128),(13938,11129),(13939,11130),(13940,11131),(13941,11132),(13942,11133),(13943,11134),(13944,11135),(13945,11136),(13946,11137),(13947,11138),(13949,11140),(13950,11142),(13951,11143),(13952,11144),(13953,11145),(13954,11146),(13955,11147),(13956,11148),(13957,11149),(13958,11150),(13959,11151),(13960,11152),(13961,11153),(13962,11154),(13963,11155),(13964,11156),(13965,11157),(13966,11158),(13967,11159),(13968,11160),(13969,11161),(13970,11162),(13971,11163),(13972,11164),(13973,11165),(13974,11166),(13975,11167),(13976,11168),(13977,11169),(13978,11170),(13979,11171),(13980,11172),(13981,11173),(13982,11174),(13983,11175),(13984,11176),(13985,11177),(13986,11178),(13987,11179),(13988,11180),(13989,11181),(13990,11182),(13991,11183),(13992,11184),(13993,11185),(13994,11186),(13995,11187),(13996,11188),(13997,11189),(13998,11190),(13999,11191),(14000,11192),(14001,11193),(14002,11194),(14003,11195),(14004,11196),(14006,11198),(14007,11199),(14008,11200),(14009,11201),(14010,11203),(14011,11204),(14012,11205),(14013,11206),(14014,11207),(14015,11208),(14016,11209),(14017,11210),(14018,11211),(14019,11212),(14020,11213),(14021,11214),(14023,11216),(14025,11222),(14026,11223),(14027,11224),(14028,11225),(14029,11226),(14030,11227),(14031,11228),(14032,11229),(14033,11230),(14034,11231),(14035,11232),(14036,11233),(14037,11234),(14038,11235),(14039,11236),(14040,11237),(14041,11238),(14042,11239),(14043,11240),(14044,11241),(14045,11242),(14046,11243),(14047,11244),(14048,11245),(14049,11246),(14050,11247),(14051,11248),(14052,11249),(14053,11250),(14054,11251),(14055,11252),(14056,11253),(14057,11254),(14058,11255),(14059,11256),(14060,11257),(14061,11258),(14062,11259),(14063,11260),(14064,11261),(14065,11262),(14066,11263),(14067,11264),(14068,11265),(14069,11266),(14070,11267),(14071,11268),(14072,11269),(14073,11270),(14074,11271),(14075,11272),(14076,11273),(14077,11274),(14078,11275),(14079,11276),(14080,11277),(14081,11278),(14082,11279),(14083,11280),(14084,11281),(14085,11282),(14086,11283),(14087,11284),(14088,11285),(14089,11286),(14090,11287),(14091,11288),(14092,11289),(14093,11290),(14094,11291),(14095,11292),(14096,11293),(14097,11294),(14098,11295),(14099,11296),(14100,11297),(14101,11298),(14102,11299),(14103,11300),(14104,11301),(14105,11302),(14106,11303),(14107,11304),(14108,11305),(14109,11306),(14110,11307),(14111,11308),(14112,11309),(14113,11310),(14114,11311),(14115,11312),(14116,11313),(14117,11314),(14118,11315),(14119,11316),(14120,11317),(14121,11318),(14122,11319),(14123,11320),(14124,11321),(14125,11322),(14126,11323),(14127,11324),(14128,11325),(14129,11326),(14130,11327),(14131,11328),(14132,11329),(14133,11330),(14134,11331),(14135,11332),(14136,11333),(14137,11334),(14138,11335),(14139,11336),(14140,11337),(14141,11338),(14142,11339),(14143,11340),(14144,11341),(14145,11342),(14146,11343),(14147,11344),(14148,11345),(14149,11346),(14150,11347),(14151,11348),(14152,11349),(14153,11350),(14154,11351),(14155,11352),(14156,11353),(14157,11354),(14158,11355),(14159,11356),(14160,11357),(14161,11358),(14162,11359),(14163,11360),(14164,11361),(14165,11362),(14166,11363),(14167,11364),(14168,11365),(14169,11366),(14170,11367),(14171,11368),(14172,11369),(14173,11370),(14174,11371),(14175,11372),(14176,11373),(14177,11374),(14178,11375),(14179,11376),(14180,11377),(14181,11378),(14182,11379),(14183,11380),(14184,11381),(14185,11382),(14186,11383),(14187,11384),(14188,11385),(14189,11386),(14190,11387),(14191,11388),(14192,11389),(14193,11390),(14194,11391),(14195,11392),(14196,11393),(14197,11394),(14198,11395),(14199,11396),(14200,11397),(14201,11398),(14202,11399),(14203,11400),(14204,11401),(14205,11402),(14206,11403),(14207,11404),(14208,11405),(14209,11406),(14210,11407),(14211,11408),(14212,11409),(14213,11410),(14214,11411),(14215,11412),(14216,11413),(14217,11414),(14218,11415),(14219,11416),(14220,11417),(14221,11418),(14222,11419),(14223,11420),(14224,11421),(14225,11422),(14226,11423),(14227,11424),(14228,11425),(14229,11426),(14230,11427),(14231,11428),(14232,11429),(14233,11430),(14234,11431),(14235,11432),(14236,11433),(14237,11434),(14238,11435),(14239,11436),(14240,11437),(14241,11438),(14242,11439),(14243,11440),(14244,11441),(14245,11442),(14246,11443),(14247,11444),(14248,11445),(14249,11446),(14250,11447),(14251,11448),(14252,11449),(14253,11450),(14254,11451),(14255,11452),(14256,11453),(14257,11454),(14258,11455),(14259,11456),(14260,11457),(14261,11458),(14262,11459),(14263,11460),(14264,11461),(14265,11462),(14266,11463),(14267,11464),(14268,11465),(14269,11466),(14270,11467),(14271,11468),(14272,11469),(14273,11470),(14274,11471),(14275,11472),(14276,11473),(14277,11474),(14278,11475),(14279,11476),(14280,11477),(14281,11478),(14282,11479),(14283,11480),(14284,11481),(14285,11482),(14286,11483),(14287,11484),(14288,11485),(14289,11486),(14290,11487),(14291,11488),(14292,11489),(14293,11490),(14294,11491),(14295,11492),(14296,11493),(14297,11494),(14298,11495),(14299,11496),(14300,11497),(14301,11498),(14302,11499),(14303,11500),(14304,11501),(14305,11502),(14306,11503),(14307,11504),(14308,11505),(14309,11506),(14310,11507),(14311,11508),(14312,11509),(14313,11510),(14314,11511),(14315,11512),(14316,11513),(14317,11514),(14318,11515),(14319,11516),(14320,11517),(14321,11518),(14322,11519),(14323,11520),(14324,11521),(14325,11522),(14326,11523),(14327,11524),(14328,11525),(14329,11526),(14330,11527),(14331,11528),(14332,11529),(14333,11530),(14334,11531),(14335,11532),(14336,11533),(14337,11534),(14338,11535),(14339,11536),(14340,11537),(14341,11538),(14342,11539),(14343,11540),(14344,11541),(14345,11542),(14346,11543),(14347,11544),(14348,11545),(14349,11546),(14350,11547),(14351,11548),(14352,11549),(14353,11550),(14354,11551),(14355,11552),(14356,11553),(14357,11554),(14358,11555),(14359,11556),(14360,11557),(14361,11558),(14363,11561),(14364,11562),(14365,11563),(14366,11564),(14367,11565),(14368,11566),(14369,11567),(14370,11568),(14371,11569),(14372,11570),(14373,11571),(14374,11572),(14375,11573),(14376,11574),(14377,11575),(14378,11576),(14379,11577),(14380,11578),(14381,11579),(14382,11580),(14383,11581),(14384,11582),(14385,11583),(14386,11584),(14387,11585),(14388,11586),(14389,11587),(14390,11588),(14391,11589),(14392,11590),(14393,11591),(14394,11592),(14395,11593),(14396,11594),(14397,11595),(14398,11596),(14399,11597),(14400,11598),(14401,11599),(14402,11600),(14403,11601),(14404,11602),(14405,11603),(14406,11604),(14407,11605),(14408,11606),(14409,11607),(14410,11608),(14411,11609),(14412,11610),(14413,11611),(14414,11612),(14415,11613),(14416,11614),(14417,11615),(14418,11616),(14419,11617),(14420,11618),(14421,11619),(14422,11620),(14423,11621),(14424,11622),(14425,11623),(14426,11624),(14427,11625),(14428,11626),(14429,11627),(14430,11628),(14431,11629),(14432,11630),(14433,11631),(14434,11632),(14435,11633),(14436,11634),(14437,11635),(14438,11636),(14439,11637),(14440,11638),(14441,11639),(14442,11640),(14443,11641),(14444,11642),(14445,11643),(14446,11644),(14447,11645),(14448,11646),(14449,11647),(14450,11648),(14451,11649),(14452,11650),(14453,11651),(14454,11652),(14455,11653),(14456,11654),(14457,11655),(14458,11656),(14459,11657),(14460,11658),(14461,11659),(14462,11660),(14463,11661),(14464,11662),(14465,11663),(14466,11664),(14467,11665),(14468,11666),(14469,11667),(14470,11668),(14471,11669),(14472,11670),(14473,11671),(14474,11672),(14475,11673),(14476,11674),(14477,11675),(14478,11676),(14479,11677),(14480,11678),(14481,11679),(14482,11680),(14483,11681),(14484,11682),(14485,11683),(14486,11684),(14487,11685),(14488,11686),(14489,11687),(14490,11688),(14491,11689),(14492,11690),(14493,11691),(14494,11692),(14495,11693),(14496,11694),(14497,11695),(14498,11696),(14499,11697),(14500,11698),(14501,11699),(14502,11700),(14503,11701),(14504,11702),(14505,11703),(14506,11704),(14507,11705),(14508,11706),(14509,11707),(14510,11708),(14511,11709),(14512,11710),(14513,11711),(14514,11712),(14515,11713),(14516,11714),(14517,11715),(14518,11716),(14519,11717),(14520,11718),(14521,11719),(14522,11720),(14523,11721),(14524,11722),(14525,11723),(14526,11724),(14527,11725),(14528,11726),(14529,11727),(14530,11728),(14531,11729),(14532,11730),(14533,11731),(14534,11732),(14535,11733),(14536,11734),(14537,11735),(14538,11736),(14539,11737),(14540,11738),(14541,11739),(14542,11740),(14543,11741),(14544,11742),(14545,11743),(14546,11744),(14547,11745),(14548,11746),(14549,11747),(14550,11748),(14551,11749),(14552,11750),(14553,11751),(14554,11752),(14555,11753),(14556,11754),(14557,11755),(14558,11756),(14559,11757),(14560,11758),(14561,11759),(14562,11760),(14563,11761),(14564,11762),(14565,11763),(14566,11764),(14567,11765),(14568,11766),(14569,11767),(14570,11768),(14571,11769),(14572,11770),(14573,11771),(14574,11772),(14575,11773),(14576,11774),(14577,11775),(14578,11776),(14579,11777),(14580,11778),(14581,11779),(14582,11780),(14583,11781),(14584,11782),(14585,11783),(14586,11784),(14587,11785),(14588,11786),(14589,11787),(14590,11788),(14591,11789),(14592,11790),(14593,11791),(14594,11792),(14595,11793),(14596,11794),(14597,11795),(14598,11796),(14599,11797),(14600,11798),(14601,11799),(14602,11800),(14603,11801),(14604,11802),(14605,11803),(14606,11804),(14607,11805),(14608,11806),(14609,11807),(14610,11808),(14611,11809),(14612,11810),(14613,11811),(14614,11812),(14615,11813),(14616,11814),(14617,11815),(14618,11816),(14619,11817),(14620,11818),(14621,11819),(14622,11820),(14623,11821),(14624,11822),(14625,11823),(14626,11824),(14627,11825),(14628,11826),(14629,11827),(14630,11828),(14631,11829),(14632,11830),(14633,11831),(14634,11832),(14635,11833),(14636,11834),(14637,11835),(14638,11836),(14639,11837),(14640,11838),(14641,11839),(14642,11840),(14643,11841),(14644,11842),(14645,11843),(14646,11844),(14647,11845),(14648,11846),(14649,11847),(14650,11848),(14651,11849),(14652,11850),(14653,11851),(14654,11852),(14655,11853),(14656,11854),(14657,11855),(14658,11856),(14659,11857),(14660,11858),(14661,11859),(14662,11860),(14663,11861),(14664,11862),(14665,11863),(14667,11867),(14668,11868),(14669,11869),(14670,11870),(14671,11871),(14672,11872),(14673,11873),(14674,11874),(14675,11875),(14676,11876),(14682,11877),(14683,11878),(14684,11879),(14685,11880),(14686,11881),(14687,11882),(14688,11883),(14689,11884),(14690,11885),(14691,11886),(14692,11887),(14693,11888),(14694,11889),(14695,11890),(14696,11891),(14697,11892),(14698,11893),(14699,11895),(14700,11896),(14701,11897),(14702,11898),(14703,11899),(14704,11900),(14705,11901),(14706,11902),(14707,11903),(14708,11904),(14709,11905),(14710,11906),(14711,11907),(14712,11908),(14713,11909),(14714,11910),(14715,11911),(14716,11912),(14717,11913),(14718,11914),(14719,11915),(14720,11916),(14721,11917),(14722,11918),(14723,11919),(14724,11920),(14725,11921),(14726,11922),(14727,11923),(14728,11924),(14729,11925),(14730,11926),(14731,11927),(14732,11928),(14733,11929),(14734,11930),(14735,11931),(14736,11932),(14737,11933),(14738,11934),(14739,11935),(14740,11936),(14741,11937),(14742,11938),(14743,11939),(14744,11940),(14745,11941),(14746,11942),(14747,11943),(14748,11944),(14749,11945),(14750,11946),(14751,11947),(14752,11948),(14753,11949),(14754,11950),(14755,11951),(14756,11952),(14757,11953),(14758,11954),(14759,11955),(14760,11956),(14761,11957),(14762,11958),(14763,11959),(14764,11960),(14765,11961),(14766,11962),(14767,11963),(14768,11964),(14769,11965),(14770,11966),(14771,11967),(14772,11968),(14773,11969),(14774,11970),(14775,11971),(14776,11973),(14777,11974),(14778,11975),(14779,11976),(14780,11977),(14781,11978),(14782,11979),(14783,11980),(14784,11981),(14785,11982),(14786,11983),(14787,11984),(14788,11985),(14789,11986),(14790,11987),(14791,11988),(14792,11989),(14793,11990),(14794,11991),(14795,11992),(14796,11993),(14797,11995),(14798,11996),(14799,11997),(14800,11998),(14801,11999),(14802,12000),(14803,12001),(14804,12002),(14805,12003),(14806,12004),(14807,12005),(14808,12006),(14809,12007),(14810,12008),(14811,12009),(14812,12010),(14813,12011),(14814,12012),(14815,12013),(14816,12014),(14817,12015),(14818,12016),(14819,12017),(14820,12018),(14821,12019),(14822,12020),(14823,12021),(14824,12022),(14825,12023),(14826,12024),(14827,12025),(14828,12026),(14829,12027),(14830,12028),(14831,12029),(14832,12030),(14833,12031),(14834,12032),(14835,12033),(14836,12034),(14837,12035),(14838,12036),(14839,12037),(14840,12038),(14841,12039),(14842,12040),(14843,12041),(14844,12042),(14845,12043),(14846,12044),(14847,12045),(14848,12046),(14849,12047),(14850,12048),(14851,12049),(14852,12050),(14853,12051),(14854,12052),(14855,12053),(14856,12054),(14857,12055),(14858,12056),(14859,12057),(14860,12058),(14861,12059),(14862,12060),(14863,12061),(14864,12062),(14865,12063),(14866,12064),(14867,12065),(14868,12066),(14869,12067),(14870,12068),(14871,12069),(14872,12070),(14873,12071),(14874,12072),(14875,12073),(14876,12074),(14877,12075),(14878,12076),(14879,12077),(14880,12078),(14881,12079),(14882,12080),(14883,12081),(14884,12082),(14885,12083),(14886,12084),(14887,12085),(14888,12086),(14889,12087),(14890,12088),(14891,12089),(14892,12090),(14893,12091),(14894,12092),(14895,12093),(14896,12094),(14897,12095),(14898,12096),(14899,12097),(14900,12098),(14901,12099),(14902,12100),(14903,12101),(14904,12102),(14905,12103),(14906,12104),(14907,12105),(14908,12106),(14909,12107),(14910,12108),(14911,12109),(14912,12110),(14913,12111),(14914,12112),(14915,12113),(14916,12114),(14917,12115),(14918,12116),(14919,12117),(14920,12118),(14921,12119),(14922,12120),(14923,12121),(14924,12122),(14925,12123),(14926,12124),(14927,12125),(14928,12126),(14929,12127),(14930,12128),(14931,12129),(14932,12130),(14933,12131),(14934,12132),(14935,12133),(14936,12134),(14937,12135),(14938,12136),(14939,12137),(14940,12138),(14941,12139),(14942,12140),(14943,12141),(14944,12142),(14945,12143),(14946,12144),(14947,12145),(14948,12146),(14949,12147),(14950,12148),(14951,12149),(14952,12150),(14953,12151),(14954,12152),(14955,12153),(14956,12154),(14957,12155),(14958,12156),(14959,12157),(14960,12158),(14961,12159),(14962,12160),(14963,12161),(14964,12162),(14965,12163),(14966,12164),(14967,12165),(14968,12166),(14969,12167),(14970,12168),(14971,12169),(14972,12170),(14973,12171),(14974,12172),(14975,12173),(14976,12174),(14977,12175),(14978,12176),(14979,12177),(14980,12178),(14981,12179),(14982,12180),(14983,12181),(14984,12183),(14985,12184),(14986,12185),(14987,12186),(14988,12187),(14989,12188),(14990,12189),(14991,12190),(14992,12191),(14993,12192),(14994,12193),(14995,12194),(14996,12195),(14997,12197),(14998,12198),(14999,12200),(15000,12201),(15001,12202),(15002,12203),(15003,12204),(15004,12205),(15005,12206),(15006,12207),(15007,12209),(15008,12210),(15009,12211),(15010,12212),(15011,12213),(15012,12214),(15013,12216),(15014,12217),(15015,12219),(15016,12220),(15017,12222),(15018,12223),(15019,12224),(15020,12225),(15021,12226),(15022,12227),(15023,12228),(15024,12229),(15025,12230),(15026,12231),(15027,12232),(15028,12233),(15029,12234),(15030,12235),(15031,12236),(15032,12237),(15033,12238),(15034,12239),(15035,12241),(15036,12242),(15037,12243),(15038,12244),(15039,12245),(15040,12246),(15041,12247),(15042,12248),(15043,12249),(15044,12250),(15045,12251),(15046,12252),(15047,12253),(15048,12254),(15049,12255),(15050,12256),(15051,12257),(15052,12259),(15053,12260),(15054,12261),(15055,12262),(15056,12263),(15057,12264),(15058,12265),(15059,12266),(15060,12267),(15061,12268),(15062,12270),(15063,12271),(15064,12272),(15065,12273),(15066,12274),(15067,12275),(15068,12276),(15069,12277),(15070,12279),(15071,12280),(15072,12281),(15073,12282),(15074,12283),(15075,12285),(15076,12286),(15077,12287),(15078,12288),(15079,12289),(15080,12290),(15081,12291),(15082,12292),(15083,12293),(15084,12294),(15085,12295),(15086,12296),(15087,12297),(15088,12299),(15089,12300),(15090,12301),(15091,12302),(15092,12303),(15093,12304),(15094,12305),(15095,12306),(15096,12307),(15098,12309),(15099,12310),(15100,12311),(15101,12312),(15102,12313),(15103,12314),(15104,12315),(15105,12316),(15106,12317),(15107,12318),(15108,12319),(15109,12320),(15110,12321),(15111,12322),(15112,12323),(15113,12324),(15114,12325),(15115,12326),(15116,12328),(15117,12329),(15118,12330),(15119,12331),(15120,12332),(15121,12333),(15122,12334),(15123,12335),(15124,12336),(15125,12337),(15126,12338),(15127,12339),(15128,12340),(15129,12341),(15130,12342),(15131,12343),(15132,12344),(15133,12345),(15134,12347),(15135,12348),(15136,12349),(15137,12350),(15138,12351),(15139,12352),(15140,12353),(15141,12354),(15142,12355),(15143,12356),(15144,12357),(15145,12358),(15146,12359),(15147,12360),(15148,12361),(15149,12362),(15150,12363),(15151,12364),(15152,12365),(15153,12366),(15154,12367),(15155,12368),(15156,12369),(15157,12370),(15158,12371),(15159,12372),(15160,12373),(15161,12374),(15162,12375),(15163,12376),(15164,12377),(15165,12378),(15166,12379),(15167,12380),(15168,12381),(15169,12382),(15170,12383),(15171,12385),(15172,12386),(15173,12387),(15174,12388),(15175,12389),(15176,12390),(15177,12391),(15178,12392),(15179,12393),(15180,12394),(15181,12395),(15182,12396),(15183,12397),(15184,12398),(15185,12399),(15186,12400),(15187,12402),(15188,12403),(15189,12404),(15190,12405),(15191,12406),(15192,12408),(15193,12409),(15194,12410),(15195,12411),(15196,12412),(15197,12413),(15198,12414),(15199,12415),(15200,12416),(15201,12418),(15202,12419),(15203,12420),(15204,12421),(15205,12422),(15206,12423),(15207,12424),(15208,12425),(15209,12427),(15210,12428),(15211,12429),(15212,12430),(15213,12431),(15214,12432),(15215,12433),(15216,12434),(15217,12435),(15218,12436),(15219,12437),(15220,12438),(15221,12439),(15222,12440),(15223,12441),(15224,12442),(15225,12443),(15226,12444),(15227,12445),(15228,12446),(15229,12447),(15230,12448),(15231,12449),(15232,12450),(15233,12451),(15234,12452),(15235,12453),(15236,12454),(15237,12455),(15238,12458),(15239,12459),(15240,12460),(15241,12461),(15242,12462),(15243,12463),(15244,12464),(15245,12465),(15246,12466),(15247,12468),(15248,12469),(15249,12470),(15250,12471),(15251,12472),(15252,12473),(15253,12474),(15254,12475),(15255,12477),(15256,12478),(15257,12479),(15258,12480),(15259,12481),(15260,12482),(15261,12483),(15262,12485),(15263,12486),(15264,12487),(15265,12488),(15266,12489),(15267,12490),(15268,12491),(15269,12492),(15270,12493),(15271,12494),(15272,12495),(15273,12496),(15274,12497),(15275,12498),(15276,12499),(15277,12500),(15278,12501),(15279,12502),(15280,12503),(15281,12504),(15282,12506),(15283,12507),(15284,12508),(15285,12509),(15286,12510),(15287,12511),(15288,12512),(15289,12513),(15290,12514),(15291,12515),(15292,12516),(15293,12517),(15294,12518),(15295,12519),(15296,12520),(15297,12521),(15298,12522),(15299,12523),(15300,12524),(15301,12525),(15302,12526),(15303,12527),(15304,12528),(15305,12529),(15306,12530),(15307,12531),(15308,12532),(15309,12533),(15310,12534),(15311,12535),(15312,12536),(15313,12537),(15314,12538),(15315,12539),(15316,12540),(15317,12541),(15318,12544),(15319,12545),(15320,12546),(15321,12547),(15322,12548),(15323,12549),(15324,12550),(15325,12551),(15326,12552),(15327,12554),(15328,12555),(15329,12556),(15330,12557),(15331,12558),(15332,12559),(15333,12560),(15334,12561),(15335,12562),(15336,12565),(15337,12566),(15338,12567),(15340,12569),(15341,12571),(15342,12572),(15343,12573),(15344,12574),(15345,12575),(15346,12576),(15347,12577),(15348,12578),(15349,12579),(15350,12580),(15351,12581),(15352,12582),(15353,12584),(15354,12586),(15355,12587),(15356,12589),(15357,12590),(15358,12592),(15359,12593),(15360,12595),(15361,12596),(15362,12597),(15363,12598),(15364,12600),(15365,12601),(15366,12602),(15367,12603),(15368,12604),(15369,12605),(15370,12606),(15371,12607),(15372,12608),(15373,12610),(15374,12611),(15375,12612),(15376,12613),(15377,12615),(15378,12616),(15379,12617),(15380,12618),(15381,12619),(15382,12621),(15383,12622),(15384,12623),(15385,12624),(15386,12625),(15387,12626),(15388,12627),(15389,12628),(15390,12629),(15391,12631),(15392,12632),(15393,12633),(15394,12634),(15395,12636),(15396,12637),(15397,12638),(15398,12639),(15399,12641),(15400,12642),(15401,12643),(15402,12644),(15403,12646),(15404,12647),(15405,12648),(15406,12649),(15407,12650),(15408,12652),(15409,12653),(15410,12654),(15411,12655),(15412,12656),(15413,12658),(15414,12659),(15415,12661),(15416,12662),(15417,12664),(15418,12665),(15419,12666),(15420,12667),(15421,12668),(15422,12669),(15423,12670),(15424,12671),(15425,12672),(15426,12673),(15427,12674),(15428,12675),(15429,12676),(15430,12677),(15431,12678),(15432,12679),(15433,12681),(15434,12682),(15435,12683),(15436,12684),(15437,12685),(15438,12686),(15439,12687),(15440,12689),(15441,12690),(15442,12691),(15443,12692),(15444,12693),(15445,12694),(15446,12696),(15447,12697),(15448,12698),(15449,12699),(15450,12700),(15452,12702),(15453,12703),(15454,12704),(15455,12706),(15456,12707),(15457,12708),(15458,12710),(15459,12711),(15460,12712),(15461,12715),(15462,12716),(15463,12717),(15464,12718),(15465,12719),(15466,12720),(15467,12721),(15468,12722),(15469,12723),(15470,12724),(15471,12725),(15472,12726),(15473,12727),(15474,12728),(15475,12730),(15476,12731),(15477,12732),(15478,12733),(15479,12734),(15480,12735),(15481,12736),(15482,12737),(15483,12738),(15484,12739),(15485,12740),(15486,12741),(15488,12743),(15489,12744),(15490,12745),(15491,12748),(15492,12749),(15493,12750),(15494,12751),(15495,12752),(15496,12753),(15497,12754),(15498,12755),(15499,12756),(15500,12757),(15501,12758),(15502,12759),(15503,12761),(15504,12762),(15505,12763),(15506,12764),(15507,12765),(15508,12766),(15509,12767),(15510,12768),(15511,12769),(15513,12771),(15514,12772),(15515,12773),(15516,12775),(15517,12776),(15518,12777),(15519,12778),(15520,12779),(15521,12780),(15522,12781),(15523,12783),(15524,12784),(15525,12785),(15526,12787),(15527,12788),(15528,12789),(15529,12790),(15530,12791),(15531,12792),(15532,12793),(15533,12794),(15534,12795),(15535,12796),(15536,12797),(15537,12798),(15538,12799),(15539,12800),(15540,12801),(15542,12803),(15543,12804),(15544,12805),(15545,12807),(15546,12808),(15547,12809),(15548,12810),(15549,12811),(15550,12812),(15551,12813),(15552,12814),(15553,12815),(15554,12816),(15555,12817),(15556,12818),(15557,12819),(15558,12820),(15559,12821),(15560,12822),(15561,12823),(15562,12824),(15563,12825),(15564,12826),(15565,12827),(15566,12828),(15567,12829),(15568,12830),(15569,12831),(15570,12832),(15571,12833),(15572,12834),(15573,12835),(15574,12836),(15575,12837),(15576,12838),(15577,12839),(15578,12840),(15579,12841),(15580,12842),(15581,12843),(15582,12844),(15583,12845),(15584,12847),(15585,12848),(15586,12849),(15587,12851),(15588,12852),(15589,12853),(15590,12854),(15591,12855),(15592,12856),(15593,12857),(15594,12858),(15595,12859),(15596,12860),(15597,12861),(15598,12862),(15599,12863),(15600,12864),(15601,12865),(15602,12866),(15603,12868),(15604,12869),(15605,12870),(15606,12871),(15607,12872),(15608,12873),(15609,12875),(15610,12876),(15611,12877),(15612,12878),(15614,12880),(15615,12883),(15616,12884),(15617,12885),(15618,12886),(15619,12887),(15620,12888),(15621,12890),(15622,12891),(15623,12892),(15624,12893),(15625,12894),(15626,12895),(15627,12896),(15628,12897),(15629,12898),(15630,12899),(15631,12900),(15632,12902),(15633,12903),(15634,12904),(15635,12905),(15636,12906),(15637,12907),(15638,12908),(15639,12909),(15640,12910),(15641,12911),(15642,12912),(15643,12913),(15644,12914),(15645,12915),(15646,12916),(15647,12917),(15648,12918),(15649,12919),(15650,12920),(15651,12921),(15652,12922),(15653,12923),(15654,12924),(15655,12925),(15656,12926),(15657,12927),(15658,12928),(15659,12929),(15660,12930),(15661,12931),(15662,12932),(15663,12933),(15664,12934),(15665,12935),(15666,12936),(15667,12937),(15668,12938),(15669,12939),(15670,12940),(15671,12941),(15672,12942),(15673,12943),(15674,12944),(15675,12945),(15676,12946),(15677,12947),(15678,12948),(15679,12949),(15680,12950),(15681,12951),(15682,12952),(15683,12953),(15684,12954),(15685,12955),(15686,12956),(15687,12957),(15688,12958),(15689,12959),(15690,12960),(15691,12961),(15692,12962),(15693,12963),(15694,12964),(15695,12965),(15696,12966),(15697,12967),(15698,12968),(15699,12969),(15700,12970),(15701,12971),(15702,12972),(15703,12973),(15704,12974),(15705,12975),(15706,12976),(15707,12977),(15708,12978),(15709,12979),(15710,12980),(15711,12981),(15712,12982),(15713,12983),(15714,12984),(15715,12985),(15716,12986),(15717,12987),(15718,12988),(15719,12989),(15720,12990),(15721,12991),(15722,12992),(15723,12993),(15724,12994),(15725,12995),(15726,12996),(15727,12997),(15728,12998),(15729,12999),(15730,13000),(15731,13001),(15732,13002),(15733,13003),(15734,13004),(15735,13005),(15736,13006),(15737,13007),(15738,13008),(15739,13009),(15740,13010),(15741,13011),(15742,13012),(15743,13013),(15744,13014),(15745,13015),(15746,13016),(15747,13017),(15748,13018),(15749,13019),(15750,13020),(15751,13021),(15752,13022),(15753,13023),(15754,13024),(15755,13025),(15756,13026),(15757,13027),(15758,13028),(15759,13029),(15760,13030),(15761,13031),(15762,13032),(15763,13033),(15764,13034),(15765,13035),(15766,13036),(15767,13037),(15768,13038),(15769,13039),(15770,13040),(15771,13041),(15772,13042),(15773,13043),(15774,13044),(15775,13045),(15776,13046),(15777,13047),(15778,13048),(15779,13049),(15780,13050),(15781,13051),(15782,13052),(15783,13053),(15784,13054),(15785,13055),(15786,13056),(15787,13057),(15788,13058),(15789,13059),(15790,13060),(15791,13061),(15792,13062),(15793,13063),(15794,13064),(15795,13065),(15796,13066),(15797,13067),(15798,13068),(15799,13069),(15800,13071),(15801,13072),(15802,13073),(15803,13074),(15804,13075),(15805,13077),(15806,13079),(15807,13080),(15808,13081),(15809,13082),(15810,13083),(15811,13084),(15812,13086),(15813,13087),(15814,13088),(15815,13089),(15816,13090),(15817,13091),(15818,13092),(15819,13093),(15820,13094),(15821,13095),(15822,13096),(15823,13097),(15824,13098),(15825,13099),(15826,13100),(15827,13101),(15828,13102),(15829,13103),(15830,13104),(15831,13105),(15832,13106),(15833,13107),(15834,13108),(15835,13109),(15836,13110),(15837,13111),(15838,13112),(15839,13113),(15840,13114),(15841,13115),(15842,13116),(15843,13117),(15844,13118),(15845,13119),(15846,13120),(15847,13121),(15848,13122),(15849,13123),(15850,13124),(15851,13125),(15852,13126),(15853,13127),(15854,13128),(15855,13129),(15856,13130),(15857,13131),(15858,13132),(15859,13133),(15860,13134),(15861,13135),(15862,13136),(15863,13137),(15864,13138),(15865,13139),(15866,13140),(15867,13141),(15868,13142),(15869,13143),(15870,13144),(15871,13145),(15872,13146),(15873,13147),(15874,13148),(15875,13149),(15876,13150),(15877,13151),(15879,13153),(15880,13154),(15882,13161),(15884,13162),(15886,13163),(15887,13164),(15888,13165),(15891,13166),(15892,13167),(15893,13168),(15894,13169),(15895,13170),(15898,13172),(15899,13174),(15901,13177),(15902,13178),(15904,13179),(15906,13180),(15908,13183),(15909,13184),(15910,13185),(15912,13186),(15913,13187),(15914,13188),(15915,13189),(15918,13190),(15919,13191),(15920,13192),(15922,13193),(15924,13194),(15925,13195),(15926,13196),(15927,13197),(15930,13198),(15931,13200),(15933,13203),(15934,13205),(15936,13208),(15937,13209),(15938,13210),(15939,13211),(15940,13212),(15943,13213),(15944,13214),(15946,13218),(15948,13219),(15949,13220),(15952,13221),(15953,13222),(15954,13223),(15955,13224),(15958,13226),(15960,13228),(15961,13230),(15962,13231),(15963,13232),(15964,13233),(15965,13234),(15966,13235),(15967,13236),(15968,13237),(15969,13238),(15970,13239),(15971,13241),(15972,13244),(15976,13247),(15977,13248),(15978,13249),(15979,13250),(15980,13251),(15981,13252),(15982,13253),(15983,13254),(15984,13255),(15985,13256),(15986,13257),(15987,13258),(15988,13259),(15989,13260),(15990,13261),(15991,13262),(15992,13263),(15993,13264),(15994,13265),(15995,13266),(15996,13267),(15997,13268),(15998,13269),(15999,13270),(16000,13271),(16001,13272),(16002,13273),(16003,13274),(16004,13275),(16005,13276),(16006,13277),(16007,13278),(16008,13279),(16009,13280),(16010,13281),(16011,13282),(16012,13283),(16013,13284),(16014,13285),(16015,13286),(16016,13287),(16017,13288),(16018,13289),(16019,13290),(16020,13291),(16021,13292),(16022,13293),(16023,13294),(16024,13295),(16025,13296),(16026,13297),(16027,13298),(16028,13299),(16029,13300),(16030,13302),(16031,13303),(16032,13304),(16033,13305),(16034,13306),(16038,13307),(16042,13308),(16044,13309),(16046,13310),(16048,13312),(16049,13313),(16050,13314),(16053,13315),(16055,13317),(16058,13318),(16059,13320),(16060,13321),(16066,13322),(16067,13323),(16068,13324),(16069,13325),(16070,13326),(16071,13327),(16072,13328),(16073,13329),(16074,13330),(16075,13331),(16076,13332),(16077,13333),(16078,13334),(16079,13335),(16080,13336),(16081,13338),(16082,13339),(16084,13340),(16085,13341),(16086,13342),(16087,13343),(16088,13344),(16089,13345),(16090,13346),(16091,13347),(16092,13348),(16093,13349),(16094,13350),(16095,13351),(16096,13352),(16097,13353),(16098,13354),(16099,13355),(16100,13357),(16102,13358),(16104,13359),(16106,13360),(16108,13361),(16110,13362),(16112,13363),(16114,13364),(16116,13365),(16118,13366),(16120,13367),(16122,13368),(16124,13369),(16126,13370),(16128,13371),(16130,13372),(16132,13373),(16134,13374),(16136,13375),(16138,13376),(16140,13377),(16142,13378),(16144,13379),(16146,13380),(16148,13381),(16150,13382),(16152,13383),(16154,13384),(16156,13385),(16157,13386),(16158,13388),(16159,13389),(16160,13390),(16162,13391),(16163,13393),(16165,13394),(16167,13395),(16169,13396),(16171,13397),(16173,13398),(16175,13399),(16176,13400),(16177,13401),(16178,13402),(16179,13403),(16181,13405),(16182,13408),(16184,13409),(16186,13410),(16188,13411),(16190,13412),(16191,13413),(16192,13415),(16194,13418),(16195,13419),(16196,13420),(16197,13421),(16198,13422),(16199,13423),(16200,13424),(16201,13425),(16202,13426),(16203,13427),(16204,13428),(16205,13429),(16206,13430),(16207,13431),(16208,13432),(16209,13433),(16210,13434),(16211,13435),(16212,13436),(16213,13437),(16214,13438),(16215,13439),(16216,13440),(16217,13441),(16218,13442),(16219,13443),(16220,13444),(16221,13445),(16222,13446),(16223,13447),(16224,13448),(16225,13449),(16226,13450),(16227,13451),(16228,13452),(16229,13453),(16230,13454),(16231,13455),(16232,13456),(16233,13457),(16234,13458),(16235,13459),(16236,13460),(16237,13461),(16239,13464),(16241,13465),(16242,13466),(16243,13467),(16244,13468),(16245,13469),(16246,13470),(16247,13471),(16248,13472),(16249,13473),(16250,13474),(16251,13475),(16252,13476),(16253,13477),(16254,13479),(16255,13480),(16256,13481),(16257,13482),(16258,13483),(16259,13484),(16260,13485),(16261,13486),(16262,13487),(16264,13488),(16265,13489),(16266,13490),(16267,13491),(16268,13492),(16269,13493),(16270,13494),(16271,13495),(16272,13496),(16273,13497),(16275,13498),(16277,13499),(16279,13500),(16280,13501),(16282,13502),(16285,13503),(16287,13505),(16288,13506),(16290,13507),(16293,13508),(16295,13510),(16296,13511),(16298,13512),(16299,13513),(16302,13514),(16304,13517),(16305,13519),(16306,13520),(16307,13523),(16308,13524),(16309,13525),(16310,13526),(16311,13527),(16312,13528),(16313,13529),(16314,13530),(16315,13531),(16316,13532),(16317,13533),(16318,13534),(16319,13535),(16320,13536),(16321,13537),(16322,13538),(16323,13539),(16324,13540),(16325,13541),(16326,13542),(16327,13543),(16328,13544),(16329,13545),(16330,13546),(16331,13547),(16332,13548),(16333,13549),(16334,13550),(16335,13551),(16336,13552),(16337,13553),(16338,13554),(16340,13555),(16341,13556),(16342,13557),(16343,13558),(16344,13559),(16345,13560),(16346,13561),(16347,13562),(16353,13563),(16355,13564),(16356,13565),(16357,13566),(16358,13567),(16359,13568),(16360,13569),(16362,13570),(16366,13571),(16369,13572),(16373,13573),(16374,13574),(16378,13575),(16379,13577),(16380,13578),(16381,13579),(16383,13580),(16385,13581),(16388,13582),(16389,13583),(16390,13586),(16391,13587),(16392,13588),(16393,13589),(16394,13590),(16395,13591),(16396,13592),(16397,13593),(16398,13594),(16399,13595),(16400,13596),(16401,13597),(16403,13598),(16404,13599),(16405,13600),(16406,13601),(16407,13602),(16408,13603),(16409,13604),(16410,13605),(16411,13606),(16412,13607),(16413,13608),(16414,13609),(16415,13610),(16416,13611),(16417,13612),(16418,13613),(16419,13614),(16420,13615),(16421,13616),(16422,13617),(16423,13618),(16424,13619),(16425,13620),(16426,13621),(16428,13622),(16429,13623),(16431,13624),(16432,13625),(16433,13626),(16434,13627),(16435,13628),(16436,13629),(16437,13630),(16438,13631),(16439,13632),(16440,13633),(16441,13634),(16442,13635),(16443,13636),(16446,13637),(16447,13638),(16449,13639),(16450,13640),(16451,13641),(16452,13642),(16453,13643),(16454,13644),(16455,13645),(16456,13646),(16457,13647),(16458,13648),(16459,13649),(16460,13650),(16461,13651),(16462,13652),(16463,13653),(16464,13654),(16465,13655),(16466,13656),(16467,13657),(16468,13658),(16469,13659),(16470,13660),(16471,13661),(16472,13662),(16473,13663),(16474,13664),(16475,13665),(16476,13666),(16477,13667),(16478,13668),(16479,13669),(16480,13670),(16481,13671),(16482,13672),(16483,13673),(16484,13674),(16485,13675),(16486,13676),(16487,13677),(16488,13678),(16489,13679),(16490,13680),(16491,13681),(16492,13682),(16493,13683),(16494,13684),(16495,13685),(16496,13686),(16497,13687),(16498,13688),(16499,13689),(16500,13690),(16501,13691),(16502,13692),(16503,13693),(16504,13694),(16505,13695),(16506,13696),(16507,13697),(16508,13698),(16509,13699),(16510,13700),(16511,13701),(16512,13702),(16513,13703),(16514,13704),(16515,13705),(16516,13706),(16517,13707),(16518,13708),(16519,13709),(16520,13710),(16521,13711),(16522,13712),(16523,13713),(16524,13714),(16525,13715),(16526,13716),(16527,13717),(16528,13718),(16529,13719),(16530,13720),(16531,13721),(16532,13722),(16533,13723),(16534,13724),(16535,13725),(16536,13726),(16537,13727),(16538,13728),(16539,13729),(16540,13730),(16541,13731),(16542,13732),(16543,13733),(16544,13734),(16545,13735),(16546,13736),(16547,13737),(16548,13738),(16549,13739),(16550,13740),(16551,13743),(16552,13744),(16553,13745),(16554,13746),(16555,13747),(16556,13748),(16557,13749),(16558,13751),(16559,13752),(16560,13753),(16561,13754),(16562,13755),(16563,13756),(16564,13757),(16565,13758),(16566,13759),(16567,13760),(16568,13761),(16569,13762),(16570,13763),(16571,13765),(16572,13766),(16573,13767),(16574,13768),(16575,13769),(16576,13770),(16577,13771),(16578,13772),(16579,13773),(16580,13774),(16581,13775),(16582,13776),(16585,13777),(16586,13778),(16587,13779),(16588,13780),(16589,13781),(16590,13782),(16591,13784),(16592,13785),(16593,13786),(16594,13788),(16595,13789),(16596,13790),(16597,13792),(16598,13793),(16599,13794),(16600,13795),(16601,13796),(16602,13797),(16603,13798),(16606,13799),(16607,13800),(16608,13801),(16610,13803),(16611,13804),(16612,13805),(16613,13806),(16614,13807),(16615,13808),(16616,13809),(16617,13810),(16618,13811),(16619,13812),(16620,13813),(16621,13814),(16622,13815),(16623,13816),(16624,13817),(16625,13818),(16626,13819),(16627,13820),(16628,13821),(16629,13822),(16630,13823),(16632,13825),(16633,13826),(16634,13828),(16635,13829),(16636,13830),(16637,13831),(16638,13832),(16639,13833),(16640,13835),(16641,13836),(16642,13837),(16643,13839),(16644,13840),(16645,13841),(16646,13843),(16647,13844),(16648,13845),(16649,13846),(16650,13847),(16651,13848),(16652,13849),(16653,13851),(16654,13852),(16655,13853),(16656,13855),(16657,13856),(16658,13857),(16659,13859),(16660,13860),(16661,13861),(16662,13862),(16663,13863),(16664,13864),(16665,13865),(16666,13867),(16667,13868),(16668,13869),(16669,13871),(16670,13872),(16671,13873),(16672,13875),(16674,13877),(16675,13878),(16676,13880),(16677,13882),(16678,13883),(16679,13884),(16680,13885),(16681,13887),(16682,13888),(16683,13889),(16684,13890),(16685,13891),(16686,13892),(16687,13893),(16688,13894),(16689,13895),(16690,13896),(16691,13897),(16692,13898),(16693,13899),(16694,13900),(16695,13901),(16696,13902),(16697,13904),(16698,13905),(16699,13906),(16701,13908),(16702,13909),(16703,13911),(16705,13913),(16707,13915),(16708,13916),(16709,13917),(16710,13918),(16711,13919),(16712,13920),(16713,13921),(16714,13922),(16716,13924),(16717,13925),(16718,13926),(16720,13928),(16721,13929),(16722,13931),(16723,13932),(16724,13933),(16725,13934),(16726,13935),(16727,13936),(16728,13937),(16729,13939),(16730,13940),(16731,13941),(16732,13943),(16733,13944),(16734,13945),(16735,13946),(16736,13948),(16737,13949),(16739,13950),(16740,13951),(16741,13952),(16742,13953),(16743,13954),(16745,13955),(16746,13956),(16748,13958),(16749,13959),(16750,13960),(16751,13961),(16752,13962),(16753,13963),(16755,13964),(16757,13965),(16758,13966),(16759,13967),(16760,13969),(16761,13970),(16762,13971),(16763,13972),(16764,13974),(16765,13975),(16766,13976),(16767,13977),(16768,13978),(16769,13979),(16770,13980),(16771,13981),(16773,13984),(16774,13985),(16775,13987),(16776,13988),(16778,13991),(16779,13992),(16781,13995),(16782,13996),(16783,13997),(16784,13998),(16785,14000),(16786,14002),(16787,14005),(16788,14006),(16789,14007),(16790,14008),(16791,14009),(16792,14011),(16793,14012),(16794,14013),(16795,14014),(16796,14015),(16797,14016),(16798,14017),(16799,14018),(16801,14019),(16802,14021),(16803,14022),(16804,14023),(16805,14024),(16807,14025),(16808,14027),(16809,14028),(16810,14029),(16812,14030),(16813,14034),(16814,14035),(16815,14036),(16816,14037),(16818,14038),(16819,14039),(16820,14040),(16821,14041),(16823,14042),(16824,14043),(16825,14044),(16826,14045),(16828,14046),(16832,14048),(16835,14049),(16838,14050),(16840,14055),(16841,14056),(16842,14057),(16843,14058),(16844,14059),(16845,14060),(16846,14062),(16847,14063),(16848,14064),(16850,14065),(16853,14066),(16854,14068),(16856,14070),(16857,14071),(16858,14072),(16860,14073),(16863,14074),(16864,14077),(16865,14078),(16866,14079),(16867,14080),(16868,14083),(16869,14084),(16870,14085),(16871,14086),(16872,14088),(16873,14089),(16874,14090),(16875,14091),(16876,14095),(16877,14096),(16878,14097),(16879,14098),(16880,14099),(16881,14100),(16882,14101),(16883,14102),(16884,14103),(16885,14104),(16886,14105),(16887,14106),(16888,14107),(16889,14108),(16890,14109),(16891,14110),(16897,14112),(16898,14113),(16899,14114),(16901,14116),(16902,14117),(16903,14118),(16904,14119),(16905,14120),(16906,14122),(16908,14123),(16909,14124),(16910,14125),(16911,14126),(16912,14128),(16913,14129),(16914,14131),(16915,14132),(16916,14133),(16917,14136),(16918,14137),(16919,14138),(16920,14139),(16921,14140),(16922,14141),(16923,14142),(16924,14143),(16925,14145),(16926,14148),(16927,14149),(16928,14150),(16929,14151),(16930,14152),(16933,14153),(16934,14155),(16935,14156),(16936,14157),(16937,14158),(16938,14162),(16939,14163),(16940,14164),(16941,14165),(16942,14166),(16943,14167),(16945,14169),(16946,14170),(16947,14172),(16948,14173),(16949,14174),(16950,14175),(16951,14176),(16952,14177),(16953,14178),(16954,14179),(16955,14180),(16956,14181),(16958,14182),(16961,14183),(16962,14185),(16963,14187),(16964,14188),(16965,14189),(16966,14190),(16968,14191),(16971,14192),(16972,14194),(16973,14196),(16974,14197),(16976,14199),(16977,14200),(16978,14201),(16980,14202),(16982,14204),(16983,14205),(16986,14206),(16987,14208),(16988,14209),(16991,14210),(16992,14211),(16995,14212),(16996,14213),(16998,14217),(16999,14218),(17000,14219),(17001,14220),(17002,14221),(17004,14222),(17005,14223),(17006,14225),(17007,14228),(17008,14229),(17009,14230),(17010,14231),(17011,14232),(17012,14233),(17013,14234),(17015,14235),(17018,14236),(17019,14238),(17020,14240),(17021,14241),(17022,14242),(17023,14243),(17025,14244),(17028,14245),(17029,14247),(17030,14249),(17031,14252),(17032,14253),(17033,14254),(17035,14255),(17036,14259),(17039,14260),(17046,14261),(17050,14262),(17059,14263),(17064,14264),(17068,14265),(17076,14266),(17087,14267),(17100,14268),(17102,14269),(17110,14270),(17113,14271),(17119,14272),(17123,14273),(17124,14274),(17129,14275),(17133,14276),(17139,14277),(17144,14278),(17148,14279),(17162,14280),(17164,14281),(17169,14282),(17171,14283),(17175,14284),(17182,14285),(17187,14286),(17193,14287),(17194,14288),(17195,14290),(17197,14291)]
if __name__ == '__main__':
    _run_main(main, 2)
