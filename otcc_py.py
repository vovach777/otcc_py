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
obj_mode = 0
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
            if 1 if ei >= 0 and _ui(_M, ext_mod + ei * 4)[0] >= 0 else 0:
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
        if 1 if _L1_ei >= 0 and _ui(_M, ext_mod + _L1_ei * 4)[0] >= 0 else 0:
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
        if 1 if ei >= 0 and _ui(_M, ext_mod + ei * 4)[0] >= 0 else 0:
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
                opened_path_off = hfile_off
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
                    if fp != 0:
                        opened_path_off = pool_len
                        k = 0
                        while _M[pbuf + k] != 0:
                            pool_push(_M[pbuf + k])
                            k += 1
                        pool_push(0)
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
                    if fp != 0:
                        opened_path_off = pool_len
                        k = 0
                        while _M[pbuf + k] != 0:
                            pool_push(_M[pbuf + k])
                            k += 1
                        pool_push(0)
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
                if 1 if out_mode != 0 and (0 if obj_mode else 1) else 0:
                    in_hdr_mod = mod_off
                cur_file = opened_path_off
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
    if obj_mode:
        ei = 0
        while ei < n_ext:
            if 1 if _ui(_M, ext_mod + ei * 4)[0] < 0 and find_glb(_ui(_M, ext_name + ei * 4)[0]) < 0 else 0:
                _L1_shadowed = 0
                _L2_j = 0
                while _L2_j < nparams:
                    if pool_eq(_ui(_M, ext_name + ei * 4)[0], _ui(_M, pnames + _L2_j * 4)[0]):
                        _L1_shadowed = 1
                    _L2_j += 1
                if 0 if _L1_shadowed else 1:
                    if 0 if any else 1:
                        emit_indent()
                        o_str(_str(b"global "))
                        any = 1
                    else:
                        o_str(_str(b", "))
                    print_py_ident(_ui(_M, ext_name + ei * 4)[0])
            ei += 1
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
                    elif 1 if is_ext and obj_mode else 0:
                        if 1 if find_glb(name) < 0 and find_ext(name) < 0 else 0:
                            add_ext(name, -1, is_ptr, bt)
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
    global src, src_pos, src_len, src_cap, src_line, pool, pool_cap, ebuf, ebuf_cap, str_buf, str_cap, loc_name, loc_ptr, loc_bt, loc_arr, loc_parr, loc_dim, loc_pta, loc_esc, loc_py, loc_has_rng, loc_rlo, loc_rhi, loc_cap, ssa_loc_name, n_ssa_loc, ssa_loc_cap, seen_loc, n_seen_loc, seen_loc_cap, loc_uid, stat_loc_uid, last_decl_stat, block_depth, sl_buf, sl_len, sl_cap, glb_name, glb_hnext, glb_hhead, fn_hnext, fn_hhead, id_hhead, id_hnext, id_off, id_len, id_tok, id_mac, ch_cls, scan_hhead, ca_e, ca_prec, ca_bt, ca_ptr, ca_c, ca_cv, ca_hr, ca_rlo, ca_rhi, ca_nn, ca_var, ca_sp, ca_cap, n_id, id_cap, glb_ptr, glb_bt, glb_arr, glb_parr, glb_dim, glb_pta, glb_file, glb_line, glb_stat, glb_written, glb_esc, gesc_name, n_gesc, gesc_cap, glb_cap, fn_name, fn_ret, fn_ret_bt, fn_def, fn_file, fn_line, fn_stat, fn_called, fn_cfile, fn_cline, fn_is_inl, fn_inl_pos, fn_inl_end, fn_inl_np, fn_inl_pbase, fn_inl_busy, fn_has_rng, fn_rlo, fn_rhi, fn_is_empty, td_name, td_bt, td_ptr, td_dim, td_pta, n_td, td_cap, last_td_ptr, last_td_dim, last_td_pta, dim_len, dim_stride, dim_next, n_dim, dim_cap, iv_buf, iv_len, iv_cap, stmt_elided, fn_cap, opt_no_inline, opt_float_eval_double, has_float, has_fp, has_heap, inc_stdint, inc_inttypes, f32_lit_off, n_f32_lit, f32_lit_cap, inl_tok, inl_num, inl_id, inl_uns, inl_nstr, inl_line, inl_len, inl_cap, inl_pname, inl_pptr, inl_pbt, inl_pdim, inl_ppta, inl_plen, inl_pcap, inl_sp, inl_pos_st, inl_end_st, inl_sbase_st, inl_np_st, inl_uid, sub_name, sub_ebuf, sub_first, sub_prec, sub_bt, sub_ptr, sub_dim, sub_pta, sub_nn, sub_c, sub_cv, sub_hr, sub_rlo, sub_rhi, sub_len, sub_cap, inc_dirs, n_inc, opt_werror, opt_pedantic, eu_calls, eu_mod, eu_read, esc_name, n_esc, esc_cap, nn_loc_name, n_nn_loc, nn_loc_cap, sw_st, sw_has_c, sw_sp, sw_inner_loop, sw_uid, loop_depth, outer_loop_start, mac_name, mac_body, mac_blen, mac_def, mac_busy, n_mac, mac_cap, pp_active, pp_taken, pp_sp, cur_in_pool, cur_mac, in_is_pool, in_pos, in_end, in_mac, in_sp, ft_mode, ft_tok, ft_num, ft_id, ft_uns, ft_nstr, ft_line, n_ft, ft_cap, ft_pos, ft_sbuf, ft_slen, ft_scap, if_exp_buf, if_exp_len, if_exp_cap, out_mode, obj_mode, opt_use_libpy, main_nparams, in_hdr_mod, self_mod, ext_name, ext_mod, ext_ptr, ext_bt, n_ext, ext_cap, imp_mod, n_imp, cur_file, err_count, out_line, lmap_py, lmap_c, n_lmap, lmap_cap, in_sizeof, opt_trap, opt_linebuf, opt_strip, opt_no_asan, opt_heap_mb, opt_stack_mb, opt_mem_reserve_mb, opt_indent, opt_compact, out_buf, out_len, out_cap, cur_fn_idx, fn_out_s, fn_out_e, fn_live, dead_ready, cg_from, cg_to, n_cg, cg_cap
    out_mode = 0
    obj_mode = 0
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
            elif 1 if (1 if (1 if _Vb[0][_uq(_M, argv + ai * 8)[0] + 2] == 111 and _Vb[0][_uq(_M, argv + ai * 8)[0] + 3] == 98 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 4] == 106 else 0) and _Vb[0][_uq(_M, argv + ai * 8)[0] + 5] == 0 else 0:
                out_mode = 1
                obj_mode = 1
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
    if out_mode != 1:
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
                _printf("_IMPORTS=_frozenset([")
                first_im = 1
                fi = 0
                while fi < n_fn:
                    if _ui(_M, fn_def + fi * 4)[0] == 0:
                        if 0 if first_im else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, fn_name + fi * 4)[0])
                        _putchar(39)
                        first_im = 0
                    fi += 1
                _L17_ei = 0
                while _L17_ei < n_ext:
                    if 1 if _ui(_M, ext_mod + _L17_ei * 4)[0] < 0 and find_glb(_ui(_M, ext_name + _L17_ei * 4)[0]) < 0 else 0:
                        if 0 if first_im else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, ext_name + _L17_ei * 4)[0])
                        _putchar(39)
                        first_im = 0
                    _L17_ei += 1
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
                _L18_first_ex = 1
                fi = 0
                while fi < n_fn:
                    if 1 if _ui(_M, fn_def + fi * 4)[0] == 1 and (0 if _ui(_M, fn_stat + fi * 4)[0] else 1) else 0:
                        if 0 if _L18_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, fn_name + fi * 4)[0])
                        _putchar(39)
                        _L18_first_ex = 0
                    fi += 1
                _L19_gi = 0
                while _L19_gi < n_glb:
                    if 0 if _ui(_M, glb_stat + _L19_gi * 4)[0] else 1:
                        if 0 if _L18_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, glb_name + _L19_gi * 4)[0])
                        _putchar(39)
                        _L18_first_ex = 0
                    _L19_gi += 1
                _printf("])\n")
                _printf("_IMPORTS = _frozenset([")
                _L20_first_im = 1
                fi = 0
                while fi < n_fn:
                    if _ui(_M, fn_def + fi * 4)[0] == 0:
                        if 0 if _L20_first_im else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, fn_name + fi * 4)[0])
                        _putchar(39)
                        _L20_first_im = 0
                    fi += 1
                _L21_ei = 0
                while _L21_ei < n_ext:
                    if 1 if _ui(_M, ext_mod + _L21_ei * 4)[0] < 0 and find_glb(_ui(_M, ext_name + _L21_ei * 4)[0]) < 0 else 0:
                        if 0 if _L20_first_im else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ui(_M, ext_name + _L21_ei * 4)[0])
                        _putchar(39)
                        _L20_first_im = 0
                    _L21_ei += 1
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

_LMAP = [(310,431),(311,432),(312,433),(313,434),(314,436),(315,437),(317,438),(318,439),(320,442),(321,443),(322,444),(323,445),(324,447),(325,448),(327,449),(328,450),(330,453),(332,454),(333,455),(334,456),(335,458),(337,461),(339,462),(340,463),(341,464),(342,466),(344,469),(346,470),(347,471),(348,472),(349,474),(351,478),(352,479),(354,480),(355,481),(356,482),(358,483),(360,484),(361,486),(363,489),(364,490),(366,493),(367,494),(369,495),(371,496),(373,497),(375,498),(377,499),(379,500),(381,501),(383,502),(385,503),(387,504),(389,505),(391,506),(393,507),(395,508),(397,509),(399,510),(401,511),(403,514),(404,515),(405,516),(406,517),(408,518),(410,519),(412,520),(413,522),(414,523),(416,524),(418,525),(419,527),(420,528),(422,529),(424,530),(426,531),(428,532),(429,534),(430,535),(432,536),(434,537),(436,538),(437,540),(438,541),(440,542),(442,543),(444,544),(446,545),(448,546),(449,548),(453,549),(457,550),(458,551),(460,552),(462,553),(463,555),(467,556),(471,557),(475,558),(479,559),(483,560),(487,561),(489,564),(491,565),(492,566),(493,567),(494,568),(495,569),(496,570),(497,572),(498,574),(499,575),(500,576),(501,577),(502,578),(503,579),(504,580),(505,582),(506,583),(507,584),(508,585),(509,586),(510,587),(511,588),(512,589),(514,592),(516,593),(517,594),(518,595),(519,596),(520,597),(521,599),(522,600),(523,601),(524,602),(526,603),(527,605),(528,606),(529,607),(530,608),(531,609),(532,610),(533,611),(534,613),(535,614),(536,615),(537,616),(538,617),(539,618),(540,619),(541,620),(543,623),(545,624),(546,625),(547,626),(548,628),(549,629),(551,632),(552,633),(554,636),(556,637),(557,638),(558,639),(561,640),(562,641),(564,645),(566,646),(567,647),(568,648),(571,649),(572,650),(574,654),(575,655),(576,656),(577,657),(578,658),(583,659),(588,660),(589,662),(590,664),(592,665),(594,668),(595,669),(596,670),(599,673),(600,674),(601,675),(603,676),(605,677),(608,680),(609,681),(610,682),(612,683),(614,684),(616,685),(618,686),(621,689),(623,690),(624,691),(625,692),(626,693),(627,695),(628,696),(630,698),(632,702),(633,703),(634,704),(635,705),(636,706),(638,710),(639,711),(640,712),(641,713),(644,714),(645,716),(647,717),(649,720),(650,721),(651,722),(652,723),(653,724),(655,728),(656,729),(657,730),(658,731),(659,732),(661,736),(662,737),(663,740),(665,741),(667,742),(669,743),(671,744),(673,745),(675,746),(677,747),(679,748),(681,749),(683,750),(685,751),(687,752),(689,753),(691,754),(693,755),(695,756),(697,757),(699,758),(701,759),(703,760),(705,767),(706,768),(707,769),(708,770),(710,771),(711,773),(713,776),(715,777),(716,778),(719,780),(720,781),(722,785),(724,786),(725,787),(726,788),(727,789),(728,790),(729,792),(730,793),(731,794),(733,798),(734,799),(735,800),(736,801),(737,802),(739,806),(740,807),(741,808),(743,811),(745,812),(746,813),(747,814),(748,815),(750,817),(752,821),(754,822),(755,823),(756,824),(758,827),(759,828),(760,829),(761,830),(763,831),(764,833),(766,836),(768,837),(770,838),(771,839),(772,840),(773,841),(774,842),(775,844),(776,845),(778,849),(780,850),(782,851),(783,852),(784,853),(785,854),(786,855),(787,857),(788,858),(790,862),(791,863),(793,864),(795,865),(797,866),(801,867),(803,868),(805,869),(807,870),(809,871),(811,872),(813,873),(815,874),(817,875),(819,876),(821,877),(823,878),(825,879),(827,880),(829,881),(831,882),(833,883),(835,884),(837,885),(839,886),(841,887),(843,888),(845,889),(847,890),(849,891),(851,892),(854,893),(856,896),(858,897),(860,898),(861,899),(862,900),(863,901),(864,902),(865,903),(866,905),(867,906),(868,907),(869,908),(870,909),(872,912),(874,913),(875,914),(876,915),(878,916),(879,918),(880,919),(881,920),(882,921),(883,923),(884,924),(885,925),(886,926),(887,927),(889,930),(890,931),(891,932),(892,933),(893,934),(894,935),(895,936),(896,938),(898,941),(899,942),(900,943),(901,944),(902,945),(903,946),(904,947),(905,948),(907,949),(908,951),(909,952),(910,953),(911,954),(912,955),(913,958),(914,959),(915,961),(916,962),(917,963),(918,964),(919,966),(920,967),(921,969),(922,970),(923,971),(924,972),(925,973),(926,976),(928,979),(929,980),(930,981),(931,982),(932,983),(933,984),(934,986),(936,987),(937,988),(938,990),(939,991),(940,992),(941,993),(942,994),(943,997),(945,998),(947,1001),(948,1002),(949,1003),(950,1004),(951,1005),(952,1006),(954,1010),(955,1011),(956,1012),(957,1013),(958,1014),(960,1016),(962,1020),(963,1021),(964,1022),(965,1023),(966,1024),(968,1025),(969,1027),(971,1030),(972,1031),(973,1032),(974,1033),(975,1034),(976,1035),(979,1036),(982,1037),(985,1038),(988,1039),(991,1040),(992,1041),(993,1042),(994,1043),(996,1044),(997,1045),(999,1047),(1000,1049),(1001,1051),(1003,1054),(1004,1055),(1005,1056),(1006,1057),(1008,1061),(1009,1062),(1011,1063),(1013,1064),(1015,1065),(1017,1068),(1018,1069),(1020,1070),(1022,1073),(1023,1074),(1025,1075),(1027,1076),(1029,1077),(1031,1080),(1032,1081),(1034,1082),(1036,1083),(1038,1086),(1039,1087),(1041,1090),(1043,1091),(1044,1092),(1045,1093),(1047,1094),(1049,1095),(1051,1096),(1053,1097),(1055,1098),(1057,1099),(1059,1100),(1060,1101),(1061,1102),(1062,1103),(1063,1104),(1064,1105),(1065,1106),(1066,1108),(1067,1110),(1068,1111),(1069,1112),(1070,1113),(1071,1114),(1072,1116),(1073,1118),(1075,1122),(1076,1123),(1077,1124),(1078,1125),(1080,1126),(1081,1128),(1083,1131),(1084,1132),(1085,1133),(1087,1134),(1089,1137),(1091,1138),(1092,1139),(1093,1140),(1094,1141),(1095,1142),(1096,1143),(1097,1145),(1098,1146),(1099,1147),(1100,1148),(1101,1149),(1102,1150),(1103,1151),(1104,1153),(1105,1154),(1106,1155),(1107,1156),(1108,1157),(1109,1158),(1110,1159),(1111,1160),(1113,1163),(1114,1164),(1115,1165),(1116,1166),(1119,1167),(1120,1168),(1121,1169),(1122,1170),(1125,1171),(1126,1172),(1128,1175),(1129,1176),(1130,1177),(1133,1180),(1135,1181),(1138,1184),(1140,1185),(1142,1186),(1143,1187),(1144,1188),(1146,1192),(1148,1193),(1149,1194),(1150,1195),(1151,1196),(1152,1198),(1153,1199),(1155,1202),(1157,1203),(1159,1204),(1160,1205),(1161,1206),(1162,1207),(1163,1208),(1165,1212),(1167,1213),(1168,1214),(1169,1215),(1170,1216),(1171,1217),(1172,1219),(1173,1220),(1174,1221),(1175,1222),(1176,1224),(1177,1225),(1178,1226),(1179,1227),(1180,1229),(1181,1230),(1182,1231),(1183,1232),(1185,1233),(1186,1235),(1187,1236),(1189,1238),(1190,1239),(1191,1240),(1192,1242),(1193,1244),(1195,1248),(1196,1249),(1198,1250),(1199,1251),(1201,1252),(1203,1253),(1205,1258),(1207,1259),(1208,1260),(1210,1261),(1211,1262),(1212,1263),(1213,1265),(1214,1266),(1215,1267),(1216,1268),(1217,1269),(1219,1270),(1220,1271),(1221,1272),(1222,1273),(1223,1275),(1224,1276),(1225,1278),(1226,1279),(1227,1280),(1228,1281),(1229,1282),(1230,1284),(1231,1285),(1232,1286),(1233,1287),(1234,1288),(1235,1289),(1236,1291),(1238,1293),(1239,1294),(1240,1296),(1241,1297),(1242,1298),(1243,1300),(1244,1301),(1246,1302),(1247,1303),(1248,1305),(1249,1306),(1250,1307),(1251,1308),(1252,1309),(1253,1310),(1254,1311),(1255,1312),(1256,1313),(1257,1314),(1258,1316),(1259,1317),(1260,1318),(1261,1319),(1262,1321),(1264,1322),(1265,1323),(1266,1324),(1267,1325),(1268,1326),(1269,1327),(1270,1329),(1271,1330),(1272,1331),(1273,1333),(1276,1335),(1277,1336),(1278,1337),(1279,1338),(1280,1341),(1281,1342),(1282,1343),(1283,1344),(1286,1345),(1287,1346),(1288,1348),(1289,1349),(1290,1350),(1291,1352),(1292,1353),(1293,1354),(1294,1356),(1295,1357),(1296,1359),(1297,1360),(1298,1361),(1299,1362),(1300,1363),(1301,1364),(1302,1365),(1303,1366),(1304,1367),(1305,1368),(1306,1369),(1307,1371),(1308,1372),(1309,1373),(1310,1375),(1311,1376),(1312,1377),(1313,1378),(1314,1379),(1315,1380),(1316,1381),(1317,1382),(1318,1384),(1319,1386),(1320,1387),(1321,1389),(1322,1390),(1323,1391),(1324,1393),(1325,1394),(1327,1397),(1329,1398),(1330,1399),(1332,1400),(1333,1401),(1334,1402),(1335,1404),(1336,1405),(1337,1406),(1338,1407),(1339,1408),(1341,1409),(1342,1411),(1345,1412),(1348,1413),(1353,1414),(1355,1417),(1357,1418),(1358,1419),(1359,1420),(1360,1421),(1361,1422),(1363,1423),(1364,1424),(1365,1425),(1366,1426),(1367,1427),(1368,1428),(1370,1429),(1371,1430),(1372,1431),(1375,1432),(1377,1434),(1378,1435),(1379,1436),(1380,1437),(1381,1439),(1382,1440),(1383,1441),(1384,1442),(1385,1443),(1387,1445),(1388,1448),(1390,1450),(1391,1453),(1392,1454),(1394,1457),(1396,1458),(1397,1459),(1398,1460),(1399,1461),(1400,1462),(1402,1463),(1403,1464),(1404,1465),(1405,1466),(1406,1467),(1407,1468),(1409,1469),(1410,1470),(1411,1471),(1413,1473),(1414,1475),(1416,1477),(1417,1480),(1418,1481),(1420,1484),(1422,1485),(1423,1486),(1424,1487),(1425,1488),(1426,1489),(1428,1490),(1429,1491),(1430,1492),(1431,1493),(1432,1494),(1433,1495),(1435,1496),(1438,1497),(1439,1498),(1440,1499),(1441,1500),(1442,1501),(1444,1502),(1447,1503),(1449,1505),(1450,1508),(1451,1509),(1453,1512),(1455,1513),(1456,1514),(1457,1515),(1458,1516),(1459,1517),(1461,1518),(1462,1519),(1463,1520),(1464,1521),(1467,1522),(1470,1523),(1473,1524),(1477,1525),(1478,1526),(1479,1527),(1480,1528),(1481,1529),(1483,1530),(1485,1531),(1488,1532),(1490,1534),(1492,1535),(1494,1536),(1497,1537),(1498,1539),(1499,1541),(1500,1542),(1502,1545),(1504,1546),(1505,1547),(1506,1548),(1507,1549),(1508,1550),(1510,1551),(1511,1552),(1512,1553),(1513,1554),(1514,1555),(1515,1556),(1516,1557),(1517,1558),(1518,1559),(1519,1560),(1520,1561),(1521,1562),(1523,1564),(1524,1567),(1525,1568),(1527,1571),(1529,1572),(1530,1573),(1531,1574),(1532,1575),(1533,1576),(1535,1577),(1536,1578),(1537,1579),(1538,1580),(1539,1581),(1540,1582),(1541,1583),(1543,1585),(1544,1588),(1545,1589),(1547,1592),(1549,1593),(1550,1594),(1551,1595),(1552,1596),(1553,1597),(1555,1598),(1556,1599),(1557,1600),(1558,1601),(1559,1602),(1561,1604),(1562,1607),(1563,1608),(1565,1611),(1567,1612),(1568,1613),(1569,1614),(1570,1615),(1571,1616),(1573,1617),(1574,1618),(1575,1619),(1576,1620),(1577,1621),(1578,1622),(1579,1623),(1581,1625),(1582,1628),(1583,1629),(1585,1632),(1587,1633),(1588,1634),(1589,1635),(1590,1636),(1591,1637),(1593,1638),(1594,1639),(1595,1640),(1596,1641),(1597,1642),(1598,1643),(1600,1644),(1601,1645),(1602,1646),(1603,1647),(1605,1649),(1606,1652),(1607,1653),(1609,1656),(1611,1657),(1612,1658),(1613,1659),(1614,1660),(1615,1661),(1617,1662),(1618,1663),(1619,1664),(1620,1665),(1621,1666),(1622,1667),(1624,1668),(1625,1669),(1626,1670),(1627,1671),(1629,1673),(1630,1676),(1631,1677),(1633,1680),(1635,1681),(1636,1682),(1637,1683),(1639,1684),(1640,1685),(1641,1686),(1642,1687),(1643,1688),(1645,1689),(1646,1690),(1647,1691),(1648,1692),(1650,1693),(1651,1694),(1652,1695),(1653,1696),(1654,1698),(1655,1699),(1657,1700),(1658,1701),(1659,1702),(1660,1703),(1661,1704),(1662,1706),(1663,1707),(1665,1710),(1667,1711),(1668,1712),(1669,1713),(1670,1715),(1672,1718),(1674,1719),(1675,1720),(1676,1721),(1677,1722),(1678,1723),(1679,1724),(1680,1725),(1681,1726),(1682,1727),(1683,1728),(1684,1729),(1685,1730),(1686,1731),(1687,1732),(1688,1733),(1689,1734),(1690,1735),(1691,1738),(1692,1740),(1693,1741),(1694,1742),(1695,1743),(1696,1744),(1697,1745),(1699,1746),(1700,1747),(1701,1749),(1702,1750),(1703,1751),(1704,1752),(1705,1753),(1708,1754),(1709,1755),(1710,1756),(1712,1757),(1713,1758),(1714,1760),(1715,1761),(1716,1762),(1717,1763),(1718,1764),(1719,1765),(1721,1766),(1722,1767),(1723,1770),(1724,1771),(1725,1772),(1727,1773),(1728,1774),(1729,1776),(1730,1778),(1731,1779),(1732,1780),(1733,1781),(1734,1782),(1736,1783),(1737,1784),(1738,1785),(1740,1787),(1741,1788),(1744,1790),(1745,1792),(1746,1793),(1748,1797),(1750,1798),(1751,1799),(1752,1800),(1753,1801),(1754,1802),(1755,1803),(1756,1804),(1757,1805),(1758,1806),(1759,1807),(1762,1809),(1763,1810),(1766,1812),(1767,1813),(1768,1814),(1769,1815),(1771,1816),(1772,1818),(1773,1819),(1774,1820),(1777,1821),(1779,1823),(1780,1824),(1781,1826),(1782,1828),(1783,1829),(1784,1830),(1787,1831),(1789,1832),(1790,1833),(1791,1834),(1794,1835),(1795,1836),(1796,1837),(1799,1838),(1800,1839),(1801,1840),(1802,1843),(1803,1845),(1806,1846),(1807,1847),(1808,1849),(1809,1850),(1810,1851),(1811,1852),(1812,1853),(1813,1855),(1817,1856),(1821,1857),(1822,1858),(1823,1859),(1824,1860),(1825,1861),(1826,1862),(1827,1863),(1828,1864),(1829,1865),(1830,1866),(1831,1870),(1835,1871),(1836,1872),(1837,1873),(1838,1874),(1840,1879),(1841,1880),(1842,1881),(1843,1882),(1845,1883),(1846,1885),(1848,1888),(1849,1889),(1850,1890),(1851,1891),(1854,1892),(1855,1893),(1857,1896),(1859,1897),(1861,1898),(1862,1899),(1864,1900),(1866,1901),(1868,1902),(1870,1903),(1872,1904),(1874,1905),(1876,1906),(1878,1907),(1880,1908),(1882,1909),(1884,1910),(1886,1911),(1887,1912),(1888,1913),(1889,1914),(1890,1916),(1891,1917),(1892,1918),(1893,1919),(1894,1920),(1895,1921),(1896,1922),(1897,1923),(1898,1924),(1899,1925),(1900,1926),(1901,1927),(1902,1929),(1903,1930),(1904,1931),(1905,1932),(1906,1933),(1907,1934),(1908,1935),(1909,1936),(1910,1937),(1911,1938),(1912,1939),(1913,1940),(1914,1942),(1915,1943),(1916,1944),(1917,1945),(1918,1946),(1919,1947),(1920,1948),(1921,1949),(1922,1950),(1923,1951),(1924,1952),(1925,1953),(1926,1955),(1927,1956),(1928,1957),(1929,1958),(1930,1959),(1931,1960),(1932,1961),(1934,1964),(1935,1965),(1936,1966),(1940,1967),(1941,1968),(1944,1969),(1945,1970),(1946,1971),(1947,1972),(1948,1973),(1951,1974),(1952,1975),(1953,1976),(1954,1977),(1955,1978),(1957,1981),(1959,1982),(1960,1983),(1962,1984),(1963,1985),(1964,1986),(1965,1987),(1966,1988),(1967,1989),(1968,1990),(1969,1991),(1970,1992),(1971,1993),(1972,1994),(1973,1995),(1974,1996),(1975,1997),(1976,1998),(1977,1999),(1978,2000),(1979,2001),(1980,2002),(1981,2003),(1983,2007),(1985,2008),(1986,2009),(1987,2010),(1988,2011),(1989,2012),(1990,2013),(1991,2014),(1992,2015),(1993,2016),(1994,2017),(1995,2018),(1996,2019),(1997,2021),(1998,2022),(1999,2023),(2000,2024),(2001,2025),(2002,2026),(2003,2027),(2004,2028),(2005,2029),(2006,2030),(2007,2031),(2008,2033),(2009,2034),(2010,2035),(2011,2036),(2012,2037),(2013,2038),(2015,2039),(2016,2040),(2017,2041),(2018,2042),(2019,2043),(2020,2045),(2021,2046),(2022,2047),(2023,2048),(2024,2049),(2025,2050),(2026,2051),(2027,2052),(2028,2053),(2029,2054),(2032,2056),(2033,2059),(2034,2060),(2035,2061),(2036,2062),(2037,2063),(2038,2065),(2039,2066),(2041,2067),(2042,2068),(2043,2069),(2044,2070),(2045,2071),(2046,2072),(2047,2073),(2049,2075),(2050,2076),(2051,2077),(2052,2078),(2053,2079),(2054,2080),(2055,2081),(2057,2083),(2058,2084),(2059,2085),(2060,2086),(2061,2087),(2062,2088),(2063,2089),(2064,2090),(2067,2092),(2068,2093),(2071,2095),(2072,2096),(2073,2097),(2074,2098),(2076,2099),(2077,2101),(2081,2102),(2083,2103),(2084,2105),(2085,2106),(2086,2107),(2088,2108),(2089,2109),(2090,2110),(2091,2111),(2092,2112),(2093,2113),(2094,2114),(2095,2117),(2096,2119),(2097,2120),(2098,2122),(2100,2123),(2101,2124),(2102,2125),(2104,2129),(2105,2130),(2106,2131),(2107,2132),(2108,2133),(2109,2135),(2110,2136),(2111,2137),(2112,2138),(2113,2139),(2114,2140),(2115,2141),(2116,2142),(2117,2143),(2118,2144),(2119,2145),(2120,2147),(2121,2148),(2122,2149),(2124,2150),(2125,2153),(2126,2154),(2127,2155),(2128,2156),(2130,2157),(2131,2159),(2132,2160),(2133,2161),(2134,2162),(2135,2163),(2136,2165),(2137,2167),(2138,2168),(2139,2169),(2140,2170),(2141,2171),(2142,2173),(2143,2176),(2144,2177),(2145,2178),(2146,2179),(2147,2180),(2148,2181),(2150,2182),(2151,2184),(2152,2185),(2153,2186),(2154,2187),(2155,2188),(2158,2189),(2159,2190),(2161,2191),(2162,2192),(2163,2193),(2164,2194),(2165,2195),(2166,2196),(2169,2197),(2170,2200),(2171,2201),(2172,2203),(2173,2204),(2174,2205),(2175,2206),(2176,2207),(2178,2208),(2180,2209),(2181,2210),(2183,2211),(2184,2212),(2185,2213),(2186,2214),(2187,2215),(2188,2216),(2191,2217),(2192,2219),(2193,2221),(2194,2222),(2195,2223),(2196,2224),(2197,2225),(2198,2226),(2199,2227),(2200,2228),(2201,2230),(2202,2231),(2203,2232),(2204,2233),(2205,2234),(2206,2235),(2208,2236),(2209,2237),(2210,2238),(2211,2240),(2212,2241),(2213,2243),(2214,2244),(2218,2245),(2221,2246),(2223,2247),(2225,2248),(2229,2249),(2231,2250),(2232,2251),(2233,2252),(2234,2253),(2238,2254),(2241,2255),(2243,2256),(2245,2257),(2246,2258),(2247,2259),(2248,2260),(2249,2261),(2250,2262),(2251,2263),(2252,2264),(2253,2266),(2254,2267),(2256,2268),(2257,2269),(2258,2270),(2259,2271),(2260,2272),(2261,2274),(2262,2278),(2264,2281),(2265,2282),(2267,2283),(2269,2284),(2271,2285),(2273,2286),(2275,2289),(2276,2290),(2278,2291),(2280,2292),(2282,2293),(2284,2294),(2286,2297),(2288,2298),(2289,2299),(2294,2300),(2295,2302),(2296,2303),(2297,2304),(2298,2305),(2299,2306),(2300,2307),(2301,2308),(2302,2309),(2303,2311),(2304,2312),(2307,2313),(2308,2314),(2309,2315),(2310,2316),(2312,2318),(2313,2319),(2314,2320),(2315,2321),(2317,2325),(2319,2326),(2320,2327),(2321,2328),(2322,2329),(2323,2330),(2324,2331),(2326,2334),(2328,2335),(2329,2336),(2332,2337),(2338,2340),(2339,2341),(2341,2342),(2343,2345),(2344,2346),(2346,2347),(2348,2350),(2349,2351),(2351,2352),(2353,2355),(2354,2356),(2355,2357),(2356,2358),(2358,2360),(2360,2364),(2361,2365),(2363,2368),(2365,2369),(2366,2370),(2367,2371),(2368,2372),(2369,2373),(2371,2375),(2372,2377),(2373,2379),(2374,2380),(2375,2381),(2376,2382),(2377,2383),(2378,2384),(2379,2385),(2380,2386),(2381,2387),(2382,2388),(2383,2389),(2384,2391),(2386,2393),(2387,2395),(2388,2397),(2389,2398),(2390,2399),(2391,2400),(2392,2401),(2394,2402),(2396,2403),(2397,2405),(2398,2406),(2399,2407),(2400,2408),(2401,2409),(2402,2410),(2403,2411),(2404,2412),(2405,2413),(2406,2415),(2407,2416),(2408,2418),(2409,2419),(2410,2420),(2411,2422),(2412,2423),(2413,2424),(2414,2426),(2415,2427),(2417,2428),(2418,2430),(2419,2431),(2420,2432),(2421,2433),(2423,2434),(2424,2436),(2426,2437),(2427,2439),(2428,2442),(2429,2445),(2430,2446),(2431,2447),(2432,2448),(2433,2449),(2434,2450),(2435,2451),(2436,2452),(2437,2453),(2439,2454),(2441,2456),(2442,2457),(2443,2458),(2444,2459),(2445,2461),(2446,2462),(2447,2463),(2448,2464),(2449,2465),(2450,2466),(2451,2469),(2452,2470),(2453,2471),(2454,2472),(2455,2473),(2456,2474),(2457,2476),(2458,2477),(2459,2478),(2460,2481),(2461,2482),(2462,2483),(2463,2484),(2464,2485),(2467,2486),(2469,2488),(2470,2489),(2471,2490),(2472,2491),(2473,2492),(2474,2494),(2475,2495),(2476,2496),(2477,2497),(2478,2498),(2479,2499),(2480,2500),(2481,2501),(2482,2502),(2483,2503),(2484,2504),(2485,2505),(2486,2506),(2487,2507),(2490,2508),(2491,2509),(2493,2510),(2494,2511),(2495,2512),(2496,2514),(2497,2515),(2498,2516),(2499,2517),(2500,2518),(2501,2519),(2502,2520),(2503,2521),(2504,2522),(2507,2523),(2508,2524),(2510,2525),(2511,2526),(2512,2527),(2514,2530),(2515,2531),(2516,2532),(2518,2533),(2519,2534),(2520,2535),(2523,2536),(2524,2537),(2525,2538),(2526,2539),(2527,2540),(2529,2541),(2530,2542),(2531,2543),(2532,2546),(2534,2547),(2535,2548),(2536,2549),(2537,2550),(2538,2551),(2539,2552),(2540,2553),(2543,2554),(2546,2555),(2547,2556),(2550,2557),(2551,2559),(2552,2560),(2553,2561),(2554,2562),(2555,2564),(2556,2565),(2557,2566),(2558,2567),(2559,2568),(2560,2569),(2562,2571),(2563,2572),(2566,2573),(2570,2574),(2573,2575),(2575,2577),(2577,2579),(2578,2580),(2579,2581),(2580,2582),(2581,2583),(2584,2584),(2585,2585),(2586,2586),(2587,2587),(2588,2588),(2590,2589),(2592,2590),(2595,2591),(2597,2593),(2599,2594),(2602,2595),(2603,2598),(2604,2599),(2605,2603),(2606,2604),(2607,2605),(2608,2606),(2609,2607),(2610,2608),(2612,2610),(2613,2611),(2614,2613),(2616,2614),(2618,2615),(2619,2616),(2620,2617),(2621,2618),(2622,2619),(2623,2623),(2624,2624),(2625,2625),(2626,2626),(2627,2627),(2628,2628),(2629,2629),(2630,2630),(2631,2631),(2632,2632),(2634,2633),(2635,2635),(2636,2636),(2637,2637),(2639,2638),(2640,2640),(2641,2641),(2643,2643),(2644,2644),(2646,2645),(2647,2647),(2648,2649),(2650,2650),(2651,2651),(2652,2652),(2653,2653),(2655,2654),(2657,2655),(2658,2657),(2659,2658),(2660,2659),(2661,2660),(2662,2661),(2663,2662),(2664,2663),(2665,2664),(2666,2666),(2667,2667),(2669,2668),(2670,2670),(2671,2671),(2672,2672),(2673,2673),(2675,2674),(2676,2676),(2678,2677),(2679,2679),(2680,2681),(2681,2682),(2682,2683),(2683,2685),(2684,2686),(2685,2687),(2686,2688),(2687,2689),(2688,2690),(2689,2691),(2691,2692),(2692,2693),(2693,2694),(2694,2696),(2695,2697),(2696,2698),(2697,2699),(2698,2700),(2699,2701),(2700,2702),(2701,2703),(2702,2704),(2703,2705),(2704,2706),(2706,2707),(2709,2709),(2710,2711),(2711,2713),(2712,2714),(2713,2715),(2714,2716),(2715,2717),(2716,2718),(2717,2719),(2718,2720),(2719,2721),(2720,2722),(2721,2723),(2722,2724),(2723,2725),(2725,2726),(2726,2727),(2727,2729),(2728,2731),(2729,2733),(2730,2734),(2731,2738),(2732,2739),(2733,2740),(2734,2741),(2735,2742),(2736,2743),(2738,2744),(2741,2745),(2742,2746),(2743,2747),(2744,2749),(2745,2750),(2746,2751),(2747,2752),(2748,2753),(2749,2754),(2750,2755),(2751,2756),(2752,2757),(2753,2758),(2756,2759),(2759,2761),(2761,2762),(2762,2763),(2763,2764),(2764,2767),(2767,2768),(2768,2769),(2769,2770),(2770,2773),(2771,2774),(2772,2775),(2773,2776),(2774,2777),(2775,2778),(2776,2779),(2777,2780),(2778,2782),(2779,2783),(2780,2784),(2781,2785),(2782,2786),(2783,2787),(2784,2788),(2785,2789),(2786,2790),(2787,2791),(2788,2792),(2789,2795),(2790,2796),(2791,2797),(2792,2801),(2793,2802),(2795,2803),(2799,2804),(2803,2805),(2807,2806),(2811,2807),(2815,2808),(2819,2809),(2820,2810),(2822,2811),(2826,2812),(2830,2813),(2834,2814),(2838,2815),(2842,2816),(2846,2817),(2850,2818),(2854,2819),(2858,2820),(2862,2821),(2866,2822),(2870,2823),(2874,2824),(2878,2826),(2879,2827),(2880,2828),(2882,2832),(2883,2833),(2884,2834),(2885,2835),(2886,2836),(2887,2837),(2888,2838),(2889,2839),(2890,2840),(2891,2842),(2893,2848),(2894,2849),(2895,2850),(2896,2851),(2898,2852),(2899,2854),(2901,2857),(2903,2858),(2904,2859),(2905,2860),(2906,2861),(2907,2862),(2908,2863),(2909,2864),(2910,2866),(2911,2867),(2912,2868),(2913,2869),(2914,2870),(2915,2871),(2917,2874),(2919,2875),(2920,2876),(2921,2877),(2922,2878),(2923,2879),(2924,2881),(2925,2882),(2926,2883),(2927,2884),(2928,2885),(2930,2888),(2931,2889),(2933,2890),(2935,2893),(2936,2894),(2937,2895),(2938,2896),(2939,2897),(2940,2898),(2941,2900),(2943,2903),(2944,2904),(2946,2905),(2948,2906),(2950,2909),(2951,2910),(2952,2911),(2954,2913),(2955,2914),(2956,2915),(2958,2919),(2959,2920),(2960,2921),(2965,2922),(2967,2924),(2972,2925),(2973,2926),(2974,2927),(2976,2931),(2978,2932),(2979,2933),(2980,2934),(2981,2936),(2983,2939),(2984,2940),(2986,2941),(2988,2942),(2990,2943),(2992,2944),(2994,2947),(2995,2948),(2997,2949),(2999,2950),(3001,2953),(3002,2954),(3004,2957),(3005,2958),(3007,2961),(3008,2962),(3010,2963),(3012,2964),(3014,2967),(3015,2968),(3017,2969),(3019,2970),(3021,2971),(3023,2972),(3025,2973),(3027,2974),(3029,2977),(3030,2978),(3032,2979),(3034,2980),(3035,2981),(3037,2982),(3039,2983),(3041,2984),(3043,2985),(3045,2988),(3046,2989),(3048,2992),(3049,2993),(3051,2996),(3052,2997),(3054,3000),(3055,3001),(3057,3004),(3058,3005),(3060,3008),(3061,3009),(3062,3010),(3063,3011),(3064,3012),(3065,3014),(3067,3017),(3068,3018),(3070,3019),(3071,3020),(3073,3021),(3075,3022),(3077,3023),(3079,3024),(3081,3025),(3083,3026),(3085,3027),(3086,3028),(3087,3029),(3088,3030),(3090,3031),(3092,3032),(3094,3033),(3095,3035),(3097,3038),(3098,3039),(3099,3040),(3100,3041),(3101,3043),(3102,3044),(3103,3045),(3105,3048),(3106,3049),(3107,3050),(3108,3051),(3109,3053),(3114,3054),(3115,3055),(3116,3056),(3118,3059),(3119,3060),(3121,3061),(3123,3062),(3125,3063),(3127,3066),(3128,3067),(3130,3068),(3132,3069),(3134,3070),(3136,3073),(3137,3074),(3139,3075),(3142,3076),(3144,3079),(3145,3080),(3147,3081),(3150,3082),(3152,3085),(3153,3086),(3154,3087),(3160,3088),(3161,3090),(3162,3091),(3167,3092),(3168,3094),(3169,3095),(3173,3096),(3174,3098),(3177,3099),(3181,3102),(3182,3103),(3183,3104),(3184,3105),(3185,3106),(3190,3107),(3191,3109),(3192,3110),(3196,3111),(3197,3114),(3201,3115),(3202,3116),(3204,3119),(3205,3120),(3206,3121),(3207,3122),(3211,3123),(3212,3124),(3213,3125),(3214,3127),(3215,3128),(3218,3129),(3219,3130),(3220,3131),(3221,3133),(3222,3134),(3224,3135),(3225,3136),(3226,3137),(3227,3139),(3228,3140),(3229,3141),(3230,3142),(3231,3143),(3233,3144),(3234,3145),(3238,3147),(3242,3148),(3244,3150),(3245,3151),(3246,3153),(3247,3154),(3249,3155),(3251,3156),(3255,3157),(3256,3159),(3257,3160),(3262,3161),(3263,3162),(3265,3165),(3266,3166),(3267,3167),(3271,3168),(3272,3169),(3274,3170),(3275,3171),(3277,3174),(3279,3175),(3280,3176),(3281,3177),(3283,3178),(3284,3180),(3285,3181),(3286,3182),(3287,3184),(3288,3185),(3289,3186),(3291,3189),(3293,3190),(3294,3191),(3295,3192),(3298,3193),(3299,3194),(3300,3195),(3302,3196),(3304,3199),(3305,3200),(3306,3201),(3307,3202),(3308,3204),(3309,3205),(3310,3206),(3314,3208),(3319,3212),(3320,3213),(3322,3216),(3323,3217),(3325,3221),(3326,3222),(3328,3223),(3330,3224),(3332,3228),(3333,3229),(3335,3230),(3337,3231),(3338,3232),(3339,3233),(3341,3234),(3342,3235),(3343,3236),(3344,3237),(3345,3238),(3346,3239),(3347,3240),(3349,3241),(3351,3242),(3352,3244),(3353,3245),(3354,3246),(3355,3247),(3356,3248),(3357,3249),(3358,3250),(3360,3251),(3362,3253),(3364,3256),(3365,3257),(3367,3258),(3369,3259),(3370,3260),(3371,3261),(3372,3262),(3373,3263),(3374,3264),(3376,3265),(3377,3267),(3379,3268),(3381,3269),(3383,3273),(3384,3274),(3386,3277),(3387,3278),(3389,3279),(3391,3282),(3392,3283),(3394,3284),(3395,3285),(3397,3286),(3399,3289),(3400,3290),(3401,3291),(3402,3292),(3404,3293),(3406,3294),(3407,3296),(3409,3297),(3411,3300),(3412,3301),(3414,3302),(3415,3303),(3416,3304),(3418,3305),(3420,3306),(3421,3308),(3423,3309),(3424,3310),(3426,3313),(3427,3314),(3429,3315),(3431,3316),(3433,3319),(3434,3320),(3436,3321),(3438,3322),(3440,3325),(3441,3326),(3443,3327),(3445,3328),(3447,3331),(3448,3332),(3450,3333),(3452,3336),(3453,3337),(3454,3338),(3456,3339),(3458,3340),(3460,3343),(3462,3344),(3463,3345),(3464,3346),(3465,3347),(3467,3349),(3468,3350),(3469,3351),(3471,3355),(3472,3356),(3473,3357),(3474,3358),(3475,3359),(3476,3360),(3477,3361),(3478,3362),(3479,3364),(3481,3368),(3482,3369),(3483,3370),(3484,3371),(3485,3372),(3486,3373),(3487,3374),(3488,3375),(3489,3377),(3491,3381),(3492,3382),(3497,3383),(3500,3384),(3502,3385),(3503,3386),(3504,3387),(3506,3389),(3507,3390),(3508,3391),(3510,3395),(3511,3396),(3514,3397),(3517,3398),(3518,3399),(3519,3400),(3520,3401),(3522,3403),(3523,3404),(3524,3405),(3526,3409),(3527,3410),(3532,3411),(3535,3412),(3537,3413),(3538,3414),(3539,3415),(3541,3417),(3542,3418),(3543,3419),(3545,3423),(3546,3424),(3549,3425),(3552,3426),(3553,3427),(3554,3428),(3555,3429),(3557,3431),(3558,3432),(3559,3433),(3561,3438),(3563,3439),(3564,3440),(3565,3441),(3566,3442),(3570,3443),(3571,3444),(3572,3445),(3578,3446),(3580,3448),(3581,3449),(3582,3450),(3583,3451),(3585,3454),(3586,3455),(3590,3456),(3591,3457),(3592,3458),(3595,3459),(3596,3460),(3597,3461),(3602,3462),(3606,3463),(3608,3465),(3609,3466),(3610,3467),(3611,3468),(3612,3469),(3613,3470),(3614,3471),(3615,3472),(3616,3473),(3618,3478),(3619,3479),(3620,3480),(3621,3481),(3622,3482),(3625,3483),(3626,3484),(3632,3486),(3637,3487),(3638,3488),(3641,3491),(3642,3492),(3645,3493),(3646,3494),(3649,3495),(3650,3496),(3658,3498),(3659,3499),(3664,3500),(3665,3501),(3667,3502),(3669,3503),(3672,3509),(3674,3510),(3675,3511),(3676,3512),(3677,3514),(3678,3515),(3679,3516),(3680,3517),(3682,3520),(3684,3521),(3686,3522),(3687,3523),(3688,3524),(3689,3525),(3691,3526),(3693,3527),(3695,3531),(3697,3532),(3698,3533),(3699,3534),(3700,3536),(3701,3537),(3704,3538),(3707,3539),(3708,3540),(3710,3541),(3711,3542),(3714,3543),(3715,3544),(3717,3545),(3720,3546),(3721,3547),(3722,3549),(3723,3550),(3725,3551),(3728,3552),(3729,3553),(3730,3555),(3731,3556),(3732,3557),(3735,3558),(3736,3559),(3738,3560),(3741,3561),(3742,3562),(3743,3564),(3744,3565),(3749,3566),(3752,3567),(3753,3568),(3754,3569),(3759,3571),(3760,3573),(3761,3574),(3762,3575),(3763,3577),(3764,3578),(3766,3579),(3767,3580),(3768,3581),(3769,3582),(3770,3583),(3771,3585),(3772,3586),(3773,3587),(3774,3588),(3779,3589),(3780,3591),(3781,3592),(3782,3593),(3783,3594),(3784,3595),(3785,3597),(3786,3598),(3788,3601),(3789,3602),(3790,3603),(3793,3604),(3794,3605),(3795,3607),(3796,3608),(3797,3609),(3798,3610),(3799,3612),(3800,3613),(3802,3614),(3803,3615),(3804,3616),(3805,3618),(3806,3619),(3807,3620),(3812,3621),(3813,3623),(3814,3624),(3816,3626),(3818,3630),(3819,3631),(3820,3632),(3821,3633),(3825,3634),(3826,3635),(3827,3636),(3831,3637),(3832,3638),(3833,3639),(3834,3641),(3835,3642),(3838,3643),(3839,3644),(3840,3645),(3841,3646),(3845,3647),(3846,3648),(3847,3650),(3848,3651),(3849,3652),(3850,3653),(3851,3654),(3852,3655),(3853,3656),(3855,3657),(3856,3658),(3861,3659),(3862,3660),(3864,3661),(3865,3662),(3866,3663),(3871,3664),(3872,3665),(3875,3666),(3880,3667),(3882,3669),(3884,3670),(3886,3672),(3887,3673),(3889,3674),(3893,3675),(3894,3676),(3896,3677),(3897,3679),(3898,3680),(3902,3681),(3903,3682),(3904,3683),(3906,3684),(3910,3685),(3911,3686),(3913,3687),(3915,3691),(3917,3692),(3918,3693),(3919,3694),(3920,3695),(3921,3696),(3922,3697),(3923,3698),(3924,3699),(3925,3701),(3926,3702),(3927,3703),(3928,3704),(3931,3705),(3932,3706),(3937,3707),(3942,3708),(3945,3709),(3947,3710),(3949,3711),(3950,3712),(3953,3713),(3956,3714),(3958,3715),(3963,3716),(3964,3717),(3965,3719),(3966,3720),(3968,3721),(3969,3722),(3970,3723),(3971,3724),(3975,3725),(3977,3726),(3978,3727),(3983,3728),(3988,3729),(3991,3730),(3993,3731),(3994,3732),(3995,3733),(3996,3734),(3999,3735),(4001,3736),(4004,3737),(4009,3738),(4010,3739),(4011,3741),(4012,3742),(4013,3743),(4014,3744),(4015,3745),(4018,3746),(4019,3747),(4021,3748),(4026,3749),(4031,3750),(4034,3751),(4039,3752),(4043,3753),(4044,3754),(4047,3755),(4048,3756),(4050,3757),(4055,3758),(4060,3759),(4063,3760),(4068,3761),(4072,3762),(4073,3763),(4076,3764),(4077,3765),(4079,3766),(4084,3767),(4089,3768),(4092,3769),(4097,3770),(4100,3771),(4105,3773),(4108,3774),(4109,3775),(4114,3776),(4119,3777),(4122,3778),(4127,3779),(4128,3781),(4129,3782),(4130,3783),(4132,3784),(4133,3785),(4134,3786),(4135,3787),(4136,3788),(4137,3789),(4139,3790),(4140,3791),(4141,3792),(4143,3797),(4145,3798),(4146,3799),(4147,3800),(4148,3801),(4149,3802),(4150,3803),(4151,3804),(4152,3805),(4153,3806),(4154,3807),(4155,3808),(4156,3809),(4157,3811),(4158,3812),(4159,3813),(4160,3814),(4161,3815),(4164,3816),(4165,3818),(4166,3819),(4172,3820),(4173,3822),(4174,3823),(4175,3824),(4176,3825),(4177,3826),(4180,3827),(4181,3828),(4182,3829),(4183,3830),(4184,3831),(4185,3832),(4191,3834),(4200,3835),(4202,3836),(4203,3837),(4206,3838),(4209,3839),(4211,3840),(4216,3841),(4217,3842),(4218,3845),(4219,3846),(4221,3847),(4222,3848),(4223,3849),(4224,3850),(4225,3852),(4226,3853),(4228,3854),(4230,3855),(4231,3856),(4232,3857),(4233,3858),(4245,3859),(4257,3860),(4269,3861),(4270,3862),(4271,3863),(4279,3865),(4287,3868),(4288,3869),(4289,3870),(4290,3871),(4291,3872),(4297,3874),(4306,3875),(4308,3876),(4309,3877),(4312,3878),(4314,3879),(4317,3880),(4322,3881),(4323,3882),(4324,3885),(4325,3886),(4326,3887),(4327,3888),(4328,3889),(4332,3890),(4333,3891),(4336,3892),(4340,3893),(4343,3895),(4347,3897),(4348,3898),(4349,3899),(4353,3900),(4354,3901),(4357,3902),(4361,3903),(4364,3905),(4368,3907),(4369,3908),(4370,3909),(4374,3910),(4375,3911),(4378,3912),(4382,3913),(4385,3915),(4389,3917),(4390,3918),(4396,3919),(4402,3920),(4408,3921),(4409,3922),(4410,3923),(4416,3924),(4417,3925),(4418,3926),(4419,3927),(4428,3928),(4429,3929),(4430,3930),(4434,3931),(4435,3932),(4439,3933),(4443,3934),(4446,3936),(4450,3938),(4451,3939),(4452,3940),(4461,3941),(4462,3942),(4463,3943),(4467,3944),(4468,3945),(4472,3946),(4476,3947),(4479,3949),(4483,3951),(4484,3952),(4488,3953),(4489,3954),(4494,3956),(4498,3958),(4499,3960),(4500,3961),(4501,3962),(4503,3963),(4504,3964),(4506,3967),(4507,3968),(4508,3969),(4509,3970),(4510,3971),(4511,3974),(4512,3975),(4513,3976),(4519,3978),(4528,3979),(4529,3980),(4530,3982),(4531,3983),(4532,3984),(4534,3985),(4535,3986),(4536,3987),(4537,3988),(4538,3989),(4539,3990),(4541,3991),(4542,3992),(4543,3993),(4545,3996),(4547,3997),(4548,3998),(4549,3999),(4550,4000),(4551,4001),(4552,4002),(4553,4003),(4554,4004),(4555,4005),(4556,4006),(4557,4007),(4558,4008),(4559,4009),(4560,4010),(4561,4011),(4562,4012),(4563,4013),(4564,4014),(4565,4015),(4566,4016),(4567,4017),(4568,4019),(4571,4020),(4573,4021),(4575,4022),(4577,4023),(4580,4024),(4583,4025),(4586,4026),(4591,4027),(4595,4028),(4598,4029),(4599,4030),(4600,4031),(4601,4032),(4602,4033),(4603,4034),(4604,4035),(4605,4036),(4606,4038),(4607,4040),(4609,4041),(4610,4042),(4611,4043),(4612,4044),(4613,4046),(4614,4047),(4615,4048),(4616,4049),(4617,4050),(4618,4051),(4619,4052),(4620,4053),(4621,4054),(4622,4055),(4623,4056),(4624,4057),(4625,4058),(4626,4059),(4627,4060),(4628,4061),(4629,4063),(4630,4065),(4632,4066),(4634,4067),(4636,4068),(4638,4069),(4640,4070),(4642,4071),(4644,4074),(4645,4075),(4650,4078),(4651,4079),(4656,4080),(4661,4081),(4662,4082),(4663,4083),(4667,4084),(4671,4085),(4677,4086),(4681,4089),(4682,4090),(4685,4091),(4688,4092),(4689,4093),(4690,4094),(4692,4095),(4694,4096),(4697,4097),(4699,4101),(4700,4102),(4701,4103),(4702,4104),(4704,4105),(4705,4107),(4707,4110),(4708,4111),(4709,4112),(4710,4113),(4712,4114),(4713,4116),(4715,4119),(4716,4120),(4717,4121),(4718,4122),(4720,4123),(4721,4125),(4723,4128),(4725,4129),(4727,4130),(4728,4131),(4729,4132),(4730,4134),(4732,4137),(4736,4138),(4737,4139),(4738,4140),(4739,4141),(4740,4142),(4741,4143),(4742,4144),(4743,4145),(4746,4146),(4749,4147),(4750,4148),(4751,4149),(4752,4150),(4753,4151),(4754,4152),(4755,4154),(4756,4155),(4760,4158),(4764,4159),(4765,4160),(4766,4161),(4767,4162),(4768,4163),(4769,4164),(4770,4165),(4771,4166),(4774,4167),(4777,4168),(4778,4169),(4779,4170),(4780,4171),(4781,4172),(4782,4173),(4783,4175),(4784,4176),(4788,4179),(4790,4180),(4791,4181),(4792,4182),(4793,4184),(4795,4187),(4796,4188),(4797,4189),(4801,4192),(4804,4193),(4807,4194),(4810,4195),(4812,4196),(4815,4197),(4821,4200),(4822,4201),(4823,4202),(4827,4205),(4828,4206),(4829,4207),(4833,4210),(4834,4211),(4837,4212),(4840,4213),(4841,4214),(4842,4215),(4844,4216),(4846,4217),(4849,4218),(4851,4221),(4853,4222),(4854,4223),(4855,4224),(4856,4225),(4858,4226),(4860,4227),(4862,4228),(4864,4229),(4866,4231),(4867,4232),(4868,4233),(4869,4234),(4870,4235),(4871,4236),(4872,4237),(4873,4238),(4874,4239),(4875,4240),(4876,4241),(4877,4242),(4878,4243),(4879,4244),(4880,4245),(4881,4247),(4882,4248),(4883,4249),(4884,4250),(4885,4251),(4886,4252),(4887,4253),(4888,4254),(4889,4255),(4890,4256),(4891,4257),(4892,4258),(4893,4259),(4895,4261),(4896,4262),(4897,4263),(4898,4265),(4899,4266),(4902,4269),(4903,4270),(4905,4273),(4906,4274),(4907,4275),(4908,4276),(4910,4277),(4911,4279),(4913,4282),(4914,4283),(4915,4284),(4916,4285),(4918,4286),(4919,4288),(4921,4291),(4923,4292),(4924,4293),(4925,4294),(4926,4295),(4927,4296),(4928,4297),(4929,4298),(4931,4299),(4932,4301),(4933,4302),(4934,4303),(4936,4304),(4938,4305),(4939,4307),(4940,4308),(4941,4309),(4942,4310),(4943,4311),(4946,4312),(4947,4314),(4949,4315),(4950,4316),(4951,4318),(4952,4319),(4953,4320),(4954,4321),(4955,4322),(4956,4323),(4958,4324),(4959,4325),(4960,4326),(4961,4327),(4962,4328),(4963,4329),(4964,4330),(4965,4331),(4966,4332),(4967,4333),(4968,4335),(4969,4336),(4970,4337),(4972,4338),(4973,4339),(4974,4340),(4975,4341),(4976,4342),(4977,4343),(4978,4344),(4979,4346),(4981,4349),(4982,4351),(4983,4352),(4984,4353),(4985,4356),(4989,4357),(4990,4358),(4991,4359),(4992,4361),(4994,4362),(4996,4366),(4997,4367),(4998,4368),(4999,4369),(5001,4371),(5002,4372),(5004,4373),(5006,4376),(5007,4377),(5008,4378),(5009,4379),(5010,4380),(5012,4382),(5013,4383),(5015,4384),(5016,4385),(5018,4386),(5020,4389),(5021,4390),(5022,4391),(5024,4392),(5025,4393),(5027,4394),(5029,4397),(5031,4398),(5032,4399),(5033,4400),(5034,4401),(5035,4402),(5036,4403),(5037,4404),(5038,4405),(5039,4406),(5040,4407),(5041,4408),(5042,4409),(5043,4411),(5044,4412),(5045,4413),(5046,4414),(5047,4415),(5048,4416),(5049,4418),(5050,4419),(5051,4420),(5052,4421),(5053,4422),(5054,4423),(5055,4424),(5057,4427),(5058,4428),(5059,4429),(5060,4430),(5061,4432),(5062,4433),(5064,4434),(5065,4435),(5066,4436),(5068,4438),(5069,4440),(5071,4443),(5073,4444),(5074,4445),(5075,4446),(5076,4447),(5077,4448),(5080,4449),(5081,4450),(5082,4451),(5083,4452),(5084,4453),(5085,4454),(5086,4455),(5087,4456),(5088,4457),(5089,4458),(5090,4459),(5091,4460),(5092,4461),(5093,4462),(5094,4463),(5095,4464),(5096,4465),(5097,4466),(5098,4467),(5099,4469),(5100,4470),(5101,4471),(5102,4472),(5103,4473),(5104,4475),(5105,4476),(5107,4477),(5108,4478),(5109,4479),(5110,4481),(5111,4482),(5113,4483),(5114,4484),(5115,4485),(5116,4487),(5117,4488),(5119,4489),(5120,4490),(5121,4491),(5122,4493),(5123,4494),(5124,4495),(5125,4496),(5126,4498),(5127,4499),(5128,4500),(5129,4502),(5130,4503),(5131,4504),(5132,4506),(5133,4507),(5135,4508),(5138,4509),(5139,4510),(5140,4511),(5141,4512),(5143,4513),(5144,4514),(5146,4515),(5148,4516),(5149,4519),(5150,4521),(5151,4522),(5152,4523),(5153,4524),(5154,4525),(5155,4526),(5156,4527),(5157,4528),(5158,4529),(5159,4531),(5160,4532),(5161,4535),(5162,4536),(5163,4537),(5164,4539),(5165,4540),(5166,4541),(5167,4543),(5168,4544),(5169,4545),(5170,4546),(5171,4547),(5172,4548),(5173,4549),(5174,4550),(5175,4552),(5176,4553),(5177,4554),(5178,4555),(5179,4556),(5180,4558),(5182,4561),(5183,4562),(5184,4563),(5185,4564),(5186,4565),(5187,4566),(5190,4567),(5191,4569),(5192,4570),(5193,4571),(5194,4572),(5195,4573),(5197,4575),(5199,4579),(5200,4580),(5201,4581),(5202,4583),(5203,4584),(5204,4586),(5206,4589),(5207,4590),(5208,4591),(5209,4592),(5211,4593),(5212,4595),(5214,4599),(5215,4600),(5216,4601),(5219,4602),(5221,4603),(5222,4604),(5223,4605),(5225,4606),(5227,4608),(5229,4609),(5231,4613),(5232,4614),(5234,4615),(5235,4616),(5236,4617),(5237,4620),(5239,4623),(5240,4624),(5241,4625),(5242,4626),(5244,4627),(5245,4629),(5247,4635),(5249,4636),(5250,4637),(5251,4638),(5252,4639),(5253,4640),(5254,4641),(5255,4642),(5256,4643),(5257,4644),(5258,4645),(5259,4646),(5260,4647),(5261,4648),(5262,4649),(5263,4650),(5264,4652),(5265,4653),(5266,4654),(5267,4655),(5268,4656),(5269,4657),(5270,4658),(5271,4659),(5272,4660),(5273,4661),(5274,4662),(5275,4663),(5276,4664),(5277,4665),(5278,4666),(5279,4667),(5280,4668),(5281,4670),(5282,4671),(5283,4672),(5284,4673),(5285,4674),(5286,4676),(5287,4677),(5288,4678),(5289,4679),(5290,4680),(5291,4682),(5292,4683),(5293,4684),(5294,4685),(5295,4686),(5296,4687),(5297,4688),(5298,4689),(5299,4690),(5300,4691),(5302,4692),(5304,4694),(5305,4695),(5307,4697),(5308,4698),(5309,4699),(5310,4700),(5312,4701),(5313,4702),(5315,4703),(5317,4704),(5318,4707),(5319,4709),(5320,4710),(5321,4711),(5322,4712),(5323,4713),(5324,4714),(5326,4715),(5327,4717),(5328,4718),(5329,4719),(5330,4720),(5335,4722),(5336,4725),(5337,4726),(5338,4727),(5339,4728),(5341,4729),(5342,4730),(5343,4731),(5344,4732),(5345,4733),(5346,4734),(5347,4735),(5348,4736),(5349,4737),(5350,4738),(5351,4739),(5352,4740),(5353,4741),(5354,4743),(5355,4744),(5356,4745),(5358,4746),(5360,4747),(5366,4748),(5367,4749),(5370,4751),(5373,4754),(5375,4756),(5377,4757),(5378,4758),(5380,4759),(5382,4760),(5384,4761),(5387,4762),(5390,4763),(5392,4767),(5393,4768),(5394,4769),(5395,4770),(5396,4771),(5397,4772),(5398,4773),(5399,4774),(5400,4775),(5401,4776),(5402,4777),(5403,4778),(5404,4779),(5405,4780),(5406,4782),(5407,4783),(5408,4784),(5410,4785),(5412,4786),(5418,4787),(5419,4788),(5421,4790),(5422,4792),(5423,4793),(5426,4794),(5427,4795),(5428,4796),(5429,4797),(5430,4799),(5431,4800),(5432,4801),(5433,4802),(5434,4804),(5435,4805),(5436,4806),(5437,4807),(5438,4808),(5439,4809),(5440,4810),(5441,4811),(5442,4812),(5443,4813),(5447,4814),(5448,4815),(5449,4816),(5451,4818),(5453,4819),(5455,4823),(5456,4824),(5457,4825),(5458,4827),(5459,4828),(5460,4831),(5461,4832),(5462,4833),(5463,4834),(5464,4835),(5465,4836),(5466,4838),(5467,4840),(5468,4841),(5469,4842),(5470,4843),(5471,4845),(5472,4847),(5473,4849),(5474,4850),(5477,4851),(5481,4852),(5488,4855),(5489,4856),(5490,4857),(5491,4858),(5492,4859),(5494,4860),(5495,4862),(5497,4865),(5499,4866),(5500,4867),(5501,4868),(5502,4869),(5503,4870),(5504,4871),(5505,4872),(5506,4873),(5507,4874),(5508,4875),(5509,4876),(5510,4877),(5511,4878),(5513,4880),(5514,4881),(5515,4882),(5516,4883),(5517,4885),(5518,4886),(5519,4888),(5520,4890),(5521,4891),(5522,4892),(5523,4893),(5524,4894),(5525,4895),(5526,4896),(5527,4897),(5528,4898),(5529,4899),(5530,4900),(5531,4901),(5532,4902),(5533,4903),(5534,4904),(5535,4905),(5536,4906),(5537,4907),(5538,4908),(5539,4909),(5540,4910),(5541,4911),(5542,4912),(5543,4913),(5544,4914),(5545,4915),(5546,4916),(5547,4917),(5548,4918),(5549,4919),(5554,4922),(5555,4923),(5558,4924),(5559,4925),(5560,4926),(5561,4927),(5562,4928),(5563,4929),(5564,4930),(5565,4931),(5566,4932),(5567,4933),(5568,4934),(5569,4935),(5570,4936),(5571,4937),(5572,4938),(5573,4939),(5574,4940),(5575,4941),(5576,4942),(5577,4943),(5578,4944),(5580,4947),(5581,4948),(5583,4949),(5585,4950),(5587,4951),(5589,4952),(5591,4953),(5593,4954),(5595,4955),(5596,4956),(5598,4957),(5600,4960),(5601,4961),(5602,4962),(5604,4963),(5606,4966),(5607,4967),(5608,4968),(5609,4969),(5610,4970),(5612,4972),(5613,4973),(5615,4974),(5616,4975),(5618,4976),(5620,4979),(5621,4980),(5622,4981),(5623,4982),(5624,4983),(5626,4985),(5627,4986),(5629,4987),(5631,4990),(5632,4991),(5633,4992),(5634,4993),(5635,4994),(5637,4996),(5638,4997),(5640,4998),(5642,5001),(5643,5002),(5644,5003),(5645,5004),(5646,5005),(5648,5007),(5649,5008),(5651,5009),(5653,5012),(5654,5013),(5655,5014),(5656,5015),(5658,5016),(5660,5017),(5662,5018),(5663,5020),(5664,5021),(5666,5022),(5668,5023),(5670,5024),(5671,5026),(5672,5027),(5674,5028),(5676,5029),(5677,5031),(5678,5032),(5680,5033),(5682,5034),(5684,5035),(5686,5036),(5687,5038),(5688,5039),(5690,5040),(5691,5042),(5692,5043),(5694,5044),(5696,5045),(5697,5047),(5698,5048),(5700,5049),(5701,5051),(5702,5052),(5704,5053),(5706,5054),(5708,5055),(5709,5057),(5710,5058),(5712,5059),(5714,5060),(5715,5062),(5717,5065),(5718,5066),(5720,5067),(5722,5068),(5724,5069),(5726,5070),(5728,5071),(5730,5072),(5732,5073),(5734,5074),(5736,5075),(5738,5076),(5740,5077),(5742,5078),(5744,5079),(5746,5080),(5748,5081),(5750,5082),(5752,5083),(5754,5084),(5756,5085),(5758,5086),(5760,5087),(5762,5088),(5764,5095),(5766,5096),(5767,5097),(5768,5098),(5769,5099),(5770,5100),(5771,5101),(5772,5102),(5773,5103),(5775,5105),(5776,5107),(5777,5108),(5778,5109),(5781,5110),(5782,5111),(5783,5112),(5784,5113),(5785,5114),(5787,5115),(5790,5116),(5792,5117),(5793,5118),(5794,5120),(5795,5121),(5796,5122),(5799,5123),(5800,5124),(5801,5125),(5802,5126),(5804,5127),(5805,5128),(5806,5129),(5807,5130),(5808,5131),(5809,5132),(5810,5133),(5813,5134),(5817,5135),(5818,5136),(5819,5137),(5820,5138),(5821,5139),(5822,5140),(5823,5141),(5825,5142),(5826,5143),(5827,5144),(5830,5145),(5832,5146),(5834,5147),(5835,5148),(5838,5149),(5840,5150),(5842,5152),(5843,5153),(5844,5154),(5845,5155),(5846,5156),(5847,5157),(5848,5158),(5849,5159),(5850,5160),(5851,5161),(5852,5162),(5853,5163),(5860,5164),(5861,5166),(5862,5167),(5863,5168),(5864,5169),(5865,5171),(5866,5172),(5867,5173),(5868,5174),(5869,5175),(5870,5176),(5871,5177),(5872,5178),(5873,5179),(5876,5180),(5877,5181),(5878,5182),(5883,5183),(5888,5185),(5889,5186),(5892,5187),(5893,5188),(5894,5189),(5899,5190),(5902,5191),(5903,5194),(5904,5195),(5906,5196),(5907,5197),(5908,5198),(5909,5199),(5910,5200),(5911,5201),(5912,5202),(5914,5203),(5917,5204),(5918,5205),(5919,5207),(5920,5208),(5921,5209),(5922,5210),(5923,5211),(5924,5212),(5925,5213),(5926,5214),(5927,5215),(5928,5216),(5931,5217),(5932,5218),(5933,5219),(5934,5220),(5935,5221),(5936,5222),(5937,5223),(5938,5224),(5939,5225),(5940,5226),(5941,5227),(5942,5228),(5943,5229),(5944,5230),(5945,5231),(5946,5232),(5947,5233),(5948,5234),(5953,5235),(5956,5236),(5957,5237),(5958,5239),(5959,5240),(5961,5241),(5962,5242),(5965,5243),(5968,5244),(5969,5245),(5970,5246),(5971,5247),(5972,5248),(5973,5250),(5974,5251),(5975,5252),(5976,5253),(5977,5254),(5978,5255),(5979,5256),(5980,5257),(5981,5258),(5982,5259),(5983,5260),(5984,5261),(5985,5262),(5986,5263),(5987,5266),(5988,5267),(5989,5269),(5990,5270),(5991,5271),(5993,5272),(5994,5273),(5996,5274),(5999,5275),(6001,5276),(6002,5277),(6003,5278),(6004,5279),(6005,5280),(6006,5281),(6007,5282),(6008,5283),(6009,5284),(6010,5285),(6011,5286),(6013,5287),(6014,5288),(6015,5289),(6018,5290),(6020,5291),(6022,5292),(6023,5293),(6026,5294),(6028,5295),(6030,5297),(6031,5298),(6032,5299),(6033,5300),(6034,5301),(6035,5302),(6036,5303),(6037,5304),(6038,5305),(6039,5306),(6040,5307),(6041,5308),(6050,5309),(6051,5311),(6052,5312),(6053,5313),(6054,5314),(6055,5316),(6056,5317),(6057,5318),(6058,5319),(6059,5320),(6060,5321),(6061,5322),(6062,5323),(6063,5324),(6068,5325),(6069,5326),(6070,5327),(6075,5328),(6080,5330),(6081,5331),(6084,5332),(6085,5333),(6086,5334),(6091,5335),(6094,5336),(6095,5339),(6096,5340),(6098,5341),(6099,5342),(6101,5343),(6104,5344),(6106,5345),(6107,5346),(6108,5347),(6109,5348),(6110,5349),(6111,5351),(6112,5352),(6113,5353),(6114,5356),(6115,5357),(6116,5358),(6118,5359),(6120,5360),(6122,5361),(6124,5362),(6125,5363),(6126,5364),(6127,5365),(6128,5366),(6129,5367),(6132,5368),(6133,5369),(6134,5370),(6137,5372),(6140,5373),(6143,5376),(6144,5377),(6145,5378),(6147,5379),(6150,5380),(6151,5381),(6152,5382),(6153,5383),(6154,5384),(6155,5385),(6158,5387),(6159,5388),(6162,5389),(6165,5390),(6166,5391),(6167,5393),(6170,5394),(6172,5395),(6174,5396),(6176,5397),(6177,5398),(6178,5399),(6179,5400),(6180,5404),(6181,5405),(6182,5406),(6183,5407),(6184,5408),(6185,5409),(6186,5410),(6187,5411),(6188,5412),(6189,5413),(6190,5414),(6191,5415),(6192,5416),(6193,5417),(6194,5418),(6195,5419),(6196,5420),(6197,5421),(6198,5423),(6199,5424),(6200,5425),(6201,5426),(6202,5427),(6203,5428),(6204,5429),(6205,5430),(6206,5431),(6207,5432),(6208,5433),(6209,5434),(6210,5435),(6211,5436),(6213,5437),(6215,5438),(6218,5439),(6220,5440),(6221,5441),(6222,5442),(6225,5443),(6226,5446),(6227,5447),(6228,5448),(6229,5449),(6230,5451),(6231,5452),(6232,5453),(6233,5454),(6234,5455),(6235,5456),(6236,5457),(6237,5458),(6238,5459),(6239,5460),(6240,5461),(6241,5462),(6242,5463),(6243,5464),(6244,5465),(6247,5466),(6248,5469),(6249,5470),(6250,5471),(6251,5472),(6252,5473),(6253,5474),(6254,5475),(6255,5477),(6256,5478),(6257,5479),(6258,5480),(6259,5481),(6260,5483),(6261,5484),(6262,5485),(6263,5487),(6264,5488),(6265,5489),(6266,5490),(6267,5491),(6268,5493),(6270,5495),(6271,5496),(6272,5497),(6273,5498),(6274,5499),(6275,5500),(6276,5501),(6277,5502),(6278,5503),(6279,5504),(6280,5505),(6281,5506),(6282,5507),(6284,5508),(6288,5509),(6291,5510),(6292,5511),(6293,5512),(6294,5513),(6295,5514),(6296,5517),(6297,5518),(6298,5519),(6299,5520),(6300,5521),(6301,5522),(6302,5523),(6303,5524),(6304,5525),(6305,5526),(6306,5527),(6307,5528),(6308,5529),(6309,5530),(6310,5531),(6311,5532),(6312,5533),(6313,5534),(6314,5535),(6315,5536),(6317,5537),(6318,5539),(6319,5540),(6320,5541),(6321,5542),(6322,5543),(6323,5544),(6324,5545),(6325,5546),(6326,5547),(6327,5549),(6328,5550),(6329,5551),(6330,5552),(6331,5553),(6332,5554),(6334,5555),(6336,5556),(6337,5558),(6338,5559),(6340,5560),(6342,5561),(6344,5563),(6345,5564),(6346,5565),(6347,5566),(6348,5567),(6349,5568),(6350,5569),(6351,5570),(6352,5571),(6353,5572),(6354,5573),(6355,5574),(6356,5575),(6357,5576),(6358,5577),(6359,5578),(6360,5580),(6361,5581),(6362,5582),(6363,5583),(6364,5584),(6365,5585),(6366,5586),(6367,5587),(6368,5588),(6369,5589),(6370,5590),(6371,5591),(6372,5592),(6373,5593),(6378,5594),(6379,5595),(6380,5596),(6381,5597),(6382,5598),(6383,5599),(6385,5601),(6386,5602),(6387,5603),(6388,5604),(6389,5605),(6390,5606),(6391,5607),(6392,5608),(6393,5609),(6394,5610),(6395,5611),(6396,5613),(6397,5614),(6398,5615),(6399,5616),(6400,5617),(6401,5618),(6402,5619),(6405,5620),(6406,5621),(6410,5623),(6413,5625),(6414,5626),(6415,5630),(6418,5631),(6421,5632),(6422,5633),(6423,5634),(6424,5635),(6425,5636),(6426,5637),(6427,5638),(6428,5639),(6429,5640),(6430,5641),(6431,5642),(6432,5643),(6433,5644),(6434,5645),(6437,5646),(6438,5647),(6439,5648),(6440,5649),(6441,5650),(6444,5651),(6447,5653),(6448,5654),(6449,5655),(6450,5656),(6451,5657),(6452,5658),(6453,5659),(6454,5660),(6455,5661),(6460,5662),(6461,5665),(6462,5666),(6463,5667),(6464,5668),(6465,5669),(6466,5670),(6467,5671),(6468,5672),(6473,5673),(6474,5675),(6475,5676),(6476,5677),(6477,5678),(6478,5680),(6480,5681),(6481,5682),(6482,5683),(6484,5684),(6485,5685),(6486,5686),(6487,5687),(6488,5688),(6490,5689),(6492,5690),(6493,5691),(6494,5692),(6495,5693),(6496,5694),(6497,5697),(6498,5698),(6499,5699),(6500,5700),(6501,5701),(6502,5702),(6503,5703),(6504,5704),(6507,5705),(6509,5706),(6511,5708),(6513,5709),(6514,5710),(6515,5711),(6516,5712),(6517,5713),(6518,5714),(6519,5715),(6520,5716),(6523,5718),(6524,5720),(6525,5721),(6526,5722),(6527,5723),(6530,5724),(6531,5725),(6533,5726),(6536,5728),(6537,5730),(6538,5732),(6539,5733),(6542,5734),(6543,5736),(6544,5738),(6545,5739),(6546,5740),(6547,5741),(6549,5742),(6550,5743),(6551,5744),(6552,5745),(6554,5746),(6555,5747),(6556,5748),(6559,5749),(6560,5750),(6562,5752),(6565,5754),(6566,5755),(6567,5756),(6568,5757),(6569,5761),(6570,5762),(6571,5763),(6572,5764),(6573,5765),(6574,5766),(6575,5767),(6576,5768),(6577,5769),(6578,5770),(6579,5771),(6580,5772),(6581,5773),(6582,5774),(6584,5775),(6585,5776),(6586,5777),(6587,5778),(6588,5779),(6591,5780),(6592,5781),(6595,5782),(6596,5783),(6599,5784),(6603,5785),(6607,5787),(6608,5788),(6609,5789),(6610,5790),(6611,5791),(6616,5792),(6618,5793),(6619,5794),(6621,5795),(6622,5796),(6625,5797),(6626,5798),(6627,5799),(6628,5800),(6629,5801),(6630,5802),(6635,5803),(6637,5804),(6638,5805),(6640,5806),(6643,5807),(6644,5808),(6647,5809),(6648,5810),(6649,5811),(6651,5812),(6652,5813),(6653,5814),(6655,5815),(6656,5816),(6657,5817),(6659,5818),(6662,5819),(6663,5820),(6665,5821),(6666,5822),(6669,5823),(6670,5824),(6672,5825),(6673,5826),(6675,5827),(6676,5828),(6677,5829),(6681,5830),(6682,5831),(6683,5832),(6686,5833),(6687,5834),(6691,5835),(6693,5836),(6696,5837),(6698,5839),(6700,5840),(6701,5841),(6702,5842),(6703,5843),(6706,5844),(6707,5845),(6710,5846),(6711,5848),(6712,5849),(6713,5850),(6717,5852),(6718,5853),(6719,5854),(6720,5855),(6721,5856),(6722,5857),(6724,5858),(6725,5859),(6726,5860),(6729,5861),(6731,5862),(6733,5863),(6734,5864),(6737,5865),(6739,5866),(6741,5868),(6742,5869),(6743,5870),(6744,5871),(6745,5872),(6746,5873),(6747,5874),(6748,5875),(6749,5876),(6750,5877),(6751,5878),(6752,5879),(6757,5880),(6758,5882),(6759,5883),(6760,5884),(6761,5885),(6762,5887),(6763,5888),(6764,5889),(6765,5890),(6766,5891),(6767,5892),(6768,5893),(6769,5894),(6770,5895),(6771,5896),(6772,5897),(6773,5898),(6778,5899),(6783,5901),(6784,5902),(6787,5903),(6788,5904),(6789,5905),(6794,5906),(6797,5907),(6798,5910),(6799,5911),(6801,5912),(6802,5913),(6803,5914),(6804,5915),(6805,5916),(6806,5917),(6808,5918),(6811,5919),(6812,5920),(6813,5924),(6814,5925),(6815,5926),(6816,5927),(6817,5928),(6818,5929),(6819,5930),(6820,5931),(6821,5932),(6822,5933),(6823,5934),(6824,5935),(6825,5936),(6826,5937),(6827,5938),(6828,5939),(6829,5940),(6830,5941),(6834,5942),(6835,5943),(6836,5945),(6837,5948),(6838,5949),(6839,5950),(6840,5951),(6841,5952),(6842,5953),(6843,5954),(6845,5956),(6846,5957),(6847,5958),(6849,5960),(6850,5961),(6851,5963),(6852,5964),(6853,5965),(6854,5966),(6855,5967),(6856,5968),(6857,5969),(6858,5970),(6860,5971),(6861,5972),(6862,5973),(6863,5974),(6864,5975),(6865,5976),(6866,5977),(6867,5978),(6868,5979),(6869,5980),(6870,5981),(6871,5982),(6873,5983),(6875,5984),(6877,5985),(6878,5986),(6880,5988),(6881,5989),(6882,5990),(6883,5991),(6884,5992),(6885,5993),(6889,5994),(6890,5995),(6891,5996),(6892,5999),(6893,6000),(6894,6001),(6895,6002),(6896,6004),(6897,6005),(6898,6006),(6899,6007),(6900,6008),(6904,6009),(6905,6010),(6906,6011),(6907,6012),(6909,6013),(6911,6015),(6912,6016),(6913,6017),(6915,6020),(6916,6021),(6917,6022),(6919,6023),(6920,6024),(6921,6025),(6922,6026),(6923,6027),(6924,6028),(6926,6029),(6929,6030),(6930,6031),(6931,6033),(6932,6034),(6933,6035),(6935,6036),(6936,6037),(6937,6038),(6938,6039),(6939,6040),(6940,6041),(6942,6042),(6945,6043),(6946,6044),(6947,6046),(6948,6047),(6950,6048),(6951,6049),(6952,6050),(6953,6051),(6954,6052),(6955,6053),(6957,6054),(6958,6055),(6959,6056),(6960,6060),(6961,6061),(6962,6062),(6963,6063),(6964,6064),(6965,6065),(6966,6066),(6967,6067),(6968,6068),(6970,6069),(6971,6070),(6972,6071),(6973,6072),(6974,6073),(6975,6074),(6976,6075),(6979,6076),(6981,6077),(6982,6078),(6983,6079),(6984,6080),(6985,6081),(6986,6083),(6987,6085),(6988,6090),(6989,6091),(6990,6092),(6991,6093),(6992,6094),(6993,6095),(6994,6096),(6995,6097),(6997,6099),(6998,6101),(6999,6102),(7000,6103),(7001,6104),(7002,6105),(7003,6106),(7005,6107),(7006,6108),(7008,6109),(7011,6110),(7012,6111),(7013,6112),(7014,6113),(7016,6114),(7017,6115),(7018,6116),(7021,6117),(7022,6118),(7024,6120),(7027,6122),(7028,6123),(7029,6124),(7030,6127),(7031,6128),(7032,6129),(7033,6130),(7034,6131),(7035,6132),(7037,6135),(7041,6136),(7042,6137),(7043,6138),(7044,6139),(7045,6140),(7046,6141),(7049,6142),(7053,6143),(7054,6144),(7055,6145),(7056,6146),(7058,6147),(7059,6148),(7064,6149),(7065,6150),(7066,6151),(7072,6152),(7073,6154),(7074,6155),(7075,6156),(7076,6157),(7078,6158),(7079,6160),(7080,6161),(7082,6162),(7084,6163),(7087,6164),(7089,6166),(7092,6167),(7099,6168),(7100,6169),(7101,6170),(7102,6171),(7103,6172),(7104,6173),(7106,6176),(7107,6177),(7108,6178),(7109,6179),(7110,6180),(7111,6181),(7112,6183),(7113,6184),(7114,6185),(7115,6186),(7116,6187),(7118,6188),(7119,6189),(7121,6190),(7124,6191),(7126,6192),(7127,6193),(7128,6194),(7129,6195),(7130,6196),(7131,6198),(7132,6199),(7133,6200),(7134,6201),(7135,6202),(7136,6203),(7137,6204),(7138,6205),(7139,6206),(7144,6207),(7145,6208),(7146,6209),(7152,6210),(7153,6211),(7155,6212),(7156,6213),(7157,6214),(7158,6215),(7160,6216),(7161,6217),(7163,6219),(7165,6221),(7166,6222),(7167,6223),(7168,6224),(7169,6225),(7170,6226),(7171,6227),(7173,6228),(7176,6229),(7177,6230),(7178,6231),(7179,6232),(7180,6233),(7181,6234),(7183,6235),(7184,6236),(7187,6237),(7190,6238),(7191,6239),(7192,6240),(7193,6241),(7194,6242),(7195,6244),(7196,6245),(7197,6246),(7200,6247),(7202,6249),(7203,6250),(7204,6251),(7205,6252),(7207,6253),(7208,6254),(7209,6255),(7211,6256),(7214,6257),(7215,6258),(7216,6259),(7217,6260),(7218,6261),(7219,6263),(7220,6264),(7221,6265),(7223,6266),(7224,6267),(7225,6268),(7226,6269),(7227,6270),(7232,6271),(7233,6274),(7234,6275),(7235,6276),(7237,6277),(7239,6279),(7240,6280),(7241,6281),(7242,6282),(7244,6284),(7245,6286),(7246,6287),(7247,6288),(7249,6289),(7250,6290),(7251,6291),(7253,6292),(7254,6293),(7258,6295),(7259,6297),(7260,6298),(7261,6299),(7262,6300),(7263,6301),(7265,6303),(7266,6304),(7272,6305),(7275,6306),(7278,6307),(7279,6308),(7280,6311),(7281,6312),(7283,6314),(7284,6315),(7285,6316),(7286,6319),(7287,6320),(7288,6321),(7289,6322),(7290,6323),(7291,6324),(7292,6325),(7293,6326),(7295,6327),(7296,6328),(7297,6329),(7298,6330),(7299,6331),(7300,6332),(7301,6333),(7303,6335),(7304,6337),(7305,6338),(7306,6339),(7307,6340),(7308,6341),(7309,6342),(7310,6343),(7311,6344),(7312,6345),(7313,6346),(7314,6347),(7315,6348),(7316,6349),(7317,6350),(7319,6351),(7320,6352),(7322,6354),(7323,6355),(7324,6356),(7325,6357),(7326,6358),(7327,6359),(7328,6360),(7329,6361),(7331,6362),(7332,6363),(7335,6366),(7336,6367),(7337,6368),(7338,6369),(7339,6370),(7341,6371),(7342,6372),(7345,6373),(7346,6377),(7347,6378),(7348,6379),(7349,6380),(7353,6381),(7356,6382),(7357,6383),(7358,6384),(7359,6385),(7360,6386),(7361,6388),(7362,6389),(7363,6390),(7364,6391),(7365,6392),(7366,6393),(7367,6394),(7368,6395),(7369,6396),(7370,6397),(7371,6398),(7372,6399),(7373,6400),(7374,6401),(7375,6402),(7376,6403),(7377,6407),(7378,6408),(7379,6409),(7380,6410),(7381,6411),(7382,6412),(7383,6413),(7384,6414),(7385,6415),(7386,6416),(7387,6417),(7391,6418),(7394,6420),(7395,6421),(7397,6423),(7401,6424),(7404,6425),(7405,6426),(7406,6427),(7407,6428),(7408,6429),(7409,6431),(7410,6432),(7411,6433),(7412,6434),(7413,6435),(7417,6436),(7420,6437),(7421,6439),(7422,6440),(7423,6441),(7424,6443),(7425,6444),(7426,6445),(7427,6446),(7428,6447),(7429,6448),(7430,6449),(7431,6450),(7433,6451),(7436,6452),(7437,6453),(7438,6454),(7439,6456),(7441,6457),(7442,6458),(7444,6459),(7447,6460),(7448,6461),(7455,6462),(7462,6463),(7463,6464),(7465,6465),(7470,6466),(7474,6468),(7475,6469),(7476,6470),(7477,6471),(7479,6472),(7484,6473),(7487,6475),(7488,6476),(7489,6477),(7491,6478),(7492,6479),(7493,6480),(7494,6481),(7495,6482),(7496,6483),(7497,6484),(7498,6486),(7499,6487),(7500,6488),(7501,6489),(7502,6490),(7503,6491),(7504,6493),(7505,6494),(7506,6495),(7507,6496),(7508,6497),(7509,6498),(7510,6499),(7511,6500),(7512,6501),(7513,6502),(7514,6503),(7515,6504),(7516,6505),(7518,6506),(7519,6507),(7520,6508),(7521,6509),(7522,6510),(7523,6511),(7526,6512),(7528,6513),(7529,6514),(7530,6516),(7531,6517),(7532,6518),(7533,6519),(7534,6520),(7535,6521),(7536,6522),(7537,6523),(7538,6524),(7539,6525),(7540,6526),(7541,6527),(7542,6528),(7543,6529),(7545,6530),(7546,6531),(7547,6532),(7548,6533),(7549,6534),(7550,6535),(7551,6536),(7554,6537),(7555,6538),(7556,6540),(7557,6541),(7558,6542),(7559,6543),(7560,6544),(7561,6545),(7562,6546),(7563,6547),(7564,6548),(7565,6549),(7566,6550),(7567,6551),(7568,6552),(7569,6553),(7570,6554),(7571,6555),(7572,6556),(7573,6557),(7574,6558),(7575,6559),(7577,6560),(7580,6561),(7581,6562),(7582,6564),(7583,6565),(7584,6566),(7585,6567),(7586,6568),(7587,6569),(7588,6570),(7590,6571),(7591,6572),(7592,6573),(7593,6574),(7594,6575),(7595,6576),(7597,6577),(7600,6578),(7601,6579),(7602,6581),(7603,6582),(7604,6583),(7606,6584),(7607,6585),(7608,6586),(7609,6587),(7610,6588),(7611,6589),(7613,6590),(7614,6591),(7615,6592),(7616,6594),(7617,6595),(7618,6596),(7619,6598),(7620,6599),(7621,6600),(7622,6601),(7623,6602),(7624,6604),(7625,6605),(7626,6606),(7627,6607),(7628,6608),(7629,6609),(7630,6610),(7631,6611),(7632,6614),(7633,6615),(7634,6616),(7635,6617),(7636,6618),(7637,6619),(7638,6620),(7639,6621),(7640,6622),(7641,6623),(7644,6624),(7645,6627),(7648,6629),(7649,6630),(7650,6631),(7651,6633),(7652,6634),(7653,6635),(7654,6636),(7655,6637),(7656,6638),(7657,6639),(7658,6640),(7659,6641),(7661,6643),(7662,6645),(7663,6646),(7664,6647),(7665,6648),(7666,6649),(7667,6650),(7668,6651),(7669,6652),(7670,6653),(7671,6654),(7672,6655),(7673,6656),(7674,6657),(7675,6658),(7677,6659),(7678,6660),(7679,6661),(7680,6663),(7681,6664),(7682,6665),(7683,6666),(7684,6667),(7685,6668),(7686,6669),(7687,6670),(7689,6671),(7690,6672),(7692,6673),(7693,6675),(7694,6678),(7695,6679),(7696,6680),(7697,6681),(7698,6682),(7699,6683),(7700,6684),(7701,6685),(7702,6686),(7705,6687),(7706,6688),(7707,6689),(7708,6690),(7709,6691),(7710,6692),(7711,6693),(7712,6694),(7715,6695),(7716,6696),(7717,6697),(7718,6698),(7719,6699),(7720,6700),(7721,6701),(7722,6702),(7724,6703),(7727,6704),(7728,6705),(7730,6706),(7731,6707),(7732,6708),(7733,6709),(7734,6710),(7735,6711),(7738,6712),(7739,6713),(7742,6714),(7743,6715),(7744,6716),(7746,6717),(7747,6718),(7748,6719),(7749,6720),(7750,6721),(7751,6722),(7755,6723),(7756,6724),(7757,6725),(7760,6726),(7761,6727),(7765,6728),(7768,6730),(7769,6731),(7770,6732),(7771,6733),(7772,6734),(7775,6735),(7776,6736),(7777,6738),(7778,6739),(7779,6740),(7781,6741),(7782,6742),(7783,6743),(7784,6744),(7785,6745),(7786,6746),(7788,6747),(7794,6748),(7795,6749),(7796,6751),(7800,6755),(7802,6756),(7803,6757),(7805,6758),(7806,6759),(7807,6760),(7808,6761),(7809,6763),(7810,6765),(7811,6766),(7812,6767),(7813,6768),(7814,6770),(7815,6771),(7817,6774),(7819,6775),(7820,6776),(7821,6777),(7823,6778),(7824,6779),(7825,6780),(7826,6781),(7827,6782),(7829,6783),(7832,6784),(7834,6785),(7835,6786),(7837,6787),(7838,6788),(7839,6789),(7840,6790),(7841,6791),(7842,6792),(7843,6793),(7845,6794),(7848,6795),(7850,6796),(7851,6797),(7852,6798),(7854,6799),(7856,6800),(7857,6801),(7858,6802),(7859,6803),(7861,6804),(7864,6805),(7867,6807),(7870,6808),(7872,6811),(7873,6812),(7874,6813),(7879,6814),(7881,6816),(7883,6817),(7888,6818),(7889,6821),(7890,6822),(7894,6823),(7902,6824),(7903,6825),(7904,6827),(7905,6828),(7906,6831),(7907,6832),(7909,6833),(7910,6834),(7914,6835),(7920,6837),(7921,6838),(7925,6839),(7932,6842),(7933,6843),(7937,6844),(7943,6846),(7944,6847),(7948,6848),(7954,6853),(7957,6854),(7958,6855),(7959,6856),(7961,6857),(7963,6858),(7970,6859),(7977,6860),(7979,6862),(7980,6863),(7981,6864),(7984,6865),(7985,6866),(7989,6869),(7990,6870),(7991,6871),(7992,6872),(7993,6873),(7994,6874),(7997,6878),(7998,6879),(8000,6880),(8001,6881),(8002,6882),(8005,6883),(8006,6884),(8007,6885),(8010,6887),(8013,6889),(8014,6890),(8018,6891),(8019,6892),(8022,6893),(8026,6894),(8029,6896),(8032,6897),(8033,6899),(8034,6900),(8035,6901),(8039,6902),(8040,6904),(8041,6905),(8044,6906),(8045,6907),(8047,6908),(8050,6909),(8051,6910),(8052,6911),(8053,6912),(8057,6913),(8058,6915),(8060,6917),(8061,6918),(8064,6919),(8065,6920),(8067,6921),(8070,6922),(8071,6923),(8072,6924),(8073,6926),(8074,6927),(8075,6928),(8076,6929),(8077,6930),(8078,6931),(8081,6932),(8083,6933),(8084,6934),(8086,6935),(8087,6937),(8088,6938),(8090,6939),(8091,6940),(8092,6941),(8093,6942),(8094,6943),(8096,6944),(8099,6945),(8101,6946),(8103,6949),(8105,6950),(8106,6951),(8107,6952),(8109,6953),(8110,6954),(8111,6955),(8112,6956),(8113,6957),(8115,6958),(8118,6959),(8120,6960),(8121,6961),(8122,6962),(8123,6963),(8124,6964),(8125,6965),(8127,6966),(8128,6967),(8129,6968),(8130,6969),(8133,6970),(8135,6971),(8136,6972),(8140,6973),(8141,6974),(8142,6975),(8143,6976),(8144,6977),(8145,6978),(8148,6979),(8150,6981),(8151,6982),(8152,6984),(8153,6985),(8154,6986),(8155,6987),(8156,6988),(8157,6990),(8158,6991),(8159,6992),(8160,6993),(8161,6994),(8163,6995),(8168,6996),(8169,6997),(8173,6998),(8174,6999),(8175,7000),(8176,7001),(8177,7002),(8178,7003),(8179,7004),(8180,7005),(8181,7006),(8182,7007),(8183,7008),(8185,7010),(8187,7012),(8188,7013),(8189,7014),(8190,7015),(8191,7016),(8193,7017),(8198,7018),(8199,7019),(8200,7020),(8201,7021),(8202,7022),(8203,7023),(8204,7024),(8212,7025),(8213,7026),(8214,7027),(8217,7028),(8219,7030),(8220,7031),(8223,7032),(8227,7033),(8228,7035),(8229,7036),(8230,7037),(8233,7038),(8234,7039),(8235,7040),(8236,7041),(8238,7042),(8244,7044),(8245,7045),(8246,7046),(8248,7047),(8250,7048),(8251,7049),(8252,7050),(8254,7051),(8259,7052),(8262,7054),(8267,7055),(8268,7057),(8269,7058),(8275,7059),(8283,7060),(8284,7061),(8285,7063),(8286,7064),(8287,7065),(8289,7066),(8290,7067),(8294,7068),(8300,7070),(8301,7071),(8305,7072),(8311,7074),(8314,7075),(8315,7076),(8316,7077),(8319,7078),(8320,7079),(8323,7082),(8324,7083),(8326,7084),(8327,7085),(8332,7086),(8333,7087),(8334,7088),(8337,7090),(8340,7092),(8341,7093),(8345,7094),(8346,7095),(8351,7096),(8355,7097),(8358,7099),(8363,7100),(8364,7102),(8365,7103),(8366,7104),(8369,7105),(8370,7106),(8371,7107),(8374,7108),(8376,7109),(8377,7110),(8379,7111),(8380,7114),(8381,7115),(8383,7116),(8384,7117),(8385,7118),(8386,7119),(8387,7120),(8389,7121),(8392,7122),(8394,7123),(8396,7126),(8398,7127),(8399,7128),(8400,7129),(8402,7130),(8403,7131),(8404,7132),(8405,7133),(8406,7134),(8408,7135),(8411,7136),(8413,7137),(8414,7138),(8416,7139),(8417,7140),(8418,7141),(8419,7143),(8420,7144),(8421,7145),(8423,7146),(8424,7147),(8425,7148),(8426,7150),(8427,7151),(8428,7152),(8432,7153),(8438,7155),(8441,7156),(8442,7157),(8443,7158),(8444,7159),(8448,7162),(8451,7165),(8452,7166),(8454,7167),(8455,7168),(8456,7169),(8457,7170),(8460,7171),(8461,7172),(8468,7174),(8471,7175),(8472,7176),(8481,7179),(8484,7180),(8485,7181),(8493,7183),(8494,7184),(8499,7186),(8500,7187),(8503,7188),(8504,7189),(8505,7190),(8506,7191),(8507,7192),(8511,7193),(8514,7194),(8515,7195),(8518,7198),(8519,7199),(8520,7200),(8521,7201),(8522,7202),(8523,7203),(8526,7204),(8528,7205),(8529,7206),(8531,7207),(8532,7209),(8533,7210),(8535,7211),(8536,7212),(8537,7213),(8538,7214),(8539,7215),(8541,7216),(8544,7217),(8546,7218),(8548,7221),(8550,7222),(8551,7223),(8552,7224),(8554,7225),(8555,7226),(8556,7227),(8557,7228),(8558,7229),(8560,7230),(8563,7231),(8565,7232),(8566,7233),(8568,7234),(8569,7235),(8570,7236),(8571,7237),(8572,7238),(8573,7239),(8574,7240),(8575,7241),(8576,7243),(8581,7244),(8585,7245),(8586,7246),(8587,7247),(8589,7248),(8591,7249),(8594,7250),(8595,7251),(8600,7252),(8601,7253),(8606,7254),(8614,7255),(8615,7257),(8616,7258),(8617,7259),(8619,7260),(8621,7261),(8622,7262),(8623,7263),(8624,7264),(8626,7265),(8628,7266),(8631,7267),(8632,7268),(8633,7269),(8634,7270),(8636,7271),(8637,7272),(8642,7273),(8650,7274),(8651,7276),(8652,7277),(8653,7278),(8654,7279),(8655,7280),(8656,7281),(8657,7282),(8658,7283),(8659,7286),(8660,7287),(8661,7288),(8662,7289),(8663,7290),(8665,7292),(8666,7294),(8668,7295),(8670,7296),(8673,7297),(8674,7298),(8675,7299),(8676,7300),(8677,7301),(8679,7303),(8680,7305),(8681,7306),(8682,7307),(8683,7308),(8684,7309),(8685,7310),(8686,7311),(8689,7312),(8694,7314),(8695,7315),(8697,7316),(8698,7317),(8699,7318),(8700,7319),(8701,7320),(8703,7321),(8706,7322),(8708,7323),(8711,7324),(8713,7327),(8715,7328),(8716,7329),(8717,7330),(8719,7331),(8720,7332),(8721,7333),(8722,7334),(8723,7335),(8725,7336),(8728,7337),(8730,7338),(8731,7339),(8733,7340),(8734,7341),(8735,7342),(8736,7343),(8737,7344),(8738,7345),(8739,7346),(8740,7347),(8745,7348),(8749,7349),(8750,7350),(8751,7351),(8753,7352),(8755,7353),(8756,7354),(8757,7355),(8758,7356),(8761,7357),(8762,7358),(8763,7359),(8764,7360),(8766,7361),(8767,7362),(8772,7363),(8780,7364),(8781,7366),(8782,7367),(8783,7368),(8784,7369),(8785,7370),(8786,7371),(8787,7372),(8788,7373),(8789,7376),(8790,7377),(8791,7378),(8792,7379),(8793,7380),(8795,7382),(8796,7384),(8799,7385),(8800,7386),(8801,7387),(8802,7388),(8803,7389),(8805,7391),(8806,7393),(8807,7394),(8808,7395),(8809,7396),(8810,7397),(8811,7398),(8812,7399),(8815,7400),(8820,7402),(8821,7403),(8823,7404),(8824,7405),(8825,7406),(8826,7407),(8827,7408),(8829,7409),(8832,7410),(8834,7411),(8837,7412),(8839,7415),(8841,7416),(8842,7417),(8843,7418),(8845,7419),(8846,7420),(8847,7421),(8848,7422),(8849,7423),(8851,7424),(8854,7425),(8856,7426),(8857,7427),(8859,7428),(8860,7429),(8861,7430),(8862,7431),(8863,7432),(8864,7433),(8866,7434),(8869,7435),(8871,7436),(8872,7437),(8873,7439),(8874,7440),(8875,7441),(8878,7442),(8879,7443),(8883,7445),(8884,7446),(8888,7448),(8889,7449),(8892,7450),(8893,7451),(8894,7452),(8897,7453),(8898,7454),(8899,7455),(8902,7456),(8904,7457),(8905,7458),(8910,7459),(8911,7460),(8917,7462),(8918,7463),(8919,7464),(8920,7465),(8921,7466),(8924,7467),(8925,7468),(8928,7469),(8929,7470),(8932,7471),(8933,7472),(8936,7476),(8937,7477),(8938,7478),(8939,7479),(8940,7480),(8941,7481),(8944,7482),(8946,7483),(8947,7484),(8949,7485),(8950,7487),(8951,7488),(8953,7489),(8954,7490),(8955,7491),(8956,7492),(8957,7493),(8959,7494),(8962,7495),(8964,7496),(8966,7499),(8968,7500),(8969,7501),(8970,7502),(8972,7503),(8973,7504),(8974,7505),(8975,7506),(8976,7507),(8978,7508),(8981,7509),(8983,7510),(8984,7511),(8986,7512),(8987,7513),(8988,7514),(8989,7515),(8990,7516),(8991,7517),(8994,7518),(8996,7519),(8997,7520),(8998,7521),(9001,7522),(9002,7523),(9006,7525),(9007,7526),(9011,7528),(9012,7529),(9015,7530),(9016,7531),(9017,7532),(9020,7533),(9021,7534),(9022,7535),(9023,7536),(9024,7537),(9027,7538),(9028,7539),(9029,7540),(9030,7541),(9033,7542),(9034,7543),(9037,7546),(9038,7547),(9039,7548),(9040,7549),(9041,7550),(9042,7551),(9045,7552),(9047,7553),(9048,7554),(9050,7555),(9051,7557),(9052,7558),(9054,7559),(9055,7560),(9056,7561),(9057,7562),(9058,7563),(9060,7564),(9063,7565),(9065,7566),(9067,7569),(9069,7570),(9070,7571),(9071,7572),(9073,7573),(9074,7574),(9075,7575),(9076,7576),(9077,7577),(9079,7578),(9082,7579),(9084,7580),(9085,7581),(9087,7582),(9088,7583),(9089,7584),(9090,7585),(9091,7586),(9092,7587),(9095,7588),(9097,7589),(9098,7590),(9099,7591),(9102,7592),(9103,7593),(9107,7595),(9108,7596),(9112,7598),(9113,7599),(9116,7600),(9117,7601),(9118,7602),(9121,7603),(9122,7604),(9123,7605),(9124,7606),(9125,7607),(9128,7608),(9129,7609),(9130,7610),(9131,7611),(9134,7612),(9135,7613),(9138,7616),(9139,7617),(9140,7618),(9141,7619),(9142,7620),(9143,7621),(9146,7622),(9148,7623),(9149,7624),(9151,7625),(9152,7627),(9153,7628),(9155,7629),(9156,7630),(9157,7631),(9158,7632),(9159,7633),(9161,7634),(9164,7635),(9166,7636),(9168,7639),(9170,7640),(9171,7641),(9172,7642),(9174,7643),(9175,7644),(9176,7645),(9177,7646),(9178,7647),(9180,7648),(9183,7649),(9185,7650),(9186,7651),(9188,7652),(9193,7653),(9194,7654),(9195,7655),(9196,7656),(9197,7657),(9198,7658),(9199,7659),(9200,7660),(9201,7661),(9202,7662),(9203,7663),(9204,7664),(9205,7665),(9206,7666),(9207,7667),(9208,7668),(9209,7669),(9210,7670),(9211,7671),(9214,7672),(9219,7673),(9220,7675),(9221,7676),(9223,7677),(9224,7678),(9225,7679),(9226,7680),(9227,7681),(9229,7682),(9232,7683),(9234,7684),(9236,7687),(9238,7688),(9239,7689),(9240,7690),(9242,7691),(9243,7692),(9244,7693),(9245,7694),(9246,7695),(9248,7696),(9251,7697),(9253,7698),(9254,7699),(9256,7700),(9261,7701),(9262,7702),(9263,7703),(9264,7704),(9265,7705),(9266,7706),(9267,7707),(9268,7708),(9269,7709),(9270,7710),(9271,7711),(9272,7712),(9273,7713),(9274,7714),(9275,7715),(9276,7716),(9277,7717),(9278,7718),(9279,7719),(9282,7720),(9287,7721),(9288,7723),(9289,7724),(9291,7725),(9292,7726),(9293,7727),(9294,7728),(9295,7729),(9297,7730),(9300,7731),(9302,7732),(9304,7735),(9306,7736),(9307,7737),(9308,7738),(9310,7739),(9311,7740),(9312,7741),(9313,7742),(9314,7743),(9316,7744),(9319,7745),(9321,7746),(9322,7747),(9327,7748),(9328,7749),(9329,7750),(9330,7751),(9331,7752),(9332,7753),(9334,7754),(9335,7755),(9336,7756),(9337,7757),(9340,7758),(9341,7759),(9342,7760),(9343,7761),(9344,7762),(9345,7763),(9347,7764),(9348,7765),(9349,7766),(9350,7767),(9353,7768),(9354,7769),(9357,7771),(9358,7772),(9359,7773),(9360,7774),(9362,7775),(9364,7777),(9365,7778),(9368,7779),(9369,7780),(9370,7781),(9371,7782),(9372,7783),(9375,7784),(9376,7785),(9377,7786),(9378,7787),(9380,7788),(9381,7789),(9382,7790),(9383,7791),(9385,7792),(9386,7793),(9387,7794),(9388,7795),(9389,7796),(9390,7797),(9392,7799),(9395,7801),(9396,7802),(9397,7803),(9398,7804),(9399,7806),(9400,7807),(9402,7808),(9403,7809),(9404,7810),(9405,7811),(9406,7812),(9408,7813),(9411,7814),(9413,7815),(9415,7818),(9417,7819),(9418,7820),(9419,7821),(9420,7822),(9421,7823),(9422,7824),(9423,7825),(9424,7826),(9425,7827),(9426,7828),(9427,7829),(9428,7830),(9430,7831),(9433,7832),(9434,7833),(9435,7834),(9437,7835),(9438,7837),(9439,7838),(9440,7839),(9441,7840),(9442,7841),(9443,7842),(9444,7843),(9445,7844),(9447,7845),(9450,7846),(9454,7847),(9458,7848),(9459,7850),(9460,7851),(9462,7852),(9463,7853),(9464,7854),(9465,7855),(9466,7856),(9467,7857),(9470,7858),(9471,7859),(9472,7860),(9473,7862),(9474,7863),(9475,7865),(9476,7866),(9477,7867),(9478,7868),(9479,7869),(9482,7870),(9483,7871),(9484,7872),(9485,7873),(9486,7874),(9487,7875),(9488,7876),(9489,7877),(9490,7878),(9492,7879),(9494,7880),(9495,7882),(9496,7883),(9497,7884),(9498,7885),(9499,7886),(9500,7887),(9501,7888),(9502,7889),(9503,7890),(9504,7891),(9505,7892),(9507,7893),(9510,7894),(9511,7895),(9512,7896),(9514,7897),(9521,7898),(9522,7900),(9523,7901),(9524,7902),(9525,7903),(9526,7904),(9527,7905),(9528,7906),(9529,7907),(9530,7908),(9531,7909),(9532,7910),(9533,7911),(9535,7912),(9538,7913),(9542,7914),(9546,7915),(9547,7917),(9548,7918),(9550,7919),(9551,7920),(9552,7921),(9553,7922),(9554,7923),(9555,7924),(9558,7925),(9559,7926),(9560,7927),(9561,7930),(9562,7931),(9563,7933),(9564,7934),(9565,7935),(9566,7936),(9567,7937),(9568,7938),(9569,7939),(9570,7940),(9572,7941),(9574,7942),(9575,7944),(9576,7945),(9577,7946),(9578,7947),(9579,7948),(9580,7949),(9581,7950),(9583,7951),(9585,7952),(9586,7954),(9587,7956),(9588,7957),(9589,7958),(9590,7959),(9591,7960),(9595,7961),(9596,7962),(9601,7963),(9603,7964),(9604,7965),(9605,7966),(9606,7967),(9607,7968),(9608,7969),(9611,7970),(9612,7971),(9613,7972),(9614,7973),(9616,7974),(9621,7975),(9623,7977),(9624,7978),(9625,7979),(9626,7980),(9627,7981),(9628,7982),(9629,7983),(9631,7984),(9634,7986),(9635,7987),(9636,7988),(9637,7989),(9638,7990),(9639,7991),(9640,7992),(9641,7993),(9643,7994),(9645,7997),(9647,7999),(9648,8001),(9649,8002),(9650,8003),(9651,8004),(9653,8005),(9656,8006),(9657,8007),(9658,8008),(9660,8009),(9667,8010),(9668,8012),(9669,8013),(9670,8014),(9671,8015),(9672,8016),(9673,8017),(9674,8018),(9675,8019),(9676,8020),(9677,8021),(9678,8022),(9679,8023),(9681,8024),(9684,8025),(9688,8026),(9692,8027),(9693,8029),(9694,8030),(9696,8031),(9697,8032),(9698,8033),(9699,8034),(9700,8035),(9701,8036),(9704,8037),(9705,8038),(9706,8039),(9707,8042),(9708,8043),(9709,8045),(9710,8046),(9711,8047),(9712,8048),(9713,8051),(9714,8052),(9715,8053),(9716,8054),(9717,8055),(9718,8056),(9719,8057),(9720,8058),(9721,8059),(9722,8061),(9724,8062),(9725,8063),(9726,8064),(9729,8065),(9730,8066),(9734,8067),(9735,8068),(9736,8069),(9737,8070),(9738,8071),(9739,8072),(9740,8073),(9741,8074),(9742,8075),(9743,8076),(9744,8077),(9745,8078),(9746,8079),(9747,8080),(9749,8082),(9751,8085),(9752,8086),(9755,8087),(9756,8088),(9757,8089),(9758,8090),(9759,8091),(9761,8092),(9763,8093),(9765,8094),(9766,8095),(9778,8096),(9790,8097),(9803,8099),(9804,8100),(9812,8102),(9820,8105),(9821,8106),(9822,8107),(9823,8108),(9824,8109),(9825,8110),(9828,8111),(9829,8112),(9830,8113),(9831,8114),(9832,8115),(9834,8116),(9837,8117),(9838,8118),(9839,8119),(9840,8120),(9841,8121),(9842,8122),(9843,8123),(9847,8124),(9848,8125),(9852,8126),(9856,8127),(9857,8128),(9858,8129),(9862,8130),(9863,8131),(9867,8132),(9871,8133),(9873,8135),(9877,8136),(9878,8137),(9879,8138),(9886,8140),(9887,8141),(9889,8142),(9892,8143),(9893,8144),(9894,8146),(9898,8147),(9899,8149),(9900,8150),(9901,8151),(9902,8152),(9903,8153),(9905,8155),(9906,8157),(9907,8158),(9908,8159),(9909,8160),(9912,8161),(9913,8162),(9921,8163),(9922,8164),(9923,8165),(9927,8167),(9929,8170),(9931,8171),(9936,8172),(9941,8173),(9946,8174),(9954,8175),(9962,8176),(9967,8177),(9972,8178),(9977,8179),(9983,8180),(9987,8181),(9988,8182),(9989,8183),(9990,8184),(9991,8185),(9993,8187),(9994,8191),(9995,8192),(9996,8193),(10000,8194),(10001,8195),(10003,8196),(10004,8197),(10006,8199),(10007,8200),(10008,8201),(10009,8202),(10010,8203),(10011,8205),(10012,8206),(10013,8207),(10015,8208),(10016,8209),(10017,8210),(10018,8211),(10019,8212),(10022,8213),(10028,8214),(10029,8215),(10030,8219),(10031,8220),(10032,8221),(10033,8222),(10034,8223),(10035,8224),(10036,8225),(10037,8226),(10039,8227),(10041,8228),(10042,8230),(10043,8231),(10046,8232),(10047,8234),(10048,8235),(10049,8236),(10050,8237),(10051,8238),(10052,8239),(10053,8240),(10056,8241),(10057,8242),(10058,8243),(10061,8244),(10063,8245),(10064,8246),(10065,8247),(10066,8248),(10067,8249),(10068,8250),(10071,8251),(10072,8252),(10073,8253),(10074,8254),(10076,8255),(10079,8256),(10081,8257),(10084,8259),(10085,8260),(10086,8261),(10087,8262),(10088,8263),(10089,8264),(10090,8265),(10093,8266),(10094,8267),(10096,8269),(10097,8270),(10098,8271),(10099,8272),(10100,8273),(10101,8274),(10102,8275),(10103,8276),(10106,8277),(10108,8280),(10110,8282),(10111,8284),(10112,8285),(10113,8286),(10114,8287),(10116,8288),(10119,8289),(10120,8290),(10121,8291),(10123,8292),(10130,8293),(10131,8295),(10132,8296),(10133,8297),(10134,8298),(10135,8299),(10136,8300),(10137,8301),(10138,8302),(10139,8303),(10140,8304),(10141,8305),(10142,8306),(10144,8307),(10147,8308),(10151,8309),(10155,8310),(10156,8312),(10157,8313),(10159,8314),(10160,8315),(10161,8316),(10162,8317),(10163,8318),(10164,8319),(10167,8320),(10168,8321),(10169,8322),(10170,8327),(10171,8329),(10173,8332),(10175,8333),(10176,8334),(10178,8335),(10179,8336),(10180,8337),(10181,8338),(10182,8339),(10183,8340),(10184,8341),(10185,8342),(10186,8343),(10187,8344),(10188,8345),(10191,8346),(10192,8348),(10193,8349),(10194,8350),(10195,8351),(10196,8352),(10199,8353),(10200,8354),(10201,8356),(10202,8357),(10203,8358),(10204,8359),(10205,8360),(10206,8361),(10208,8362),(10209,8363),(10211,8367),(10213,8368),(10214,8369),(10215,8370),(10216,8371),(10217,8372),(10218,8373),(10219,8374),(10220,8375),(10221,8376),(10222,8377),(10223,8378),(10224,8379),(10226,8380),(10229,8381),(10230,8382),(10231,8383),(10232,8384),(10233,8386),(10234,8387),(10235,8389),(10236,8390),(10237,8391),(10238,8392),(10239,8393),(10242,8394),(10243,8395),(10244,8396),(10245,8397),(10246,8398),(10247,8399),(10248,8400),(10249,8401),(10251,8402),(10253,8403),(10254,8405),(10255,8406),(10256,8407),(10257,8408),(10258,8409),(10259,8410),(10260,8411),(10261,8412),(10262,8413),(10263,8414),(10265,8415),(10268,8416),(10269,8417),(10270,8418),(10271,8419),(10272,8420),(10276,8421),(10277,8422),(10278,8423),(10282,8424),(10283,8425),(10284,8426),(10285,8429),(10286,8430),(10287,8432),(10288,8433),(10289,8434),(10290,8435),(10291,8438),(10292,8439),(10293,8440),(10296,8442),(10297,8443),(10299,8445),(10300,8446),(10301,8447),(10302,8448),(10303,8449),(10305,8450),(10307,8451),(10308,8453),(10309,8454),(10310,8455),(10311,8456),(10312,8457),(10313,8458),(10314,8459),(10315,8460),(10316,8461),(10317,8462),(10318,8463),(10319,8464),(10320,8465),(10323,8466),(10326,8467),(10327,8469),(10328,8470),(10330,8471),(10331,8472),(10332,8473),(10333,8475),(10336,8476),(10337,8479),(10338,8480),(10340,8481),(10341,8487),(10342,8488),(10343,8489),(10344,8490),(10345,8491),(10346,8492),(10347,8493),(10348,8494),(10349,8495),(10350,8496),(10351,8497),(10352,8498),(10353,8499),(10354,8500),(10355,8501),(10359,8502),(10361,8503),(10362,8504),(10363,8505),(10366,8506),(10370,8507),(10371,8508),(10372,8509),(10377,8510),(10381,8511),(10382,8512),(10383,8513),(10388,8514),(10392,8515),(10393,8516),(10397,8517),(10402,8518),(10406,8519),(10409,8520),(10411,8522),(10416,8523),(10420,8525),(10421,8526),(10422,8528),(10423,8529),(10424,8530),(10425,8531),(10429,8532),(10430,8533),(10431,8534),(10432,8535),(10433,8536),(10436,8537),(10437,8538),(10438,8539),(10439,8540),(10440,8541),(10442,8542),(10443,8543),(10446,8544),(10447,8545),(10449,8546),(10450,8547),(10453,8548),(10454,8549),(10455,8550),(10458,8551),(10459,8552),(10462,8553),(10464,8555),(10467,8556),(10468,8558),(10469,8563),(10470,8564),(10471,8565),(10472,8566),(10473,8567),(10474,8568),(10475,8569),(10476,8570),(10477,8571),(10478,8573),(10480,8574),(10483,8575),(10484,8576),(10488,8577),(10489,8578),(10490,8579),(10491,8580),(10492,8581),(10493,8582),(10494,8583),(10495,8584),(10496,8585),(10497,8586),(10498,8587),(10499,8588),(10503,8589),(10505,8590),(10506,8591),(10509,8592),(10512,8594),(10513,8595),(10519,8596),(10520,8597),(10521,8598),(10522,8599),(10524,8600),(10526,8601),(10528,8602),(10529,8603),(10541,8604),(10553,8605),(10566,8607),(10567,8608),(10575,8610),(10583,8613),(10584,8614),(10585,8615),(10586,8616),(10587,8617),(10590,8618),(10591,8619),(10592,8620),(10594,8621),(10596,8622),(10601,8623),(10603,8625),(10605,8626),(10610,8627),(10615,8628),(10620,8629),(10628,8630),(10636,8631),(10641,8632),(10646,8633),(10651,8634),(10657,8635),(10661,8636),(10662,8637),(10663,8638),(10667,8639),(10672,8640),(10673,8641),(10679,8642),(10683,8643),(10686,8644),(10690,8645),(10691,8646),(10695,8647),(10701,8648),(10702,8649),(10704,8651),(10705,8655),(10706,8656),(10707,8658),(10708,8659),(10709,8660),(10710,8661),(10711,8662),(10712,8663),(10713,8664),(10714,8665),(10715,8666),(10716,8667),(10717,8668),(10718,8669),(10719,8670),(10720,8671),(10721,8672),(10723,8674),(10725,8678),(10726,8679),(10728,8682),(10729,8683),(10730,8684),(10731,8685),(10732,8686),(10733,8687),(10735,8688),(10737,8689),(10739,8690),(10740,8691),(10752,8692),(10764,8693),(10777,8695),(10778,8696),(10786,8698),(10794,8701),(10795,8702),(10796,8703),(10797,8705),(10798,8706),(10802,8707),(10814,8708),(10830,8709),(10843,8710),(10845,8712),(10846,8713),(10850,8714),(10862,8715),(10878,8716),(10891,8717),(10893,8719),(10894,8720),(10906,8721),(10922,8722),(10935,8723),(10937,8725),(10938,8726),(10946,8727),(10947,8728),(10951,8729),(10956,8730),(10957,8731),(10960,8733),(10962,8736),(10963,8737),(10971,8738),(10975,8739),(10977,8741),(10978,8742),(10986,8743),(10998,8744),(11010,8745),(11027,8746),(11029,8748),(11030,8749),(11038,8750),(11050,8751),(11067,8752),(11069,8754),(11070,8755),(11087,8756),(11089,8758),(11090,8759),(11102,8760),(11119,8761),(11122,8764),(11134,8765),(11151,8766),(11153,8768),(11154,8772),(11155,8773),(11156,8774),(11157,8775),(11158,8776),(11159,8777),(11160,8778),(11162,8779),(11164,8780),(11165,8782),(11166,8783),(11169,8784),(11170,8786),(11171,8787),(11172,8788),(11173,8789),(11174,8790),(11175,8791),(11176,8792),(11177,8793),(11178,8794),(11181,8796),(11182,8797),(11183,8798),(11185,8800),(11186,8801),(11187,8802),(11189,8803),(11190,8804),(11191,8805),(11192,8806),(11193,8807),(11194,8808),(11197,8809),(11198,8810),(11199,8811),(11200,8812),(11201,8813),(11203,8814),(11207,8815),(11209,8816),(11212,8818),(11213,8819),(11214,8820),(11215,8821),(11216,8822),(11217,8823),(11218,8824),(11221,8825),(11222,8826),(11224,8828),(11225,8829),(11226,8830),(11227,8831),(11228,8832),(11232,8833),(11234,8836),(11236,8838),(11237,8840),(11238,8841),(11239,8842),(11241,8843),(11244,8844),(11245,8845),(11246,8846),(11247,8847),(11248,8848),(11249,8853),(11250,8856),(11251,8857),(11252,8858),(11254,8861),(11256,8862),(11257,8863),(11258,8864),(11259,8865),(11260,8866),(11261,8867),(11262,8868),(11263,8869),(11264,8870),(11266,8872),(11267,8873),(11268,8875),(11269,8876),(11270,8877),(11271,8878),(11272,8879),(11273,8880),(11274,8882),(11275,8884),(11276,8885),(11277,8886),(11278,8887),(11279,8888),(11281,8890),(11283,8898),(11284,8899),(11285,8900),(11286,8901),(11287,8902),(11288,8903),(11289,8905),(11291,8906),(11292,8907),(11293,8908),(11295,8911),(11296,8912),(11299,8913),(11302,8914),(11305,8915),(11308,8916),(11310,8919),(11311,8920),(11312,8921),(11313,8922),(11315,8923),(11316,8924),(11318,8925),(11320,8927),(11322,8930),(11323,8931),(11324,8932),(11325,8933),(11327,8934),(11328,8935),(11329,8937),(11331,8940),(11332,8941),(11333,8942),(11334,8943),(11336,8944),(11337,8945),(11338,8947),(11340,8950),(11341,8951),(11342,8952),(11343,8953),(11345,8954),(11346,8955),(11348,8956),(11351,8957),(11352,8959),(11354,8963),(11355,8964),(11356,8965),(11357,8966),(11360,8967),(11361,8968),(11362,8969),(11363,8970),(11364,8971),(11365,8972),(11366,8973),(11367,8974),(11369,8976),(11370,8977),(11371,8978),(11372,8979),(11375,8980),(11376,8981),(11377,8983),(11378,8985),(11379,8986),(11380,8987),(11381,8988),(11382,8989),(11383,8990),(11385,8991),(11388,8992),(11389,8993),(11390,8995),(11393,8996),(11395,8998),(11396,8999),(11399,9000),(11400,9001),(11401,9003),(11406,9004),(11407,9006),(11408,9007),(11409,9008),(11412,9012),(11415,9013),(11416,9014),(11417,9015),(11418,9016),(11419,9017),(11420,9018),(11421,9019),(11426,9020),(11427,9021),(11428,9022),(11429,9023),(11435,9024),(11437,9025),(11438,9026),(11439,9027),(11441,9029),(11443,9030),(11444,9031),(11445,9033),(11446,9034),(11447,9035),(11448,9036),(11449,9037),(11450,9038),(11452,9039),(11453,9040),(11455,9042),(11457,9043),(11458,9044),(11459,9045),(11460,9046),(11461,9048),(11464,9049),(11465,9051),(11469,9054),(11470,9055),(11471,9056),(11472,9057),(11473,9058),(11475,9059),(11477,9060),(11479,9064),(11483,9065),(11484,9066),(11485,9067),(11486,9068),(11487,9069),(11488,9070),(11489,9071),(11490,9072),(11491,9073),(11492,9074),(11493,9075),(11498,9076),(11499,9077),(11500,9078),(11501,9079),(11507,9080),(11509,9081),(11510,9082),(11511,9083),(11513,9085),(11515,9086),(11516,9087),(11517,9089),(11518,9090),(11519,9091),(11520,9092),(11521,9093),(11524,9094),(11525,9096),(11526,9097),(11527,9098),(11528,9099),(11529,9100),(11530,9101),(11531,9102),(11535,9103),(11536,9104),(11537,9105),(11539,9107),(11540,9108),(11541,9109),(11542,9110),(11543,9111),(11544,9112),(11545,9113),(11546,9114),(11547,9115),(11548,9116),(11549,9117),(11550,9118),(11552,9119),(11553,9120),(11554,9121),(11556,9122),(11557,9123),(11558,9124),(11559,9125),(11560,9127),(11561,9128),(11562,9129),(11564,9131),(11565,9132),(11566,9133),(11567,9134),(11568,9135),(11569,9136),(11570,9137),(11571,9138),(11572,9139),(11573,9140),(11574,9141),(11575,9142),(11576,9143),(11577,9144),(11578,9145),(11579,9146),(11580,9147),(11581,9148),(11582,9149),(11583,9150),(11584,9151),(11585,9152),(11586,9153),(11587,9154),(11589,9155),(11591,9156),(11594,9157),(11595,9158),(11596,9159),(11600,9160),(11603,9161),(11604,9162),(11605,9163),(11607,9164),(11609,9165),(11610,9167),(11611,9168),(11612,9169),(11613,9170),(11614,9171),(11615,9172),(11616,9173),(11618,9174),(11621,9175),(11622,9176),(11624,9177),(11625,9178),(11626,9179),(11628,9181),(11629,9183),(11630,9185),(11633,9186),(11634,9187),(11635,9188),(11636,9189),(11640,9190),(11643,9191),(11646,9193),(11648,9197),(11650,9198),(11654,9201),(11655,9202),(11656,9203),(11657,9204),(11658,9205),(11659,9206),(11660,9207),(11661,9208),(11663,9209),(11666,9210),(11667,9211),(11668,9212),(11669,9213),(11670,9214),(11671,9215),(11674,9216),(11675,9219),(11676,9220),(11677,9221),(11678,9222),(11679,9223),(11680,9224),(11681,9226),(11682,9227),(11684,9229),(11685,9232),(11686,9233),(11687,9234),(11691,9235),(11692,9236),(11695,9237),(11696,9238),(11697,9239),(11698,9240),(11702,9242),(11704,9243),(11707,9244),(11708,9247),(11709,9248),(11712,9249),(11713,9251),(11714,9252),(11715,9253),(11716,9254),(11717,9255),(11718,9256),(11719,9257),(11720,9258),(11721,9259),(11723,9260),(11725,9261),(11727,9262),(11730,9263),(11731,9264),(11732,9265),(11733,9266),(11734,9267),(11739,9268),(11742,9269),(11743,9270),(11744,9271),(11746,9272),(11749,9273),(11750,9275),(11751,9276),(11752,9277),(11753,9278),(11754,9279),(11755,9280),(11756,9281),(11758,9282),(11761,9283),(11762,9284),(11764,9285),(11765,9286),(11766,9287),(11768,9289),(11769,9291),(11770,9293),(11772,9294),(11775,9295),(11776,9296),(11777,9297),(11778,9298),(11779,9299),(11780,9300),(11785,9301),(11788,9302),(11792,9304),(11794,9308),(11796,9309),(11798,9310),(11801,9311),(11802,9312),(11803,9314),(11804,9315),(11805,9316),(11806,9317),(11807,9318),(11809,9319),(11812,9320),(11813,9321),(11814,9322),(11818,9323),(11819,9324),(11822,9325),(11824,9326),(11827,9327),(11828,9328),(11830,9330),(11831,9331),(11835,9332),(11838,9333),(11839,9334),(11840,9336),(11841,9337),(11842,9338),(11843,9339),(11844,9340),(11846,9341),(11849,9342),(11850,9343),(11851,9344),(11852,9345),(11853,9346),(11854,9347),(11855,9348),(11856,9349),(11857,9350),(11860,9351),(11861,9352),(11865,9354),(11867,9358),(11868,9359),(11869,9360),(11870,9361),(11872,9364),(11875,9365),(11878,9366),(11879,9367),(11880,9369),(11881,9370),(11884,9371),(11885,9373),(11887,9374),(11891,9377),(11893,9378),(11894,9379),(11895,9380),(11896,9381),(11897,9382),(11898,9383),(11899,9384),(11902,9385),(11903,9386),(11906,9387),(11909,9388),(11910,9389),(11912,9391),(11913,9392),(11914,9393),(11915,9394),(11916,9396),(11917,9397),(11918,9398),(11919,9399),(11921,9402),(11922,9403),(11924,9404),(11926,9405),(11927,9406),(11928,9407),(11929,9408),(11930,9409),(11932,9410),(11934,9411),(11936,9412),(11937,9414),(11939,9417),(11940,9418),(11941,9419),(11942,9420),(11943,9421),(11944,9422),(11946,9423),(11948,9424),(11949,9426),(11950,9428),(11952,9429),(11953,9430),(11954,9431),(11955,9432),(11956,9433),(11958,9434),(11960,9435),(11962,9436),(11964,9437),(11965,9439),(11967,9442),(11968,9443),(11969,9444),(11970,9445),(11971,9446),(11972,9447),(11973,9448),(11974,9449),(11975,9450),(11976,9451),(11978,9452),(11979,9453),(11980,9454),(11981,9456),(11982,9457),(11983,9458),(11984,9460),(11985,9461),(11986,9462),(11987,9463),(11989,9464),(11990,9465),(11991,9466),(11993,9469),(11994,9470),(11995,9471),(11996,9473),(11997,9474),(11998,9476),(12000,9479),(12001,9480),(12002,9481),(12003,9482),(12004,9483),(12005,9484),(12006,9485),(12007,9486),(12013,9487),(12019,9488),(12023,9489),(12024,9490),(12025,9491),(12026,9492),(12027,9493),(12028,9495),(12029,9496),(12030,9497),(12031,9499),(12032,9500),(12033,9501),(12034,9502),(12035,9503),(12036,9505),(12037,9506),(12038,9507),(12039,9508),(12040,9509),(12041,9510),(12042,9511),(12045,9512),(12048,9513),(12049,9515),(12051,9517),(12052,9519),(12055,9521),(12056,9523),(12058,9526),(12059,9527),(12061,9528),(12062,9529),(12063,9530),(12064,9531),(12066,9532),(12068,9533),(12070,9537),(12071,9538),(12072,9539),(12073,9540),(12074,9541),(12075,9542),(12077,9543),(12079,9544),(12080,9546),(12081,9548),(12084,9549),(12085,9550),(12088,9551),(12091,9552),(12092,9554),(12093,9555),(12096,9556),(12097,9558),(12098,9559),(12100,9560),(12103,9561),(12105,9562),(12106,9564),(12108,9565),(12111,9568),(12113,9569),(12114,9570),(12115,9571),(12116,9572),(12117,9573),(12118,9574),(12121,9576),(12122,9577),(12123,9578),(12124,9579),(12125,9580),(12127,9581),(12129,9586),(12131,9587),(12132,9588),(12133,9589),(12136,9590),(12139,9591),(12140,9593),(12141,9594),(12142,9595),(12143,9596),(12144,9597),(12145,9598),(12146,9599),(12147,9600),(12148,9601),(12149,9602),(12150,9603),(12152,9604),(12153,9605),(12154,9606),(12155,9607),(12156,9608),(12157,9609),(12158,9610),(12159,9611),(12160,9612),(12161,9613),(12162,9614),(12163,9615),(12164,9616),(12165,9617),(12166,9618),(12167,9619),(12168,9620),(12169,9621),(12170,9622),(12172,9623),(12173,9624),(12174,9625),(12175,9626),(12177,9628),(12178,9629),(12180,9630),(12181,9631),(12182,9632),(12183,9633),(12184,9636),(12185,9639),(12186,9640),(12187,9641),(12188,9642),(12189,9643),(12190,9644),(12191,9645),(12192,9646),(12193,9647),(12194,9648),(12195,9649),(12197,9650),(12198,9651),(12199,9652),(12201,9653),(12202,9654),(12203,9655),(12204,9656),(12205,9657),(12206,9658),(12207,9659),(12208,9660),(12209,9661),(12210,9664),(12211,9665),(12212,9666),(12213,9667),(12214,9668),(12215,9669),(12216,9672),(12217,9673),(12218,9674),(12219,9675),(12220,9676),(12223,9677),(12224,9678),(12225,9679),(12226,9680),(12227,9681),(12230,9683),(12232,9685),(12234,9686),(12235,9687),(12239,9688),(12242,9689),(12243,9690),(12246,9691),(12251,9692),(12252,9694),(12256,9695),(12260,9696),(12264,9697),(12267,9698),(12268,9699),(12271,9700),(12276,9701),(12277,9703),(12281,9704),(12282,9705),(12283,9706),(12284,9707),(12288,9708),(12289,9709),(12290,9710),(12292,9711),(12293,9712),(12294,9713),(12298,9714),(12299,9715),(12300,9716),(12304,9717),(12308,9718),(12313,9719),(12315,9720),(12316,9722),(12320,9723),(12321,9724),(12322,9725),(12324,9726),(12326,9727),(12327,9728),(12329,9729),(12331,9732),(12332,9733),(12334,9734),(12335,9735),(12336,9736),(12337,9737),(12338,9738),(12339,9739),(12340,9740),(12343,9741),(12345,9743),(12348,9744),(12349,9745),(12350,9746),(12353,9747),(12354,9749),(12356,9750),(12357,9751),(12359,9752),(12360,9753),(12361,9754),(12362,9755),(12363,9756),(12364,9757),(12365,9758),(12366,9759),(12367,9760),(12368,9761),(12369,9762),(12370,9764),(12371,9766),(12372,9767),(12373,9768),(12374,9769),(12375,9770),(12376,9771),(12378,9773),(12379,9776),(12380,9777),(12381,9778),(12382,9779),(12383,9780),(12384,9781),(12385,9782),(12386,9783),(12387,9785),(12388,9788),(12389,9789),(12390,9790),(12392,9792),(12393,9793),(12394,9794),(12395,9795),(12398,9796),(12399,9798),(12400,9801),(12401,9802),(12402,9803),(12403,9804),(12404,9805),(12405,9806),(12407,9807),(12409,9808),(12410,9810),(12411,9812),(12412,9813),(12413,9814),(12414,9815),(12415,9816),(12416,9817),(12420,9818),(12421,9819),(12423,9820),(12424,9821),(12425,9822),(12429,9823),(12430,9824),(12431,9825),(12435,9826),(12436,9827),(12437,9828),(12439,9829),(12440,9831),(12441,9832),(12442,9833),(12443,9834),(12444,9835),(12445,9836),(12446,9837),(12447,9838),(12448,9839),(12449,9840),(12450,9841),(12451,9842),(12452,9843),(12455,9844),(12457,9846),(12458,9847),(12460,9848),(12461,9849),(12462,9850),(12463,9851),(12464,9852),(12465,9853),(12466,9854),(12467,9855),(12468,9856),(12469,9857),(12470,9858),(12471,9859),(12472,9860),(12473,9861),(12476,9862),(12479,9864),(12481,9866),(12482,9867),(12484,9868),(12485,9869),(12486,9870),(12487,9871),(12488,9872),(12489,9873),(12490,9874),(12491,9876),(12492,9877),(12493,9878),(12494,9879),(12495,9880),(12496,9881),(12497,9882),(12499,9884),(12500,9885),(12501,9886),(12502,9887),(12503,9888),(12504,9889),(12507,9890),(12510,9892),(12512,9894),(12513,9895),(12515,9896),(12516,9897),(12517,9898),(12518,9899),(12519,9900),(12520,9901),(12521,9902),(12522,9903),(12523,9905),(12524,9906),(12525,9907),(12526,9908),(12527,9911),(12528,9912),(12529,9913),(12530,9914),(12531,9915),(12532,9916),(12533,9917),(12536,9919),(12537,9920),(12539,9921),(12542,9922),(12543,9923),(12544,9924),(12545,9925),(12546,9926),(12547,9928),(12550,9929),(12551,9930),(12554,9931),(12555,9932),(12558,9934),(12559,9935),(12564,9936),(12569,9938),(12571,9941),(12572,9942),(12573,9943),(12574,9945),(12575,9947),(12576,9948),(12577,9951),(12578,9952),(12579,9953),(12580,9954),(12581,9955),(12582,9956),(12583,9957),(12584,9958),(12585,9959),(12586,9960),(12587,9961),(12588,9962),(12589,9963),(12590,9964),(12591,9965),(12592,9966),(12593,9967),(12597,9968),(12598,9969),(12601,9970),(12602,9971),(12604,9972),(12605,9973),(12606,9974),(12607,9975),(12611,9976),(12612,9977),(12614,9978),(12615,9979),(12616,9980),(12617,9981),(12618,9982),(12619,9983),(12620,9984),(12621,9985),(12622,9986),(12623,9987),(12624,9990),(12625,9991),(12626,9992),(12627,9993),(12628,9996),(12629,9997),(12630,9998),(12631,9999),(12632,10000),(12633,10001),(12634,10002),(12635,10003),(12636,10004),(12637,10005),(12638,10006),(12639,10007),(12642,10008),(12644,10009),(12645,10010),(12646,10011),(12647,10012),(12648,10015),(12649,10016),(12650,10017),(12651,10018),(12652,10019),(12653,10020),(12654,10021),(12655,10022),(12656,10023),(12657,10024),(12658,10025),(12659,10026),(12662,10027),(12663,10028),(12664,10030),(12665,10031),(12666,10032),(12667,10033),(12668,10035),(12669,10036),(12670,10037),(12671,10038),(12672,10040),(12673,10041),(12674,10042),(12675,10043),(12676,10044),(12677,10045),(12678,10046),(12679,10047),(12680,10048),(12683,10049),(12685,10050),(12686,10052),(12687,10053),(12688,10055),(12689,10057),(12690,10058),(12691,10059),(12692,10060),(12693,10061),(12694,10062),(12697,10063),(12698,10064),(12699,10065),(12700,10066),(12701,10068),(12702,10070),(12703,10071),(12704,10073),(12708,10074),(12713,10075),(12715,10076),(12716,10078),(12717,10080),(12718,10081),(12719,10082),(12720,10083),(12721,10084),(12722,10085),(12726,10086),(12727,10087),(12728,10088),(12729,10091),(12730,10092),(12733,10093),(12736,10094),(12739,10096),(12740,10099),(12741,10100),(12742,10101),(12746,10102),(12747,10103),(12748,10104),(12752,10106),(12753,10107),(12755,10108),(12756,10109),(12757,10110),(12758,10111),(12759,10112),(12760,10113),(12761,10114),(12762,10115),(12763,10116),(12764,10117),(12765,10118),(12766,10119),(12767,10120),(12768,10121),(12771,10122),(12773,10124),(12774,10125),(12775,10126),(12776,10129),(12777,10130),(12778,10131),(12779,10133),(12780,10134),(12781,10135),(12782,10136),(12783,10137),(12784,10138),(12789,10139),(12791,10140),(12792,10142),(12793,10143),(12795,10145),(12796,10146),(12800,10147),(12802,10148),(12803,10149),(12804,10150),(12805,10151),(12806,10152),(12807,10153),(12808,10154),(12813,10155),(12816,10156),(12817,10158),(12819,10160),(12820,10161),(12821,10162),(12822,10163),(12823,10164),(12824,10165),(12825,10166),(12830,10167),(12831,10168),(12833,10169),(12834,10170),(12835,10172),(12836,10174),(12838,10178),(12839,10179),(12843,10180),(12845,10181),(12846,10182),(12850,10184),(12851,10185),(12852,10186),(12853,10187),(12855,10188),(12856,10189),(12857,10191),(12858,10194),(12859,10195),(12860,10196),(12861,10197),(12862,10198),(12866,10199),(12867,10200),(12870,10201),(12871,10202),(12874,10203),(12877,10204),(12878,10206),(12879,10207),(12880,10209),(12881,10210),(12883,10211),(12884,10212),(12885,10213),(12886,10214),(12889,10215),(12890,10216),(12894,10218),(12895,10220),(12896,10223),(12897,10224),(12898,10225),(12899,10226),(12900,10227),(12901,10228),(12902,10229),(12903,10230),(12904,10233),(12905,10234),(12906,10235),(12907,10236),(12908,10237),(12909,10238),(12911,10239),(12912,10242),(12913,10243),(12914,10244),(12915,10245),(12916,10246),(12917,10247),(12918,10248),(12923,10250),(12925,10252),(12926,10255),(12927,10256),(12929,10260),(12930,10261),(12931,10262),(12932,10263),(12933,10264),(12934,10265),(12935,10266),(12936,10267),(12938,10268),(12939,10270),(12940,10271),(12941,10272),(12942,10273),(12943,10274),(12945,10276),(12946,10278),(12947,10280),(12948,10282),(12949,10283),(12950,10284),(12951,10285),(12952,10286),(12953,10287),(12954,10288),(12955,10289),(12957,10290),(12958,10292),(12959,10293),(12960,10294),(12961,10295),(12962,10296),(12964,10298),(12965,10300),(12966,10303),(12967,10306),(12970,10309),(12974,10310),(12975,10311),(12978,10312),(12979,10313),(12980,10314),(12981,10316),(12982,10317),(12983,10318),(12984,10319),(12985,10320),(12987,10321),(12989,10322),(12991,10323),(12992,10325),(12993,10326),(12994,10327),(12995,10328),(12996,10329),(12997,10330),(12998,10331),(12999,10333),(13000,10334),(13002,10336),(13003,10337),(13004,10338),(13005,10339),(13006,10340),(13007,10342),(13008,10343),(13009,10344),(13010,10345),(13015,10346),(13016,10347),(13017,10348),(13018,10349),(13024,10350),(13026,10351),(13027,10352),(13028,10353),(13030,10355),(13032,10356),(13033,10357),(13034,10360),(13035,10361),(13036,10362),(13037,10363),(13038,10364),(13039,10365),(13040,10366),(13041,10367),(13042,10368),(13043,10369),(13044,10370),(13045,10371),(13046,10372),(13047,10373),(13048,10374),(13049,10375),(13050,10376),(13051,10377),(13052,10378),(13053,10380),(13058,10381),(13059,10382),(13060,10383),(13061,10384),(13067,10385),(13070,10386),(13071,10387),(13072,10388),(13073,10389),(13074,10391),(13075,10392),(13076,10393),(13077,10394),(13078,10395),(13079,10396),(13081,10397),(13082,10398),(13084,10400),(13086,10401),(13087,10402),(13088,10403),(13089,10404),(13090,10405),(13091,10406),(13092,10407),(13093,10408),(13094,10409),(13095,10411),(13096,10412),(13097,10413),(13098,10414),(13099,10415),(13100,10417),(13101,10418),(13102,10419),(13103,10420),(13104,10421),(13105,10422),(13106,10424),(13109,10425),(13110,10428),(13111,10431),(13112,10432),(13113,10433),(13114,10434),(13115,10435),(13116,10436),(13117,10437),(13118,10438),(13119,10439),(13124,10440),(13125,10441),(13126,10442),(13127,10443),(13133,10444),(13135,10445),(13136,10446),(13137,10447),(13139,10449),(13141,10450),(13142,10451),(13143,10453),(13144,10454),(13145,10455),(13146,10456),(13147,10457),(13148,10458),(13150,10459),(13151,10460),(13153,10462),(13155,10463),(13156,10464),(13157,10465),(13158,10466),(13159,10467),(13160,10468),(13161,10469),(13162,10470),(13163,10472),(13164,10473),(13165,10474),(13166,10475),(13167,10476),(13168,10477),(13169,10478),(13170,10479),(13171,10480),(13172,10482),(13173,10484),(13176,10485),(13177,10487),(13178,10491),(13179,10492),(13180,10493),(13181,10494),(13182,10495),(13183,10496),(13184,10497),(13185,10498),(13186,10499),(13187,10500),(13188,10501),(13189,10502),(13190,10503),(13191,10504),(13194,10505),(13196,10507),(13197,10509),(13198,10510),(13199,10511),(13200,10512),(13201,10513),(13202,10514),(13204,10515),(13205,10516),(13206,10517),(13211,10518),(13213,10519),(13214,10520),(13215,10521),(13216,10522),(13217,10523),(13218,10524),(13219,10525),(13220,10526),(13221,10527),(13224,10528),(13227,10529),(13232,10531),(13234,10534),(13237,10535),(13238,10536),(13239,10537),(13242,10538),(13243,10539),(13244,10540),(13246,10541),(13247,10543),(13249,10544),(13250,10545),(13251,10546),(13252,10547),(13253,10548),(13254,10549),(13255,10550),(13256,10551),(13257,10552),(13258,10553),(13259,10554),(13260,10555),(13261,10556),(13262,10557),(13263,10558),(13264,10559),(13265,10561),(13266,10562),(13269,10563),(13273,10564),(13275,10565),(13278,10566),(13279,10567),(13280,10568),(13281,10569),(13282,10570),(13283,10571),(13284,10572),(13288,10573),(13289,10574),(13297,10576),(13299,10580),(13302,10581),(13303,10583),(13304,10584),(13305,10587),(13306,10588),(13307,10589),(13308,10590),(13309,10591),(13311,10592),(13313,10593),(13314,10594),(13315,10595),(13316,10596),(13317,10597),(13318,10598),(13319,10599),(13322,10600),(13325,10601),(13326,10602),(13327,10603),(13328,10604),(13331,10605),(13334,10607),(13335,10608),(13336,10609),(13337,10610),(13340,10611),(13341,10613),(13342,10615),(13343,10616),(13344,10617),(13346,10618),(13347,10620),(13348,10621),(13349,10622),(13350,10624),(13351,10625),(13352,10626),(13353,10627),(13358,10628),(13359,10629),(13360,10630),(13362,10631),(13363,10633),(13364,10634),(13365,10635),(13366,10636),(13367,10637),(13368,10638),(13369,10639),(13370,10640),(13371,10641),(13372,10642),(13373,10643),(13374,10644),(13375,10646),(13376,10647),(13377,10648),(13378,10649),(13379,10650),(13380,10651),(13381,10652),(13382,10653),(13383,10655),(13384,10656),(13385,10657),(13386,10658),(13387,10659),(13388,10660),(13389,10661),(13390,10662),(13391,10663),(13392,10664),(13393,10666),(13394,10667),(13395,10668),(13396,10669),(13397,10670),(13398,10671),(13399,10672),(13400,10674),(13401,10675),(13402,10676),(13403,10677),(13404,10678),(13405,10681),(13406,10682),(13407,10683),(13408,10684),(13410,10686),(13414,10688),(13415,10689),(13416,10690),(13417,10691),(13418,10692),(13419,10693),(13420,10694),(13421,10695),(13423,10696),(13424,10697),(13425,10698),(13426,10699),(13427,10700),(13428,10701),(13429,10703),(13431,10704),(13432,10705),(13433,10706),(13434,10707),(13435,10708),(13436,10709),(13439,10710),(13442,10711),(13443,10712),(13444,10713),(13447,10714),(13450,10715),(13451,10717),(13452,10718),(13453,10719),(13454,10720),(13455,10721),(13456,10722),(13457,10723),(13458,10724),(13459,10725),(13460,10726),(13461,10727),(13462,10728),(13463,10729),(13464,10730),(13465,10731),(13466,10732),(13467,10733),(13468,10734),(13469,10735),(13470,10736),(13471,10737),(13472,10738),(13473,10739),(13474,10740),(13476,10742),(13477,10743),(13478,10744),(13479,10745),(13480,10746),(13481,10747),(13482,10748),(13483,10749),(13484,10751),(13485,10753),(13486,10755),(13487,10756),(13488,10757),(13489,10758),(13490,10759),(13491,10760),(13492,10761),(13493,10762),(13497,10763),(13498,10764),(13499,10765),(13503,10766),(13505,10768),(13506,10771),(13507,10772),(13508,10773),(13509,10774),(13510,10775),(13511,10776),(13515,10777),(13516,10778),(13517,10779),(13518,10780),(13519,10781),(13520,10782),(13521,10784),(13522,10785),(13523,10786),(13526,10787),(13529,10789),(13530,10790),(13531,10791),(13532,10792),(13534,10793),(13535,10794),(13538,10795),(13539,10796),(13540,10797),(13541,10798),(13542,10799),(13544,10800),(13545,10801),(13548,10802),(13549,10804),(13550,10805),(13551,10806),(13552,10807),(13553,10808),(13556,10809),(13557,10810),(13558,10812),(13560,10813),(13562,10816),(13563,10817),(13564,10818),(13565,10819),(13566,10820),(13567,10821),(13568,10822),(13573,10823),(13574,10824),(13575,10825),(13581,10826),(13583,10827),(13584,10828),(13585,10829),(13587,10831),(13589,10832),(13590,10833),(13591,10836),(13592,10837),(13593,10838),(13594,10839),(13595,10840),(13596,10841),(13597,10842),(13598,10843),(13601,10844),(13604,10845),(13609,10847),(13610,10849),(13613,10850),(13614,10852),(13615,10853),(13616,10854),(13617,10855),(13618,10856),(13619,10857),(13620,10858),(13624,10859),(13625,10860),(13626,10861),(13628,10863),(13629,10864),(13630,10865),(13631,10866),(13632,10867),(13633,10868),(13634,10869),(13635,10870),(13636,10871),(13637,10872),(13638,10873),(13639,10874),(13641,10875),(13642,10876),(13643,10877),(13645,10878),(13646,10879),(13647,10880),(13648,10881),(13649,10883),(13650,10884),(13651,10885),(13653,10887),(13654,10888),(13655,10889),(13658,10890),(13662,10891),(13664,10892),(13665,10893),(13666,10894),(13667,10895),(13668,10896),(13669,10897),(13670,10898),(13671,10899),(13672,10900),(13673,10901),(13674,10902),(13676,10903),(13679,10904),(13680,10905),(13682,10906),(13683,10907),(13685,10909),(13686,10912),(13687,10913),(13688,10914),(13689,10915),(13691,10916),(13693,10918),(13694,10919),(13695,10920),(13696,10921),(13699,10922),(13700,10925),(13702,10926),(13703,10927),(13704,10928),(13705,10929),(13706,10930),(13707,10931),(13708,10932),(13709,10933),(13710,10934),(13713,10935),(13714,10936),(13715,10937),(13716,10938),(13717,10939),(13718,10940),(13719,10941),(13720,10942),(13721,10943),(13722,10944),(13723,10945),(13724,10946),(13725,10947),(13726,10948),(13727,10949),(13729,10951),(13730,10952),(13731,10953),(13732,10954),(13733,10955),(13734,10956),(13735,10957),(13736,10958),(13737,10959),(13738,10960),(13739,10961),(13740,10962),(13741,10963),(13742,10964),(13743,10965),(13744,10967),(13745,10968),(13748,10969),(13749,10970),(13750,10971),(13751,10972),(13752,10973),(13753,10974),(13754,10975),(13755,10976),(13756,10977),(13757,10978),(13758,10979),(13759,10980),(13760,10981),(13761,10982),(13762,10983),(13763,10984),(13764,10985),(13768,10986),(13769,10987),(13770,10988),(13771,10989),(13775,10990),(13778,10991),(13779,10992),(13780,10993),(13782,10994),(13785,10995),(13786,10997),(13787,10998),(13788,10999),(13789,11000),(13790,11001),(13794,11002),(13797,11003),(13801,11005),(13802,11008),(13803,11009),(13804,11010),(13808,11011),(13809,11012),(13810,11013),(13811,11014),(13812,11015),(13814,11017),(13815,11018),(13816,11020),(13819,11022),(13820,11023),(13821,11024),(13823,11025),(13826,11026),(13827,11027),(13828,11028),(13830,11030),(13831,11031),(13832,11033),(13833,11037),(13836,11038),(13837,11040),(13838,11043),(13839,11044),(13840,11045),(13841,11046),(13844,11047),(13845,11048),(13847,11049),(13851,11055),(13852,11056),(13854,11057),(13856,11058),(13857,11059),(13860,11060),(13861,11062),(13862,11063),(13863,11064),(13867,11065),(13868,11074),(13869,11075),(13870,11076),(13875,11077),(13876,11081),(13877,11083),(13879,11086),(13880,11087),(13882,11088),(13884,11089),(13886,11090),(13888,11091),(13890,11094),(13892,11095),(13893,11096),(13894,11097),(13895,11098),(13896,11099),(13898,11100),(13899,11102),(13900,11103),(13901,11104),(13903,11105),(13905,11106),(13906,11108),(13907,11109),(13909,11110),(13910,11111),(13913,11112),(13914,11114),(13916,11115),(13917,11117),(13918,11118),(13919,11119),(13921,11120),(13922,11121),(13925,11122),(13927,11123),(13929,11124),(13930,11125),(13931,11126),(13933,11127),(13935,11129),(13936,11131),(13937,11132),(13938,11133),(13939,11134),(13941,11135),(13942,11137),(13944,11138),(13945,11139),(13946,11140),(13948,11141),(13950,11143),(13951,11144),(13953,11145),(13955,11146),(13957,11148),(13958,11149),(13959,11150),(13962,11152),(13963,11154),(13965,11160),(13966,11161),(13968,11162),(13969,11163),(13970,11164),(13971,11165),(13972,11166),(13973,11167),(13974,11168),(13975,11169),(13976,11170),(13977,11171),(13978,11172),(13979,11173),(13980,11174),(13981,11175),(13982,11176),(13983,11177),(13984,11178),(13985,11179),(13987,11181),(13988,11183),(13989,11184),(13990,11185),(13991,11186),(13992,11187),(13993,11188),(13994,11189),(13995,11190),(13996,11191),(13997,11192),(13998,11193),(13999,11194),(14000,11195),(14001,11196),(14002,11197),(14003,11198),(14004,11199),(14005,11200),(14006,11201),(14007,11202),(14008,11203),(14009,11204),(14010,11205),(14011,11206),(14012,11207),(14013,11208),(14014,11209),(14015,11210),(14016,11211),(14017,11212),(14018,11213),(14019,11214),(14020,11215),(14021,11216),(14022,11217),(14023,11218),(14024,11219),(14025,11220),(14026,11221),(14027,11222),(14028,11223),(14029,11224),(14030,11225),(14031,11226),(14032,11227),(14033,11228),(14034,11229),(14035,11230),(14036,11231),(14037,11232),(14038,11233),(14039,11234),(14040,11235),(14041,11236),(14042,11237),(14044,11239),(14045,11240),(14046,11241),(14047,11242),(14048,11244),(14049,11245),(14050,11246),(14051,11247),(14052,11248),(14053,11249),(14054,11250),(14055,11251),(14056,11252),(14057,11253),(14058,11254),(14059,11255),(14061,11257),(14063,11263),(14064,11264),(14065,11265),(14066,11266),(14067,11267),(14068,11268),(14069,11269),(14070,11270),(14071,11271),(14072,11272),(14073,11273),(14074,11274),(14075,11275),(14076,11276),(14077,11277),(14078,11278),(14079,11279),(14080,11280),(14081,11281),(14082,11282),(14083,11283),(14084,11284),(14085,11285),(14086,11286),(14087,11287),(14088,11288),(14089,11289),(14090,11290),(14091,11291),(14092,11292),(14093,11293),(14094,11294),(14095,11295),(14096,11296),(14097,11297),(14098,11298),(14099,11299),(14100,11300),(14101,11301),(14102,11302),(14103,11303),(14104,11304),(14105,11305),(14106,11306),(14107,11307),(14108,11308),(14109,11309),(14110,11310),(14111,11311),(14112,11312),(14113,11313),(14114,11314),(14115,11315),(14116,11316),(14117,11317),(14118,11318),(14119,11319),(14120,11320),(14121,11321),(14122,11322),(14123,11323),(14124,11324),(14125,11325),(14126,11326),(14127,11327),(14128,11328),(14129,11329),(14130,11330),(14131,11331),(14132,11332),(14133,11333),(14134,11334),(14135,11335),(14136,11336),(14137,11337),(14138,11338),(14139,11339),(14140,11340),(14141,11341),(14142,11342),(14143,11343),(14144,11344),(14145,11345),(14146,11346),(14147,11347),(14148,11348),(14149,11349),(14150,11350),(14151,11351),(14152,11352),(14153,11353),(14154,11354),(14155,11355),(14156,11356),(14157,11357),(14158,11358),(14159,11359),(14160,11360),(14161,11361),(14162,11362),(14163,11363),(14164,11364),(14165,11365),(14166,11366),(14167,11367),(14168,11368),(14169,11369),(14170,11370),(14171,11371),(14172,11372),(14173,11373),(14174,11374),(14175,11375),(14176,11376),(14177,11377),(14178,11378),(14179,11379),(14180,11380),(14181,11381),(14182,11382),(14183,11383),(14184,11384),(14185,11385),(14186,11386),(14187,11387),(14188,11388),(14189,11389),(14190,11390),(14191,11391),(14192,11392),(14193,11393),(14194,11394),(14195,11395),(14196,11396),(14197,11397),(14198,11398),(14199,11399),(14200,11400),(14201,11401),(14202,11402),(14203,11403),(14204,11404),(14205,11405),(14206,11406),(14207,11407),(14208,11408),(14209,11409),(14210,11410),(14211,11411),(14212,11412),(14213,11413),(14214,11414),(14215,11415),(14216,11416),(14217,11417),(14218,11418),(14219,11419),(14220,11420),(14221,11421),(14222,11422),(14223,11423),(14224,11424),(14225,11425),(14226,11426),(14227,11427),(14228,11428),(14229,11429),(14230,11430),(14231,11431),(14232,11432),(14233,11433),(14234,11434),(14235,11435),(14236,11436),(14237,11437),(14238,11438),(14239,11439),(14240,11440),(14241,11441),(14242,11442),(14243,11443),(14244,11444),(14245,11445),(14246,11446),(14247,11447),(14248,11448),(14249,11449),(14250,11450),(14251,11451),(14252,11452),(14253,11453),(14254,11454),(14255,11455),(14256,11456),(14257,11457),(14258,11458),(14259,11459),(14260,11460),(14261,11461),(14262,11462),(14263,11463),(14264,11464),(14265,11465),(14266,11466),(14267,11467),(14268,11468),(14269,11469),(14270,11470),(14271,11471),(14272,11472),(14273,11473),(14274,11474),(14275,11475),(14276,11476),(14277,11477),(14278,11478),(14279,11479),(14280,11480),(14281,11481),(14282,11482),(14283,11483),(14284,11484),(14285,11485),(14286,11486),(14287,11487),(14288,11488),(14289,11489),(14290,11490),(14291,11491),(14292,11492),(14293,11493),(14294,11494),(14295,11495),(14296,11496),(14297,11497),(14298,11498),(14299,11499),(14300,11500),(14301,11501),(14302,11502),(14303,11503),(14304,11504),(14305,11505),(14306,11506),(14307,11507),(14308,11508),(14309,11509),(14310,11510),(14311,11511),(14312,11512),(14313,11513),(14314,11514),(14315,11515),(14316,11516),(14317,11517),(14318,11518),(14319,11519),(14320,11520),(14321,11521),(14322,11522),(14323,11523),(14324,11524),(14325,11525),(14326,11526),(14327,11527),(14328,11528),(14329,11529),(14330,11530),(14331,11531),(14332,11532),(14333,11533),(14334,11534),(14335,11535),(14336,11536),(14337,11537),(14338,11538),(14339,11539),(14340,11540),(14341,11541),(14342,11542),(14343,11543),(14344,11544),(14345,11545),(14346,11546),(14347,11547),(14348,11548),(14349,11549),(14350,11550),(14351,11551),(14352,11552),(14353,11553),(14354,11554),(14355,11555),(14356,11556),(14357,11557),(14358,11558),(14359,11559),(14360,11560),(14361,11561),(14362,11562),(14363,11563),(14364,11564),(14365,11565),(14366,11566),(14367,11567),(14368,11568),(14369,11569),(14370,11570),(14371,11571),(14372,11572),(14373,11573),(14374,11574),(14375,11575),(14376,11576),(14377,11577),(14378,11578),(14379,11579),(14380,11580),(14381,11581),(14382,11582),(14383,11583),(14384,11584),(14385,11585),(14386,11586),(14387,11587),(14388,11588),(14389,11589),(14390,11590),(14391,11591),(14392,11592),(14393,11593),(14394,11594),(14395,11595),(14396,11596),(14397,11597),(14398,11598),(14399,11599),(14401,11602),(14402,11603),(14403,11604),(14404,11605),(14405,11606),(14406,11607),(14407,11608),(14408,11609),(14409,11610),(14410,11611),(14411,11612),(14412,11613),(14413,11614),(14414,11615),(14415,11616),(14416,11617),(14417,11618),(14418,11619),(14419,11620),(14420,11621),(14421,11622),(14422,11623),(14423,11624),(14424,11625),(14425,11626),(14426,11627),(14427,11628),(14428,11629),(14429,11630),(14430,11631),(14431,11632),(14432,11633),(14433,11634),(14434,11635),(14435,11636),(14436,11637),(14437,11638),(14438,11639),(14439,11640),(14440,11641),(14441,11642),(14442,11643),(14443,11644),(14444,11645),(14445,11646),(14446,11647),(14447,11648),(14448,11649),(14449,11650),(14450,11651),(14451,11652),(14452,11653),(14453,11654),(14454,11655),(14455,11656),(14456,11657),(14457,11658),(14458,11659),(14459,11660),(14460,11661),(14461,11662),(14462,11663),(14463,11664),(14464,11665),(14465,11666),(14466,11667),(14467,11668),(14468,11669),(14469,11670),(14470,11671),(14471,11672),(14472,11673),(14473,11674),(14474,11675),(14475,11676),(14476,11677),(14477,11678),(14478,11679),(14479,11680),(14480,11681),(14481,11682),(14482,11683),(14483,11684),(14484,11685),(14485,11686),(14486,11687),(14487,11688),(14488,11689),(14489,11690),(14490,11691),(14491,11692),(14492,11693),(14493,11694),(14494,11695),(14495,11696),(14496,11697),(14497,11698),(14498,11699),(14499,11700),(14500,11701),(14501,11702),(14502,11703),(14503,11704),(14504,11705),(14505,11706),(14506,11707),(14507,11708),(14508,11709),(14509,11710),(14510,11711),(14511,11712),(14512,11713),(14513,11714),(14514,11715),(14515,11716),(14516,11717),(14517,11718),(14518,11719),(14519,11720),(14520,11721),(14521,11722),(14522,11723),(14523,11724),(14524,11725),(14525,11726),(14526,11727),(14527,11728),(14528,11729),(14529,11730),(14530,11731),(14531,11732),(14532,11733),(14533,11734),(14534,11735),(14535,11736),(14536,11737),(14537,11738),(14538,11739),(14539,11740),(14540,11741),(14541,11742),(14542,11743),(14543,11744),(14544,11745),(14545,11746),(14546,11747),(14547,11748),(14548,11749),(14549,11750),(14550,11751),(14551,11752),(14552,11753),(14553,11754),(14554,11755),(14555,11756),(14556,11757),(14557,11758),(14558,11759),(14559,11760),(14560,11761),(14561,11762),(14562,11763),(14563,11764),(14564,11765),(14565,11766),(14566,11767),(14567,11768),(14568,11769),(14569,11770),(14570,11771),(14571,11772),(14572,11773),(14573,11774),(14574,11775),(14575,11776),(14576,11777),(14577,11778),(14578,11779),(14579,11780),(14580,11781),(14581,11782),(14582,11783),(14583,11784),(14584,11785),(14585,11786),(14586,11787),(14587,11788),(14588,11789),(14589,11790),(14590,11791),(14591,11792),(14592,11793),(14593,11794),(14594,11795),(14595,11796),(14596,11797),(14597,11798),(14598,11799),(14599,11800),(14600,11801),(14601,11802),(14602,11803),(14603,11804),(14604,11805),(14605,11806),(14606,11807),(14607,11808),(14608,11809),(14609,11810),(14610,11811),(14611,11812),(14612,11813),(14613,11814),(14614,11815),(14615,11816),(14616,11817),(14617,11818),(14618,11819),(14619,11820),(14620,11821),(14621,11822),(14622,11823),(14623,11824),(14624,11825),(14625,11826),(14626,11827),(14627,11828),(14628,11829),(14629,11830),(14630,11831),(14631,11832),(14632,11833),(14633,11834),(14634,11835),(14635,11836),(14636,11837),(14637,11838),(14638,11839),(14639,11840),(14640,11841),(14641,11842),(14642,11843),(14643,11844),(14644,11845),(14645,11846),(14646,11847),(14647,11848),(14648,11849),(14649,11850),(14650,11851),(14651,11852),(14652,11853),(14653,11854),(14654,11855),(14655,11856),(14656,11857),(14657,11858),(14658,11859),(14659,11860),(14660,11861),(14661,11862),(14662,11863),(14663,11864),(14664,11865),(14665,11866),(14666,11867),(14667,11868),(14668,11869),(14669,11870),(14670,11871),(14671,11872),(14672,11873),(14673,11874),(14674,11875),(14675,11876),(14676,11877),(14677,11878),(14678,11879),(14679,11880),(14680,11881),(14681,11882),(14682,11883),(14683,11884),(14684,11885),(14685,11886),(14686,11887),(14687,11888),(14688,11889),(14689,11890),(14690,11891),(14691,11892),(14692,11893),(14693,11894),(14694,11895),(14695,11896),(14696,11897),(14697,11898),(14698,11899),(14699,11900),(14700,11901),(14701,11902),(14702,11903),(14703,11904),(14705,11908),(14706,11909),(14707,11910),(14708,11911),(14709,11912),(14710,11913),(14711,11914),(14712,11915),(14713,11916),(14714,11917),(14720,11918),(14721,11919),(14722,11920),(14723,11921),(14724,11922),(14725,11923),(14726,11924),(14727,11925),(14728,11926),(14729,11927),(14730,11928),(14731,11929),(14732,11930),(14733,11931),(14734,11932),(14735,11933),(14736,11934),(14737,11936),(14738,11937),(14739,11938),(14740,11939),(14741,11940),(14742,11941),(14743,11942),(14744,11943),(14745,11944),(14746,11945),(14747,11946),(14748,11947),(14749,11948),(14750,11949),(14751,11950),(14752,11951),(14753,11952),(14754,11953),(14755,11954),(14756,11955),(14757,11956),(14758,11957),(14759,11958),(14760,11959),(14761,11960),(14762,11961),(14763,11962),(14764,11963),(14765,11964),(14766,11965),(14767,11966),(14768,11967),(14769,11968),(14770,11969),(14771,11970),(14772,11971),(14773,11972),(14774,11973),(14775,11974),(14776,11975),(14777,11976),(14778,11977),(14779,11978),(14780,11979),(14781,11980),(14782,11981),(14783,11982),(14784,11983),(14785,11984),(14786,11985),(14787,11986),(14788,11987),(14789,11988),(14790,11989),(14791,11990),(14792,11991),(14793,11992),(14794,11993),(14795,11994),(14796,11995),(14797,11996),(14798,11997),(14799,11998),(14800,11999),(14801,12000),(14802,12001),(14803,12002),(14804,12003),(14805,12004),(14806,12005),(14807,12006),(14808,12007),(14809,12008),(14810,12009),(14811,12010),(14812,12011),(14813,12012),(14814,12014),(14815,12015),(14816,12016),(14817,12017),(14818,12018),(14819,12019),(14820,12020),(14821,12021),(14822,12022),(14823,12023),(14824,12024),(14825,12025),(14826,12026),(14827,12027),(14828,12028),(14829,12029),(14830,12030),(14831,12031),(14832,12032),(14833,12033),(14834,12034),(14835,12036),(14836,12037),(14837,12038),(14838,12039),(14839,12040),(14840,12041),(14841,12042),(14842,12043),(14843,12044),(14844,12045),(14845,12046),(14846,12047),(14847,12048),(14848,12049),(14849,12050),(14850,12051),(14851,12052),(14852,12053),(14853,12054),(14854,12055),(14855,12056),(14856,12057),(14857,12058),(14858,12059),(14859,12060),(14860,12061),(14861,12062),(14862,12063),(14863,12064),(14864,12065),(14865,12066),(14866,12067),(14867,12068),(14868,12069),(14869,12070),(14870,12071),(14871,12072),(14872,12073),(14873,12074),(14874,12075),(14875,12076),(14876,12077),(14877,12078),(14878,12079),(14879,12080),(14880,12081),(14881,12082),(14882,12083),(14883,12084),(14884,12085),(14885,12086),(14886,12087),(14887,12088),(14888,12089),(14889,12090),(14890,12091),(14891,12092),(14892,12093),(14893,12094),(14894,12095),(14895,12096),(14896,12097),(14897,12098),(14898,12099),(14899,12100),(14900,12101),(14901,12102),(14902,12103),(14903,12104),(14904,12105),(14905,12106),(14906,12107),(14907,12108),(14908,12109),(14909,12110),(14910,12111),(14911,12112),(14912,12113),(14913,12114),(14914,12115),(14915,12116),(14916,12117),(14917,12118),(14918,12119),(14919,12120),(14920,12121),(14921,12122),(14922,12123),(14923,12124),(14924,12125),(14925,12126),(14926,12127),(14927,12128),(14928,12129),(14929,12130),(14930,12131),(14931,12132),(14932,12133),(14933,12134),(14934,12135),(14935,12136),(14936,12137),(14937,12138),(14938,12139),(14939,12140),(14940,12141),(14941,12142),(14942,12143),(14943,12144),(14944,12145),(14945,12146),(14946,12147),(14947,12148),(14948,12149),(14949,12150),(14950,12151),(14951,12152),(14952,12153),(14953,12154),(14954,12155),(14955,12156),(14956,12157),(14957,12158),(14958,12159),(14959,12160),(14960,12161),(14961,12162),(14962,12163),(14963,12164),(14964,12165),(14965,12166),(14966,12167),(14967,12168),(14968,12169),(14969,12170),(14970,12171),(14971,12172),(14972,12173),(14973,12174),(14974,12175),(14975,12176),(14976,12177),(14977,12178),(14978,12179),(14979,12180),(14980,12181),(14981,12182),(14982,12183),(14983,12184),(14984,12185),(14985,12186),(14986,12187),(14987,12188),(14988,12189),(14989,12190),(14990,12191),(14991,12192),(14992,12193),(14993,12194),(14994,12195),(14995,12196),(14996,12197),(14997,12198),(14998,12199),(14999,12200),(15000,12201),(15001,12202),(15002,12203),(15003,12204),(15004,12205),(15005,12206),(15006,12207),(15007,12208),(15008,12209),(15009,12210),(15010,12211),(15011,12212),(15012,12213),(15013,12214),(15014,12215),(15015,12216),(15016,12217),(15017,12218),(15018,12219),(15019,12220),(15020,12221),(15021,12222),(15022,12224),(15023,12225),(15024,12226),(15025,12227),(15026,12228),(15027,12229),(15028,12230),(15029,12231),(15030,12232),(15031,12233),(15032,12234),(15033,12235),(15034,12236),(15035,12238),(15036,12239),(15037,12241),(15038,12242),(15039,12243),(15040,12244),(15041,12245),(15042,12246),(15043,12247),(15044,12248),(15045,12250),(15046,12251),(15047,12252),(15048,12253),(15049,12254),(15050,12255),(15051,12257),(15052,12258),(15053,12260),(15054,12261),(15055,12263),(15056,12264),(15057,12265),(15058,12266),(15059,12267),(15060,12268),(15061,12269),(15062,12270),(15063,12271),(15064,12272),(15065,12273),(15066,12274),(15067,12275),(15068,12276),(15069,12277),(15070,12278),(15071,12279),(15072,12280),(15073,12282),(15074,12283),(15075,12284),(15076,12285),(15077,12286),(15078,12287),(15079,12288),(15080,12289),(15081,12290),(15082,12291),(15083,12292),(15084,12293),(15085,12294),(15086,12295),(15087,12296),(15088,12297),(15089,12298),(15090,12300),(15091,12301),(15092,12302),(15093,12303),(15094,12304),(15095,12305),(15096,12306),(15097,12307),(15098,12308),(15099,12309),(15100,12311),(15101,12312),(15102,12313),(15103,12314),(15104,12315),(15105,12316),(15106,12317),(15107,12318),(15108,12320),(15109,12321),(15110,12322),(15111,12323),(15112,12324),(15113,12326),(15114,12327),(15115,12328),(15116,12329),(15117,12330),(15118,12331),(15119,12332),(15120,12333),(15121,12334),(15122,12335),(15123,12336),(15124,12337),(15125,12338),(15126,12340),(15127,12341),(15128,12342),(15129,12343),(15130,12344),(15131,12345),(15132,12346),(15133,12347),(15134,12348),(15136,12350),(15137,12351),(15138,12352),(15139,12353),(15140,12354),(15141,12355),(15142,12356),(15143,12357),(15144,12358),(15145,12359),(15146,12360),(15147,12361),(15148,12362),(15149,12363),(15150,12364),(15151,12365),(15152,12366),(15153,12367),(15154,12369),(15155,12370),(15156,12371),(15157,12372),(15158,12373),(15159,12374),(15160,12375),(15161,12376),(15162,12377),(15163,12378),(15164,12379),(15165,12380),(15166,12381),(15167,12382),(15168,12383),(15169,12384),(15170,12385),(15171,12386),(15172,12388),(15173,12389),(15174,12390),(15175,12391),(15176,12392),(15177,12393),(15178,12394),(15179,12395),(15180,12396),(15181,12397),(15182,12398),(15183,12399),(15184,12400),(15185,12401),(15186,12402),(15187,12403),(15188,12404),(15189,12405),(15190,12406),(15191,12407),(15192,12408),(15193,12409),(15194,12410),(15195,12411),(15196,12412),(15197,12413),(15198,12414),(15199,12415),(15200,12416),(15201,12417),(15202,12418),(15203,12419),(15204,12420),(15205,12421),(15206,12422),(15207,12423),(15208,12424),(15209,12426),(15210,12427),(15211,12428),(15212,12429),(15213,12430),(15214,12431),(15215,12432),(15216,12433),(15217,12434),(15218,12435),(15219,12436),(15220,12437),(15221,12438),(15222,12439),(15223,12440),(15224,12441),(15225,12443),(15226,12444),(15227,12445),(15228,12446),(15229,12447),(15230,12449),(15231,12450),(15232,12451),(15233,12452),(15234,12453),(15235,12454),(15236,12455),(15237,12456),(15238,12457),(15239,12459),(15240,12460),(15241,12461),(15242,12462),(15243,12463),(15244,12464),(15245,12465),(15246,12466),(15247,12468),(15248,12469),(15249,12470),(15250,12471),(15251,12472),(15252,12473),(15253,12474),(15254,12475),(15255,12476),(15256,12477),(15257,12478),(15258,12479),(15259,12480),(15260,12481),(15261,12482),(15262,12483),(15263,12484),(15264,12485),(15265,12486),(15266,12487),(15267,12488),(15268,12489),(15269,12490),(15270,12491),(15271,12492),(15272,12493),(15273,12494),(15274,12495),(15275,12496),(15276,12499),(15277,12500),(15278,12501),(15279,12502),(15280,12503),(15281,12504),(15282,12505),(15283,12506),(15284,12507),(15285,12509),(15286,12510),(15287,12511),(15288,12512),(15289,12513),(15290,12514),(15291,12515),(15292,12516),(15293,12518),(15294,12519),(15295,12520),(15296,12521),(15297,12522),(15298,12523),(15299,12524),(15300,12526),(15301,12527),(15302,12528),(15303,12529),(15304,12530),(15305,12531),(15306,12532),(15307,12533),(15308,12534),(15309,12535),(15310,12536),(15311,12537),(15312,12538),(15313,12539),(15314,12540),(15315,12541),(15316,12542),(15317,12543),(15318,12544),(15319,12545),(15320,12547),(15321,12548),(15322,12549),(15323,12550),(15324,12551),(15325,12552),(15326,12553),(15327,12554),(15328,12555),(15329,12556),(15330,12557),(15331,12558),(15332,12559),(15333,12560),(15334,12561),(15335,12562),(15336,12563),(15337,12564),(15338,12565),(15339,12566),(15340,12567),(15341,12568),(15342,12569),(15343,12570),(15344,12571),(15345,12572),(15346,12573),(15347,12574),(15348,12575),(15349,12576),(15350,12577),(15351,12578),(15352,12579),(15353,12580),(15354,12581),(15355,12582),(15356,12585),(15357,12586),(15358,12587),(15359,12588),(15360,12589),(15361,12590),(15362,12591),(15363,12592),(15364,12593),(15365,12595),(15366,12596),(15367,12597),(15368,12598),(15369,12599),(15370,12600),(15371,12601),(15372,12602),(15373,12603),(15374,12606),(15375,12607),(15376,12608),(15378,12610),(15379,12612),(15380,12613),(15381,12614),(15382,12615),(15383,12616),(15384,12617),(15385,12618),(15386,12619),(15387,12620),(15388,12621),(15389,12622),(15390,12623),(15391,12625),(15392,12627),(15393,12628),(15394,12630),(15395,12631),(15396,12633),(15397,12634),(15398,12636),(15399,12637),(15400,12638),(15401,12639),(15402,12641),(15403,12642),(15404,12643),(15405,12644),(15406,12645),(15407,12646),(15408,12647),(15409,12648),(15410,12649),(15411,12651),(15412,12652),(15413,12653),(15414,12654),(15415,12656),(15416,12657),(15417,12658),(15418,12659),(15419,12660),(15420,12662),(15421,12663),(15422,12664),(15423,12665),(15424,12666),(15425,12667),(15426,12668),(15427,12669),(15428,12670),(15429,12672),(15430,12673),(15431,12674),(15432,12675),(15433,12677),(15434,12678),(15435,12679),(15436,12680),(15437,12682),(15438,12683),(15439,12684),(15440,12685),(15441,12687),(15442,12688),(15443,12689),(15444,12690),(15445,12691),(15446,12693),(15447,12694),(15448,12695),(15449,12696),(15450,12697),(15451,12699),(15452,12700),(15453,12702),(15454,12703),(15455,12705),(15456,12706),(15457,12707),(15458,12708),(15459,12709),(15460,12710),(15461,12711),(15462,12712),(15463,12713),(15464,12714),(15465,12715),(15466,12716),(15467,12717),(15468,12718),(15469,12719),(15470,12720),(15471,12722),(15472,12723),(15473,12724),(15474,12725),(15475,12726),(15476,12727),(15477,12728),(15478,12730),(15479,12731),(15480,12732),(15481,12733),(15482,12734),(15483,12735),(15484,12737),(15485,12738),(15486,12739),(15487,12740),(15488,12741),(15490,12743),(15491,12744),(15492,12745),(15493,12747),(15494,12748),(15495,12749),(15496,12751),(15497,12752),(15498,12753),(15499,12756),(15500,12757),(15501,12758),(15502,12759),(15503,12760),(15504,12761),(15505,12762),(15506,12763),(15507,12764),(15508,12765),(15509,12766),(15510,12767),(15511,12768),(15512,12769),(15513,12771),(15514,12772),(15515,12773),(15516,12774),(15517,12775),(15518,12776),(15519,12777),(15520,12778),(15521,12779),(15522,12780),(15523,12781),(15524,12782),(15526,12784),(15527,12785),(15528,12786),(15529,12789),(15530,12790),(15531,12791),(15532,12792),(15533,12793),(15534,12794),(15535,12795),(15536,12796),(15537,12797),(15538,12798),(15539,12799),(15540,12800),(15541,12802),(15542,12803),(15543,12804),(15544,12805),(15545,12806),(15546,12807),(15547,12808),(15548,12809),(15549,12810),(15551,12812),(15552,12813),(15553,12814),(15554,12816),(15555,12817),(15556,12818),(15557,12819),(15558,12820),(15559,12821),(15560,12822),(15561,12824),(15562,12825),(15563,12826),(15564,12828),(15565,12829),(15566,12830),(15567,12831),(15568,12832),(15569,12833),(15570,12834),(15571,12835),(15572,12836),(15573,12837),(15574,12838),(15575,12839),(15576,12840),(15577,12841),(15578,12842),(15580,12844),(15581,12845),(15582,12846),(15583,12848),(15584,12849),(15585,12850),(15586,12851),(15587,12852),(15588,12853),(15589,12854),(15590,12855),(15591,12856),(15592,12857),(15593,12858),(15594,12859),(15595,12860),(15596,12861),(15597,12862),(15598,12863),(15599,12864),(15600,12865),(15601,12866),(15602,12867),(15603,12868),(15604,12869),(15605,12870),(15606,12871),(15607,12872),(15608,12873),(15609,12874),(15610,12875),(15611,12876),(15612,12877),(15613,12878),(15614,12879),(15615,12880),(15616,12881),(15617,12882),(15618,12883),(15619,12884),(15620,12885),(15621,12886),(15622,12888),(15623,12889),(15624,12890),(15625,12892),(15626,12893),(15627,12894),(15628,12895),(15629,12896),(15630,12897),(15631,12898),(15632,12899),(15633,12900),(15634,12901),(15635,12902),(15636,12903),(15637,12904),(15638,12905),(15639,12906),(15640,12907),(15641,12909),(15642,12910),(15643,12911),(15644,12912),(15645,12913),(15646,12914),(15647,12916),(15648,12917),(15649,12918),(15650,12919),(15652,12921),(15653,12924),(15654,12925),(15655,12926),(15656,12927),(15657,12928),(15658,12929),(15659,12931),(15660,12932),(15661,12933),(15662,12934),(15663,12935),(15664,12936),(15665,12937),(15666,12938),(15667,12939),(15668,12940),(15669,12941),(15670,12943),(15671,12944),(15672,12945),(15673,12946),(15674,12947),(15675,12948),(15676,12949),(15677,12950),(15678,12951),(15679,12952),(15680,12953),(15681,12954),(15682,12955),(15683,12956),(15684,12957),(15685,12958),(15686,12959),(15687,12960),(15688,12961),(15689,12962),(15690,12963),(15691,12964),(15692,12965),(15693,12966),(15694,12967),(15695,12968),(15696,12969),(15697,12970),(15698,12971),(15699,12972),(15700,12973),(15701,12974),(15702,12975),(15703,12976),(15704,12977),(15705,12978),(15706,12979),(15707,12980),(15708,12981),(15709,12982),(15710,12983),(15711,12984),(15712,12985),(15713,12986),(15714,12987),(15715,12988),(15716,12989),(15717,12990),(15718,12991),(15719,12992),(15720,12993),(15721,12994),(15722,12995),(15723,12996),(15724,12997),(15725,12998),(15726,12999),(15727,13000),(15728,13001),(15729,13002),(15730,13003),(15731,13004),(15732,13005),(15733,13006),(15734,13007),(15735,13008),(15736,13009),(15737,13010),(15738,13011),(15739,13012),(15740,13013),(15741,13014),(15742,13015),(15743,13016),(15744,13017),(15745,13018),(15746,13019),(15747,13020),(15748,13021),(15749,13022),(15750,13023),(15751,13024),(15752,13025),(15753,13026),(15754,13027),(15755,13028),(15756,13029),(15757,13030),(15758,13031),(15759,13032),(15760,13033),(15761,13034),(15762,13035),(15763,13036),(15764,13037),(15765,13038),(15766,13039),(15767,13040),(15768,13041),(15769,13042),(15770,13043),(15771,13044),(15772,13045),(15773,13046),(15774,13047),(15775,13048),(15776,13049),(15777,13050),(15778,13051),(15779,13052),(15780,13053),(15781,13054),(15782,13055),(15783,13056),(15784,13057),(15785,13058),(15786,13059),(15787,13060),(15788,13061),(15789,13062),(15790,13063),(15791,13064),(15792,13065),(15793,13066),(15794,13067),(15795,13068),(15796,13069),(15797,13070),(15798,13071),(15799,13072),(15800,13073),(15801,13074),(15802,13075),(15803,13076),(15804,13077),(15805,13078),(15806,13079),(15807,13080),(15808,13081),(15809,13082),(15810,13083),(15811,13084),(15812,13085),(15813,13086),(15814,13087),(15815,13088),(15816,13089),(15817,13090),(15818,13091),(15819,13092),(15820,13093),(15821,13094),(15822,13095),(15823,13096),(15824,13097),(15825,13098),(15826,13099),(15827,13100),(15828,13101),(15829,13102),(15830,13103),(15831,13104),(15832,13105),(15833,13106),(15834,13107),(15835,13108),(15836,13109),(15837,13110),(15838,13112),(15839,13113),(15840,13114),(15841,13115),(15842,13116),(15843,13118),(15844,13120),(15845,13121),(15846,13122),(15847,13123),(15848,13124),(15849,13125),(15850,13127),(15851,13128),(15852,13129),(15853,13130),(15854,13131),(15855,13132),(15856,13133),(15857,13134),(15858,13135),(15859,13136),(15860,13137),(15861,13138),(15862,13139),(15863,13140),(15864,13141),(15865,13142),(15866,13143),(15867,13144),(15868,13145),(15869,13146),(15870,13147),(15871,13148),(15872,13149),(15873,13150),(15874,13151),(15875,13152),(15876,13153),(15877,13154),(15878,13155),(15879,13156),(15880,13157),(15881,13158),(15882,13159),(15883,13160),(15884,13161),(15885,13162),(15886,13163),(15887,13164),(15888,13165),(15889,13166),(15890,13167),(15891,13168),(15892,13169),(15893,13170),(15894,13171),(15895,13172),(15896,13173),(15897,13174),(15898,13175),(15899,13176),(15900,13177),(15901,13178),(15902,13179),(15903,13180),(15904,13181),(15905,13182),(15906,13183),(15907,13184),(15908,13185),(15909,13186),(15910,13187),(15911,13188),(15912,13189),(15913,13190),(15914,13191),(15915,13192),(15917,13194),(15918,13195),(15920,13202),(15922,13203),(15924,13204),(15925,13205),(15926,13206),(15929,13207),(15930,13208),(15931,13209),(15932,13210),(15933,13211),(15936,13213),(15937,13215),(15939,13218),(15940,13219),(15942,13220),(15944,13221),(15946,13224),(15947,13225),(15948,13226),(15950,13227),(15951,13228),(15952,13229),(15953,13230),(15956,13231),(15957,13232),(15958,13233),(15960,13234),(15962,13235),(15963,13236),(15964,13237),(15965,13238),(15968,13239),(15969,13241),(15971,13244),(15972,13246),(15974,13249),(15975,13250),(15976,13251),(15977,13252),(15978,13253),(15981,13254),(15982,13255),(15984,13259),(15986,13260),(15987,13261),(15990,13262),(15991,13263),(15992,13264),(15993,13265),(15996,13267),(15998,13269),(15999,13271),(16000,13272),(16001,13273),(16002,13274),(16003,13275),(16004,13276),(16005,13277),(16006,13278),(16007,13279),(16008,13280),(16009,13282),(16010,13285),(16014,13288),(16015,13289),(16016,13290),(16017,13291),(16018,13292),(16019,13293),(16020,13294),(16021,13295),(16022,13296),(16023,13297),(16024,13298),(16025,13299),(16026,13300),(16027,13301),(16028,13302),(16029,13303),(16030,13304),(16031,13305),(16032,13306),(16033,13307),(16034,13308),(16035,13309),(16036,13310),(16037,13311),(16038,13312),(16039,13313),(16040,13314),(16041,13315),(16042,13316),(16043,13317),(16044,13318),(16045,13319),(16046,13320),(16047,13321),(16048,13322),(16049,13323),(16050,13324),(16051,13325),(16052,13326),(16053,13327),(16054,13328),(16055,13329),(16056,13330),(16057,13331),(16058,13332),(16059,13333),(16060,13334),(16061,13335),(16062,13336),(16063,13337),(16064,13338),(16065,13339),(16066,13340),(16067,13341),(16068,13343),(16069,13344),(16070,13345),(16071,13346),(16072,13347),(16076,13348),(16080,13349),(16082,13350),(16084,13351),(16086,13353),(16087,13354),(16088,13355),(16091,13356),(16093,13358),(16096,13359),(16097,13361),(16098,13362),(16104,13363),(16105,13364),(16106,13365),(16107,13366),(16108,13367),(16109,13368),(16110,13369),(16111,13370),(16112,13371),(16113,13372),(16114,13373),(16115,13374),(16116,13375),(16117,13376),(16118,13377),(16119,13379),(16120,13380),(16122,13381),(16123,13382),(16124,13383),(16125,13384),(16126,13385),(16127,13386),(16128,13387),(16129,13388),(16130,13389),(16131,13390),(16132,13391),(16133,13392),(16134,13393),(16135,13394),(16136,13395),(16137,13396),(16138,13398),(16140,13399),(16142,13400),(16144,13401),(16146,13402),(16148,13403),(16150,13404),(16152,13405),(16154,13406),(16156,13407),(16158,13408),(16160,13409),(16162,13410),(16164,13411),(16166,13412),(16168,13413),(16170,13414),(16172,13415),(16174,13416),(16176,13417),(16178,13418),(16180,13419),(16182,13420),(16184,13421),(16186,13422),(16188,13423),(16190,13424),(16192,13425),(16194,13426),(16195,13427),(16196,13429),(16197,13430),(16198,13431),(16200,13432),(16201,13434),(16203,13435),(16205,13436),(16207,13437),(16209,13438),(16211,13439),(16213,13440),(16214,13441),(16215,13442),(16216,13443),(16217,13444),(16219,13446),(16220,13449),(16222,13450),(16224,13451),(16226,13452),(16228,13453),(16229,13454),(16230,13456),(16232,13459),(16233,13460),(16234,13461),(16235,13462),(16236,13463),(16237,13464),(16238,13465),(16239,13466),(16240,13467),(16241,13468),(16242,13469),(16243,13470),(16244,13471),(16245,13472),(16246,13473),(16247,13474),(16248,13475),(16249,13476),(16250,13477),(16251,13478),(16252,13479),(16253,13480),(16254,13481),(16255,13482),(16256,13483),(16257,13484),(16258,13485),(16259,13486),(16260,13487),(16261,13488),(16262,13489),(16263,13490),(16264,13491),(16265,13492),(16266,13493),(16267,13494),(16268,13495),(16269,13496),(16270,13497),(16271,13498),(16272,13499),(16273,13500),(16274,13501),(16275,13502),(16277,13505),(16279,13506),(16280,13507),(16281,13508),(16282,13509),(16283,13510),(16284,13511),(16285,13512),(16286,13513),(16287,13514),(16288,13515),(16289,13516),(16290,13517),(16291,13518),(16292,13519),(16293,13521),(16294,13522),(16295,13523),(16296,13524),(16297,13525),(16298,13526),(16299,13527),(16300,13528),(16301,13529),(16303,13530),(16304,13531),(16305,13532),(16306,13533),(16307,13534),(16308,13535),(16309,13536),(16310,13537),(16311,13538),(16312,13539),(16314,13540),(16316,13541),(16318,13542),(16319,13543),(16321,13544),(16324,13545),(16326,13547),(16327,13548),(16329,13549),(16332,13550),(16334,13552),(16335,13553),(16337,13554),(16338,13555),(16341,13556),(16343,13559),(16344,13561),(16345,13562),(16346,13565),(16347,13566),(16348,13567),(16349,13568),(16350,13569),(16351,13570),(16352,13571),(16353,13572),(16354,13573),(16355,13574),(16356,13575),(16357,13576),(16358,13577),(16359,13578),(16360,13579),(16361,13580),(16362,13581),(16363,13582),(16364,13583),(16365,13584),(16366,13585),(16367,13586),(16368,13587),(16369,13588),(16370,13589),(16371,13590),(16372,13591),(16373,13592),(16374,13593),(16375,13594),(16376,13595),(16377,13596),(16379,13597),(16380,13598),(16381,13599),(16382,13600),(16383,13601),(16384,13602),(16385,13603),(16386,13604),(16392,13605),(16394,13606),(16395,13607),(16396,13608),(16397,13609),(16398,13610),(16399,13611),(16401,13612),(16405,13613),(16408,13614),(16412,13615),(16413,13616),(16417,13617),(16418,13619),(16419,13620),(16420,13621),(16422,13622),(16424,13623),(16427,13624),(16428,13625),(16429,13628),(16430,13629),(16431,13630),(16432,13631),(16433,13632),(16434,13633),(16435,13634),(16436,13635),(16437,13636),(16438,13637),(16439,13638),(16440,13639),(16442,13640),(16443,13641),(16444,13642),(16445,13643),(16446,13644),(16447,13645),(16448,13646),(16449,13647),(16450,13648),(16451,13649),(16452,13650),(16453,13651),(16454,13652),(16455,13653),(16456,13654),(16457,13655),(16458,13656),(16459,13657),(16460,13658),(16461,13659),(16462,13660),(16463,13661),(16464,13662),(16465,13663),(16467,13664),(16468,13665),(16470,13666),(16471,13667),(16472,13668),(16473,13669),(16474,13670),(16475,13671),(16476,13672),(16477,13673),(16478,13674),(16479,13675),(16480,13676),(16481,13677),(16482,13678),(16485,13679),(16486,13680),(16488,13681),(16489,13682),(16490,13683),(16491,13684),(16492,13685),(16493,13686),(16494,13687),(16495,13688),(16496,13689),(16497,13690),(16498,13691),(16499,13692),(16500,13693),(16501,13694),(16502,13695),(16503,13696),(16504,13697),(16505,13698),(16506,13699),(16507,13700),(16508,13701),(16509,13702),(16510,13703),(16511,13704),(16512,13705),(16513,13706),(16514,13707),(16515,13708),(16516,13709),(16517,13710),(16518,13711),(16519,13712),(16520,13713),(16521,13714),(16522,13715),(16523,13716),(16524,13717),(16525,13718),(16526,13719),(16527,13720),(16528,13721),(16529,13722),(16530,13723),(16531,13724),(16532,13725),(16533,13726),(16534,13727),(16535,13728),(16536,13729),(16537,13730),(16538,13731),(16539,13732),(16540,13733),(16541,13734),(16542,13735),(16543,13736),(16544,13737),(16545,13738),(16546,13739),(16547,13740),(16548,13741),(16549,13742),(16550,13743),(16551,13744),(16552,13745),(16553,13746),(16554,13747),(16555,13748),(16556,13749),(16557,13750),(16558,13751),(16559,13752),(16560,13753),(16561,13754),(16562,13755),(16563,13756),(16564,13757),(16565,13758),(16566,13759),(16567,13760),(16568,13761),(16569,13762),(16570,13763),(16571,13764),(16572,13765),(16573,13766),(16574,13767),(16575,13768),(16576,13769),(16577,13770),(16578,13771),(16579,13772),(16580,13773),(16581,13774),(16582,13775),(16583,13776),(16584,13777),(16585,13778),(16586,13779),(16587,13780),(16588,13781),(16589,13782),(16590,13785),(16591,13786),(16592,13787),(16593,13788),(16594,13789),(16595,13790),(16596,13791),(16597,13793),(16598,13794),(16599,13795),(16600,13796),(16601,13797),(16602,13798),(16603,13799),(16604,13800),(16605,13801),(16606,13802),(16607,13803),(16608,13804),(16609,13805),(16610,13807),(16611,13808),(16612,13809),(16613,13810),(16614,13811),(16615,13812),(16616,13813),(16617,13814),(16618,13815),(16619,13816),(16620,13817),(16621,13818),(16622,13819),(16623,13820),(16624,13821),(16627,13822),(16628,13823),(16629,13824),(16630,13825),(16631,13826),(16632,13827),(16633,13829),(16634,13830),(16635,13831),(16636,13833),(16637,13834),(16638,13835),(16639,13837),(16640,13838),(16641,13839),(16642,13840),(16643,13841),(16644,13842),(16645,13843),(16648,13844),(16649,13845),(16650,13846),(16652,13848),(16653,13849),(16654,13850),(16655,13851),(16656,13852),(16657,13853),(16658,13854),(16659,13855),(16660,13856),(16661,13857),(16662,13858),(16663,13859),(16664,13860),(16665,13861),(16666,13862),(16667,13863),(16668,13864),(16669,13865),(16670,13866),(16671,13867),(16672,13868),(16674,13870),(16675,13871),(16676,13873),(16677,13874),(16678,13875),(16679,13876),(16680,13877),(16681,13878),(16682,13880),(16683,13881),(16684,13882),(16685,13884),(16686,13885),(16687,13886),(16688,13888),(16689,13889),(16690,13890),(16691,13891),(16692,13892),(16693,13893),(16694,13894),(16695,13896),(16696,13897),(16697,13898),(16698,13900),(16699,13901),(16700,13902),(16701,13904),(16702,13905),(16703,13906),(16704,13907),(16705,13908),(16706,13909),(16707,13910),(16708,13912),(16709,13913),(16710,13914),(16711,13916),(16712,13917),(16713,13918),(16714,13920),(16716,13922),(16717,13923),(16718,13925),(16719,13927),(16720,13928),(16721,13929),(16722,13930),(16723,13932),(16724,13933),(16725,13934),(16726,13935),(16727,13936),(16728,13937),(16729,13938),(16730,13939),(16731,13940),(16732,13941),(16733,13942),(16734,13943),(16735,13944),(16736,13945),(16737,13946),(16738,13947),(16739,13949),(16740,13950),(16741,13951),(16743,13953),(16744,13954),(16745,13956),(16747,13958),(16749,13960),(16750,13961),(16751,13962),(16752,13963),(16753,13964),(16754,13965),(16755,13966),(16756,13967),(16758,13969),(16759,13970),(16760,13971),(16762,13973),(16763,13974),(16764,13976),(16765,13977),(16766,13978),(16767,13979),(16768,13980),(16769,13981),(16770,13982),(16771,13984),(16772,13985),(16773,13986),(16774,13988),(16775,13989),(16776,13990),(16777,13991),(16778,13993),(16779,13994),(16781,13995),(16782,13996),(16783,13997),(16784,13998),(16785,13999),(16787,14000),(16788,14001),(16790,14003),(16791,14004),(16792,14005),(16793,14006),(16794,14007),(16795,14008),(16797,14009),(16799,14010),(16800,14011),(16801,14012),(16802,14014),(16803,14015),(16804,14016),(16805,14017),(16806,14019),(16807,14020),(16808,14021),(16809,14022),(16810,14023),(16811,14024),(16812,14025),(16813,14026),(16815,14029),(16816,14030),(16817,14032),(16818,14033),(16820,14036),(16821,14037),(16823,14040),(16824,14041),(16825,14042),(16826,14043),(16827,14045),(16828,14047),(16829,14050),(16830,14051),(16831,14052),(16832,14053),(16833,14054),(16834,14056),(16835,14057),(16836,14058),(16837,14059),(16838,14060),(16839,14061),(16840,14062),(16841,14063),(16843,14064),(16844,14066),(16845,14067),(16846,14068),(16847,14069),(16849,14070),(16850,14072),(16851,14073),(16852,14074),(16854,14075),(16855,14079),(16856,14080),(16857,14081),(16858,14082),(16860,14083),(16861,14084),(16862,14085),(16863,14086),(16865,14087),(16866,14088),(16867,14089),(16868,14090),(16870,14091),(16874,14093),(16877,14094),(16880,14095),(16882,14100),(16883,14101),(16884,14102),(16885,14103),(16886,14104),(16887,14105),(16888,14107),(16889,14108),(16890,14109),(16892,14110),(16895,14111),(16896,14113),(16898,14115),(16899,14116),(16900,14117),(16902,14118),(16905,14119),(16906,14122),(16907,14123),(16908,14124),(16909,14125),(16910,14128),(16911,14129),(16912,14130),(16913,14131),(16914,14133),(16915,14134),(16916,14135),(16917,14136),(16918,14140),(16919,14141),(16920,14142),(16921,14143),(16922,14144),(16923,14145),(16924,14146),(16925,14147),(16926,14148),(16927,14149),(16928,14150),(16929,14151),(16930,14152),(16931,14153),(16932,14154),(16933,14155),(16939,14157),(16940,14158),(16941,14159),(16943,14161),(16944,14162),(16945,14163),(16946,14164),(16947,14165),(16948,14167),(16950,14168),(16951,14169),(16952,14170),(16953,14171),(16954,14173),(16955,14174),(16956,14176),(16957,14177),(16958,14178),(16959,14181),(16960,14182),(16961,14183),(16962,14184),(16963,14185),(16964,14186),(16965,14187),(16966,14188),(16967,14189),(16968,14191),(16969,14195),(16970,14196),(16971,14197),(16972,14198),(16973,14199),(16976,14200),(16977,14202),(16978,14203),(16979,14204),(16980,14205),(16981,14209),(16982,14210),(16983,14211),(16984,14212),(16985,14213),(16986,14214),(16988,14216),(16989,14217),(16990,14219),(16991,14220),(16992,14221),(16993,14222),(16994,14223),(16995,14224),(16996,14225),(16997,14226),(16998,14227),(16999,14228),(17001,14229),(17004,14230),(17005,14232),(17006,14234),(17007,14235),(17008,14236),(17009,14237),(17011,14238),(17014,14239),(17015,14241),(17016,14243),(17017,14244),(17018,14245),(17019,14246),(17020,14247),(17021,14248),(17022,14249),(17024,14250),(17027,14251),(17028,14253),(17029,14255),(17030,14256),(17031,14257),(17032,14258),(17034,14259),(17037,14260),(17038,14262),(17039,14264),(17040,14265),(17042,14267),(17043,14268),(17044,14269),(17046,14270),(17048,14272),(17049,14273),(17052,14274),(17053,14276),(17054,14277),(17057,14278),(17058,14279),(17061,14280),(17062,14281),(17064,14285),(17065,14286),(17066,14287),(17067,14288),(17068,14289),(17070,14290),(17071,14291),(17072,14293),(17073,14296),(17074,14297),(17075,14298),(17076,14299),(17077,14300),(17078,14301),(17079,14302),(17081,14303),(17084,14304),(17085,14306),(17086,14308),(17087,14309),(17088,14310),(17089,14311),(17091,14312),(17094,14313),(17095,14315),(17096,14317),(17097,14318),(17098,14319),(17099,14320),(17100,14321),(17101,14322),(17102,14323),(17104,14324),(17107,14325),(17108,14327),(17109,14329),(17110,14330),(17111,14331),(17112,14332),(17114,14333),(17117,14334),(17118,14336),(17119,14338),(17120,14341),(17121,14342),(17122,14343),(17124,14344),(17125,14348),(17128,14349),(17135,14350),(17139,14351),(17148,14352),(17153,14353),(17157,14354),(17165,14355),(17176,14356),(17189,14357),(17191,14358),(17199,14359),(17202,14360),(17208,14361),(17212,14362),(17213,14363),(17218,14364),(17222,14365),(17228,14366),(17233,14367),(17237,14368),(17251,14369),(17253,14370),(17258,14371),(17260,14372),(17264,14373),(17271,14374),(17276,14375),(17282,14376),(17283,14377),(17284,14379),(17286,14380)]
if __name__ == '__main__':
    _run_main(main, 2)
