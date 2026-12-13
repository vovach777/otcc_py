#!/usr/bin/env python3
import bisect as _bisect, math as _math, os as _os, struct as _struct, sys as _sys
_len,_int,_float_t,_str_t,_bytes,_bytearray,_any,_tuple = len,int,float,str,bytes,bytearray,any,tuple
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
_SP = [4096]
_BRK = _STK_END
_FB = {}
_BM = 0
_FS = {}
_FE = {}

def _grow(need):
    global _MEM_RES
    if _MEM_MAX and need > _MEM_MAX:
        return 0
    cur = _len(_M)
    if need <= cur:
        return 1
    step = 262144 if cur < 4194304 else 2097152
    nl = (need + step - 1) & ~(step - 1)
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
    rem = nl - cur
    while rem >= 262144:
        _M.extend(_Z256)
        rem -= 262144
    if rem:
        _M.extend(_bytes(rem))
    return 1

def _rb(p): v = _M[p]; return v - 256 if v > 127 else v
def _wb(p, v): _M[p] = v & 255; return v
def _rB(p): return _M[p]
def _wB(p, v): _M[p] = v & 255; return v
def _rh(p): return _uh(_M, p)[0]
def _wh(p, v): _ph(_M, p, v); return v
def _rH(p): return _uH(_M, p)[0]
def _wH(p, v): _pH(_M, p, v); return v
def _ri(p): return _ui(_M, p)[0]
def _wi(p, v): _pi(_M, p, v); return v
def _rI(p): return _uI(_M, p)[0]
def _wI(p, v): _pI(_M, p, v); return v
def _rq(p): return _uq(_M, p)[0]
def _wq(p, v): _pq(_M, p, ((v & 18446744073709551615) ^ 9223372036854775808) - 9223372036854775808 if v > 9223372036854775807 else v); return v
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

__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_SP','_BRK','_FB','_BM','_FS','_FE','_STRS','_fbin','_fadd','_fdel','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']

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
        if 1 if u_cnt > 1 or l_cnt > 2 else 0:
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
    if_raw = _malloc(rcap * 4)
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
                fname = _malloc(256)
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
                pbuf = _malloc(512)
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
                _free(hbuf)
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
            hi64 = 0
            lo64 = 0
            ovf64 = 0
            is_hex_oct = 0
            if 1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and (1 if ((_ia6 := src_pos + 1), _ri(pool + _ia6 * 4) if cur_in_pool else _ri(src + _ia6 * 4))[-1] == 120 or ((_ia7 := src_pos + 1), _ri(pool + _ia7 * 4) if cur_in_pool else _ri(src + _ia7 * 4))[-1] == 88 else 0) else 0:
                is_hex_oct = 1
                pool_push(48)
                pool_push(120)
                src_pos += 2
                while 1 if src_pos < src_len and is_hex(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) else 0:
                    hd = hex_val(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                    pool_push(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
                    if v < 134217728:
                        v = v * 16 + hd
                    else:
                        v_v_ovf = 1
                    if hi64 >= 0x10000000:
                        ovf64 = 1
                    hi64 = _u32(hi64 << 4 | lo64 >> 28)
                    lo64 = _u32(lo64 << 4 | _u32(hd))
                    src_pos += 1
            elif 1 if (1 if (1 if c == 48 and src_pos + 1 < src_len else 0) and ((_ia8 := src_pos + 1), _ri(pool + _ia8 * 4) if cur_in_pool else _ri(src + _ia8 * 4))[-1] >= 48 else 0) and ((_ia9 := src_pos + 1), _ri(pool + _ia9 * 4) if cur_in_pool else _ri(src + _ia9 * 4))[-1] <= 55 else 0:
                is_hex_oct = 1
                pool_push(48)
                pool_push(111)
                src_pos += 1
                while 1 if (1 if src_pos < src_len and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) >= 48 else 0) and (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) <= 55 else 0:
                    od = (_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)) - 48
                    pool_push(_ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4))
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
                    dc = _ri(pool + src_pos * 4) if cur_in_pool else _ri(src + src_pos * 4)
                    if _ri(ch_cls + (dc & 255) * 4) != 2:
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
        _SP[0] = _sp0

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
            _wi(d + ((nd := nd + 1) - 1) * 4, 48 + _cmod(v, 10))
            v = _cdiv(v, 10)
        while nd > 0:
            nd -= 1
            sl_ch(_ri(d + nd * 4))
    finally:
        _SP[0] = _sp0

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
    _free(floc)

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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _ri(pool + name_off * 4) == 95 and _ri(pool + (name_off + 1) * 4) == 95 else 0) and _ri(pool + (name_off + 2) * 4) == 102 else 0) and _ri(pool + (name_off + 3) * 4) == 111 else 0) and _ri(pool + (name_off + 4) * 4) == 112 else 0) and _ri(pool + (name_off + 5) * 4) == 101 else 0) and _ri(pool + (name_off + 6) * 4) == 110 else 0) and _ri(pool + (name_off + 7) * 4) == 95 else 0) and _ri(pool + (name_off + 8) * 4) == 114 else 0) and _ri(pool + (name_off + 9) * 4) == 0 else 0:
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
                bind_names = _malloc(32 * 4)
                bind_exprs = _malloc(32 * 4)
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
    ce = _malloc(cap * 4)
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
            _L15_rhs = parse_assign()
            if 1 if (0 if in_sizeof else 1) and eu_has(eu_mod, n_eu_mod, name) else 0:
                warn_loc()
                _fprintf(stderr, "unsequenced modification and access to '")
                err_str(name)
                _fprintf(stderr, "'\n")
            _L16_rbt = expr_bt
            _L17_rprec = expr_prec
            _L18_rhr = expr_has_rng
            _L19_rlo = expr_lo
            _L20_rhi = expr_hi
            _L21_rdir = expr_dirty
            if op != 61:
                _L15_rhs = e_mat(_L15_rhs, _L17_rprec, _L16_rbt, _L21_rdir)
                _L17_rprec = expr_prec
                _L21_rdir = 0
            _L22_lesc = is_loc_esc(name)
            lpk = is_sym_ptr(name)
            ldim = get_sym_dim(name)
            lpta = get_sym_pta(name)
            lbt = get_sym_bt(name)
            lu = 1 if (1 if lpk == 0 and bt_is_uns(lbt) else 0) else 0
            ln = bt_bits(lbt)
            _L23_do_t = 1 if (1 if (1 if opt_trap and lpk == 0 else 0) and (0 if lu else 1) else 0) else 0
            snr = 1 if (1 if (1 if (0 if lu else 1) and lpk == 0 else 0) and needs_conv(bt_uac(lbt, _L16_rbt), lbt) else 0) else 0
            if _L22_lesc:
                _L24_ech_c = 113 if lpk else bt_rw_ch(0, lbt)
                o_ch(95)
                o_ch(119)
                o_ch(_L24_ech_c)
                o_ch(40)
                print_py_ident(name)
                o_str(_str(b", "))
                if op == 61:
                    if lpk == 0:
                        o_conv_to(_L15_rhs, _L17_rprec, _L16_rbt, _L21_rdir, _L18_rhr, _L19_rlo, _L20_rhi, lbt)
                    else:
                        _L15_rhs = e_mat(_L15_rhs, _L17_rprec, _L16_rbt, _L21_rdir)
                        print_ebuf(_L15_rhs)
                else:
                    lhs_e = epos
                    ech(95)
                    ech(114)
                    ech(_L24_ech_c)
                    ech(40)
                    e_py_ident(name)
                    ech(41)
                    eend()
                    if 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L16_rbt) else 0) else 0) and (1 if op >= 30 and op <= 33 else 0) else 0:
                        ubt = bt_uac(lbt, _L16_rbt)
                        le = e_conv_to(lhs_e, 100, lbt, 0, 0, 0, 0, ubt)
                        lp2 = expr_prec
                        re = e_conv_to(_L15_rhs, _L17_rprec, _L16_rbt, 0, 0, 0, 0, ubt)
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
                        _L25_step = ptr_elem_bytes(lpk, ldim, lpta)
                        print_ebuf(lhs_e)
                        o_str(_str(b" + "))
                        o_mul_stride(_L15_rhs, _L17_rprec, _L25_step)
                    elif 1 if op == 31 and lpk != 0 else 0:
                        _L26_step = ptr_elem_bytes(lpk, ldim, lpta)
                        print_ebuf(lhs_e)
                        o_str(_str(b" - "))
                        if _L26_step > 1:
                            o_mul_stride(_L15_rhs, _L17_rprec, _L26_step)
                        elif _L17_rprec < 11:
                            o_ch(40)
                            print_ebuf(_L15_rhs)
                            o_ch(41)
                        else:
                            print_ebuf(_L15_rhs)
                    else:
                        _L27_raw = epos
                        _L28_rawp = 10
                        if op == 30:
                            ecopy(lhs_e)
                            e_s4(32, 43, 32, 0)
                            ecopy_p(_L15_rhs, _L17_rprec, 11)
                            _L28_rawp = 10
                        elif op == 31:
                            ecopy(lhs_e)
                            e_s4(32, 45, 32, 0)
                            ecopy_p(_L15_rhs, _L17_rprec, 11)
                            _L28_rawp = 10
                        elif op == 32:
                            ecopy(lhs_e)
                            e_s4(32, 42, 32, 0)
                            ecopy_p(_L15_rhs, _L17_rprec, 12)
                            _L28_rawp = 11
                        elif op == 33:
                            e_s6(95, 99, 100, 105, 118, 40)
                            ecopy(lhs_e)
                            ech(44)
                            ech(32)
                            ecopy(_L15_rhs)
                            ech(41)
                            _L28_rawp = 100
                        elif op == 34:
                            e_s6(95, 99, 109, 111, 100, 40)
                            ecopy(lhs_e)
                            ech(44)
                            ech(32)
                            ecopy(_L15_rhs)
                            ech(41)
                            _L28_rawp = 100
                        elif op == 35:
                            ecopy(lhs_e)
                            e_s4(32, 60, 60, 32)
                            ecopy_p(_L15_rhs, _L17_rprec, 10)
                            _L28_rawp = 9
                        elif op == 36:
                            ecopy(lhs_e)
                            e_s4(32, 62, 62, 32)
                            ecopy_p(_L15_rhs, _L17_rprec, 10)
                            _L28_rawp = 9
                        elif op == 141:
                            ecopy(lhs_e)
                            e_s4(32, 38, 32, 0)
                            ecopy_p(_L15_rhs, _L17_rprec, 8)
                            _L28_rawp = 8
                        elif op == 142:
                            ecopy(lhs_e)
                            e_s4(32, 124, 32, 0)
                            ecopy_p(_L15_rhs, _L17_rprec, 6)
                            _L28_rawp = 6
                        else:
                            ecopy(lhs_e)
                            e_s4(32, 94, 32, 0)
                            ecopy_p(_L15_rhs, _L17_rprec, 7)
                            _L28_rawp = 7
                        eend()
                        if 1 if _L23_do_t and (1 if (1 if (1 if op == 30 or op == 31 else 0) or op == 32 else 0) or op == 33 else 0) else 0:
                            if ln == 32:
                                o_str(_str(b"_chk32("))
                            else:
                                o_str(_str(b"_chks("))
                            print_ebuf(_L27_raw)
                            if ln != 32:
                                o_str(_str(b", "))
                                o_int(ln)
                            o_ch(41)
                        elif 1 if _L23_do_t and (1 if op == 35 or op == 36 else 0) else 0:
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
                            print_ebuf(_L15_rhs)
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
                            print_ebuf(_L15_rhs)
                            o_str(_str(b", "))
                            o_int(ln)
                            o_ch(41)
                        elif 1 if (1 if lu and op != 141 else 0) or snr else 0:
                            o_wrap_bt(_L27_raw, _L28_rawp, lbt)
                        else:
                            print_ebuf(_L27_raw)
                o_ch(41)
                return
            print_py_ident(name)
            if op == 61:
                if lpk == 0:
                    o_str(_str(b" = "))
                    o_conv_to(_L15_rhs, _L17_rprec, _L16_rbt, _L21_rdir, _L18_rhr, _L19_rlo, _L20_rhi, lbt)
                    s_li = find_loc(name)
                    if 1 if s_li >= 0 and is_ssa_loc(name) else 0:
                        if 1 if (1 if _L18_rhr and (0 if _L21_rdir else 1) else 0) and (1 if (0 if needs_conv(_L16_rbt, lbt) else 1) or rng_fits_bt(_L19_rlo, _L20_rhi, lbt) else 0) else 0:
                            _wi(loc_has_rng + s_li * 4, 1)
                            _wi(loc_rlo + s_li * 4, _L19_rlo if _L19_rlo < 0 else 0)
                            _wi(loc_rhi + s_li * 4, _L20_rhi if _L20_rhi > 0 else 0)
                        elif bt_has_safe_rng(lbt):
                            _wi(loc_has_rng + s_li * 4, 1)
                            _wi(loc_rlo + s_li * 4, bt_rng_lo(lbt))
                            _wi(loc_rhi + s_li * 4, bt_rng_hi(lbt))
                        else:
                            _wi(loc_has_rng + s_li * 4, 0)
                else:
                    _L15_rhs = e_mat(_L15_rhs, _L17_rprec, _L16_rbt, _L21_rdir)
                    o_str(_str(b" = "))
                    print_ebuf(_L15_rhs)
            elif 1 if (1 if lpk == 0 and (1 if bt_is_fp(lbt) or bt_is_fp(_L16_rbt) else 0) else 0) and (1 if op >= 30 and op <= 33 else 0) else 0:
                _L29_ubt = bt_uac(lbt, _L16_rbt)
                _L30_le = epos
                e_py_ident(name)
                eend()
                _L30_le = e_conv_to(_L30_le, 100, lbt, 0, 0, 0, 0, _L29_ubt)
                _L31_lp2 = expr_prec
                _L32_re = e_conv_to(_L15_rhs, _L17_rprec, _L16_rbt, 0, 0, 0, 0, _L29_ubt)
                _L33_rp2 = expr_prec
                _L34_raw = epos
                _L35_rawp = 10
                _L36_w32 = 1 if (1 if _L29_ubt == 8 and (0 if opt_float_eval_double else 1) else 0) else 0
                if op == 30:
                    if _L36_w32:
                        e_s4(95, 102, 51, 50)
                        ech(40)
                    ecopy_p(_L30_le, _L31_lp2, 10)
                    e_s4(32, 43, 32, 0)
                    ecopy_p(_L32_re, _L33_rp2, 11)
                    if _L36_w32:
                        ech(41)
                        _L35_rawp = 100
                    else:
                        _L35_rawp = 10
                elif op == 31:
                    if _L36_w32:
                        e_s4(95, 102, 51, 50)
                        ech(40)
                    ecopy_p(_L30_le, _L31_lp2, 10)
                    e_s4(32, 45, 32, 0)
                    ecopy_p(_L32_re, _L33_rp2, 11)
                    if _L36_w32:
                        ech(41)
                        _L35_rawp = 100
                    else:
                        _L35_rawp = 10
                elif op == 32:
                    if _L36_w32:
                        e_s4(95, 102, 51, 50)
                        ech(40)
                    ecopy_p(_L30_le, _L31_lp2, 11)
                    e_s4(32, 42, 32, 0)
                    ecopy_p(_L32_re, _L33_rp2, 12)
                    if _L36_w32:
                        ech(41)
                        _L35_rawp = 100
                    else:
                        _L35_rawp = 11
                else:
                    if 1 if _L29_ubt == 9 or opt_float_eval_double else 0:
                        e_s6(95, 102, 100, 105, 118, 40)
                        ecopy(_L30_le)
                        ech(44)
                        ech(32)
                        ecopy(_L32_re)
                        ech(41)
                        _L35_rawp = 100
                    else:
                        e_s6(95, 102, 100, 105, 118, 51)
                        e_s4(50, 40, 0, 0)
                        ecopy(_L30_le)
                        ech(44)
                        ech(32)
                        ecopy(_L32_re)
                        ech(41)
                        _L35_rawp = 100
                eend()
                o_str(_str(b" = "))
                o_conv_to(_L34_raw, _L35_rawp, _L29_ubt, 0, 0, 0, 0, lbt)
            elif op == 30:
                if lpk != 0:
                    _L37_step = ptr_elem_bytes(lpk, ldim, lpta)
                    o_str(_str(b" += "))
                    o_mul_stride(_L15_rhs, _L17_rprec, _L37_step)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" + "))
                    if _L17_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" + "))
                    if _L17_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L23_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    o_str(_str(b" + "))
                    print_ebuf(_L15_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" += "))
                    print_ebuf(_L15_rhs)
            elif op == 31:
                if lpk != 0:
                    _L38_step = ptr_elem_bytes(lpk, ldim, lpta)
                    o_str(_str(b" -= "))
                    o_mul_stride(_L15_rhs, _L17_rprec, _L38_step)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" - "))
                    if _L17_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" - "))
                    if _L17_rprec < 11:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L23_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    o_str(_str(b" - "))
                    print_ebuf(_L15_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" -= "))
                    print_ebuf(_L15_rhs)
            elif op == 32:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" * "))
                    if _L17_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" * "))
                    if _L17_rprec < 12:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                elif _L23_do_t:
                    if ln == 32:
                        o_str(_str(b" = _chk32("))
                    else:
                        o_str(_str(b" = _chks("))
                    print_py_ident(name)
                    o_str(_str(b" * "))
                    print_ebuf(_L15_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                else:
                    o_str(_str(b" *= "))
                    print_ebuf(_L15_rhs)
            elif op == 33:
                _L39_raw = epos
                e_s6(95, 99, 100, 105, 118, 40)
                e_py_ident(name)
                ech(44)
                ech(32)
                ecopy(_L15_rhs)
                ech(41)
                eend()
                if _L23_do_t:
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
                ecopy(_L15_rhs)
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
                    print_ebuf(_L15_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" << "))
                    if _L17_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif _L23_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shl32("))
                    else:
                        o_str(_str(b" = _shls("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L15_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" << "))
                    if _L17_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" <<= "))
                    print_ebuf(_L15_rhs)
            elif op == 36:
                if 1 if lu and opt_trap else 0:
                    o_str(_str(b" = _shru("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L15_rhs)
                    o_str(_str(b", "))
                    o_int(ln)
                    o_ch(41)
                elif _L23_do_t:
                    if ln == 32:
                        o_str(_str(b" = _shr32("))
                    else:
                        o_str(_str(b" = _shrs("))
                    print_py_ident(name)
                    o_str(_str(b", "))
                    print_ebuf(_L15_rhs)
                    if ln != 32:
                        o_str(_str(b", "))
                        o_int(ln)
                    o_ch(41)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" >> "))
                    if _L17_rprec < 10:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" >>= "))
                    print_ebuf(_L15_rhs)
            elif op == 141:
                if snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" & "))
                    if _L17_rprec < 8:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" &= "))
                    print_ebuf(_L15_rhs)
            elif op == 142:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" | "))
                    if _L17_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" | "))
                    if _L17_rprec < 6:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" |= "))
                    print_ebuf(_L15_rhs)
            else:
                if lu:
                    o_str(_str(b" = ("))
                    print_py_ident(name)
                    o_str(_str(b" ^ "))
                    if _L17_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                elif snr:
                    o_str(_str(b" = (("))
                    print_py_ident(name)
                    o_str(_str(b" ^ "))
                    if _L17_rprec < 7:
                        o_ch(40)
                        print_ebuf(_L15_rhs)
                        o_ch(41)
                    else:
                        print_ebuf(_L15_rhs)
                    o_str(_str(b") & "))
                    o_mask(ln)
                    o_str(_str(b" ^ "))
                    o_signbit(ln)
                    o_str(_str(b") - "))
                    o_signbit(ln)
                else:
                    o_str(_str(b" ^= "))
                    print_ebuf(_L15_rhs)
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
        cond_save = _malloc((clen + 1) * 4)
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
                    o_int(_ri(sw_st + (sw_sp - 2) * 4))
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
                        kd_arr = _salloc(64)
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
        _SP[0] = _sp0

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

def prescan_is_heap_id(st, ln):
    if 1 if (1 if (1 if (1 if ln == 4 and _ri(src + st * 4) == 102 else 0) and _ri(src + (st + 1) * 4) == 114 else 0) and _ri(src + (st + 2) * 4) == 101 else 0) and _ri(src + (st + 3) * 4) == 101 else 0:
        return 1
    if 1 if (1 if (1 if (1 if (1 if (1 if ln == 6 and _ri(src + st * 4) == 109 else 0) and _ri(src + (st + 1) * 4) == 97 else 0) and _ri(src + (st + 2) * 4) == 108 else 0) and _ri(src + (st + 3) * 4) == 108 else 0) and _ri(src + (st + 4) * 4) == 111 else 0) and _ri(src + (st + 5) * 4) == 99 else 0:
        return 1
    if 1 if (1 if (1 if (1 if (1 if (1 if ln == 6 and _ri(src + st * 4) == 99 else 0) and _ri(src + (st + 1) * 4) == 97 else 0) and _ri(src + (st + 2) * 4) == 108 else 0) and _ri(src + (st + 3) * 4) == 108 else 0) and _ri(src + (st + 4) * 4) == 111 else 0) and _ri(src + (st + 5) * 4) == 99 else 0:
        return 1
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if ln == 7 and _ri(src + st * 4) == 114 else 0) and _ri(src + (st + 1) * 4) == 101 else 0) and _ri(src + (st + 2) * 4) == 97 else 0) and _ri(src + (st + 3) * 4) == 108 else 0) and _ri(src + (st + 4) * 4) == 108 else 0) and _ri(src + (st + 5) * 4) == 111 else 0) and _ri(src + (st + 6) * 4) == 99 else 0:
        return 1
    return 0

def prescan_float_usage():
    global has_float, has_fp, has_heap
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
            if prescan_is_heap_id(st, p - st):
                has_heap = 1
            if 1 if (1 if (1 if (1 if (1 if (1 if (1 if p - st == 7 and _ri(src + st * 4) == 105 else 0) and _ri(src + (st + 1) * 4) == 110 else 0) and _ri(src + (st + 2) * 4) == 99 else 0) and _ri(src + (st + 3) * 4) == 108 else 0) and _ri(src + (st + 4) * 4) == 117 else 0) and _ri(src + (st + 5) * 4) == 100 else 0) and _ri(src + (st + 6) * 4) == 101 else 0:
                _L1_q = p
                while 1 if _L1_q < src_len and (1 if _ri(src + _L1_q * 4) == 32 or _ri(src + _L1_q * 4) == 9 else 0) else 0:
                    _L1_q += 1
                if 1 if _L1_q < src_len and _ri(src + _L1_q * 4) == 34 else 0:
                    has_heap = 1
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
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3): return _uf(b, o)[0]\n")
        _printf("    _mem_err(p, bid, o, 4, 0)\n")
        _printf("def _wf(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3):\n")
        _printf("            try: _pf(b, o, v); return _uf(b, o)[0]\n")
        _printf("            except (_OverflowError, _serr): v = _INF if v > 0 else _NINF; _pf(b, o, v); return v\n")
        _printf("    _mem_err(p, bid, o, 4, 1)\n")
        _printf("def _rF(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o and o + 8 <= _len(b) and not (o & 7): return _ud(b, o)[0]\n")
        _printf("    _mem_err(p, bid, o, 8, 0)\n")
        _printf("def _wF(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 8 <= _len(b) and not (o & 7): _pd(b, o, v); return _float_t(v)\n")
        _printf("    _mem_err(p, bid, o, 8, 1)\n")
    else:
        _printf("def _rf(p): return _uf(_M, p)[0]\n")
        _printf("def _wf(p, v):\n")
        _printf("    try: _pf(_M, p, v); return _uf(_M, p)[0]\n")
        _printf("    except (_OverflowError, _serr): v = _INF if v > 0 else _NINF; _pf(_M, p, v); return v\n")
        _printf("def _rF(p): return _ud(_M, p)[0]\n")
        _printf("def _wF(p, v): _pd(_M, p, v); return _float_t(v)\n")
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
    _printf("_len,_int,_float_t,_str_t,_bytes,_bytearray,_any,_tuple = len,int,float,str,bytes,bytearray,any,tuple\n")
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
        _printf("_LIVE = {}\n\n")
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
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o and o + 2 <= _len(b) and not (o & 1): return _uh(b, o)[0]\n")
        _printf("    _mem_err(p, bid, o, 2, 0)\n")
        _printf("def _wh(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 2 <= _len(b) and not (o & 1): _ph(b, o, v); return v\n")
        _printf("    _mem_err(p, bid, o, 2, 1)\n")
        _printf("def _rH(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o and o + 2 <= _len(b) and not (o & 1): return _uH(b, o)[0]\n")
        _printf("    _mem_err(p, bid, o, 2, 0)\n")
        _printf("def _wH(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 2 <= _len(b) and not (o & 1): _pH(b, o, v); return v\n")
        _printf("    _mem_err(p, bid, o, 2, 1)\n")
        _printf("def _ri(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3): return _ui(b, o)[0]\n")
        _printf("    _mem_err(p, bid, o, 4, 0)\n")
        _printf("def _wi(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3): _pi(b, o, v); return v\n")
        _printf("    _mem_err(p, bid, o, 4, 1)\n")
        _printf("def _rI(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3): return _uI(b, o)[0]\n")
        _printf("    _mem_err(p, bid, o, 4, 0)\n")
        _printf("def _wI(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3): _pI(b, o, v); return v\n")
        _printf("    _mem_err(p, bid, o, 4, 1)\n")
        _printf("def _rq(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o and o + 8 <= _len(b) and not (o & 7): return _uq(b, o)[0]\n")
        _printf("    _mem_err(p, bid, o, 8, 0)\n")
        _printf("def _wq(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 8 <= _len(b) and not (o & 7):\n")
        _printf("            _pq(b, o, ((v & 18446744073709551615) ^ 9223372036854775808) - 9223372036854775808 if v > 9223372036854775807 else v); return v\n")
        _printf("    _mem_err(p, bid, o, 8, 1)\n")
        _printf("def _rQ(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o and o + 8 <= _len(b) and not (o & 7): return _uQ(b, o)[0]\n")
        _printf("    _mem_err(p, bid, o, 8, 0)\n")
        _printf("def _wQ(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 8 <= _len(b) and not (o & 7): _pQ(b, o, v & 18446744073709551615); return v\n")
        _printf("    _mem_err(p, bid, o, 8, 1)\n\n")
        _printf("def _alloc(n, kind, ln=0):\n")
        _printf("    sz = n if n > 0 else 0\n")
        _printf("    _asan_mem_chk(sz, kind)\n")
        _printf("    buf = _bytearray(sz)\n")
        _printf("    bid = _len(_BLK)\n")
        _printf("    _BLK.append(buf)\n")
        _printf("    _BKIND.append(kind)\n")
        _printf("    _BINFO.append((sz, ln))\n")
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
        _printf("_SP = [4096]\n")
        _printf("_BRK = _STK_END\n")
        if has_heap:
            _printf("_FB = {}\n")
            _printf("_BM = 0\n")
            _printf("_FS = {}\n")
            _printf("_FE = {}\n")
        _printf("\n")
        _printf("def _grow(need):\n")
        _printf("    global _MEM_RES\n")
        _printf("    if _MEM_MAX and need > _MEM_MAX:\n")
        _printf("        return 0\n")
        _printf("    cur = _len(_M)\n")
        _printf("    if need <= cur:\n")
        _printf("        return 1\n")
        _printf("    step = 262144 if cur < 4194304 else 2097152\n")
        _printf("    nl = (need + step - 1) & ~(step - 1)\n")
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
        _printf("    rem = nl - cur\n")
        _printf("    while rem >= 262144:\n")
        _printf("        _M.extend(_Z256)\n")
        _printf("        rem -= 262144\n")
        _printf("    if rem:\n")
        _printf("        _M.extend(_bytes(rem))\n")
        _printf("    return 1\n\n")
        _printf("def _rb(p): v = _M[p]; return v - 256 if v > 127 else v\n")
        _printf("def _wb(p, v): _M[p] = v & 255; return v\n")
        _printf("def _rB(p): return _M[p]\n")
        _printf("def _wB(p, v): _M[p] = v & 255; return v\n")
        _printf("def _rh(p): return _uh(_M, p)[0]\n")
        _printf("def _wh(p, v): _ph(_M, p, v); return v\n")
        _printf("def _rH(p): return _uH(_M, p)[0]\n")
        _printf("def _wH(p, v): _pH(_M, p, v); return v\n")
        _printf("def _ri(p): return _ui(_M, p)[0]\n")
        _printf("def _wi(p, v): _pi(_M, p, v); return v\n")
        _printf("def _rI(p): return _uI(_M, p)[0]\n")
        _printf("def _wI(p, v): _pI(_M, p, v); return v\n")
        _printf("def _rq(p): return _uq(_M, p)[0]\n")
        _printf("def _wq(p, v): _pq(_M, p, ((v & 18446744073709551615) ^ 9223372036854775808) - 9223372036854775808 if v > 9223372036854775807 else v); return v\n")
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
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_HEAP_USED','_MEM_RES','_MEM_SINCE','_MEM_AV','_MEM_AV0','_mem_avail','_asan_mem_chk','_STK_SZ','_STK_USED','_BLK','_STRS','_BKIND','_BINFO','_LIVE','_mem_err','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_sfree','_slot','_str','_malloc','_calloc','_realloc','_free','_check_leaks','_pchk2','_plt','_ple','_pgt','_pge','_pdiff_t','_bchk','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']\n\n")
    elif has_heap:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_SP','_BRK','_FB','_BM','_FS','_FE','_STRS','_fbin','_fadd','_fdel','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_SP','_BRK','_STRS','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_galloc','_salloc','_slot','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_math','_float_t','_any','_tuple','_cstr','_cstr_b','_CRT_FMT_CACHE_MAX','_CRT_FMT_CACHE','_CRT_S_F64_PACK','_CRT_S_U64_UNPACK','_crt_on_error','_crt_hex_round_up','_crt_hex_float','_crt_pad_raw','_crt_pad_num_parts','_crt_parse_fmt','_crt_format_parsed','_crt_format_c','_fmt_c','_printf','_fprintf','_scanf','_exit','_link','_run_main']\n\n")

def build_dead_to():
    global dead_to, dead_ready
    if dead_ready:
        _free(dead_to)
    dead_to = _malloc((out_len + 1) * 4 & 0xffffffffffffffff)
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
    if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if u_str or u_rb else 0) or u_wb else 0) or u_rB else 0) or u_wB else 0) or u_rh else 0) or u_wh else 0) or u_rH else 0) or u_wH else 0) or u_ri else 0) or u_wi else 0) or u_rI else 0) or u_wI else 0) or u_rq else 0) or u_wq else 0) or u_rQ else 0) or u_wQ else 0) or u_galloc else 0) or u_salloc else 0) or u_slot else 0) or u_malloc else 0) or u_calloc else 0) or u_realloc else 0) or u_memcpy else 0) or u_memmove else 0) or u_memset else 0) or u_cstr else 0) or u_fopen else 0) or u_argv else 0) or has_fp else 0:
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
    _printf("_len,_int,_float_t,_str_t,_bytes,_bytearray,_any,_tuple,_isinstance,_hasattr,_chr,_ord,_format,_open,_frozenset,_min,_enumerate,_RuntimeError,_OSError,_ValueError,_IndexError,_BrokenPipeError,_KeyboardInterrupt,_TypeError,_Exception=len,int,float,str,bytes,bytearray,any,tuple,isinstance,hasattr,chr,ord,format,open,frozenset,min,enumerate,RuntimeError,OSError,ValueError,IndexError,BrokenPipeError,KeyboardInterrupt,TypeError,Exception\n")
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
        _printf("_HEAP_MAX=%d*1048576;_STK_SZ=%d*1048576;_STK_END=4096+_STK_SZ;_MEM_MAX=(_STK_END+_HEAP_MAX) if _HEAP_MAX else 0;_MEM_RES=%d;_MEM_NO=[0];_MEM_AV0=[-2];_M=_bytearray(65536);_Z256=_bytes(262144);_SP=[4096];_BRK=_STK_END;_STRS={}\n", opt_heap_mb, opt_stack_mb, opt_mem_reserve_mb * 1048576 if opt_mem_reserve_mb >= 0 else -1)
        _printf("def _mem_avail():\n p=_os.environ.get('OTCC_MEMINFO','/proc/meminfo')\n if not p:return -1\n try:\n  with _open(p,'r') as f:\n   for l in f:\n    if l.startswith('MemAvailable:'):return _int(l.split()[1])*1024\n except (_OSError,_ValueError,_IndexError):pass\n return -1\n")
        _printf("def _grow(nd):\n global _MEM_RES\n if _MEM_MAX and nd>_MEM_MAX:return 0\n c=_len(_M)\n if nd<=c:return 1\n st=262144 if c<4194304 else 2097152;nl=(nd+st-1)&~(st-1)\n if _MEM_MAX and nl>_MEM_MAX:nl=_MEM_MAX\n if not _MEM_NO[0]:\n  av=_mem_avail()\n  if av<0:_MEM_NO[0]=1\n  else:\n   if _MEM_AV0[0]==-2:_MEM_AV0[0]=av\n   if _MEM_RES<0:r=av//10;_MEM_RES=r if r>33554432 else 33554432\n   ef=av-(c-65536) if ('OTCC_MEMINFO' in _os.environ and av==_MEM_AV0[0]) else av\n   if ef-(nl-c)<_MEM_RES:\n    if ef-(nd-c)<_MEM_RES:return 0\n    nl=nd\n r=nl-c\n while r>=262144:_M.extend(_Z256);r-=262144\n if r:_M.extend(_bytes(r))\n return 1\n")
        if u_heap:
            _printf("_FB={};_BM=0;_FS={};_FE={}\n")
            _printf("def _fbin(sz):\n if sz<256:return(sz>>4)-2\n fl=sz.bit_length()-1;return 14+((fl-8)<<3)+((sz>>(fl-3))&7)\n")
            _printf("def _fadd(blk,tot):\n global _BM\n _FS[blk]=tot;_FE[blk+tot]=blk;i=_fbin(tot);b=_FB.get(i)\n if b is None:_FB[i]={blk:1}\n else:b[blk]=1\n _BM|=1<<i\n")
            _printf("def _fdel(blk,tot):\n global _BM\n del _FS[blk];del _FE[blk+tot];i=_fbin(tot);b=_FB[i];del b[blk]\n if not b:_BM&=~(1<<i)\n")
            _printf("def _alloc(n):\n global _BRK,_BM\n tot=((n+15)&~15)+16 if n>0 else 32\n si=(tot>>4)-2 if tot<256 else _fbin(tot+(1<<(tot.bit_length()-4))-1)\n m=_BM>>si\n if m:\n  bi=si+(m&-m).bit_length()-1;b=_FB[bi];blk=b.popitem()[0]\n  if not b:_BM&=~(1<<bi)\n  ftot=_FS.pop(blk);del _FE[blk+ftot];rem=ftot-tot\n  if rem>=32:_fadd(blk+tot,rem);ftot=tot\n  _pq(_M,blk,ftot);return blk+16\n nd=_BRK+tot\n if not _grow(nd):return 0\n blk=_BRK;_pq(_M,blk,tot);_BRK=nd;return blk+16\n")
        _printf("def _galloc(n):\n global _BRK\n tot=((n+15)&~15)+16 if n>0 else 32;nd=_BRK+tot\n if not _grow(nd):return 0\n blk=_BRK;_pq(_M,blk,tot);_BRK=nd;return blk+16\n")
        if 1 if u_salloc or u_slot else 0:
            _printf("def _salloc(n,_x=None):\n p=_SP[0];np=p+(((n+15)&~15) if n>0 else 16)\n if np>_STK_END:raise _Exception('stack overflow')\n if np>_len(_M) and not _grow(np):raise _Exception('stack overflow')\n _SP[0]=np\n if n>0:_M[p:p+n]=_bytes(n)\n return p\n")
        _printf("def _rb(p):v=_M[p];return v-256 if v>127 else v\n")
        _printf("def _wb(p,v):_M[p]=v&255;return v\n")
        _printf("def _rB(p):return _M[p]\n")
        _printf("def _wB(p,v):_M[p]=v&255;return v\n")
        _printf("def _rh(p):return _uh(_M,p)[0]\n")
        _printf("def _wh(p,v):_ph(_M,p,v);return v\n")
        _printf("def _rH(p):return _uH(_M,p)[0]\n")
        _printf("def _wH(p,v):_pH(_M,p,v);return v\n")
        _printf("def _ri(p):return _ui(_M,p)[0]\n")
        _printf("def _wi(p,v):_pi(_M,p,v);return v\n")
        _printf("def _rI(p):return _uI(_M,p)[0]\n")
        _printf("def _wI(p,v):_pI(_M,p,v);return v\n")
        _printf("def _rq(p):return _uq(_M,p)[0]\n")
        _printf("def _wq(p,v):_pq(_M,p,((v&18446744073709551615)^9223372036854775808)-9223372036854775808 if v>9223372036854775807 else v);return v\n")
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
    if 1 if (1 if (1 if argc >= 2 and _rb(_rq(argv + 1 * 8) + 0) == 45 else 0) and _rb(_rq(argv + 1 * 8) + 1) == 45 else 0) and _rb(_rq(argv + 1 * 8) + 2) == 101 else 0:
        ei = 2
        has_heap = 1
        while ei < argc:
            if 1 if (1 if _rb(_rq(argv + ei * 8) + 0) == 45 and _rb(_rq(argv + ei * 8) + 1) == 45 else 0) and _rb(_rq(argv + ei * 8) + 2) == 110 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ei * 8) + 0) == 45 and _rb(_rq(argv + ei * 8) + 1) == 45 else 0) and _rb(_rq(argv + ei * 8) + 2) == 97 else 0) and _rb(_rq(argv + ei * 8) + 3) == 115 else 0) and _rb(_rq(argv + ei * 8) + 4) == 97 else 0) and _rb(_rq(argv + ei * 8) + 5) == 110 else 0) and _rb(_rq(argv + ei * 8) + 6) == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ei * 8) + 0) == 45 and _rb(_rq(argv + ei * 8) + 1) == 102 else 0) and _rb(_rq(argv + ei * 8) + 2) == 115 else 0) and _rb(_rq(argv + ei * 8) + 3) == 97 else 0) and _rb(_rq(argv + ei * 8) + 4) == 110 else 0) and _rb(_rq(argv + ei * 8) + 5) == 105 else 0) and _rb(_rq(argv + ei * 8) + 6) == 116 else 0) and _rb(_rq(argv + ei * 8) + 7) == 105 else 0) and _rb(_rq(argv + ei * 8) + 8) == 122 else 0) and _rb(_rq(argv + ei * 8) + 9) == 101 else 0) and _rb(_rq(argv + ei * 8) + 10) == 61 else 0) and _rb(_rq(argv + ei * 8) + 11) == 97 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ei * 8) + 0) == 45 and _rb(_rq(argv + ei * 8) + 1) == 45 else 0) and _rb(_rq(argv + ei * 8) + 2) == 104 else 0) and _rb(_rq(argv + ei * 8) + 3) == 101 else 0) and _rb(_rq(argv + ei * 8) + 4) == 97 else 0) and _rb(_rq(argv + ei * 8) + 5) == 112 else 0) and _rb(_rq(argv + ei * 8) + 6) == 61 else 0:
                hv = 0
                hk = 7
                while 1 if _rb(_rq(argv + ei * 8) + hk) >= 48 and _rb(_rq(argv + ei * 8) + hk) <= 57 else 0:
                    hv = hv * 10 + (_rb(_rq(argv + ei * 8) + hk) - 48)
                    hk += 1
                if 1 if hv >= 1 and _rb(_rq(argv + ei * 8) + hk) == 0 else 0:
                    opt_heap_mb = hv
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ei * 8) + 0) == 45 and _rb(_rq(argv + ei * 8) + 1) == 45 else 0) and _rb(_rq(argv + ei * 8) + 2) == 115 else 0) and _rb(_rq(argv + ei * 8) + 3) == 116 else 0) and _rb(_rq(argv + ei * 8) + 4) == 97 else 0) and _rb(_rq(argv + ei * 8) + 5) == 99 else 0) and _rb(_rq(argv + ei * 8) + 6) == 107 else 0) and _rb(_rq(argv + ei * 8) + 7) == 61 else 0:
                sv = 0
                sk = 8
                while 1 if _rb(_rq(argv + ei * 8) + sk) >= 48 and _rb(_rq(argv + ei * 8) + sk) <= 57 else 0:
                    sv = sv * 10 + (_rb(_rq(argv + ei * 8) + sk) - 48)
                    sk += 1
                if 1 if sv >= 1 and _rb(_rq(argv + ei * 8) + sk) == 0 else 0:
                    opt_stack_mb = sv
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ei * 8) + 0) == 45 and _rb(_rq(argv + ei * 8) + 1) == 45 else 0) and _rb(_rq(argv + ei * 8) + 2) == 109 else 0) and _rb(_rq(argv + ei * 8) + 3) == 101 else 0) and _rb(_rq(argv + ei * 8) + 4) == 109 else 0) and _rb(_rq(argv + ei * 8) + 5) == 45 else 0) and _rb(_rq(argv + ei * 8) + 6) == 114 else 0) and _rb(_rq(argv + ei * 8) + 7) == 101 else 0) and _rb(_rq(argv + ei * 8) + 8) == 115 else 0) and _rb(_rq(argv + ei * 8) + 9) == 101 else 0) and _rb(_rq(argv + ei * 8) + 10) == 114 else 0) and _rb(_rq(argv + ei * 8) + 11) == 118 else 0) and _rb(_rq(argv + ei * 8) + 12) == 101 else 0) and _rb(_rq(argv + ei * 8) + 13) == 61 else 0:
                rv = 0
                rk = 14
                if 1 if _rb(_rq(argv + ei * 8) + rk) >= 48 and _rb(_rq(argv + ei * 8) + rk) <= 57 else 0:
                    while 1 if _rb(_rq(argv + ei * 8) + rk) >= 48 and _rb(_rq(argv + ei * 8) + rk) <= 57 else 0:
                        rv = rv * 10 + (_rb(_rq(argv + ei * 8) + rk) - 48)
                        rk += 1
                    if _rb(_rq(argv + ei * 8) + rk) == 0:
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
        _wi(glb_hhead + hi * 4, -1)
        _wi(fn_hhead + hi * 4, -1)
        _wi(id_hhead + hi * 4, -1)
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
        _wi(scan_hhead + _L1_hi * 4, -1)
        _L1_hi += 1
    ch_cls = _malloc(256 * 4)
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
    _wi(dim_len + 0 * 4, 0)
    _wi(dim_stride + 0 * 4, 1)
    _wi(dim_next + 0 * 4, 0)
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
        if 1 if (1 if _rb(_rq(argv + ai * 8) + 0) == 45 and _rb(_rq(argv + ai * 8) + 1) == 45 else 0) and _rb(_rq(argv + ai * 8) + 2) == 0 else 0:
            run_argv_idx = ai + 1
            break
        if 1 if _rb(_rq(argv + ai * 8) + 0) == 45 and _rb(_rq(argv + ai * 8) + 1) == 45 else 0:
            if 1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 104 and _rb(_rq(argv + ai * 8) + 3) == 101 else 0) and _rb(_rq(argv + ai * 8) + 4) == 108 else 0) and _rb(_rq(argv + ai * 8) + 5) == 112 else 0) and _rb(_rq(argv + ai * 8) + 6) == 0 else 0:
                print_otcc_help()
                return 0
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 118 and _rb(_rq(argv + ai * 8) + 3) == 101 else 0) and _rb(_rq(argv + ai * 8) + 4) == 114 else 0) and _rb(_rq(argv + ai * 8) + 5) == 115 else 0) and _rb(_rq(argv + ai * 8) + 6) == 105 else 0) and _rb(_rq(argv + ai * 8) + 7) == 111 else 0) and _rb(_rq(argv + ai * 8) + 8) == 110 else 0) and _rb(_rq(argv + ai * 8) + 9) == 0 else 0:
                _printf("otcc_py 9.10 (ABI: any-cpython-any-f64)\n")
                return 0
            elif 1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 114 and _rb(_rq(argv + ai * 8) + 3) == 117 else 0) and _rb(_rq(argv + ai * 8) + 4) == 110 else 0) and _rb(_rq(argv + ai * 8) + 5) == 0 else 0:
                opt_run = 1
            elif 1 if _rb(_rq(argv + ai * 8) + 2) == 109 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0:
                out_mode = 1
                if ai + 1 < argc:
                    ai += 1
                    arg_mod_idx = ai
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 109 and _rb(_rq(argv + ai * 8) + 3) == 101 else 0) and _rb(_rq(argv + ai * 8) + 4) == 109 else 0) and _rb(_rq(argv + ai * 8) + 5) == 45 else 0) and _rb(_rq(argv + ai * 8) + 6) == 114 else 0) and _rb(_rq(argv + ai * 8) + 7) == 101 else 0) and _rb(_rq(argv + ai * 8) + 8) == 115 else 0) and _rb(_rq(argv + ai * 8) + 9) == 101 else 0) and _rb(_rq(argv + ai * 8) + 10) == 114 else 0) and _rb(_rq(argv + ai * 8) + 11) == 118 else 0) and _rb(_rq(argv + ai * 8) + 12) == 101 else 0) and _rb(_rq(argv + ai * 8) + 13) == 61 else 0:
                _L2_rv = 0
                _L3_rk = 14
                if 1 if _rb(_rq(argv + ai * 8) + _L3_rk) < 48 or _rb(_rq(argv + ai * 8) + _L3_rk) > 57 else 0:
                    _fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", _rq(argv + ai * 8))
                    return 2
                while 1 if _rb(_rq(argv + ai * 8) + _L3_rk) >= 48 and _rb(_rq(argv + ai * 8) + _L3_rk) <= 57 else 0:
                    _L2_rv = _L2_rv * 10 + (_rb(_rq(argv + ai * 8) + _L3_rk) - 48)
                    _L3_rk += 1
                if _rb(_rq(argv + ai * 8) + _L3_rk) != 0:
                    _fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", _rq(argv + ai * 8))
                    return 2
                opt_mem_reserve_mb = _L2_rv
            elif _rb(_rq(argv + ai * 8) + 2) == 117:
                out_mode = 2
            elif 1 if _rb(_rq(argv + ai * 8) + 2) == 115 and _rb(_rq(argv + ai * 8) + 3) == 114 else 0:
                if ai + 1 < argc:
                    ai += 1
                    arg_src_idx = ai
            elif 1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 115 and _rb(_rq(argv + ai * 8) + 3) == 116 else 0) and _rb(_rq(argv + ai * 8) + 4) == 114 else 0:
                opt_strip = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 115 and _rb(_rq(argv + ai * 8) + 3) == 116 else 0) and _rb(_rq(argv + ai * 8) + 4) == 97 else 0) and _rb(_rq(argv + ai * 8) + 5) == 110 else 0) and _rb(_rq(argv + ai * 8) + 6) == 100 else 0) and _rb(_rq(argv + ai * 8) + 7) == 97 else 0) and _rb(_rq(argv + ai * 8) + 8) == 108 else 0) and _rb(_rq(argv + ai * 8) + 9) == 111 else 0) and _rb(_rq(argv + ai * 8) + 10) == 110 else 0) and _rb(_rq(argv + ai * 8) + 11) == 101 else 0) and _rb(_rq(argv + ai * 8) + 12) == 0 else 0:
                pass
            elif 1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 116 and _rb(_rq(argv + ai * 8) + 3) == 114 else 0) and _rb(_rq(argv + ai * 8) + 4) == 97 else 0) and _rb(_rq(argv + ai * 8) + 5) == 112 else 0) and _rb(_rq(argv + ai * 8) + 6) == 0 else 0:
                opt_trap = 1
            elif _rb(_rq(argv + ai * 8) + 2) == 87:
                opt_werror = 1
            elif _rb(_rq(argv + ai * 8) + 2) == 112:
                opt_pedantic = 1
            elif _rb(_rq(argv + ai * 8) + 2) == 108:
                opt_linebuf = 1
            elif 1 if _rb(_rq(argv + ai * 8) + 2) == 99 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0:
                opt_compact = 1
            elif 1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 97 and _rb(_rq(argv + ai * 8) + 3) == 115 else 0) and _rb(_rq(argv + ai * 8) + 4) == 97 else 0) and _rb(_rq(argv + ai * 8) + 5) == 110 else 0) and _rb(_rq(argv + ai * 8) + 6) == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 110 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0) and _rb(_rq(argv + ai * 8) + 4) == 45 else 0) and _rb(_rq(argv + ai * 8) + 5) == 97 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 110 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0) and _rb(_rq(argv + ai * 8) + 4) == 45 else 0) and _rb(_rq(argv + ai * 8) + 5) == 105 else 0:
                opt_no_inline = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 102 and _rb(_rq(argv + ai * 8) + 3) == 108 else 0) and _rb(_rq(argv + ai * 8) + 4) == 111 else 0) and _rb(_rq(argv + ai * 8) + 5) == 97 else 0) and _rb(_rq(argv + ai * 8) + 6) == 116 else 0) and _rb(_rq(argv + ai * 8) + 7) == 45 else 0) and _rb(_rq(argv + ai * 8) + 8) == 101 else 0) and _rb(_rq(argv + ai * 8) + 9) == 118 else 0) and _rb(_rq(argv + ai * 8) + 10) == 97 else 0) and _rb(_rq(argv + ai * 8) + 11) == 108 else 0) and _rb(_rq(argv + ai * 8) + 12) == 61 else 0:
                if 1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 13) == 100 and _rb(_rq(argv + ai * 8) + 14) == 111 else 0) and _rb(_rq(argv + ai * 8) + 15) == 117 else 0) and _rb(_rq(argv + ai * 8) + 16) == 98 else 0) and _rb(_rq(argv + ai * 8) + 17) == 108 else 0) and _rb(_rq(argv + ai * 8) + 18) == 101 else 0) and _rb(_rq(argv + ai * 8) + 19) == 0 else 0:
                    opt_float_eval_double = 1
                elif 1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 13) == 102 and _rb(_rq(argv + ai * 8) + 14) == 108 else 0) and _rb(_rq(argv + ai * 8) + 15) == 111 else 0) and _rb(_rq(argv + ai * 8) + 16) == 97 else 0) and _rb(_rq(argv + ai * 8) + 17) == 116 else 0) and _rb(_rq(argv + ai * 8) + 18) == 0 else 0:
                    opt_float_eval_double = 0
                else:
                    _fprintf(stderr, "error: invalid --float-eval value '%s' (expected float or double)\n", _rq(argv + ai * 8))
                    return 2
            elif 1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 104 and _rb(_rq(argv + ai * 8) + 3) == 101 else 0) and _rb(_rq(argv + ai * 8) + 4) == 97 else 0) and _rb(_rq(argv + ai * 8) + 5) == 112 else 0) and _rb(_rq(argv + ai * 8) + 6) == 61 else 0:
                _L4_hv = 0
                _L5_hk = 7
                if 1 if _rb(_rq(argv + ai * 8) + _L5_hk) < 48 or _rb(_rq(argv + ai * 8) + _L5_hk) > 57 else 0:
                    _fprintf(stderr, "error: invalid --heap value '%s'\n", _rq(argv + ai * 8))
                    return 2
                while 1 if _rb(_rq(argv + ai * 8) + _L5_hk) >= 48 and _rb(_rq(argv + ai * 8) + _L5_hk) <= 57 else 0:
                    _L4_hv = _L4_hv * 10 + (_rb(_rq(argv + ai * 8) + _L5_hk) - 48)
                    _L5_hk += 1
                if 1 if _rb(_rq(argv + ai * 8) + _L5_hk) != 0 or _L4_hv < 1 else 0:
                    _fprintf(stderr, "error: --heap must be >= 1\n")
                    return 2
                opt_heap_mb = _L4_hv
            elif 1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 115 and _rb(_rq(argv + ai * 8) + 3) == 116 else 0) and _rb(_rq(argv + ai * 8) + 4) == 97 else 0) and _rb(_rq(argv + ai * 8) + 5) == 99 else 0) and _rb(_rq(argv + ai * 8) + 6) == 107 else 0) and _rb(_rq(argv + ai * 8) + 7) == 61 else 0:
                _L6_sv = 0
                _L7_sk = 8
                if 1 if _rb(_rq(argv + ai * 8) + _L7_sk) < 48 or _rb(_rq(argv + ai * 8) + _L7_sk) > 57 else 0:
                    _fprintf(stderr, "error: invalid --stack value '%s'\n", _rq(argv + ai * 8))
                    return 2
                while 1 if _rb(_rq(argv + ai * 8) + _L7_sk) >= 48 and _rb(_rq(argv + ai * 8) + _L7_sk) <= 57 else 0:
                    _L6_sv = _L6_sv * 10 + (_rb(_rq(argv + ai * 8) + _L7_sk) - 48)
                    _L7_sk += 1
                if 1 if _rb(_rq(argv + ai * 8) + _L7_sk) != 0 or _L6_sv < 1 else 0:
                    _fprintf(stderr, "error: --stack must be >= 1\n")
                    return 2
                opt_stack_mb = _L6_sv
            elif 1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 105 and _rb(_rq(argv + ai * 8) + 3) == 110 else 0) and _rb(_rq(argv + ai * 8) + 4) == 100 else 0) and _rb(_rq(argv + ai * 8) + 5) == 101 else 0) and _rb(_rq(argv + ai * 8) + 6) == 110 else 0) and _rb(_rq(argv + ai * 8) + 7) == 116 else 0) and _rb(_rq(argv + ai * 8) + 8) == 61 else 0:
                iv = 0
                k = 9
                if 1 if _rb(_rq(argv + ai * 8) + k) < 48 or _rb(_rq(argv + ai * 8) + k) > 57 else 0:
                    _fprintf(stderr, "error: invalid --indent value '%s'\n", _rq(argv + ai * 8))
                    return 2
                while 1 if _rb(_rq(argv + ai * 8) + k) >= 48 and _rb(_rq(argv + ai * 8) + k) <= 57 else 0:
                    iv = iv * 10 + (_rb(_rq(argv + ai * 8) + k) - 48)
                    k += 1
                if 1 if _rb(_rq(argv + ai * 8) + k) != 0 or iv < 1 else 0:
                    _fprintf(stderr, "error: --indent must be >= 1\n")
                    return 2
                opt_indent = iv
            else:
                _fprintf(stderr, "otcc_py: error: unknown option '%s' (try --help)\n", _rq(argv + ai * 8))
                return 2
        elif 1 if _rb(_rq(argv + ai * 8) + 0) == 45 and _rb(_rq(argv + ai * 8) + 1) == 0 else 0:
            n_files += 1
            if n_files > 1:
                _fprintf(stderr, "otcc_py: error: multiple input files are not yet supported\n")
                return 1
            arg_file_idx = -1
        elif 1 if _rb(_rq(argv + ai * 8) + 0) == 45 and _rb(_rq(argv + ai * 8) + 1) != 0 else 0:
            opt = _rb(_rq(argv + ai * 8) + 1)
            if 1 if opt == 104 and _rb(_rq(argv + ai * 8) + 2) == 0 else 0:
                print_otcc_help()
                return 0
            elif 1 if opt == 99 and _rb(_rq(argv + ai * 8) + 2) == 0 else 0:
                out_mode = 1
            elif 1 if opt == 69 and _rb(_rq(argv + ai * 8) + 2) == 0 else 0:
                _fprintf(stderr, "otcc_py: error: -E (preprocess-only) is not supported in single-pass otcc_py\n")
                return 1
            elif opt == 111:
                if _rb(_rq(argv + ai * 8) + 2) == 0:
                    if ai + 1 >= argc:
                        _fprintf(stderr, "otcc_py: error: missing argument after '-o' (try --help)\n")
                        return 2
                    ai += 1
                    arg_out_idx = ai
                    arg_out_off = 0
                else:
                    arg_out_idx = ai
                    arg_out_off = 2
            elif 1 if opt == 79 and (1 if _rb(_rq(argv + ai * 8) + 2) == 0 or (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 48 or _rb(_rq(argv + ai * 8) + 2) == 49 else 0) or _rb(_rq(argv + ai * 8) + 2) == 50 else 0) and _rb(_rq(argv + ai * 8) + 3) == 0 else 0) else 0) else 0:
                pass
            elif 1 if (1 if (1 if (1 if opt == 87 and _rb(_rq(argv + ai * 8) + 2) == 97 else 0) and _rb(_rq(argv + ai * 8) + 3) == 108 else 0) and _rb(_rq(argv + ai * 8) + 4) == 108 else 0) and _rb(_rq(argv + ai * 8) + 5) == 0 else 0:
                pass
            elif 1 if (1 if (1 if (1 if (1 if (1 if opt == 87 and _rb(_rq(argv + ai * 8) + 2) == 101 else 0) and _rb(_rq(argv + ai * 8) + 3) == 114 else 0) and _rb(_rq(argv + ai * 8) + 4) == 114 else 0) and _rb(_rq(argv + ai * 8) + 5) == 111 else 0) and _rb(_rq(argv + ai * 8) + 6) == 114 else 0) and _rb(_rq(argv + ai * 8) + 7) == 0 else 0:
                opt_werror = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if opt == 102 and _rb(_rq(argv + ai * 8) + 2) == 116 else 0) and _rb(_rq(argv + ai * 8) + 3) == 114 else 0) and _rb(_rq(argv + ai * 8) + 4) == 97 else 0) and _rb(_rq(argv + ai * 8) + 5) == 112 else 0) and _rb(_rq(argv + ai * 8) + 6) == 118 else 0) and _rb(_rq(argv + ai * 8) + 7) == 0 else 0:
                opt_trap = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if opt == 102 and _rb(_rq(argv + ai * 8) + 2) == 115 else 0) and _rb(_rq(argv + ai * 8) + 3) == 97 else 0) and _rb(_rq(argv + ai * 8) + 4) == 110 else 0) and _rb(_rq(argv + ai * 8) + 5) == 105 else 0) and _rb(_rq(argv + ai * 8) + 6) == 116 else 0) and _rb(_rq(argv + ai * 8) + 7) == 105 else 0) and _rb(_rq(argv + ai * 8) + 8) == 122 else 0) and _rb(_rq(argv + ai * 8) + 9) == 101 else 0) and _rb(_rq(argv + ai * 8) + 10) == 61 else 0) and _rb(_rq(argv + ai * 8) + 11) == 97 else 0) and _rb(_rq(argv + ai * 8) + 12) == 100 else 0) and _rb(_rq(argv + ai * 8) + 13) == 100 else 0) and _rb(_rq(argv + ai * 8) + 14) == 114 else 0) and _rb(_rq(argv + ai * 8) + 15) == 101 else 0) and _rb(_rq(argv + ai * 8) + 16) == 115 else 0) and _rb(_rq(argv + ai * 8) + 17) == 115 else 0) and _rb(_rq(argv + ai * 8) + 18) == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if (1 if (1 if opt == 109 and _rb(_rq(argv + ai * 8) + 2) == 108 else 0) and _rb(_rq(argv + ai * 8) + 3) == 111 else 0) and _rb(_rq(argv + ai * 8) + 4) == 110 else 0) and _rb(_rq(argv + ai * 8) + 5) == 103 else 0) and _rb(_rq(argv + ai * 8) + 6) == 61 else 0:
                if 1 if (1 if _rb(_rq(argv + ai * 8) + 7) == 54 and _rb(_rq(argv + ai * 8) + 8) == 52 else 0) and _rb(_rq(argv + ai * 8) + 9) == 0 else 0:
                    pass
                elif 1 if (1 if _rb(_rq(argv + ai * 8) + 7) == 51 and _rb(_rq(argv + ai * 8) + 8) == 50 else 0) and _rb(_rq(argv + ai * 8) + 9) == 0 else 0:
                    _fprintf(stderr, "otcc_py: error: -mlong=32 is not supported in otcc_py (LP64 only)\n")
                    return 1
                else:
                    _fprintf(stderr, "otcc_py: error: invalid -mlong value '%s' (expected 32 or 64)\n", _rq(argv + ai * 8))
                    return 2
            elif 1 if (1 if opt == 68 or opt == 85 else 0) or opt == 73 else 0:
                arg_i = ai
                off = 2
                if _rb(_rq(argv + ai * 8) + 2) == 0:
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
                    _L8_ns = pool_len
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
                    def_mac_text(_L8_ns, bs, bl)
            else:
                _fprintf(stderr, "otcc_py: error: unknown option '%s' (try --help)\n", _rq(argv + ai * 8))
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
        while _rb(_rq(argv + arg_mod_idx * 8) + _L9_k) != 0:
            pool_push(_rb(_rq(argv + arg_mod_idx * 8) + ((_L9_k := _L9_k + 1) - 1)))
        pool_push(0)
    elif 1 if out_mode == 1 and arg_file_idx >= 0 else 0:
        self_mod = pool_len
        _L10_k = 0
        last_sl = -1
        last_dot = -1
        while _rb(_rq(argv + arg_file_idx * 8) + _L10_k) != 0:
            if _rb(_rq(argv + arg_file_idx * 8) + _L10_k) == 47:
                last_sl = _L10_k
            _L10_k += 1
        start = last_sl + 1
        j = start
        while j < _L10_k:
            if _rb(_rq(argv + arg_file_idx * 8) + j) == 46:
                last_dot = j
            j += 1
        end = last_dot if last_dot > start else _L10_k
        j = start
        while j < end:
            pool_push(_rb(_rq(argv + arg_file_idx * 8) + ((j := j + 1) - 1)))
        pool_push(0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        _L11_k = 0
        while _rb(_rq(argv + arg_src_idx * 8) + _L11_k) != 0:
            pool_push(_rb(_rq(argv + arg_src_idx * 8) + ((_L11_k := _L11_k + 1) - 1)))
        pool_push(0)
    elif arg_file_idx >= 0:
        _L12_k = 0
        while _rb(_rq(argv + arg_file_idx * 8) + _L12_k) != 0:
            pool_push(_rb(_rq(argv + arg_file_idx * 8) + ((_L12_k := _L12_k + 1) - 1)))
        pool_push(0)
    elif self_mod >= 0:
        _L13_k = self_mod
        while _ri(pool + _L13_k * 4) != 0:
            pool_push(_ri(pool + ((_L13_k := _L13_k + 1) - 1) * 4))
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
            _L14_ch = ___fgetc(fp)
            if _L14_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            _wi(src + ((src_len := src_len + 1) - 1) * 4, _L14_ch)
        ___fclose(fp)
    else:
        while 1:
            _L15_ch = _getchar()
            if _L15_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            _wi(src + ((src_len := src_len + 1) - 1) * 4, _L15_ch)
    src_pos = 0
    src_line = 1
    if 1 if (1 if (1 if src_len >= 3 and _ri(src + 0 * 4) == 239 else 0) and _ri(src + 1 * 4) == 187 else 0) and _ri(src + 2 * 4) == 191 else 0:
        src_pos = 3
    if opt_run:
        if 0 if ___run_bg() else 1:
            _fprintf(stderr, "otcc_py: error: cannot create temporary file for --run\n")
            return 1
    elif arg_out_idx >= 0:
        if 0 if ___out_to(_rq(argv + arg_out_idx * 8) + arg_out_off) else 1:
            _fprintf(stderr, "otcc_py: error: cannot open output file '%s'\n", _rq(argv + arg_out_idx * 8) + arg_out_off)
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
            _wi(fn_out_s + _L16_ci * 4, -1)
            _wi(fn_out_e + _L16_ci * 4, -1)
            _wi(fn_live + _L16_ci * 4, 0)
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
                _L17_first_ex = 1
                fi = 0
                while fi < n_fn:
                    if 1 if _ri(fn_def + fi * 4) == 1 and (0 if _ri(fn_stat + fi * 4) else 1) else 0:
                        if 0 if _L17_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ri(fn_name + fi * 4))
                        _putchar(39)
                        _L17_first_ex = 0
                    fi += 1
                _L18_gi = 0
                while _L18_gi < n_glb:
                    if 0 if _ri(glb_stat + _L18_gi * 4) else 1:
                        if 0 if _L17_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ri(glb_name + _L18_gi * 4))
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

_LMAP = [(308,429),(309,430),(310,431),(311,432),(312,434),(313,435),(315,436),(316,437),(318,440),(319,441),(320,442),(321,443),(322,445),(323,446),(325,447),(326,448),(328,451),(330,452),(331,453),(332,454),(333,456),(335,459),(337,460),(338,461),(339,462),(340,464),(342,467),(344,468),(345,469),(346,470),(347,472),(349,476),(350,477),(352,478),(353,479),(354,480),(356,481),(358,482),(359,484),(361,487),(362,488),(364,491),(365,492),(367,493),(369,494),(371,495),(373,496),(375,497),(377,498),(379,499),(381,500),(383,501),(385,502),(387,503),(389,504),(391,505),(393,506),(395,507),(397,508),(399,509),(401,512),(402,513),(403,514),(404,515),(406,516),(408,517),(410,518),(411,520),(412,521),(414,522),(416,523),(417,525),(418,526),(420,527),(422,528),(424,529),(426,530),(427,532),(428,533),(430,534),(432,535),(434,536),(435,538),(436,539),(438,540),(440,541),(442,542),(444,543),(446,544),(447,546),(451,547),(455,548),(456,549),(458,550),(460,551),(461,553),(465,554),(469,555),(473,556),(477,557),(481,558),(485,559),(487,562),(489,563),(490,564),(491,565),(492,566),(493,567),(494,568),(495,570),(496,572),(497,573),(498,574),(499,575),(500,576),(501,577),(502,578),(503,580),(504,581),(505,582),(506,583),(507,584),(508,585),(509,586),(510,587),(512,590),(514,591),(515,592),(516,593),(517,594),(518,595),(519,597),(520,598),(521,599),(522,600),(524,601),(525,603),(526,604),(527,605),(528,606),(529,607),(530,608),(531,609),(532,611),(533,612),(534,613),(535,614),(536,615),(537,616),(538,617),(539,618),(541,621),(543,622),(544,623),(545,624),(546,626),(547,627),(549,630),(550,631),(552,634),(554,635),(555,636),(556,637),(559,638),(560,639),(562,643),(564,644),(565,645),(566,646),(569,647),(570,648),(572,652),(573,653),(574,654),(575,655),(576,656),(581,657),(586,658),(587,660),(588,662),(590,663),(592,666),(593,667),(594,668),(597,671),(598,672),(599,673),(601,674),(603,675),(606,678),(607,679),(608,680),(610,681),(612,682),(614,683),(616,684),(619,687),(621,688),(622,689),(623,690),(624,691),(625,693),(626,694),(628,696),(630,700),(631,701),(632,702),(633,703),(634,704),(636,708),(637,709),(638,710),(639,711),(642,712),(643,714),(645,715),(647,718),(648,719),(649,720),(650,721),(651,722),(653,726),(654,727),(655,728),(656,729),(657,730),(659,734),(660,735),(661,738),(663,739),(665,740),(667,741),(669,742),(671,743),(673,744),(675,745),(677,746),(679,747),(681,748),(683,749),(685,750),(687,751),(689,752),(691,753),(693,754),(695,755),(697,756),(699,757),(701,758),(703,765),(704,766),(705,767),(706,768),(708,769),(709,771),(711,774),(713,775),(714,776),(717,778),(718,779),(720,783),(722,784),(723,785),(724,786),(725,787),(726,788),(727,790),(728,791),(729,792),(731,796),(732,797),(733,798),(734,799),(735,800),(737,804),(738,805),(739,806),(741,809),(743,810),(744,811),(745,812),(746,813),(748,815),(750,819),(752,820),(753,821),(754,822),(756,825),(757,826),(758,827),(759,828),(761,829),(762,831),(764,834),(766,835),(768,836),(769,837),(770,838),(771,839),(772,840),(773,842),(774,843),(776,847),(778,848),(780,849),(781,850),(782,851),(783,852),(784,853),(785,855),(786,856),(788,860),(789,861),(791,862),(793,863),(795,864),(799,865),(801,866),(803,867),(805,868),(807,869),(809,870),(811,871),(813,872),(815,873),(817,874),(819,875),(821,876),(823,877),(825,878),(827,879),(829,880),(831,881),(833,882),(835,883),(837,884),(839,885),(841,886),(843,887),(845,888),(847,889),(849,890),(852,891),(854,894),(856,895),(858,896),(859,897),(860,898),(861,899),(862,900),(863,901),(864,903),(865,904),(866,905),(867,906),(868,907),(870,910),(872,911),(873,912),(874,913),(876,914),(877,916),(878,917),(879,918),(880,919),(881,921),(882,922),(883,923),(884,924),(885,925),(887,928),(888,929),(889,930),(890,931),(891,932),(892,933),(893,934),(894,936),(896,939),(897,940),(898,941),(899,942),(900,943),(901,944),(902,945),(903,946),(905,947),(906,949),(907,950),(908,951),(909,952),(910,953),(911,956),(912,957),(913,959),(914,960),(915,961),(916,962),(917,964),(918,965),(919,967),(920,968),(921,969),(922,970),(923,971),(924,974),(926,977),(927,978),(928,979),(929,980),(930,981),(931,982),(932,984),(934,985),(935,986),(936,988),(937,989),(938,990),(939,991),(940,992),(941,995),(943,996),(945,999),(946,1000),(947,1001),(948,1002),(949,1003),(950,1004),(952,1008),(953,1009),(954,1010),(955,1011),(956,1012),(958,1014),(960,1018),(961,1019),(962,1020),(963,1021),(964,1022),(966,1023),(967,1025),(969,1028),(970,1029),(971,1030),(972,1031),(973,1032),(974,1033),(977,1034),(980,1035),(983,1036),(986,1037),(989,1038),(990,1039),(991,1040),(992,1041),(994,1042),(995,1043),(997,1045),(998,1047),(999,1049),(1001,1052),(1002,1053),(1003,1054),(1004,1055),(1006,1059),(1007,1060),(1009,1061),(1011,1062),(1013,1063),(1015,1066),(1016,1067),(1018,1068),(1020,1071),(1021,1072),(1023,1073),(1025,1074),(1027,1075),(1029,1078),(1030,1079),(1032,1080),(1034,1081),(1036,1084),(1037,1085),(1039,1088),(1041,1089),(1042,1090),(1043,1091),(1045,1092),(1047,1093),(1049,1094),(1051,1095),(1053,1096),(1055,1097),(1057,1098),(1058,1099),(1059,1100),(1060,1101),(1061,1102),(1062,1103),(1063,1104),(1064,1106),(1065,1108),(1066,1109),(1067,1110),(1068,1111),(1069,1112),(1070,1114),(1071,1116),(1073,1120),(1074,1121),(1075,1122),(1076,1123),(1078,1124),(1079,1126),(1081,1129),(1082,1130),(1083,1131),(1085,1132),(1087,1135),(1089,1136),(1090,1137),(1091,1138),(1092,1139),(1093,1140),(1094,1141),(1095,1143),(1096,1144),(1097,1145),(1098,1146),(1099,1147),(1100,1148),(1101,1149),(1102,1151),(1103,1152),(1104,1153),(1105,1154),(1106,1155),(1107,1156),(1108,1157),(1109,1158),(1111,1161),(1112,1162),(1113,1163),(1114,1164),(1117,1165),(1118,1166),(1119,1167),(1120,1168),(1123,1169),(1124,1170),(1126,1173),(1127,1174),(1128,1175),(1131,1178),(1133,1179),(1136,1182),(1138,1183),(1140,1184),(1141,1185),(1142,1186),(1144,1190),(1146,1191),(1147,1192),(1148,1193),(1149,1194),(1150,1196),(1151,1197),(1153,1200),(1155,1201),(1157,1202),(1158,1203),(1159,1204),(1160,1205),(1161,1206),(1163,1210),(1165,1211),(1166,1212),(1167,1213),(1168,1214),(1169,1215),(1170,1217),(1171,1218),(1172,1219),(1173,1220),(1174,1222),(1175,1223),(1176,1224),(1177,1225),(1178,1227),(1179,1228),(1180,1229),(1181,1230),(1183,1231),(1184,1233),(1185,1234),(1187,1236),(1188,1237),(1189,1238),(1190,1240),(1191,1242),(1193,1246),(1194,1247),(1196,1248),(1197,1249),(1199,1250),(1201,1251),(1203,1256),(1205,1257),(1206,1258),(1208,1259),(1209,1260),(1210,1261),(1211,1263),(1212,1264),(1213,1265),(1214,1266),(1215,1267),(1217,1268),(1218,1269),(1219,1270),(1220,1271),(1221,1273),(1222,1274),(1223,1276),(1224,1277),(1225,1278),(1226,1279),(1227,1280),(1228,1282),(1229,1283),(1230,1284),(1231,1285),(1232,1286),(1233,1287),(1234,1289),(1236,1291),(1237,1292),(1238,1294),(1239,1295),(1240,1296),(1241,1298),(1242,1299),(1244,1300),(1245,1301),(1246,1303),(1247,1304),(1248,1305),(1249,1306),(1250,1307),(1251,1308),(1252,1309),(1253,1310),(1254,1311),(1255,1312),(1256,1314),(1257,1315),(1258,1316),(1259,1317),(1260,1319),(1262,1320),(1263,1321),(1264,1322),(1265,1323),(1266,1324),(1267,1325),(1268,1327),(1269,1328),(1270,1329),(1271,1331),(1274,1333),(1275,1334),(1276,1335),(1277,1336),(1278,1339),(1279,1340),(1280,1341),(1281,1342),(1284,1343),(1285,1344),(1286,1346),(1287,1347),(1288,1348),(1289,1350),(1290,1351),(1291,1352),(1292,1354),(1293,1355),(1294,1357),(1295,1358),(1296,1359),(1297,1360),(1298,1361),(1299,1362),(1300,1363),(1301,1364),(1302,1365),(1303,1366),(1304,1367),(1305,1369),(1306,1370),(1307,1371),(1308,1373),(1309,1374),(1310,1375),(1311,1376),(1312,1377),(1313,1378),(1314,1379),(1315,1380),(1316,1382),(1317,1384),(1318,1385),(1319,1387),(1320,1388),(1321,1389),(1322,1391),(1323,1392),(1325,1395),(1327,1396),(1328,1397),(1330,1398),(1331,1399),(1332,1400),(1333,1402),(1334,1403),(1335,1404),(1336,1405),(1337,1406),(1339,1407),(1340,1409),(1343,1410),(1346,1411),(1351,1412),(1353,1415),(1355,1416),(1356,1417),(1357,1418),(1358,1419),(1359,1420),(1361,1421),(1362,1422),(1363,1423),(1364,1424),(1365,1425),(1366,1426),(1368,1427),(1369,1428),(1370,1429),(1373,1430),(1375,1432),(1376,1433),(1377,1434),(1378,1435),(1379,1437),(1380,1438),(1381,1439),(1382,1440),(1383,1441),(1385,1443),(1386,1446),(1388,1448),(1389,1451),(1390,1452),(1392,1455),(1394,1456),(1395,1457),(1396,1458),(1397,1459),(1398,1460),(1400,1461),(1401,1462),(1402,1463),(1403,1464),(1404,1465),(1405,1466),(1407,1467),(1408,1468),(1409,1469),(1411,1471),(1412,1473),(1414,1475),(1415,1478),(1416,1479),(1418,1482),(1420,1483),(1421,1484),(1422,1485),(1423,1486),(1424,1487),(1426,1488),(1427,1489),(1428,1490),(1429,1491),(1430,1492),(1431,1493),(1433,1494),(1436,1495),(1437,1496),(1438,1497),(1439,1498),(1440,1499),(1442,1500),(1445,1501),(1447,1503),(1448,1506),(1449,1507),(1451,1510),(1453,1511),(1454,1512),(1455,1513),(1456,1514),(1457,1515),(1459,1516),(1460,1517),(1461,1518),(1462,1519),(1465,1520),(1468,1521),(1471,1522),(1475,1523),(1476,1524),(1477,1525),(1478,1526),(1479,1527),(1481,1528),(1483,1529),(1486,1530),(1488,1532),(1490,1533),(1492,1534),(1495,1535),(1496,1537),(1497,1539),(1498,1540),(1500,1543),(1502,1544),(1503,1545),(1504,1546),(1505,1547),(1506,1548),(1508,1549),(1509,1550),(1510,1551),(1511,1552),(1512,1553),(1513,1554),(1514,1555),(1515,1556),(1516,1557),(1517,1558),(1518,1559),(1519,1560),(1521,1562),(1522,1565),(1523,1566),(1525,1569),(1527,1570),(1528,1571),(1529,1572),(1530,1573),(1531,1574),(1533,1575),(1534,1576),(1535,1577),(1536,1578),(1537,1579),(1538,1580),(1539,1581),(1541,1583),(1542,1586),(1543,1587),(1545,1590),(1547,1591),(1548,1592),(1549,1593),(1550,1594),(1551,1595),(1553,1596),(1554,1597),(1555,1598),(1556,1599),(1557,1600),(1559,1602),(1560,1605),(1561,1606),(1563,1609),(1565,1610),(1566,1611),(1567,1612),(1568,1613),(1569,1614),(1571,1615),(1572,1616),(1573,1617),(1574,1618),(1575,1619),(1576,1620),(1577,1621),(1579,1623),(1580,1626),(1581,1627),(1583,1630),(1585,1631),(1586,1632),(1587,1633),(1588,1634),(1589,1635),(1591,1636),(1592,1637),(1593,1638),(1594,1639),(1595,1640),(1596,1641),(1598,1642),(1599,1643),(1600,1644),(1601,1645),(1603,1647),(1604,1650),(1605,1651),(1607,1654),(1609,1655),(1610,1656),(1611,1657),(1612,1658),(1613,1659),(1615,1660),(1616,1661),(1617,1662),(1618,1663),(1619,1664),(1620,1665),(1622,1666),(1623,1667),(1624,1668),(1625,1669),(1627,1671),(1628,1674),(1629,1675),(1631,1678),(1633,1679),(1634,1680),(1635,1681),(1637,1682),(1638,1683),(1639,1684),(1640,1685),(1641,1686),(1643,1687),(1644,1688),(1645,1689),(1646,1690),(1648,1691),(1649,1692),(1650,1693),(1651,1694),(1652,1696),(1653,1697),(1655,1698),(1656,1699),(1657,1700),(1658,1701),(1659,1702),(1660,1704),(1661,1705),(1663,1708),(1665,1709),(1666,1710),(1667,1711),(1668,1713),(1670,1716),(1672,1717),(1673,1718),(1674,1719),(1675,1720),(1676,1721),(1677,1722),(1678,1723),(1679,1724),(1680,1725),(1681,1726),(1682,1727),(1683,1728),(1684,1729),(1685,1730),(1686,1731),(1687,1732),(1688,1733),(1689,1736),(1690,1738),(1691,1739),(1692,1740),(1693,1741),(1694,1742),(1695,1743),(1697,1744),(1698,1745),(1699,1747),(1700,1748),(1701,1749),(1702,1750),(1703,1751),(1706,1752),(1707,1753),(1708,1754),(1710,1755),(1711,1756),(1712,1758),(1713,1759),(1714,1760),(1715,1761),(1716,1762),(1717,1763),(1719,1764),(1720,1765),(1721,1768),(1722,1769),(1723,1770),(1725,1771),(1726,1772),(1727,1774),(1728,1776),(1729,1777),(1730,1778),(1731,1779),(1732,1780),(1734,1781),(1735,1782),(1736,1783),(1738,1785),(1739,1786),(1742,1788),(1743,1790),(1744,1791),(1746,1795),(1748,1796),(1749,1797),(1750,1798),(1751,1799),(1752,1800),(1753,1801),(1754,1802),(1755,1803),(1756,1804),(1757,1805),(1760,1807),(1761,1808),(1764,1810),(1765,1811),(1766,1812),(1767,1813),(1769,1814),(1770,1816),(1771,1817),(1772,1818),(1775,1819),(1777,1821),(1778,1822),(1779,1824),(1780,1826),(1781,1827),(1782,1828),(1785,1829),(1787,1830),(1788,1831),(1789,1832),(1792,1833),(1793,1834),(1794,1835),(1797,1836),(1798,1837),(1799,1838),(1800,1841),(1801,1843),(1804,1844),(1805,1845),(1806,1847),(1807,1848),(1808,1849),(1809,1850),(1810,1851),(1811,1853),(1815,1854),(1819,1855),(1820,1856),(1821,1857),(1822,1858),(1823,1859),(1824,1860),(1825,1861),(1826,1862),(1827,1863),(1828,1864),(1829,1868),(1833,1869),(1834,1870),(1835,1871),(1836,1872),(1838,1877),(1839,1878),(1840,1879),(1841,1880),(1843,1881),(1844,1883),(1846,1886),(1847,1887),(1848,1888),(1849,1889),(1852,1890),(1853,1891),(1855,1894),(1857,1895),(1859,1896),(1860,1897),(1862,1898),(1864,1899),(1866,1900),(1868,1901),(1870,1902),(1872,1903),(1874,1904),(1876,1905),(1878,1906),(1880,1907),(1882,1908),(1884,1909),(1885,1910),(1886,1911),(1887,1912),(1888,1914),(1889,1915),(1890,1916),(1891,1917),(1892,1918),(1893,1919),(1894,1920),(1895,1921),(1896,1922),(1897,1923),(1898,1924),(1899,1925),(1900,1927),(1901,1928),(1902,1929),(1903,1930),(1904,1931),(1905,1932),(1906,1933),(1907,1934),(1908,1935),(1909,1936),(1910,1937),(1911,1938),(1912,1940),(1913,1941),(1914,1942),(1915,1943),(1916,1944),(1917,1945),(1918,1946),(1919,1947),(1920,1948),(1921,1949),(1922,1950),(1923,1951),(1924,1953),(1925,1954),(1926,1955),(1927,1956),(1928,1957),(1929,1958),(1930,1959),(1932,1962),(1933,1963),(1934,1964),(1938,1965),(1939,1966),(1942,1967),(1943,1968),(1944,1969),(1945,1970),(1946,1971),(1949,1972),(1950,1973),(1951,1974),(1952,1975),(1953,1976),(1955,1979),(1957,1980),(1958,1981),(1960,1982),(1961,1983),(1962,1984),(1963,1985),(1964,1986),(1965,1987),(1966,1988),(1967,1989),(1968,1990),(1969,1991),(1970,1992),(1971,1993),(1972,1994),(1973,1995),(1974,1996),(1975,1997),(1976,1998),(1977,1999),(1978,2000),(1979,2001),(1981,2005),(1983,2006),(1984,2007),(1985,2008),(1986,2009),(1987,2010),(1988,2011),(1989,2012),(1990,2013),(1991,2014),(1992,2015),(1993,2016),(1994,2017),(1995,2019),(1996,2020),(1997,2021),(1998,2022),(1999,2023),(2000,2024),(2001,2025),(2002,2026),(2003,2027),(2004,2028),(2005,2029),(2006,2031),(2007,2032),(2008,2033),(2009,2034),(2010,2035),(2011,2036),(2013,2037),(2014,2038),(2015,2039),(2016,2040),(2017,2041),(2018,2043),(2019,2044),(2020,2045),(2021,2046),(2022,2047),(2023,2048),(2024,2049),(2025,2050),(2026,2051),(2027,2052),(2030,2054),(2031,2057),(2032,2058),(2033,2059),(2034,2060),(2035,2061),(2036,2063),(2037,2064),(2039,2065),(2040,2066),(2041,2067),(2042,2068),(2043,2069),(2044,2070),(2045,2071),(2047,2073),(2048,2074),(2049,2075),(2050,2076),(2051,2077),(2052,2078),(2053,2079),(2055,2081),(2056,2082),(2057,2083),(2058,2084),(2059,2085),(2060,2086),(2061,2087),(2062,2088),(2065,2090),(2066,2091),(2069,2093),(2070,2094),(2071,2095),(2072,2096),(2074,2097),(2075,2099),(2079,2100),(2081,2101),(2082,2103),(2083,2104),(2084,2105),(2086,2106),(2087,2107),(2088,2108),(2089,2109),(2090,2110),(2091,2111),(2092,2112),(2093,2115),(2094,2117),(2095,2118),(2096,2120),(2098,2121),(2099,2122),(2100,2123),(2102,2127),(2103,2128),(2104,2129),(2105,2130),(2106,2131),(2107,2133),(2108,2134),(2109,2135),(2110,2136),(2111,2137),(2112,2138),(2113,2139),(2114,2140),(2115,2141),(2116,2142),(2117,2143),(2118,2145),(2119,2146),(2120,2147),(2122,2148),(2123,2151),(2124,2152),(2125,2153),(2126,2154),(2128,2155),(2129,2157),(2130,2158),(2131,2159),(2132,2160),(2133,2161),(2134,2163),(2135,2165),(2136,2166),(2137,2167),(2138,2168),(2139,2169),(2140,2171),(2141,2174),(2142,2175),(2143,2176),(2144,2177),(2145,2178),(2146,2179),(2148,2180),(2149,2182),(2150,2183),(2151,2184),(2152,2185),(2155,2186),(2156,2187),(2158,2188),(2159,2189),(2160,2191),(2161,2192),(2162,2194),(2163,2195),(2164,2196),(2165,2197),(2166,2198),(2168,2199),(2170,2200),(2171,2201),(2173,2202),(2174,2203),(2175,2204),(2176,2206),(2177,2207),(2178,2208),(2179,2209),(2180,2210),(2181,2211),(2182,2212),(2183,2213),(2184,2215),(2185,2216),(2186,2217),(2187,2218),(2188,2219),(2189,2220),(2191,2221),(2192,2222),(2193,2223),(2194,2225),(2195,2226),(2196,2228),(2197,2229),(2201,2230),(2204,2231),(2206,2232),(2208,2233),(2212,2234),(2214,2235),(2215,2236),(2216,2237),(2217,2238),(2221,2239),(2224,2240),(2226,2241),(2228,2242),(2229,2243),(2230,2244),(2231,2245),(2232,2246),(2233,2247),(2234,2248),(2235,2249),(2236,2251),(2237,2252),(2239,2253),(2240,2254),(2241,2255),(2242,2256),(2243,2257),(2244,2259),(2245,2263),(2247,2266),(2248,2267),(2250,2268),(2252,2269),(2254,2270),(2256,2271),(2258,2274),(2259,2275),(2261,2276),(2263,2277),(2265,2278),(2267,2279),(2269,2282),(2271,2283),(2272,2284),(2277,2285),(2278,2287),(2279,2288),(2280,2289),(2281,2290),(2282,2291),(2283,2292),(2284,2293),(2285,2294),(2286,2296),(2287,2297),(2290,2298),(2291,2299),(2292,2300),(2293,2301),(2295,2303),(2296,2304),(2297,2305),(2298,2306),(2300,2310),(2302,2311),(2303,2312),(2304,2313),(2305,2314),(2306,2315),(2307,2316),(2309,2319),(2311,2320),(2312,2321),(2315,2322),(2321,2325),(2322,2326),(2324,2327),(2326,2330),(2327,2331),(2329,2332),(2331,2335),(2332,2336),(2334,2337),(2336,2340),(2337,2341),(2338,2342),(2339,2343),(2341,2345),(2343,2349),(2344,2350),(2346,2353),(2348,2354),(2349,2355),(2350,2356),(2351,2357),(2352,2358),(2354,2360),(2355,2362),(2356,2364),(2357,2365),(2358,2366),(2359,2367),(2360,2368),(2361,2369),(2362,2370),(2363,2371),(2364,2372),(2365,2373),(2366,2374),(2367,2376),(2369,2378),(2370,2380),(2371,2382),(2372,2383),(2373,2384),(2374,2385),(2375,2386),(2377,2387),(2379,2388),(2380,2390),(2381,2391),(2382,2392),(2383,2393),(2384,2394),(2385,2395),(2386,2396),(2387,2397),(2388,2398),(2389,2400),(2390,2401),(2391,2403),(2392,2404),(2393,2405),(2394,2407),(2395,2408),(2396,2409),(2397,2411),(2398,2412),(2400,2413),(2401,2415),(2402,2416),(2403,2417),(2404,2418),(2406,2419),(2407,2421),(2409,2422),(2410,2424),(2411,2427),(2412,2430),(2413,2431),(2414,2432),(2415,2433),(2416,2434),(2417,2435),(2418,2436),(2419,2437),(2420,2438),(2422,2439),(2424,2441),(2425,2442),(2426,2443),(2427,2444),(2428,2446),(2429,2447),(2430,2448),(2431,2449),(2432,2450),(2433,2451),(2434,2454),(2435,2455),(2436,2456),(2437,2457),(2438,2458),(2439,2459),(2440,2461),(2441,2462),(2442,2463),(2443,2466),(2444,2467),(2445,2468),(2446,2469),(2447,2470),(2450,2471),(2452,2473),(2453,2474),(2454,2475),(2455,2476),(2456,2477),(2457,2479),(2458,2480),(2459,2481),(2460,2482),(2461,2483),(2462,2484),(2463,2485),(2464,2486),(2465,2487),(2466,2488),(2467,2489),(2468,2490),(2469,2491),(2470,2492),(2473,2493),(2474,2494),(2476,2495),(2477,2496),(2478,2497),(2479,2499),(2480,2500),(2481,2501),(2482,2502),(2483,2503),(2484,2504),(2485,2505),(2486,2506),(2487,2507),(2490,2508),(2491,2509),(2493,2510),(2494,2511),(2495,2512),(2497,2515),(2498,2516),(2499,2517),(2501,2518),(2502,2519),(2503,2520),(2506,2521),(2507,2522),(2508,2523),(2509,2524),(2510,2525),(2512,2526),(2513,2527),(2514,2528),(2515,2531),(2517,2532),(2518,2533),(2519,2534),(2520,2535),(2521,2536),(2522,2537),(2523,2538),(2526,2539),(2529,2540),(2530,2541),(2533,2542),(2534,2544),(2535,2545),(2536,2546),(2537,2547),(2538,2549),(2539,2550),(2540,2551),(2541,2552),(2542,2553),(2543,2554),(2545,2556),(2546,2557),(2549,2558),(2553,2559),(2556,2560),(2558,2562),(2560,2564),(2561,2565),(2562,2566),(2563,2567),(2564,2568),(2567,2569),(2568,2570),(2569,2571),(2570,2572),(2571,2573),(2573,2574),(2575,2575),(2578,2576),(2580,2578),(2582,2579),(2585,2580),(2586,2583),(2587,2584),(2588,2588),(2589,2589),(2590,2590),(2591,2591),(2592,2592),(2593,2593),(2595,2595),(2596,2596),(2597,2598),(2599,2599),(2601,2600),(2602,2601),(2603,2602),(2604,2603),(2605,2604),(2606,2608),(2607,2609),(2608,2610),(2609,2611),(2610,2612),(2611,2613),(2612,2614),(2613,2615),(2614,2616),(2615,2617),(2617,2618),(2618,2620),(2619,2621),(2620,2622),(2622,2623),(2623,2625),(2624,2626),(2626,2628),(2627,2629),(2629,2630),(2630,2632),(2631,2634),(2633,2635),(2634,2636),(2635,2637),(2636,2638),(2638,2639),(2640,2640),(2641,2642),(2642,2643),(2643,2644),(2644,2645),(2645,2646),(2646,2647),(2647,2648),(2648,2649),(2649,2651),(2650,2652),(2652,2653),(2653,2655),(2654,2656),(2655,2657),(2656,2658),(2658,2659),(2659,2661),(2661,2662),(2662,2664),(2663,2666),(2664,2667),(2665,2668),(2666,2670),(2667,2671),(2668,2672),(2669,2673),(2670,2674),(2671,2675),(2672,2676),(2674,2677),(2675,2678),(2676,2679),(2677,2681),(2678,2682),(2679,2683),(2680,2684),(2681,2685),(2682,2686),(2683,2687),(2684,2688),(2685,2689),(2686,2690),(2687,2691),(2689,2692),(2692,2694),(2693,2696),(2694,2698),(2695,2699),(2696,2700),(2697,2701),(2698,2702),(2699,2703),(2700,2704),(2701,2705),(2702,2706),(2703,2707),(2704,2708),(2705,2709),(2706,2710),(2708,2711),(2709,2712),(2710,2714),(2711,2716),(2712,2718),(2713,2719),(2714,2723),(2715,2724),(2716,2725),(2717,2726),(2718,2727),(2719,2728),(2721,2729),(2724,2730),(2725,2731),(2726,2732),(2727,2734),(2728,2735),(2729,2736),(2730,2737),(2731,2738),(2732,2739),(2733,2740),(2734,2741),(2735,2742),(2736,2743),(2739,2744),(2742,2746),(2744,2747),(2745,2748),(2746,2749),(2747,2752),(2750,2753),(2751,2754),(2752,2755),(2753,2758),(2754,2759),(2755,2760),(2756,2761),(2757,2762),(2758,2763),(2759,2764),(2760,2765),(2761,2767),(2762,2768),(2763,2769),(2764,2770),(2765,2771),(2766,2772),(2767,2773),(2768,2774),(2769,2775),(2770,2776),(2771,2777),(2772,2780),(2773,2781),(2774,2782),(2775,2786),(2776,2787),(2778,2788),(2782,2789),(2786,2790),(2790,2791),(2794,2792),(2798,2793),(2802,2794),(2803,2795),(2805,2796),(2809,2797),(2813,2798),(2817,2799),(2821,2800),(2825,2801),(2829,2802),(2833,2803),(2837,2804),(2841,2805),(2845,2806),(2849,2807),(2853,2808),(2857,2809),(2861,2811),(2862,2812),(2863,2813),(2865,2817),(2866,2818),(2867,2819),(2868,2820),(2869,2821),(2870,2822),(2871,2823),(2872,2824),(2873,2825),(2874,2827),(2876,2833),(2877,2834),(2878,2835),(2879,2836),(2881,2837),(2882,2839),(2884,2842),(2886,2843),(2887,2844),(2888,2845),(2889,2846),(2890,2847),(2891,2848),(2892,2849),(2893,2851),(2894,2852),(2895,2853),(2896,2854),(2897,2855),(2898,2856),(2900,2859),(2902,2860),(2903,2861),(2904,2862),(2905,2863),(2906,2864),(2907,2866),(2908,2867),(2909,2868),(2910,2869),(2911,2870),(2913,2873),(2914,2874),(2916,2875),(2918,2878),(2919,2879),(2920,2880),(2921,2881),(2922,2882),(2923,2883),(2924,2885),(2926,2888),(2927,2889),(2929,2890),(2931,2891),(2933,2894),(2934,2895),(2935,2896),(2937,2898),(2938,2899),(2939,2900),(2941,2904),(2942,2905),(2943,2906),(2948,2907),(2950,2909),(2955,2910),(2956,2911),(2957,2912),(2959,2916),(2961,2917),(2962,2918),(2963,2919),(2964,2921),(2966,2924),(2967,2925),(2969,2926),(2971,2927),(2973,2928),(2975,2929),(2977,2932),(2978,2933),(2980,2934),(2982,2935),(2984,2938),(2985,2939),(2987,2942),(2988,2943),(2990,2946),(2991,2947),(2993,2948),(2995,2949),(2997,2952),(2998,2953),(3000,2954),(3002,2955),(3004,2956),(3006,2957),(3008,2958),(3010,2959),(3012,2962),(3013,2963),(3015,2964),(3017,2965),(3018,2966),(3020,2967),(3022,2968),(3024,2969),(3026,2970),(3028,2973),(3029,2974),(3031,2977),(3032,2978),(3034,2981),(3035,2982),(3037,2985),(3038,2986),(3040,2989),(3041,2990),(3043,2993),(3044,2994),(3045,2995),(3046,2996),(3047,2997),(3048,2999),(3050,3002),(3051,3003),(3053,3004),(3054,3005),(3056,3006),(3058,3007),(3060,3008),(3062,3009),(3064,3010),(3066,3011),(3068,3012),(3069,3013),(3070,3014),(3071,3015),(3073,3016),(3075,3017),(3077,3018),(3078,3020),(3080,3023),(3081,3024),(3082,3025),(3083,3026),(3084,3028),(3085,3029),(3086,3030),(3088,3033),(3089,3034),(3090,3035),(3091,3036),(3092,3038),(3097,3039),(3098,3040),(3099,3041),(3101,3044),(3102,3045),(3103,3046),(3107,3047),(3108,3048),(3110,3051),(3111,3052),(3112,3053),(3116,3054),(3117,3055),(3119,3056),(3120,3057),(3122,3060),(3124,3061),(3125,3062),(3126,3063),(3128,3064),(3129,3066),(3130,3067),(3131,3068),(3132,3070),(3133,3071),(3134,3072),(3136,3075),(3138,3076),(3139,3077),(3140,3078),(3143,3079),(3144,3080),(3145,3081),(3147,3082),(3149,3085),(3150,3086),(3151,3087),(3152,3088),(3153,3090),(3154,3091),(3155,3092),(3159,3094),(3164,3098),(3165,3099),(3167,3102),(3168,3103),(3170,3107),(3171,3108),(3173,3109),(3175,3110),(3177,3114),(3178,3115),(3180,3116),(3182,3117),(3183,3118),(3184,3119),(3186,3120),(3187,3121),(3188,3122),(3189,3123),(3190,3124),(3191,3125),(3192,3126),(3194,3127),(3196,3128),(3197,3130),(3198,3131),(3199,3132),(3200,3133),(3201,3134),(3202,3135),(3203,3136),(3205,3137),(3207,3139),(3209,3142),(3210,3143),(3212,3144),(3214,3145),(3215,3146),(3216,3147),(3217,3148),(3218,3149),(3219,3150),(3221,3151),(3222,3153),(3224,3154),(3226,3155),(3228,3159),(3229,3160),(3231,3163),(3232,3164),(3234,3165),(3236,3168),(3237,3169),(3239,3170),(3240,3171),(3242,3172),(3244,3175),(3245,3176),(3246,3177),(3247,3178),(3249,3179),(3251,3180),(3252,3182),(3254,3183),(3256,3186),(3257,3187),(3259,3188),(3260,3189),(3261,3190),(3263,3191),(3265,3192),(3266,3194),(3268,3195),(3269,3196),(3271,3199),(3272,3200),(3274,3201),(3276,3202),(3278,3205),(3279,3206),(3281,3207),(3283,3208),(3285,3211),(3286,3212),(3288,3213),(3290,3214),(3292,3217),(3293,3218),(3295,3219),(3297,3222),(3298,3223),(3299,3224),(3301,3225),(3303,3226),(3305,3229),(3307,3230),(3308,3231),(3309,3232),(3310,3233),(3312,3235),(3313,3236),(3314,3237),(3316,3241),(3317,3242),(3318,3243),(3319,3244),(3320,3245),(3321,3246),(3322,3247),(3323,3248),(3324,3250),(3326,3254),(3327,3255),(3328,3256),(3329,3257),(3330,3258),(3331,3259),(3332,3260),(3333,3261),(3334,3263),(3336,3267),(3337,3268),(3342,3269),(3345,3270),(3347,3271),(3348,3272),(3349,3273),(3351,3275),(3352,3276),(3353,3277),(3355,3281),(3356,3282),(3359,3283),(3362,3284),(3363,3285),(3364,3286),(3365,3287),(3367,3289),(3368,3290),(3369,3291),(3371,3295),(3372,3296),(3377,3297),(3380,3298),(3382,3299),(3383,3300),(3384,3301),(3386,3303),(3387,3304),(3388,3305),(3390,3309),(3391,3310),(3394,3311),(3397,3312),(3398,3313),(3399,3314),(3400,3315),(3402,3317),(3403,3318),(3404,3319),(3406,3324),(3408,3325),(3409,3326),(3410,3327),(3411,3328),(3415,3329),(3416,3330),(3417,3331),(3423,3332),(3425,3334),(3426,3335),(3427,3336),(3428,3337),(3430,3340),(3431,3341),(3435,3342),(3436,3343),(3437,3344),(3440,3345),(3441,3346),(3442,3347),(3447,3348),(3451,3349),(3453,3351),(3454,3352),(3455,3353),(3456,3354),(3457,3355),(3458,3356),(3459,3357),(3460,3358),(3461,3359),(3463,3364),(3464,3365),(3465,3366),(3466,3367),(3467,3368),(3470,3369),(3471,3370),(3477,3372),(3482,3373),(3483,3374),(3486,3377),(3487,3378),(3490,3379),(3491,3380),(3494,3381),(3495,3382),(3503,3384),(3504,3385),(3509,3386),(3510,3387),(3512,3388),(3514,3389),(3517,3395),(3519,3396),(3520,3397),(3521,3398),(3522,3400),(3523,3401),(3524,3402),(3525,3403),(3527,3406),(3529,3407),(3531,3408),(3532,3409),(3533,3410),(3534,3411),(3536,3412),(3538,3413),(3540,3417),(3542,3418),(3543,3419),(3544,3420),(3545,3422),(3546,3423),(3549,3424),(3552,3425),(3553,3426),(3555,3427),(3556,3428),(3559,3429),(3560,3430),(3562,3431),(3565,3432),(3566,3433),(3567,3435),(3568,3436),(3570,3437),(3573,3438),(3574,3439),(3575,3441),(3576,3442),(3577,3443),(3580,3444),(3581,3445),(3583,3446),(3586,3447),(3587,3448),(3588,3450),(3589,3451),(3594,3452),(3597,3453),(3598,3454),(3599,3455),(3604,3457),(3605,3459),(3606,3460),(3607,3461),(3608,3463),(3609,3464),(3611,3465),(3612,3466),(3613,3467),(3614,3468),(3615,3469),(3616,3471),(3617,3472),(3618,3473),(3619,3474),(3624,3475),(3625,3477),(3626,3478),(3627,3479),(3628,3480),(3629,3481),(3630,3483),(3631,3484),(3633,3487),(3634,3488),(3635,3489),(3638,3490),(3639,3491),(3640,3493),(3641,3494),(3642,3495),(3643,3496),(3644,3498),(3645,3499),(3647,3500),(3648,3501),(3649,3502),(3650,3504),(3651,3505),(3652,3506),(3657,3507),(3658,3509),(3659,3510),(3661,3512),(3663,3517),(3665,3518),(3666,3519),(3667,3520),(3668,3521),(3669,3522),(3670,3523),(3671,3524),(3672,3525),(3673,3527),(3674,3528),(3675,3529),(3676,3530),(3679,3531),(3680,3532),(3685,3533),(3690,3534),(3693,3535),(3695,3536),(3697,3537),(3698,3538),(3701,3539),(3704,3540),(3706,3541),(3711,3542),(3712,3543),(3713,3545),(3714,3546),(3716,3547),(3717,3548),(3718,3549),(3719,3550),(3723,3551),(3725,3552),(3726,3553),(3731,3554),(3736,3555),(3739,3556),(3741,3557),(3742,3558),(3743,3559),(3744,3560),(3747,3561),(3749,3562),(3752,3563),(3757,3564),(3758,3565),(3759,3567),(3760,3568),(3761,3569),(3762,3570),(3763,3571),(3766,3572),(3767,3573),(3769,3574),(3774,3575),(3779,3576),(3782,3577),(3787,3578),(3791,3579),(3792,3580),(3795,3581),(3796,3582),(3798,3583),(3803,3584),(3808,3585),(3811,3586),(3816,3587),(3820,3588),(3821,3589),(3824,3590),(3825,3591),(3827,3592),(3832,3593),(3837,3594),(3840,3595),(3845,3596),(3848,3597),(3853,3599),(3856,3600),(3857,3601),(3862,3602),(3867,3603),(3870,3604),(3875,3605),(3876,3607),(3877,3608),(3878,3609),(3880,3610),(3881,3611),(3882,3612),(3883,3613),(3884,3614),(3885,3615),(3887,3616),(3888,3617),(3889,3618),(3891,3623),(3893,3624),(3894,3625),(3895,3626),(3896,3627),(3897,3628),(3898,3629),(3899,3630),(3900,3631),(3901,3632),(3902,3633),(3903,3634),(3904,3635),(3905,3637),(3906,3638),(3907,3639),(3908,3640),(3909,3641),(3912,3642),(3913,3644),(3914,3645),(3920,3646),(3921,3648),(3922,3649),(3923,3650),(3924,3651),(3925,3652),(3928,3653),(3929,3654),(3930,3655),(3931,3656),(3932,3657),(3933,3658),(3939,3660),(3948,3661),(3950,3662),(3951,3663),(3954,3664),(3957,3665),(3959,3666),(3964,3667),(3965,3668),(3966,3671),(3967,3672),(3969,3673),(3970,3674),(3971,3675),(3972,3676),(3973,3678),(3974,3679),(3976,3680),(3978,3681),(3979,3682),(3980,3683),(3981,3684),(3993,3685),(4005,3686),(4017,3687),(4018,3688),(4019,3689),(4027,3691),(4035,3694),(4036,3695),(4037,3696),(4038,3697),(4039,3698),(4045,3700),(4054,3701),(4056,3702),(4057,3703),(4060,3704),(4062,3705),(4065,3706),(4070,3707),(4071,3708),(4072,3711),(4073,3712),(4074,3713),(4075,3714),(4076,3715),(4080,3716),(4081,3717),(4084,3718),(4088,3719),(4091,3721),(4095,3723),(4096,3724),(4097,3725),(4101,3726),(4102,3727),(4105,3728),(4109,3729),(4112,3731),(4116,3733),(4117,3734),(4118,3735),(4122,3736),(4123,3737),(4126,3738),(4130,3739),(4133,3741),(4137,3743),(4138,3744),(4144,3745),(4150,3746),(4156,3747),(4157,3748),(4158,3749),(4164,3750),(4165,3751),(4166,3752),(4167,3753),(4176,3754),(4177,3755),(4178,3756),(4182,3757),(4183,3758),(4187,3759),(4191,3760),(4194,3762),(4198,3764),(4199,3765),(4200,3766),(4209,3767),(4210,3768),(4211,3769),(4215,3770),(4216,3771),(4220,3772),(4224,3773),(4227,3775),(4231,3777),(4232,3778),(4236,3779),(4237,3780),(4242,3782),(4246,3784),(4247,3786),(4248,3787),(4249,3788),(4251,3789),(4252,3790),(4254,3793),(4255,3794),(4256,3795),(4257,3796),(4258,3797),(4259,3800),(4260,3801),(4261,3802),(4267,3804),(4276,3805),(4277,3806),(4278,3808),(4279,3809),(4280,3810),(4282,3811),(4283,3812),(4284,3813),(4285,3814),(4286,3815),(4287,3816),(4289,3817),(4290,3818),(4291,3819),(4293,3822),(4295,3823),(4296,3824),(4297,3825),(4298,3826),(4299,3827),(4300,3828),(4301,3829),(4302,3830),(4303,3831),(4304,3832),(4305,3833),(4306,3834),(4307,3835),(4308,3836),(4309,3837),(4310,3838),(4311,3839),(4312,3840),(4313,3841),(4314,3842),(4315,3843),(4316,3845),(4319,3846),(4321,3847),(4323,3848),(4325,3849),(4328,3850),(4331,3851),(4334,3852),(4339,3853),(4343,3854),(4346,3855),(4347,3856),(4348,3857),(4349,3858),(4350,3859),(4351,3860),(4352,3861),(4353,3862),(4354,3864),(4355,3866),(4357,3867),(4358,3868),(4359,3869),(4360,3870),(4361,3872),(4362,3873),(4363,3874),(4364,3875),(4365,3876),(4366,3877),(4367,3878),(4368,3879),(4369,3880),(4370,3881),(4371,3882),(4372,3883),(4373,3884),(4374,3885),(4375,3886),(4376,3887),(4377,3889),(4378,3891),(4380,3892),(4382,3893),(4384,3894),(4386,3895),(4388,3896),(4390,3897),(4392,3900),(4393,3901),(4398,3904),(4399,3905),(4404,3906),(4409,3907),(4410,3908),(4411,3909),(4415,3910),(4419,3911),(4425,3912),(4429,3915),(4430,3916),(4433,3917),(4436,3918),(4437,3919),(4438,3920),(4440,3921),(4442,3922),(4445,3923),(4447,3927),(4448,3928),(4449,3929),(4450,3930),(4452,3931),(4453,3933),(4455,3936),(4456,3937),(4457,3938),(4458,3939),(4460,3940),(4461,3942),(4463,3945),(4464,3946),(4465,3947),(4466,3948),(4468,3949),(4469,3951),(4471,3954),(4473,3955),(4475,3956),(4476,3957),(4477,3958),(4478,3960),(4480,3963),(4484,3964),(4485,3965),(4486,3966),(4487,3967),(4488,3968),(4489,3969),(4490,3970),(4491,3971),(4494,3972),(4497,3973),(4498,3974),(4499,3975),(4500,3976),(4501,3977),(4502,3978),(4503,3980),(4504,3981),(4508,3984),(4512,3985),(4513,3986),(4514,3987),(4515,3988),(4516,3989),(4517,3990),(4518,3991),(4519,3992),(4522,3993),(4525,3994),(4526,3995),(4527,3996),(4528,3997),(4529,3998),(4530,3999),(4531,4001),(4532,4002),(4536,4005),(4538,4006),(4539,4007),(4540,4008),(4541,4010),(4543,4013),(4544,4014),(4545,4015),(4549,4018),(4552,4019),(4555,4020),(4558,4021),(4560,4022),(4563,4023),(4569,4026),(4570,4027),(4571,4028),(4575,4031),(4576,4032),(4577,4033),(4581,4036),(4582,4037),(4585,4038),(4588,4039),(4589,4040),(4590,4041),(4592,4042),(4594,4043),(4597,4044),(4599,4047),(4601,4048),(4602,4049),(4603,4050),(4604,4051),(4606,4052),(4608,4053),(4610,4054),(4612,4055),(4614,4057),(4615,4058),(4616,4059),(4617,4060),(4618,4061),(4619,4062),(4620,4063),(4621,4064),(4622,4065),(4623,4066),(4624,4067),(4625,4068),(4626,4069),(4627,4070),(4628,4071),(4629,4073),(4630,4074),(4631,4075),(4632,4076),(4633,4077),(4634,4078),(4635,4079),(4636,4080),(4637,4081),(4638,4082),(4639,4083),(4640,4084),(4641,4085),(4643,4087),(4644,4088),(4645,4089),(4646,4091),(4647,4092),(4650,4095),(4651,4096),(4653,4099),(4654,4100),(4655,4101),(4656,4102),(4658,4103),(4659,4105),(4661,4108),(4662,4109),(4663,4110),(4664,4111),(4666,4112),(4667,4114),(4669,4117),(4671,4118),(4672,4119),(4673,4120),(4674,4121),(4675,4122),(4676,4123),(4677,4124),(4679,4125),(4680,4127),(4681,4128),(4682,4129),(4684,4130),(4686,4131),(4687,4133),(4688,4134),(4689,4135),(4690,4136),(4691,4137),(4694,4138),(4695,4140),(4697,4141),(4698,4142),(4699,4144),(4700,4145),(4701,4146),(4702,4147),(4703,4148),(4704,4149),(4706,4150),(4707,4151),(4708,4152),(4709,4153),(4710,4154),(4711,4155),(4712,4156),(4713,4157),(4714,4158),(4715,4159),(4716,4161),(4717,4162),(4718,4163),(4720,4164),(4721,4165),(4722,4166),(4723,4167),(4724,4168),(4725,4169),(4726,4170),(4727,4172),(4729,4175),(4730,4177),(4731,4178),(4732,4179),(4733,4182),(4737,4183),(4738,4184),(4739,4185),(4740,4187),(4742,4188),(4744,4192),(4745,4193),(4746,4194),(4747,4195),(4749,4197),(4750,4198),(4752,4199),(4754,4202),(4755,4203),(4756,4204),(4757,4205),(4758,4206),(4760,4208),(4761,4209),(4763,4210),(4764,4211),(4766,4212),(4768,4215),(4769,4216),(4770,4217),(4772,4218),(4773,4219),(4775,4220),(4777,4223),(4779,4224),(4780,4225),(4781,4226),(4782,4227),(4783,4228),(4784,4229),(4785,4230),(4786,4231),(4787,4232),(4788,4233),(4789,4234),(4790,4235),(4791,4237),(4792,4238),(4793,4239),(4794,4240),(4795,4241),(4796,4242),(4797,4244),(4798,4245),(4799,4246),(4800,4247),(4801,4248),(4802,4249),(4803,4250),(4805,4253),(4806,4254),(4807,4255),(4808,4256),(4809,4258),(4810,4259),(4812,4260),(4813,4261),(4814,4262),(4816,4264),(4817,4266),(4819,4269),(4821,4270),(4822,4271),(4823,4272),(4824,4273),(4825,4274),(4828,4275),(4829,4276),(4830,4277),(4831,4278),(4832,4279),(4833,4280),(4834,4281),(4835,4282),(4836,4283),(4837,4284),(4838,4285),(4839,4286),(4840,4287),(4841,4288),(4842,4289),(4843,4290),(4844,4291),(4845,4292),(4846,4293),(4847,4295),(4848,4296),(4849,4297),(4850,4298),(4851,4299),(4852,4301),(4853,4302),(4855,4303),(4856,4304),(4857,4305),(4858,4307),(4859,4308),(4861,4309),(4862,4310),(4863,4311),(4864,4313),(4865,4314),(4867,4315),(4868,4316),(4869,4317),(4870,4319),(4871,4320),(4872,4321),(4873,4322),(4874,4324),(4875,4325),(4876,4326),(4877,4328),(4878,4329),(4879,4330),(4880,4332),(4881,4333),(4883,4334),(4886,4335),(4887,4336),(4888,4337),(4889,4338),(4891,4339),(4892,4340),(4894,4341),(4896,4342),(4897,4345),(4898,4347),(4899,4348),(4900,4349),(4901,4350),(4902,4351),(4903,4352),(4904,4353),(4905,4354),(4906,4355),(4907,4357),(4908,4358),(4909,4361),(4910,4362),(4911,4363),(4912,4365),(4913,4366),(4914,4367),(4915,4369),(4916,4370),(4917,4371),(4918,4372),(4919,4373),(4920,4374),(4921,4375),(4922,4376),(4923,4378),(4924,4379),(4925,4380),(4926,4381),(4927,4382),(4928,4384),(4930,4387),(4931,4388),(4932,4389),(4933,4390),(4934,4391),(4935,4392),(4938,4393),(4939,4395),(4940,4396),(4941,4397),(4942,4398),(4943,4399),(4945,4401),(4947,4405),(4948,4406),(4949,4407),(4950,4409),(4951,4410),(4952,4412),(4954,4415),(4955,4416),(4956,4417),(4957,4418),(4959,4419),(4960,4421),(4962,4425),(4963,4426),(4964,4427),(4967,4428),(4969,4429),(4970,4430),(4971,4431),(4973,4432),(4975,4434),(4977,4435),(4979,4439),(4980,4440),(4982,4441),(4983,4442),(4984,4443),(4985,4446),(4987,4449),(4988,4450),(4989,4451),(4990,4452),(4992,4453),(4993,4455),(4995,4461),(4997,4462),(4998,4463),(4999,4464),(5000,4465),(5001,4466),(5002,4467),(5003,4468),(5004,4469),(5005,4470),(5006,4471),(5007,4472),(5008,4473),(5009,4474),(5010,4475),(5011,4476),(5012,4478),(5013,4479),(5014,4480),(5015,4481),(5016,4482),(5017,4483),(5018,4484),(5019,4485),(5020,4486),(5021,4487),(5022,4488),(5023,4489),(5024,4490),(5025,4491),(5026,4492),(5027,4493),(5028,4494),(5029,4496),(5030,4497),(5031,4498),(5032,4499),(5033,4500),(5034,4502),(5035,4503),(5036,4504),(5037,4505),(5038,4506),(5039,4508),(5040,4509),(5041,4510),(5042,4511),(5043,4512),(5044,4513),(5045,4514),(5046,4515),(5047,4516),(5048,4517),(5050,4518),(5052,4520),(5053,4521),(5055,4523),(5056,4524),(5057,4525),(5058,4526),(5060,4527),(5061,4528),(5063,4529),(5065,4530),(5066,4533),(5067,4535),(5068,4536),(5069,4537),(5070,4538),(5071,4539),(5072,4540),(5074,4541),(5075,4543),(5076,4544),(5077,4545),(5078,4546),(5083,4548),(5084,4551),(5085,4552),(5086,4553),(5087,4554),(5089,4555),(5090,4556),(5091,4557),(5092,4558),(5093,4559),(5094,4560),(5095,4561),(5096,4562),(5097,4563),(5098,4564),(5099,4565),(5100,4566),(5101,4567),(5102,4569),(5103,4570),(5104,4571),(5106,4572),(5108,4573),(5114,4574),(5115,4575),(5118,4577),(5121,4580),(5123,4582),(5125,4583),(5126,4584),(5128,4585),(5130,4586),(5132,4587),(5135,4588),(5138,4589),(5140,4593),(5141,4594),(5142,4595),(5143,4596),(5144,4597),(5145,4598),(5146,4599),(5147,4600),(5148,4601),(5149,4602),(5150,4603),(5151,4604),(5152,4605),(5153,4606),(5154,4608),(5155,4609),(5156,4610),(5158,4611),(5160,4612),(5166,4613),(5167,4614),(5169,4616),(5170,4618),(5171,4619),(5174,4620),(5175,4621),(5176,4622),(5177,4623),(5178,4625),(5179,4626),(5180,4627),(5181,4628),(5182,4630),(5183,4631),(5184,4632),(5185,4633),(5186,4634),(5187,4635),(5188,4636),(5189,4637),(5190,4638),(5191,4639),(5195,4640),(5196,4641),(5197,4642),(5199,4644),(5201,4645),(5203,4649),(5204,4650),(5205,4651),(5206,4653),(5207,4654),(5208,4657),(5209,4658),(5210,4659),(5211,4660),(5212,4661),(5213,4662),(5214,4664),(5215,4666),(5216,4667),(5217,4668),(5218,4669),(5219,4671),(5220,4673),(5221,4675),(5222,4676),(5225,4677),(5229,4678),(5236,4681),(5237,4682),(5238,4683),(5239,4684),(5240,4685),(5242,4686),(5243,4688),(5245,4691),(5247,4692),(5248,4693),(5249,4694),(5250,4695),(5251,4696),(5252,4697),(5253,4698),(5254,4699),(5255,4700),(5256,4701),(5257,4702),(5258,4703),(5259,4704),(5261,4706),(5262,4707),(5263,4708),(5264,4709),(5265,4711),(5266,4712),(5267,4714),(5268,4716),(5269,4717),(5270,4718),(5271,4719),(5272,4720),(5273,4721),(5274,4722),(5275,4723),(5276,4724),(5277,4725),(5278,4726),(5279,4727),(5280,4728),(5281,4729),(5282,4730),(5283,4731),(5284,4732),(5285,4733),(5286,4734),(5287,4735),(5288,4736),(5289,4737),(5290,4738),(5291,4739),(5292,4740),(5293,4741),(5294,4742),(5295,4743),(5296,4744),(5297,4745),(5302,4748),(5303,4749),(5306,4750),(5307,4751),(5308,4752),(5309,4753),(5310,4754),(5311,4755),(5312,4756),(5313,4757),(5314,4758),(5315,4759),(5316,4760),(5317,4761),(5318,4762),(5319,4763),(5320,4764),(5321,4765),(5322,4766),(5323,4767),(5324,4768),(5325,4769),(5326,4770),(5328,4773),(5329,4774),(5331,4775),(5333,4776),(5335,4777),(5337,4778),(5339,4779),(5341,4780),(5343,4781),(5344,4782),(5346,4783),(5348,4786),(5349,4787),(5350,4788),(5352,4789),(5354,4792),(5355,4793),(5356,4794),(5357,4795),(5358,4796),(5360,4798),(5361,4799),(5363,4800),(5364,4801),(5366,4802),(5368,4805),(5369,4806),(5370,4807),(5371,4808),(5372,4809),(5374,4811),(5375,4812),(5377,4813),(5379,4816),(5380,4817),(5381,4818),(5382,4819),(5383,4820),(5385,4822),(5386,4823),(5388,4824),(5390,4827),(5391,4828),(5392,4829),(5393,4830),(5394,4831),(5396,4833),(5397,4834),(5399,4835),(5401,4838),(5402,4839),(5403,4840),(5404,4841),(5406,4842),(5408,4843),(5410,4844),(5411,4846),(5412,4847),(5414,4848),(5416,4849),(5418,4850),(5419,4852),(5420,4853),(5422,4854),(5424,4855),(5425,4857),(5426,4858),(5428,4859),(5430,4860),(5432,4861),(5434,4862),(5435,4864),(5436,4865),(5438,4866),(5439,4868),(5440,4869),(5442,4870),(5444,4871),(5445,4873),(5446,4874),(5448,4875),(5449,4877),(5450,4878),(5452,4879),(5454,4880),(5456,4881),(5457,4883),(5458,4884),(5460,4885),(5462,4886),(5463,4888),(5465,4891),(5466,4892),(5468,4893),(5470,4894),(5472,4895),(5474,4896),(5476,4897),(5478,4898),(5480,4899),(5482,4900),(5484,4901),(5486,4902),(5488,4903),(5490,4904),(5492,4905),(5494,4906),(5496,4907),(5498,4908),(5500,4909),(5502,4910),(5504,4911),(5506,4912),(5508,4913),(5510,4914),(5512,4921),(5514,4922),(5515,4923),(5516,4924),(5517,4925),(5518,4926),(5519,4927),(5520,4928),(5521,4929),(5523,4931),(5524,4933),(5525,4934),(5526,4935),(5529,4936),(5530,4937),(5531,4938),(5532,4939),(5533,4940),(5535,4941),(5538,4942),(5540,4943),(5541,4944),(5542,4946),(5543,4947),(5544,4948),(5547,4949),(5548,4950),(5549,4951),(5550,4952),(5552,4953),(5553,4954),(5554,4955),(5555,4956),(5556,4957),(5557,4958),(5558,4959),(5561,4960),(5565,4961),(5566,4962),(5567,4963),(5568,4964),(5569,4965),(5570,4966),(5571,4967),(5573,4968),(5574,4969),(5575,4970),(5578,4971),(5580,4972),(5582,4973),(5583,4974),(5586,4975),(5588,4976),(5590,4978),(5591,4979),(5592,4980),(5593,4981),(5594,4982),(5595,4983),(5596,4984),(5597,4985),(5598,4986),(5599,4987),(5600,4988),(5601,4989),(5608,4990),(5609,4992),(5610,4993),(5611,4994),(5612,4995),(5613,4997),(5614,4998),(5615,4999),(5616,5000),(5617,5001),(5618,5002),(5619,5003),(5620,5004),(5621,5005),(5624,5006),(5625,5007),(5626,5008),(5631,5009),(5636,5011),(5637,5012),(5640,5013),(5641,5014),(5642,5015),(5647,5016),(5650,5017),(5651,5020),(5652,5021),(5654,5022),(5655,5023),(5656,5024),(5657,5025),(5658,5026),(5659,5027),(5660,5028),(5662,5029),(5665,5030),(5666,5031),(5667,5033),(5668,5034),(5669,5035),(5670,5036),(5671,5037),(5672,5038),(5673,5039),(5674,5040),(5675,5041),(5676,5042),(5679,5043),(5680,5044),(5681,5045),(5682,5046),(5683,5047),(5684,5048),(5685,5049),(5686,5050),(5687,5051),(5688,5052),(5689,5053),(5690,5054),(5691,5055),(5692,5056),(5693,5057),(5694,5058),(5695,5059),(5696,5060),(5701,5061),(5704,5062),(5705,5063),(5706,5065),(5707,5066),(5709,5067),(5710,5068),(5713,5069),(5716,5070),(5717,5071),(5718,5072),(5719,5073),(5720,5074),(5721,5076),(5722,5077),(5723,5078),(5724,5079),(5725,5080),(5726,5081),(5727,5082),(5728,5083),(5729,5084),(5730,5085),(5731,5086),(5732,5087),(5733,5088),(5734,5089),(5735,5092),(5736,5093),(5737,5095),(5738,5096),(5739,5097),(5741,5098),(5742,5099),(5744,5100),(5747,5101),(5749,5102),(5750,5103),(5751,5104),(5752,5105),(5753,5106),(5754,5107),(5755,5108),(5756,5109),(5757,5110),(5758,5111),(5759,5112),(5761,5113),(5762,5114),(5763,5115),(5766,5116),(5768,5117),(5770,5118),(5771,5119),(5774,5120),(5776,5121),(5778,5123),(5779,5124),(5780,5125),(5781,5126),(5782,5127),(5783,5128),(5784,5129),(5785,5130),(5786,5131),(5787,5132),(5788,5133),(5789,5134),(5798,5135),(5799,5137),(5800,5138),(5801,5139),(5802,5140),(5803,5142),(5804,5143),(5805,5144),(5806,5145),(5807,5146),(5808,5147),(5809,5148),(5810,5149),(5811,5150),(5816,5151),(5817,5152),(5818,5153),(5823,5154),(5828,5156),(5829,5157),(5832,5158),(5833,5159),(5834,5160),(5839,5161),(5842,5162),(5843,5165),(5844,5166),(5846,5167),(5847,5168),(5849,5169),(5852,5170),(5854,5171),(5855,5172),(5856,5173),(5857,5174),(5858,5175),(5859,5177),(5860,5178),(5861,5179),(5862,5182),(5863,5183),(5864,5184),(5866,5185),(5868,5186),(5870,5187),(5872,5188),(5873,5189),(5874,5190),(5875,5191),(5876,5192),(5877,5193),(5880,5194),(5881,5195),(5882,5196),(5885,5198),(5888,5199),(5891,5202),(5892,5203),(5893,5204),(5895,5205),(5898,5206),(5899,5207),(5900,5208),(5901,5209),(5902,5210),(5903,5211),(5906,5213),(5907,5214),(5910,5215),(5913,5216),(5914,5217),(5915,5219),(5918,5220),(5920,5221),(5922,5222),(5924,5223),(5925,5224),(5926,5225),(5927,5226),(5928,5230),(5929,5231),(5930,5232),(5931,5233),(5932,5234),(5933,5235),(5934,5236),(5935,5237),(5936,5238),(5937,5239),(5938,5240),(5939,5241),(5940,5242),(5941,5243),(5942,5244),(5943,5245),(5944,5246),(5945,5247),(5946,5249),(5947,5250),(5948,5251),(5949,5252),(5950,5253),(5951,5254),(5952,5255),(5953,5256),(5954,5257),(5955,5258),(5956,5259),(5957,5260),(5958,5261),(5959,5262),(5961,5263),(5963,5264),(5966,5265),(5968,5266),(5969,5267),(5970,5268),(5973,5269),(5974,5272),(5975,5273),(5976,5274),(5977,5275),(5978,5277),(5979,5278),(5980,5279),(5981,5280),(5982,5281),(5983,5282),(5984,5283),(5985,5284),(5986,5285),(5987,5286),(5988,5287),(5989,5288),(5990,5289),(5991,5290),(5992,5291),(5995,5292),(5996,5295),(5997,5296),(5998,5297),(5999,5298),(6000,5299),(6001,5300),(6002,5301),(6003,5303),(6004,5304),(6005,5305),(6006,5306),(6007,5307),(6008,5309),(6009,5310),(6010,5311),(6011,5313),(6012,5314),(6013,5315),(6014,5316),(6015,5317),(6016,5319),(6018,5321),(6019,5322),(6020,5323),(6021,5324),(6022,5325),(6023,5326),(6024,5327),(6025,5328),(6026,5329),(6027,5330),(6028,5331),(6029,5332),(6030,5333),(6032,5334),(6036,5335),(6039,5336),(6040,5337),(6041,5338),(6042,5339),(6043,5340),(6044,5343),(6045,5344),(6046,5345),(6047,5346),(6048,5347),(6049,5348),(6050,5349),(6051,5350),(6052,5351),(6053,5352),(6054,5353),(6055,5354),(6056,5355),(6057,5356),(6058,5357),(6059,5358),(6060,5359),(6061,5360),(6062,5361),(6063,5362),(6065,5363),(6066,5365),(6067,5366),(6068,5367),(6069,5368),(6070,5369),(6071,5370),(6072,5371),(6073,5372),(6074,5373),(6075,5375),(6076,5376),(6077,5377),(6078,5378),(6079,5379),(6080,5380),(6082,5381),(6084,5382),(6085,5384),(6086,5385),(6088,5386),(6090,5387),(6092,5389),(6093,5390),(6094,5391),(6095,5392),(6096,5393),(6097,5394),(6098,5395),(6099,5396),(6100,5397),(6101,5398),(6102,5399),(6103,5400),(6104,5401),(6105,5402),(6106,5403),(6107,5404),(6108,5406),(6109,5407),(6110,5408),(6111,5409),(6112,5410),(6113,5411),(6114,5412),(6115,5413),(6116,5414),(6117,5415),(6118,5416),(6119,5417),(6120,5418),(6121,5419),(6126,5420),(6127,5421),(6128,5422),(6129,5423),(6130,5424),(6131,5425),(6133,5427),(6134,5428),(6135,5429),(6136,5430),(6137,5431),(6138,5432),(6139,5433),(6140,5434),(6141,5435),(6142,5436),(6143,5437),(6144,5439),(6145,5440),(6146,5441),(6147,5442),(6148,5443),(6149,5444),(6150,5445),(6153,5446),(6154,5447),(6158,5449),(6161,5451),(6162,5452),(6163,5456),(6166,5457),(6169,5458),(6170,5459),(6171,5460),(6172,5461),(6173,5462),(6174,5463),(6175,5464),(6176,5465),(6177,5466),(6178,5467),(6179,5468),(6180,5469),(6181,5470),(6182,5471),(6185,5472),(6186,5473),(6187,5474),(6188,5475),(6189,5476),(6192,5477),(6195,5479),(6196,5480),(6197,5481),(6198,5482),(6199,5483),(6200,5484),(6201,5485),(6202,5486),(6203,5487),(6208,5488),(6209,5491),(6210,5492),(6211,5493),(6212,5494),(6213,5495),(6214,5496),(6215,5497),(6216,5498),(6221,5499),(6222,5501),(6223,5502),(6224,5503),(6225,5504),(6226,5506),(6228,5507),(6229,5508),(6230,5509),(6232,5510),(6233,5511),(6234,5512),(6235,5513),(6236,5514),(6238,5515),(6240,5516),(6241,5517),(6242,5518),(6243,5519),(6244,5520),(6245,5523),(6246,5524),(6247,5525),(6248,5526),(6249,5527),(6250,5528),(6251,5529),(6252,5530),(6255,5531),(6257,5532),(6259,5534),(6261,5535),(6262,5536),(6263,5537),(6264,5538),(6265,5539),(6266,5540),(6267,5541),(6268,5542),(6271,5544),(6272,5546),(6273,5547),(6274,5548),(6275,5549),(6278,5550),(6279,5551),(6281,5552),(6284,5554),(6285,5556),(6286,5558),(6287,5559),(6290,5560),(6291,5562),(6292,5564),(6293,5565),(6294,5566),(6295,5567),(6297,5568),(6298,5569),(6299,5570),(6300,5571),(6302,5572),(6303,5573),(6304,5574),(6307,5575),(6308,5576),(6310,5578),(6313,5580),(6314,5581),(6315,5582),(6316,5583),(6317,5587),(6318,5588),(6319,5589),(6320,5590),(6321,5591),(6322,5592),(6323,5593),(6324,5594),(6325,5595),(6326,5596),(6327,5597),(6328,5598),(6329,5599),(6330,5600),(6332,5601),(6333,5602),(6334,5603),(6335,5604),(6336,5605),(6339,5606),(6340,5607),(6343,5608),(6344,5609),(6347,5610),(6351,5611),(6355,5613),(6356,5614),(6357,5615),(6358,5616),(6359,5617),(6364,5618),(6366,5619),(6367,5620),(6369,5621),(6370,5622),(6373,5623),(6374,5624),(6375,5625),(6376,5626),(6377,5627),(6378,5628),(6383,5629),(6385,5630),(6386,5631),(6388,5632),(6391,5633),(6392,5634),(6395,5635),(6396,5636),(6397,5637),(6399,5638),(6400,5639),(6401,5640),(6403,5641),(6404,5642),(6405,5643),(6407,5644),(6410,5645),(6411,5646),(6413,5647),(6414,5648),(6417,5649),(6418,5650),(6420,5651),(6421,5652),(6423,5653),(6424,5654),(6425,5655),(6429,5656),(6430,5657),(6431,5658),(6434,5659),(6435,5660),(6439,5661),(6441,5662),(6444,5663),(6446,5665),(6448,5666),(6449,5667),(6450,5668),(6451,5669),(6454,5670),(6455,5671),(6458,5672),(6459,5674),(6460,5675),(6461,5676),(6465,5678),(6466,5679),(6467,5680),(6468,5681),(6469,5682),(6470,5683),(6472,5684),(6473,5685),(6474,5686),(6477,5687),(6479,5688),(6481,5689),(6482,5690),(6485,5691),(6487,5692),(6489,5694),(6490,5695),(6491,5696),(6492,5697),(6493,5698),(6494,5699),(6495,5700),(6496,5701),(6497,5702),(6498,5703),(6499,5704),(6500,5705),(6505,5706),(6506,5708),(6507,5709),(6508,5710),(6509,5711),(6510,5713),(6511,5714),(6512,5715),(6513,5716),(6514,5717),(6515,5718),(6516,5719),(6517,5720),(6518,5721),(6519,5722),(6520,5723),(6521,5724),(6526,5725),(6531,5727),(6532,5728),(6535,5729),(6536,5730),(6537,5731),(6542,5732),(6545,5733),(6546,5736),(6547,5737),(6549,5738),(6550,5739),(6551,5740),(6552,5741),(6553,5742),(6554,5743),(6556,5744),(6559,5745),(6560,5746),(6561,5750),(6562,5751),(6563,5752),(6564,5753),(6565,5754),(6566,5755),(6567,5756),(6568,5757),(6569,5758),(6570,5759),(6571,5760),(6572,5761),(6573,5762),(6574,5763),(6575,5764),(6576,5765),(6577,5766),(6578,5767),(6582,5768),(6583,5769),(6584,5771),(6585,5774),(6586,5775),(6587,5776),(6588,5777),(6589,5778),(6596,5780),(6597,5782),(6598,5783),(6599,5785),(6600,5786),(6601,5787),(6602,5788),(6603,5789),(6604,5790),(6605,5791),(6606,5792),(6608,5793),(6609,5794),(6610,5795),(6611,5796),(6612,5797),(6613,5798),(6614,5799),(6615,5800),(6616,5801),(6618,5802),(6620,5803),(6621,5804),(6623,5806),(6624,5807),(6625,5808),(6626,5809),(6627,5810),(6628,5811),(6630,5812),(6631,5813),(6632,5814),(6633,5817),(6634,5818),(6635,5819),(6636,5820),(6637,5822),(6638,5823),(6639,5824),(6640,5825),(6641,5826),(6642,5827),(6643,5828),(6644,5829),(6646,5830),(6647,5831),(6648,5832),(6649,5833),(6651,5834),(6653,5836),(6654,5837),(6655,5838),(6657,5841),(6658,5842),(6659,5843),(6661,5844),(6662,5845),(6663,5846),(6664,5847),(6665,5848),(6666,5849),(6668,5850),(6671,5851),(6672,5852),(6673,5854),(6674,5855),(6675,5856),(6677,5857),(6678,5858),(6679,5859),(6680,5860),(6681,5861),(6682,5862),(6684,5863),(6687,5864),(6688,5865),(6689,5867),(6690,5868),(6692,5869),(6693,5870),(6694,5871),(6695,5872),(6696,5873),(6697,5874),(6699,5875),(6700,5876),(6701,5877),(6702,5881),(6703,5882),(6704,5883),(6705,5884),(6706,5885),(6707,5886),(6708,5887),(6709,5888),(6710,5889),(6712,5890),(6713,5891),(6714,5892),(6715,5893),(6716,5894),(6717,5895),(6718,5896),(6721,5897),(6723,5898),(6724,5899),(6725,5900),(6726,5901),(6727,5902),(6728,5904),(6729,5906),(6730,5911),(6731,5912),(6732,5913),(6733,5914),(6734,5915),(6735,5916),(6736,5917),(6737,5918),(6741,5919),(6742,5920),(6744,5922),(6745,5924),(6746,5925),(6747,5926),(6748,5927),(6749,5928),(6750,5929),(6752,5930),(6753,5931),(6755,5932),(6758,5933),(6759,5934),(6760,5935),(6761,5936),(6763,5937),(6764,5938),(6765,5939),(6768,5940),(6769,5941),(6771,5943),(6774,5945),(6775,5946),(6776,5947),(6777,5950),(6778,5951),(6779,5952),(6780,5953),(6781,5954),(6782,5955),(6784,5958),(6788,5959),(6789,5960),(6790,5961),(6791,5962),(6792,5963),(6793,5964),(6796,5965),(6800,5966),(6801,5967),(6802,5968),(6803,5969),(6805,5970),(6806,5971),(6811,5972),(6812,5973),(6813,5974),(6819,5975),(6820,5977),(6821,5978),(6822,5979),(6823,5980),(6825,5981),(6826,5983),(6827,5984),(6829,5985),(6831,5986),(6834,5987),(6836,5989),(6839,5990),(6846,5991),(6847,5992),(6848,5993),(6849,5994),(6850,5995),(6851,5996),(6853,5999),(6854,6000),(6855,6001),(6856,6002),(6857,6003),(6858,6004),(6859,6006),(6860,6007),(6861,6008),(6862,6009),(6863,6010),(6865,6011),(6866,6012),(6868,6013),(6871,6014),(6873,6015),(6874,6016),(6875,6017),(6876,6018),(6877,6019),(6878,6021),(6879,6022),(6880,6023),(6881,6024),(6882,6025),(6883,6026),(6884,6027),(6885,6028),(6886,6029),(6891,6030),(6892,6031),(6893,6032),(6899,6033),(6900,6034),(6902,6035),(6903,6036),(6904,6037),(6905,6038),(6907,6039),(6908,6040),(6910,6042),(6912,6044),(6913,6045),(6914,6046),(6915,6047),(6916,6048),(6917,6049),(6918,6050),(6920,6051),(6923,6052),(6924,6053),(6925,6054),(6926,6055),(6927,6056),(6928,6057),(6930,6058),(6931,6059),(6934,6060),(6937,6061),(6938,6062),(6939,6063),(6940,6064),(6941,6065),(6942,6067),(6943,6068),(6944,6069),(6947,6070),(6949,6072),(6950,6073),(6951,6074),(6952,6075),(6954,6076),(6955,6077),(6956,6078),(6958,6079),(6961,6080),(6962,6081),(6963,6082),(6964,6083),(6965,6084),(6966,6086),(6967,6087),(6968,6088),(6970,6089),(6971,6090),(6972,6091),(6973,6092),(6974,6093),(6979,6094),(6980,6097),(6981,6098),(6982,6099),(6984,6100),(6986,6102),(6987,6103),(6988,6104),(6989,6105),(6991,6107),(6992,6109),(6993,6110),(6994,6111),(6996,6112),(6997,6113),(6998,6114),(7000,6115),(7001,6116),(7005,6118),(7006,6120),(7007,6121),(7008,6122),(7009,6123),(7010,6124),(7012,6126),(7013,6127),(7019,6128),(7022,6129),(7025,6130),(7026,6131),(7027,6134),(7028,6135),(7030,6137),(7031,6138),(7032,6139),(7033,6142),(7034,6143),(7035,6144),(7036,6145),(7037,6146),(7038,6147),(7039,6148),(7040,6149),(7042,6150),(7043,6151),(7044,6152),(7045,6153),(7046,6154),(7047,6155),(7048,6156),(7055,6158),(7056,6160),(7057,6161),(7058,6162),(7059,6163),(7060,6164),(7061,6165),(7062,6166),(7063,6167),(7064,6168),(7065,6169),(7066,6170),(7067,6171),(7068,6172),(7069,6173),(7071,6174),(7072,6175),(7074,6177),(7075,6178),(7076,6179),(7077,6180),(7078,6181),(7079,6182),(7080,6183),(7081,6184),(7083,6185),(7084,6186),(7087,6189),(7088,6190),(7089,6191),(7090,6192),(7091,6193),(7093,6194),(7094,6195),(7097,6196),(7098,6200),(7099,6201),(7100,6202),(7101,6203),(7105,6204),(7108,6205),(7109,6206),(7110,6207),(7111,6208),(7112,6209),(7113,6211),(7114,6212),(7115,6213),(7116,6214),(7117,6215),(7118,6216),(7119,6217),(7120,6218),(7121,6219),(7122,6220),(7123,6221),(7124,6222),(7125,6223),(7126,6224),(7127,6225),(7128,6226),(7129,6230),(7130,6231),(7131,6232),(7132,6233),(7133,6234),(7134,6235),(7135,6236),(7136,6237),(7137,6238),(7138,6239),(7139,6240),(7143,6241),(7146,6243),(7147,6244),(7149,6246),(7153,6247),(7156,6248),(7157,6249),(7158,6250),(7159,6251),(7160,6252),(7161,6254),(7162,6255),(7163,6256),(7164,6257),(7165,6258),(7169,6259),(7172,6260),(7173,6262),(7174,6263),(7175,6264),(7176,6266),(7177,6267),(7178,6268),(7179,6269),(7180,6270),(7181,6271),(7182,6272),(7183,6273),(7185,6274),(7188,6275),(7189,6276),(7190,6277),(7191,6279),(7193,6280),(7194,6281),(7196,6282),(7199,6283),(7200,6284),(7207,6285),(7214,6286),(7215,6287),(7217,6288),(7222,6289),(7226,6291),(7227,6292),(7228,6293),(7229,6294),(7231,6295),(7236,6296),(7239,6298),(7240,6299),(7241,6300),(7243,6301),(7244,6302),(7245,6303),(7246,6304),(7247,6305),(7248,6306),(7249,6307),(7250,6309),(7251,6310),(7252,6311),(7253,6312),(7254,6313),(7255,6314),(7256,6316),(7257,6317),(7258,6318),(7259,6319),(7260,6320),(7261,6321),(7262,6322),(7263,6323),(7264,6324),(7265,6325),(7266,6326),(7267,6327),(7268,6328),(7270,6329),(7271,6330),(7272,6331),(7273,6332),(7274,6333),(7275,6334),(7278,6335),(7280,6336),(7281,6337),(7282,6339),(7283,6340),(7284,6341),(7285,6342),(7286,6343),(7287,6344),(7288,6345),(7289,6346),(7290,6347),(7291,6348),(7292,6349),(7293,6350),(7294,6351),(7295,6352),(7297,6353),(7298,6354),(7299,6355),(7300,6356),(7301,6357),(7302,6358),(7303,6359),(7306,6360),(7307,6361),(7308,6363),(7309,6364),(7310,6365),(7311,6366),(7312,6367),(7313,6368),(7314,6369),(7315,6370),(7316,6371),(7317,6372),(7318,6373),(7319,6374),(7320,6375),(7321,6376),(7322,6377),(7323,6378),(7324,6379),(7325,6380),(7326,6381),(7328,6382),(7331,6383),(7332,6384),(7333,6386),(7334,6387),(7335,6388),(7336,6389),(7337,6390),(7338,6391),(7339,6392),(7341,6393),(7342,6394),(7343,6395),(7344,6396),(7345,6397),(7346,6398),(7348,6399),(7351,6400),(7352,6401),(7353,6403),(7354,6404),(7355,6405),(7357,6406),(7358,6407),(7359,6408),(7360,6409),(7361,6410),(7362,6411),(7364,6412),(7365,6413),(7366,6414),(7367,6416),(7368,6417),(7369,6418),(7370,6420),(7371,6421),(7372,6422),(7373,6423),(7374,6424),(7375,6426),(7376,6427),(7377,6428),(7378,6429),(7379,6430),(7380,6431),(7381,6432),(7382,6433),(7383,6436),(7384,6437),(7385,6438),(7386,6439),(7387,6440),(7388,6441),(7389,6442),(7390,6443),(7391,6444),(7392,6445),(7395,6446),(7396,6449),(7399,6451),(7400,6452),(7401,6453),(7402,6455),(7403,6456),(7404,6457),(7405,6458),(7406,6459),(7407,6460),(7408,6461),(7409,6462),(7410,6463),(7417,6465),(7418,6467),(7419,6468),(7420,6469),(7421,6470),(7422,6471),(7423,6472),(7424,6473),(7425,6474),(7426,6475),(7427,6476),(7428,6477),(7429,6478),(7430,6479),(7431,6480),(7433,6481),(7434,6482),(7435,6483),(7436,6485),(7437,6486),(7438,6487),(7439,6488),(7440,6489),(7441,6490),(7442,6491),(7443,6492),(7445,6493),(7446,6494),(7448,6495),(7449,6497),(7450,6500),(7451,6501),(7452,6502),(7453,6503),(7454,6504),(7455,6505),(7456,6506),(7457,6507),(7458,6508),(7461,6509),(7462,6510),(7463,6511),(7464,6512),(7465,6513),(7466,6514),(7467,6515),(7468,6516),(7471,6517),(7472,6518),(7473,6519),(7474,6520),(7475,6521),(7476,6522),(7477,6523),(7478,6524),(7480,6525),(7483,6526),(7484,6527),(7486,6528),(7487,6529),(7488,6530),(7489,6531),(7490,6532),(7491,6533),(7494,6534),(7495,6535),(7498,6536),(7499,6537),(7500,6538),(7502,6539),(7503,6540),(7504,6541),(7505,6542),(7506,6543),(7507,6544),(7511,6545),(7512,6546),(7513,6547),(7516,6548),(7517,6549),(7521,6550),(7524,6552),(7525,6553),(7526,6554),(7527,6555),(7528,6556),(7531,6557),(7532,6558),(7533,6560),(7534,6561),(7535,6562),(7537,6563),(7538,6564),(7539,6565),(7540,6566),(7541,6567),(7542,6568),(7544,6569),(7550,6570),(7551,6571),(7552,6573),(7556,6577),(7558,6578),(7559,6579),(7561,6580),(7562,6581),(7563,6582),(7564,6583),(7565,6585),(7566,6587),(7567,6588),(7568,6589),(7569,6590),(7570,6592),(7571,6593),(7573,6596),(7575,6597),(7576,6598),(7577,6599),(7579,6600),(7580,6601),(7581,6602),(7582,6603),(7583,6604),(7585,6605),(7588,6606),(7590,6607),(7591,6608),(7593,6609),(7594,6610),(7595,6611),(7596,6612),(7597,6613),(7598,6614),(7599,6615),(7601,6616),(7604,6617),(7606,6618),(7607,6619),(7608,6620),(7610,6621),(7612,6622),(7613,6623),(7614,6624),(7615,6625),(7617,6626),(7620,6627),(7623,6629),(7626,6630),(7628,6633),(7629,6634),(7630,6635),(7635,6636),(7637,6638),(7639,6639),(7644,6640),(7645,6643),(7646,6644),(7650,6645),(7658,6646),(7659,6647),(7660,6649),(7661,6650),(7662,6653),(7663,6654),(7665,6655),(7666,6656),(7670,6657),(7676,6659),(7677,6660),(7681,6661),(7688,6664),(7689,6665),(7693,6666),(7699,6668),(7700,6669),(7704,6670),(7710,6675),(7713,6676),(7714,6677),(7715,6678),(7717,6679),(7719,6680),(7726,6681),(7733,6682),(7735,6684),(7736,6685),(7737,6686),(7740,6687),(7741,6688),(7745,6691),(7746,6692),(7747,6693),(7748,6694),(7749,6695),(7750,6696),(7753,6700),(7754,6701),(7756,6702),(7757,6703),(7758,6704),(7761,6705),(7762,6706),(7763,6707),(7766,6709),(7769,6711),(7770,6712),(7774,6713),(7775,6714),(7778,6715),(7782,6716),(7785,6718),(7788,6719),(7789,6721),(7790,6722),(7791,6723),(7795,6724),(7796,6726),(7797,6727),(7800,6728),(7801,6729),(7803,6730),(7806,6731),(7807,6732),(7808,6733),(7809,6734),(7813,6735),(7814,6737),(7816,6739),(7817,6740),(7820,6741),(7821,6742),(7823,6743),(7826,6744),(7827,6745),(7828,6746),(7829,6748),(7830,6749),(7831,6750),(7832,6751),(7833,6752),(7834,6753),(7837,6754),(7839,6755),(7840,6756),(7842,6757),(7843,6759),(7844,6760),(7846,6761),(7847,6762),(7848,6763),(7849,6764),(7850,6765),(7852,6766),(7855,6767),(7857,6768),(7859,6771),(7861,6772),(7862,6773),(7863,6774),(7865,6775),(7866,6776),(7867,6777),(7868,6778),(7869,6779),(7871,6780),(7874,6781),(7876,6782),(7877,6783),(7878,6784),(7879,6785),(7880,6786),(7881,6787),(7883,6788),(7884,6789),(7885,6790),(7886,6791),(7889,6792),(7891,6793),(7892,6794),(7896,6795),(7897,6796),(7898,6797),(7899,6798),(7900,6799),(7901,6800),(7904,6801),(7906,6803),(7907,6804),(7908,6806),(7909,6807),(7910,6808),(7911,6809),(7912,6810),(7913,6812),(7914,6813),(7915,6814),(7916,6815),(7917,6816),(7919,6817),(7924,6818),(7925,6819),(7929,6820),(7930,6821),(7931,6822),(7932,6823),(7933,6824),(7934,6825),(7935,6826),(7936,6827),(7937,6828),(7938,6829),(7939,6830),(7941,6832),(7943,6834),(7944,6835),(7945,6836),(7946,6837),(7947,6838),(7949,6839),(7954,6840),(7955,6841),(7956,6842),(7957,6843),(7958,6844),(7959,6845),(7960,6846),(7968,6847),(7969,6848),(7970,6849),(7973,6850),(7975,6852),(7976,6853),(7979,6854),(7983,6855),(7984,6857),(7985,6858),(7986,6859),(7989,6860),(7990,6861),(7991,6862),(7992,6863),(7994,6864),(8000,6866),(8001,6867),(8002,6868),(8004,6869),(8006,6870),(8007,6871),(8008,6872),(8010,6873),(8015,6874),(8018,6876),(8023,6877),(8024,6879),(8025,6880),(8031,6881),(8039,6882),(8040,6883),(8041,6885),(8042,6886),(8043,6887),(8045,6888),(8046,6889),(8050,6890),(8056,6892),(8057,6893),(8061,6894),(8067,6896),(8070,6897),(8071,6898),(8072,6899),(8075,6900),(8076,6901),(8079,6904),(8080,6905),(8082,6906),(8083,6907),(8088,6908),(8089,6909),(8090,6910),(8093,6912),(8096,6914),(8097,6915),(8101,6916),(8102,6917),(8107,6918),(8111,6919),(8114,6921),(8119,6922),(8120,6924),(8121,6925),(8122,6926),(8125,6927),(8126,6928),(8127,6929),(8130,6930),(8132,6931),(8133,6932),(8135,6933),(8136,6936),(8137,6937),(8139,6938),(8140,6939),(8141,6940),(8142,6941),(8143,6942),(8145,6943),(8148,6944),(8150,6945),(8152,6948),(8154,6949),(8155,6950),(8156,6951),(8158,6952),(8159,6953),(8160,6954),(8161,6955),(8162,6956),(8164,6957),(8167,6958),(8169,6959),(8170,6960),(8172,6961),(8173,6962),(8174,6963),(8175,6965),(8176,6966),(8177,6967),(8179,6968),(8180,6969),(8181,6970),(8182,6972),(8183,6973),(8184,6974),(8188,6975),(8194,6977),(8197,6978),(8198,6979),(8199,6980),(8200,6981),(8204,6984),(8207,6987),(8208,6988),(8210,6989),(8211,6990),(8212,6991),(8213,6992),(8216,6993),(8217,6994),(8224,6996),(8227,6997),(8228,6998),(8237,7001),(8240,7002),(8241,7003),(8249,7005),(8250,7006),(8255,7008),(8256,7009),(8259,7010),(8260,7011),(8261,7012),(8262,7013),(8263,7014),(8267,7015),(8270,7016),(8271,7017),(8274,7020),(8275,7021),(8276,7022),(8277,7023),(8278,7024),(8279,7025),(8282,7026),(8284,7027),(8285,7028),(8287,7029),(8288,7031),(8289,7032),(8291,7033),(8292,7034),(8293,7035),(8294,7036),(8295,7037),(8297,7038),(8300,7039),(8302,7040),(8304,7043),(8306,7044),(8307,7045),(8308,7046),(8310,7047),(8311,7048),(8312,7049),(8313,7050),(8314,7051),(8316,7052),(8319,7053),(8321,7054),(8322,7055),(8324,7056),(8325,7057),(8326,7058),(8327,7059),(8328,7060),(8329,7061),(8330,7062),(8331,7063),(8332,7065),(8337,7066),(8341,7067),(8342,7068),(8343,7069),(8345,7070),(8347,7071),(8350,7072),(8351,7073),(8356,7074),(8357,7075),(8362,7076),(8370,7077),(8371,7079),(8372,7080),(8373,7081),(8375,7082),(8377,7083),(8378,7084),(8379,7085),(8380,7086),(8382,7087),(8384,7088),(8387,7089),(8388,7090),(8389,7091),(8390,7092),(8392,7093),(8393,7094),(8398,7095),(8406,7096),(8407,7098),(8408,7099),(8409,7100),(8410,7101),(8411,7102),(8412,7103),(8413,7104),(8414,7105),(8415,7108),(8416,7109),(8417,7110),(8418,7111),(8419,7112),(8421,7114),(8422,7116),(8424,7117),(8426,7118),(8429,7119),(8430,7120),(8431,7121),(8432,7122),(8433,7123),(8435,7125),(8436,7127),(8437,7128),(8438,7129),(8439,7130),(8440,7131),(8441,7132),(8442,7133),(8445,7134),(8450,7136),(8451,7137),(8453,7138),(8454,7139),(8455,7140),(8456,7141),(8457,7142),(8459,7143),(8462,7144),(8464,7145),(8467,7146),(8469,7149),(8471,7150),(8472,7151),(8473,7152),(8475,7153),(8476,7154),(8477,7155),(8478,7156),(8479,7157),(8481,7158),(8484,7159),(8486,7160),(8487,7161),(8489,7162),(8490,7163),(8491,7164),(8492,7165),(8493,7166),(8494,7167),(8495,7168),(8496,7169),(8501,7170),(8505,7171),(8506,7172),(8507,7173),(8509,7174),(8511,7175),(8512,7176),(8513,7177),(8514,7178),(8517,7179),(8518,7180),(8519,7181),(8520,7182),(8522,7183),(8523,7184),(8528,7185),(8536,7186),(8537,7188),(8538,7189),(8539,7190),(8540,7191),(8541,7192),(8542,7193),(8543,7194),(8544,7195),(8545,7198),(8546,7199),(8547,7200),(8548,7201),(8549,7202),(8551,7204),(8552,7206),(8555,7207),(8556,7208),(8557,7209),(8558,7210),(8559,7211),(8561,7213),(8562,7215),(8563,7216),(8564,7217),(8565,7218),(8566,7219),(8567,7220),(8568,7221),(8571,7222),(8576,7224),(8577,7225),(8579,7226),(8580,7227),(8581,7228),(8582,7229),(8583,7230),(8585,7231),(8588,7232),(8590,7233),(8593,7234),(8595,7237),(8597,7238),(8598,7239),(8599,7240),(8601,7241),(8602,7242),(8603,7243),(8604,7244),(8605,7245),(8607,7246),(8610,7247),(8612,7248),(8613,7249),(8615,7250),(8616,7251),(8617,7252),(8618,7253),(8619,7254),(8620,7255),(8622,7256),(8625,7257),(8627,7258),(8628,7259),(8629,7261),(8630,7262),(8631,7263),(8634,7264),(8635,7265),(8639,7267),(8640,7268),(8644,7270),(8645,7271),(8648,7272),(8649,7273),(8650,7274),(8653,7275),(8654,7276),(8655,7277),(8658,7278),(8660,7279),(8661,7280),(8666,7281),(8667,7282),(8673,7284),(8674,7285),(8675,7286),(8676,7287),(8677,7288),(8680,7289),(8681,7290),(8684,7291),(8685,7292),(8688,7293),(8689,7294),(8692,7298),(8693,7299),(8694,7300),(8695,7301),(8696,7302),(8697,7303),(8700,7304),(8702,7305),(8703,7306),(8705,7307),(8706,7309),(8707,7310),(8709,7311),(8710,7312),(8711,7313),(8712,7314),(8713,7315),(8715,7316),(8718,7317),(8720,7318),(8722,7321),(8724,7322),(8725,7323),(8726,7324),(8728,7325),(8729,7326),(8730,7327),(8731,7328),(8732,7329),(8734,7330),(8737,7331),(8739,7332),(8740,7333),(8742,7334),(8743,7335),(8744,7336),(8745,7337),(8746,7338),(8747,7339),(8750,7340),(8752,7341),(8753,7342),(8754,7343),(8757,7344),(8758,7345),(8762,7347),(8763,7348),(8767,7350),(8768,7351),(8771,7352),(8772,7353),(8773,7354),(8776,7355),(8777,7356),(8778,7357),(8779,7358),(8780,7359),(8783,7360),(8784,7361),(8785,7362),(8786,7363),(8789,7364),(8790,7365),(8793,7368),(8794,7369),(8795,7370),(8796,7371),(8797,7372),(8798,7373),(8801,7374),(8803,7375),(8804,7376),(8806,7377),(8807,7379),(8808,7380),(8810,7381),(8811,7382),(8812,7383),(8813,7384),(8814,7385),(8816,7386),(8819,7387),(8821,7388),(8823,7391),(8825,7392),(8826,7393),(8827,7394),(8829,7395),(8830,7396),(8831,7397),(8832,7398),(8833,7399),(8835,7400),(8838,7401),(8840,7402),(8841,7403),(8843,7404),(8844,7405),(8845,7406),(8846,7407),(8847,7408),(8848,7409),(8851,7410),(8853,7411),(8854,7412),(8855,7413),(8858,7414),(8859,7415),(8863,7417),(8864,7418),(8868,7420),(8869,7421),(8872,7422),(8873,7423),(8874,7424),(8877,7425),(8878,7426),(8879,7427),(8880,7428),(8881,7429),(8884,7430),(8885,7431),(8886,7432),(8887,7433),(8890,7434),(8891,7435),(8894,7438),(8895,7439),(8896,7440),(8897,7441),(8898,7442),(8899,7443),(8902,7444),(8904,7445),(8905,7446),(8907,7447),(8908,7449),(8909,7450),(8911,7451),(8912,7452),(8913,7453),(8914,7454),(8915,7455),(8917,7456),(8920,7457),(8922,7458),(8924,7461),(8926,7462),(8927,7463),(8928,7464),(8930,7465),(8931,7466),(8932,7467),(8933,7468),(8934,7469),(8936,7470),(8939,7471),(8941,7472),(8942,7473),(8944,7474),(8949,7475),(8950,7476),(8951,7477),(8952,7478),(8953,7479),(8954,7480),(8955,7481),(8956,7482),(8957,7483),(8958,7484),(8959,7485),(8960,7486),(8961,7487),(8962,7488),(8963,7489),(8964,7490),(8965,7491),(8966,7492),(8967,7493),(8970,7494),(8975,7495),(8976,7497),(8977,7498),(8979,7499),(8980,7500),(8981,7501),(8982,7502),(8983,7503),(8985,7504),(8988,7505),(8990,7506),(8992,7509),(8994,7510),(8995,7511),(8996,7512),(8998,7513),(8999,7514),(9000,7515),(9001,7516),(9002,7517),(9004,7518),(9007,7519),(9009,7520),(9010,7521),(9012,7522),(9017,7523),(9018,7524),(9019,7525),(9020,7526),(9021,7527),(9022,7528),(9023,7529),(9024,7530),(9025,7531),(9026,7532),(9027,7533),(9028,7534),(9029,7535),(9030,7536),(9031,7537),(9032,7538),(9033,7539),(9034,7540),(9035,7541),(9038,7542),(9043,7543),(9044,7545),(9045,7546),(9047,7547),(9048,7548),(9049,7549),(9050,7550),(9051,7551),(9053,7552),(9056,7553),(9058,7554),(9060,7557),(9062,7558),(9063,7559),(9064,7560),(9066,7561),(9067,7562),(9068,7563),(9069,7564),(9070,7565),(9072,7566),(9075,7567),(9077,7568),(9078,7569),(9083,7570),(9084,7571),(9085,7572),(9086,7573),(9087,7574),(9088,7575),(9090,7576),(9091,7577),(9092,7578),(9093,7579),(9096,7580),(9097,7581),(9098,7582),(9099,7583),(9100,7584),(9101,7585),(9103,7586),(9104,7587),(9105,7588),(9106,7589),(9109,7590),(9110,7591),(9113,7593),(9114,7594),(9115,7595),(9116,7596),(9118,7597),(9120,7599),(9121,7600),(9124,7601),(9125,7602),(9126,7603),(9127,7604),(9128,7605),(9131,7606),(9132,7607),(9133,7608),(9134,7609),(9136,7610),(9137,7611),(9138,7612),(9139,7613),(9141,7614),(9142,7615),(9143,7616),(9144,7617),(9145,7618),(9146,7619),(9148,7621),(9151,7623),(9152,7624),(9153,7625),(9154,7626),(9155,7628),(9156,7629),(9158,7630),(9159,7631),(9160,7632),(9161,7633),(9162,7634),(9164,7635),(9167,7636),(9169,7637),(9171,7640),(9173,7641),(9174,7642),(9175,7643),(9176,7644),(9177,7645),(9178,7646),(9179,7647),(9180,7648),(9181,7649),(9182,7650),(9183,7651),(9184,7652),(9186,7653),(9189,7654),(9190,7655),(9191,7656),(9193,7657),(9194,7659),(9195,7660),(9196,7661),(9197,7662),(9198,7663),(9199,7664),(9200,7665),(9201,7666),(9203,7667),(9206,7668),(9210,7669),(9214,7670),(9215,7672),(9216,7673),(9218,7674),(9219,7675),(9220,7676),(9221,7677),(9222,7678),(9223,7679),(9226,7680),(9227,7681),(9228,7682),(9229,7684),(9230,7685),(9231,7687),(9232,7688),(9233,7689),(9234,7690),(9235,7691),(9238,7692),(9239,7693),(9240,7694),(9241,7695),(9242,7696),(9243,7697),(9244,7698),(9245,7699),(9246,7700),(9248,7701),(9250,7702),(9251,7704),(9252,7705),(9253,7706),(9254,7707),(9255,7708),(9256,7709),(9257,7710),(9258,7711),(9259,7712),(9260,7713),(9261,7714),(9263,7715),(9266,7716),(9267,7717),(9268,7718),(9270,7719),(9277,7720),(9278,7722),(9279,7723),(9280,7724),(9281,7725),(9282,7726),(9283,7727),(9284,7728),(9285,7729),(9286,7730),(9287,7731),(9288,7732),(9289,7733),(9291,7734),(9294,7735),(9298,7736),(9302,7737),(9303,7739),(9304,7740),(9306,7741),(9307,7742),(9308,7743),(9309,7744),(9310,7745),(9311,7746),(9314,7747),(9315,7748),(9316,7749),(9317,7752),(9318,7753),(9319,7755),(9320,7756),(9321,7757),(9322,7758),(9323,7759),(9324,7760),(9325,7761),(9326,7762),(9328,7763),(9330,7764),(9331,7766),(9332,7767),(9333,7768),(9334,7769),(9335,7770),(9336,7771),(9337,7772),(9339,7773),(9341,7774),(9342,7776),(9343,7778),(9344,7779),(9345,7780),(9346,7781),(9347,7782),(9351,7783),(9352,7784),(9357,7785),(9359,7786),(9360,7787),(9361,7788),(9362,7789),(9363,7790),(9364,7791),(9367,7792),(9368,7793),(9369,7794),(9370,7795),(9372,7796),(9377,7797),(9379,7799),(9380,7800),(9381,7801),(9382,7802),(9383,7803),(9384,7804),(9385,7805),(9387,7806),(9390,7808),(9391,7809),(9392,7810),(9393,7811),(9394,7812),(9395,7813),(9396,7814),(9397,7815),(9399,7816),(9401,7819),(9403,7821),(9404,7823),(9405,7824),(9406,7825),(9407,7826),(9409,7827),(9412,7828),(9413,7829),(9414,7830),(9416,7831),(9423,7832),(9424,7834),(9425,7835),(9426,7836),(9427,7837),(9428,7838),(9429,7839),(9430,7840),(9431,7841),(9432,7842),(9433,7843),(9434,7844),(9435,7845),(9437,7846),(9440,7847),(9444,7848),(9448,7849),(9449,7851),(9450,7852),(9452,7853),(9453,7854),(9454,7855),(9455,7856),(9456,7857),(9457,7858),(9460,7859),(9461,7860),(9462,7861),(9463,7864),(9464,7865),(9465,7867),(9466,7868),(9467,7869),(9468,7870),(9469,7873),(9470,7874),(9471,7875),(9472,7876),(9473,7877),(9474,7878),(9475,7879),(9476,7880),(9477,7881),(9478,7883),(9480,7884),(9481,7885),(9482,7886),(9485,7887),(9486,7888),(9490,7889),(9491,7890),(9492,7891),(9493,7892),(9494,7893),(9495,7894),(9496,7895),(9497,7896),(9498,7897),(9499,7898),(9500,7899),(9501,7900),(9502,7901),(9503,7902),(9505,7904),(9507,7907),(9508,7908),(9516,7909),(9517,7910),(9518,7911),(9519,7912),(9520,7913),(9522,7914),(9524,7915),(9526,7916),(9527,7917),(9539,7918),(9551,7919),(9564,7921),(9565,7922),(9573,7924),(9581,7927),(9582,7928),(9583,7929),(9584,7930),(9585,7931),(9586,7932),(9589,7933),(9590,7934),(9591,7935),(9592,7936),(9593,7937),(9595,7938),(9598,7939),(9599,7940),(9600,7941),(9601,7942),(9602,7943),(9603,7944),(9604,7945),(9608,7946),(9609,7947),(9613,7948),(9617,7949),(9618,7950),(9619,7951),(9623,7952),(9624,7953),(9628,7954),(9632,7955),(9634,7957),(9638,7958),(9639,7959),(9640,7960),(9647,7962),(9648,7963),(9650,7964),(9653,7965),(9654,7966),(9655,7968),(9659,7969),(9660,7971),(9661,7972),(9662,7973),(9663,7974),(9664,7975),(9666,7977),(9667,7979),(9668,7980),(9669,7981),(9670,7982),(9673,7983),(9674,7984),(9682,7985),(9683,7986),(9684,7987),(9688,7989),(9690,7992),(9692,7993),(9697,7994),(9702,7995),(9707,7996),(9715,7997),(9723,7998),(9728,7999),(9733,8000),(9738,8001),(9744,8002),(9748,8003),(9749,8004),(9750,8005),(9751,8006),(9752,8007),(9754,8009),(9755,8013),(9756,8014),(9757,8015),(9761,8016),(9762,8017),(9764,8018),(9765,8019),(9767,8021),(9768,8022),(9769,8023),(9770,8024),(9771,8025),(9772,8027),(9773,8028),(9774,8029),(9776,8030),(9777,8031),(9778,8032),(9779,8033),(9780,8034),(9783,8035),(9789,8036),(9790,8037),(9791,8041),(9792,8042),(9793,8043),(9794,8044),(9795,8045),(9796,8046),(9797,8047),(9798,8048),(9800,8049),(9802,8050),(9803,8052),(9804,8053),(9807,8054),(9808,8056),(9809,8057),(9810,8058),(9811,8059),(9812,8060),(9813,8061),(9814,8062),(9822,8063),(9823,8064),(9824,8065),(9827,8066),(9829,8067),(9830,8068),(9831,8069),(9832,8070),(9833,8071),(9834,8072),(9837,8073),(9838,8074),(9839,8075),(9840,8076),(9842,8077),(9845,8078),(9847,8079),(9850,8081),(9851,8082),(9852,8083),(9853,8084),(9854,8085),(9855,8086),(9856,8087),(9859,8088),(9860,8089),(9862,8091),(9863,8092),(9864,8093),(9865,8094),(9866,8095),(9867,8096),(9868,8097),(9869,8098),(9872,8099),(9874,8102),(9876,8104),(9877,8106),(9878,8107),(9879,8108),(9880,8109),(9882,8110),(9885,8111),(9886,8112),(9887,8113),(9889,8114),(9896,8115),(9897,8117),(9898,8118),(9899,8119),(9900,8120),(9901,8121),(9902,8122),(9903,8123),(9904,8124),(9905,8125),(9906,8126),(9907,8127),(9908,8128),(9910,8129),(9913,8130),(9917,8131),(9921,8132),(9922,8134),(9923,8135),(9925,8136),(9926,8137),(9927,8138),(9928,8139),(9929,8140),(9930,8141),(9933,8142),(9934,8143),(9935,8144),(9936,8149),(9937,8151),(9939,8154),(9941,8155),(9942,8156),(9944,8157),(9945,8158),(9946,8159),(9947,8160),(9948,8161),(9949,8162),(9950,8163),(9951,8164),(9952,8165),(9953,8166),(9954,8167),(9957,8168),(9958,8170),(9959,8171),(9960,8172),(9961,8173),(9962,8174),(9965,8175),(9966,8176),(9967,8178),(9968,8179),(9969,8180),(9970,8181),(9971,8182),(9972,8183),(9974,8184),(9975,8185),(9977,8189),(9979,8190),(9980,8191),(9981,8192),(9982,8193),(9983,8194),(9984,8195),(9985,8196),(9986,8197),(9987,8198),(9988,8199),(9990,8200),(9993,8201),(9994,8202),(9995,8203),(9996,8204),(10000,8205),(10001,8206),(10002,8207),(10006,8208),(10007,8209),(10008,8210),(10009,8212),(10010,8213),(10011,8215),(10012,8216),(10013,8217),(10014,8218),(10015,8219),(10018,8220),(10019,8221),(10020,8222),(10021,8223),(10022,8224),(10023,8225),(10024,8226),(10025,8227),(10027,8228),(10029,8229),(10030,8231),(10031,8232),(10032,8233),(10033,8234),(10034,8235),(10035,8236),(10036,8237),(10037,8238),(10038,8239),(10039,8240),(10041,8241),(10044,8242),(10045,8243),(10046,8244),(10047,8245),(10048,8246),(10052,8247),(10053,8248),(10054,8249),(10058,8250),(10059,8251),(10060,8252),(10061,8255),(10062,8256),(10063,8258),(10064,8259),(10065,8260),(10066,8261),(10067,8264),(10068,8265),(10069,8266),(10072,8268),(10073,8269),(10075,8271),(10076,8272),(10077,8273),(10078,8274),(10079,8275),(10081,8276),(10083,8277),(10084,8279),(10085,8280),(10086,8281),(10087,8282),(10088,8283),(10089,8284),(10090,8285),(10091,8286),(10092,8287),(10093,8288),(10094,8289),(10095,8290),(10096,8291),(10099,8292),(10102,8293),(10103,8295),(10104,8296),(10106,8297),(10107,8298),(10108,8299),(10109,8301),(10112,8302),(10113,8305),(10114,8306),(10116,8307),(10117,8313),(10118,8314),(10119,8315),(10120,8316),(10121,8317),(10122,8318),(10123,8319),(10124,8320),(10125,8321),(10126,8322),(10127,8323),(10128,8324),(10129,8325),(10130,8326),(10131,8327),(10135,8328),(10137,8329),(10138,8330),(10139,8331),(10142,8332),(10146,8333),(10147,8334),(10148,8335),(10153,8336),(10157,8337),(10158,8338),(10159,8339),(10164,8340),(10168,8341),(10169,8342),(10173,8343),(10178,8344),(10182,8345),(10185,8346),(10187,8348),(10192,8349),(10196,8351),(10197,8352),(10198,8354),(10199,8355),(10200,8356),(10201,8357),(10205,8358),(10206,8359),(10207,8360),(10208,8361),(10209,8362),(10212,8363),(10213,8364),(10214,8365),(10215,8366),(10216,8367),(10218,8368),(10219,8369),(10222,8370),(10223,8371),(10225,8372),(10226,8373),(10229,8374),(10230,8375),(10231,8376),(10234,8377),(10235,8378),(10238,8379),(10240,8381),(10243,8382),(10244,8384),(10245,8389),(10246,8390),(10247,8391),(10248,8392),(10249,8393),(10250,8394),(10251,8395),(10252,8396),(10253,8397),(10254,8399),(10256,8400),(10259,8401),(10260,8402),(10264,8403),(10265,8404),(10266,8405),(10267,8406),(10268,8407),(10269,8408),(10270,8409),(10271,8410),(10272,8411),(10273,8412),(10274,8413),(10275,8414),(10279,8415),(10281,8416),(10282,8417),(10285,8418),(10288,8420),(10289,8421),(10295,8422),(10296,8423),(10297,8424),(10298,8425),(10300,8426),(10302,8427),(10304,8428),(10305,8429),(10317,8430),(10329,8431),(10342,8433),(10343,8434),(10351,8436),(10359,8439),(10360,8440),(10361,8441),(10362,8442),(10363,8443),(10366,8444),(10367,8445),(10368,8446),(10370,8447),(10372,8448),(10377,8449),(10379,8451),(10381,8452),(10386,8453),(10391,8454),(10396,8455),(10404,8456),(10412,8457),(10417,8458),(10422,8459),(10427,8460),(10433,8461),(10437,8462),(10438,8463),(10439,8464),(10443,8465),(10448,8466),(10449,8467),(10455,8468),(10459,8469),(10462,8470),(10466,8471),(10467,8472),(10471,8473),(10477,8474),(10478,8475),(10480,8477),(10481,8481),(10482,8482),(10483,8484),(10484,8485),(10485,8486),(10486,8487),(10487,8488),(10488,8489),(10489,8490),(10490,8491),(10491,8492),(10492,8493),(10493,8494),(10494,8495),(10495,8496),(10496,8497),(10497,8498),(10499,8500),(10501,8504),(10502,8505),(10504,8508),(10505,8509),(10506,8510),(10507,8511),(10508,8512),(10509,8513),(10511,8514),(10513,8515),(10515,8516),(10516,8517),(10528,8518),(10540,8519),(10553,8521),(10554,8522),(10562,8524),(10570,8527),(10571,8528),(10572,8529),(10573,8531),(10574,8532),(10578,8533),(10590,8534),(10606,8535),(10619,8536),(10621,8538),(10622,8539),(10626,8540),(10638,8541),(10654,8542),(10667,8543),(10669,8545),(10670,8546),(10682,8547),(10698,8548),(10711,8549),(10713,8551),(10714,8552),(10722,8553),(10723,8554),(10727,8555),(10732,8556),(10733,8557),(10736,8559),(10738,8562),(10739,8563),(10747,8564),(10751,8565),(10753,8567),(10754,8568),(10762,8569),(10774,8570),(10786,8571),(10803,8572),(10805,8574),(10806,8575),(10814,8576),(10826,8577),(10843,8578),(10845,8580),(10846,8581),(10863,8582),(10865,8584),(10866,8585),(10878,8586),(10895,8587),(10898,8590),(10910,8591),(10927,8592),(10929,8594),(10930,8598),(10931,8599),(10932,8600),(10933,8601),(10934,8602),(10935,8603),(10936,8604),(10938,8605),(10940,8606),(10941,8608),(10942,8609),(10945,8610),(10946,8612),(10947,8613),(10948,8614),(10949,8615),(10950,8616),(10951,8617),(10952,8618),(10960,8619),(10961,8620),(10962,8621),(10963,8622),(10965,8623),(10966,8624),(10967,8625),(10968,8626),(10969,8627),(10970,8628),(10973,8629),(10974,8630),(10975,8631),(10976,8632),(10978,8633),(10980,8634),(10982,8635),(10985,8637),(10986,8638),(10987,8639),(10988,8640),(10989,8641),(10990,8642),(10991,8643),(10993,8644),(10994,8645),(10996,8647),(10997,8648),(10998,8649),(10999,8650),(11000,8651),(11001,8652),(11002,8653),(11003,8654),(11005,8655),(11007,8658),(11009,8660),(11010,8662),(11011,8663),(11012,8664),(11014,8665),(11017,8666),(11018,8667),(11019,8668),(11020,8669),(11021,8670),(11025,8671),(11026,8672),(11027,8673),(11031,8674),(11032,8675),(11033,8676),(11034,8681),(11035,8684),(11036,8685),(11037,8686),(11039,8689),(11041,8690),(11042,8691),(11043,8692),(11044,8693),(11045,8694),(11046,8695),(11047,8696),(11048,8697),(11049,8698),(11051,8700),(11052,8701),(11053,8703),(11054,8704),(11055,8705),(11056,8706),(11057,8707),(11058,8708),(11059,8710),(11060,8712),(11061,8713),(11062,8714),(11063,8715),(11064,8716),(11066,8718),(11068,8726),(11069,8727),(11070,8728),(11071,8729),(11072,8730),(11073,8731),(11074,8733),(11076,8734),(11077,8735),(11078,8736),(11080,8739),(11081,8740),(11084,8741),(11087,8742),(11090,8743),(11093,8744),(11095,8747),(11096,8748),(11097,8749),(11098,8750),(11100,8751),(11101,8752),(11103,8753),(11105,8755),(11107,8758),(11108,8759),(11109,8760),(11110,8761),(11112,8762),(11113,8763),(11114,8765),(11116,8768),(11117,8769),(11118,8770),(11119,8771),(11121,8772),(11122,8773),(11123,8775),(11125,8778),(11126,8779),(11127,8780),(11128,8781),(11130,8782),(11131,8783),(11133,8784),(11136,8785),(11137,8787),(11139,8791),(11140,8792),(11141,8793),(11142,8794),(11145,8795),(11146,8796),(11147,8797),(11148,8798),(11149,8799),(11150,8800),(11151,8801),(11152,8802),(11154,8804),(11155,8805),(11156,8806),(11157,8807),(11160,8808),(11161,8809),(11162,8811),(11163,8813),(11164,8814),(11165,8815),(11166,8816),(11167,8817),(11168,8818),(11170,8819),(11173,8820),(11174,8821),(11175,8823),(11178,8824),(11180,8826),(11181,8827),(11184,8828),(11185,8829),(11186,8831),(11191,8832),(11192,8834),(11193,8835),(11194,8836),(11197,8840),(11200,8841),(11201,8842),(11202,8843),(11203,8844),(11204,8845),(11205,8846),(11206,8847),(11211,8848),(11212,8849),(11213,8850),(11214,8851),(11220,8852),(11222,8853),(11223,8854),(11224,8855),(11226,8857),(11228,8858),(11229,8859),(11230,8861),(11231,8862),(11232,8863),(11233,8864),(11234,8865),(11235,8866),(11237,8867),(11238,8868),(11240,8870),(11242,8871),(11243,8872),(11244,8873),(11245,8874),(11246,8876),(11249,8877),(11250,8879),(11254,8882),(11255,8883),(11256,8884),(11257,8885),(11258,8886),(11260,8887),(11262,8888),(11264,8892),(11268,8893),(11269,8894),(11270,8895),(11271,8896),(11272,8897),(11273,8898),(11274,8899),(11275,8900),(11276,8901),(11277,8902),(11278,8903),(11283,8904),(11284,8905),(11285,8906),(11286,8907),(11292,8908),(11294,8909),(11295,8910),(11296,8911),(11298,8913),(11300,8914),(11301,8915),(11302,8917),(11303,8918),(11304,8919),(11305,8920),(11306,8921),(11309,8922),(11310,8924),(11311,8925),(11312,8926),(11313,8927),(11314,8928),(11315,8929),(11316,8930),(11320,8931),(11321,8932),(11322,8933),(11324,8935),(11325,8936),(11326,8937),(11327,8938),(11328,8939),(11329,8940),(11330,8941),(11331,8942),(11332,8943),(11333,8944),(11334,8945),(11335,8946),(11337,8947),(11338,8948),(11339,8949),(11341,8950),(11342,8951),(11343,8952),(11344,8953),(11345,8955),(11346,8956),(11347,8957),(11349,8959),(11350,8960),(11351,8961),(11352,8962),(11353,8963),(11354,8964),(11355,8965),(11356,8966),(11357,8967),(11358,8968),(11359,8969),(11360,8970),(11361,8971),(11362,8972),(11363,8973),(11364,8974),(11365,8975),(11366,8976),(11367,8977),(11368,8978),(11369,8979),(11370,8980),(11371,8981),(11372,8982),(11374,8983),(11376,8984),(11379,8985),(11380,8986),(11381,8987),(11385,8988),(11388,8989),(11389,8990),(11390,8991),(11392,8992),(11394,8993),(11395,8995),(11396,8996),(11397,8997),(11398,8998),(11399,8999),(11400,9000),(11401,9001),(11403,9002),(11406,9003),(11407,9004),(11409,9005),(11410,9006),(11411,9007),(11413,9009),(11414,9011),(11415,9013),(11418,9014),(11419,9015),(11420,9016),(11421,9017),(11425,9018),(11428,9019),(11431,9021),(11433,9025),(11435,9026),(11439,9029),(11440,9030),(11441,9031),(11442,9032),(11443,9033),(11444,9034),(11445,9035),(11446,9036),(11448,9037),(11451,9038),(11452,9039),(11453,9040),(11454,9041),(11455,9042),(11456,9043),(11459,9044),(11460,9047),(11461,9048),(11462,9049),(11463,9050),(11464,9051),(11465,9052),(11466,9054),(11467,9055),(11469,9057),(11470,9060),(11471,9061),(11472,9062),(11476,9063),(11477,9064),(11480,9065),(11481,9066),(11482,9067),(11483,9068),(11487,9070),(11489,9071),(11492,9072),(11493,9075),(11494,9076),(11497,9077),(11498,9079),(11499,9080),(11500,9081),(11501,9082),(11502,9083),(11503,9084),(11504,9085),(11505,9086),(11506,9087),(11508,9088),(11510,9089),(11512,9090),(11515,9091),(11516,9092),(11517,9093),(11518,9094),(11519,9095),(11524,9096),(11527,9097),(11528,9098),(11529,9099),(11531,9100),(11534,9101),(11535,9103),(11536,9104),(11537,9105),(11538,9106),(11539,9107),(11540,9108),(11541,9109),(11543,9110),(11546,9111),(11547,9112),(11549,9113),(11550,9114),(11551,9115),(11553,9117),(11554,9119),(11555,9121),(11557,9122),(11560,9123),(11561,9124),(11562,9125),(11563,9126),(11564,9127),(11565,9128),(11570,9129),(11573,9130),(11577,9132),(11579,9136),(11581,9137),(11583,9138),(11586,9139),(11587,9140),(11588,9142),(11589,9143),(11590,9144),(11591,9145),(11592,9146),(11594,9147),(11597,9148),(11598,9149),(11599,9150),(11603,9151),(11604,9152),(11607,9153),(11609,9154),(11612,9155),(11613,9156),(11615,9158),(11616,9159),(11620,9160),(11623,9161),(11624,9162),(11625,9164),(11626,9165),(11627,9166),(11628,9167),(11629,9168),(11631,9169),(11634,9170),(11635,9171),(11636,9172),(11637,9173),(11638,9174),(11639,9175),(11640,9176),(11641,9177),(11642,9178),(11645,9179),(11646,9180),(11650,9182),(11652,9186),(11653,9187),(11654,9188),(11655,9189),(11657,9192),(11660,9193),(11663,9194),(11664,9195),(11665,9197),(11666,9198),(11669,9199),(11670,9201),(11672,9202),(11676,9205),(11678,9206),(11679,9207),(11680,9208),(11681,9209),(11682,9210),(11683,9211),(11684,9212),(11687,9213),(11688,9214),(11691,9215),(11694,9216),(11695,9217),(11697,9219),(11698,9220),(11699,9221),(11700,9222),(11701,9224),(11702,9225),(11703,9226),(11704,9227),(11706,9230),(11707,9231),(11709,9232),(11711,9233),(11712,9234),(11713,9235),(11714,9236),(11715,9237),(11717,9238),(11719,9239),(11721,9240),(11722,9242),(11724,9245),(11725,9246),(11726,9247),(11727,9248),(11728,9249),(11729,9250),(11731,9251),(11733,9252),(11734,9254),(11735,9256),(11737,9257),(11738,9258),(11739,9259),(11740,9260),(11741,9261),(11743,9262),(11745,9263),(11747,9264),(11749,9265),(11750,9267),(11752,9270),(11753,9271),(11754,9272),(11755,9273),(11756,9274),(11757,9275),(11758,9276),(11759,9277),(11760,9278),(11761,9279),(11763,9280),(11764,9281),(11765,9282),(11766,9284),(11767,9285),(11768,9286),(11769,9288),(11770,9289),(11771,9290),(11772,9291),(11774,9292),(11775,9293),(11776,9294),(11778,9297),(11779,9298),(11780,9299),(11781,9301),(11782,9302),(11783,9304),(11785,9307),(11786,9308),(11787,9309),(11788,9310),(11789,9311),(11790,9312),(11791,9313),(11792,9314),(11798,9315),(11804,9316),(11808,9317),(11809,9318),(11810,9319),(11811,9320),(11812,9321),(11813,9323),(11814,9324),(11815,9325),(11816,9327),(11817,9328),(11818,9329),(11819,9330),(11820,9331),(11821,9333),(11822,9334),(11823,9335),(11824,9336),(11825,9337),(11826,9338),(11827,9339),(11830,9340),(11833,9341),(11834,9343),(11836,9345),(11837,9347),(11840,9349),(11841,9351),(11843,9354),(11844,9355),(11846,9356),(11847,9357),(11848,9358),(11849,9359),(11851,9360),(11853,9361),(11855,9365),(11856,9366),(11857,9367),(11858,9368),(11859,9369),(11860,9370),(11862,9371),(11864,9372),(11865,9374),(11866,9376),(11869,9377),(11870,9378),(11873,9379),(11876,9380),(11877,9382),(11878,9383),(11881,9384),(11882,9386),(11883,9387),(11885,9388),(11888,9389),(11890,9390),(11891,9392),(11893,9393),(11896,9396),(11898,9397),(11899,9398),(11900,9399),(11901,9400),(11902,9401),(11903,9402),(11906,9404),(11907,9405),(11908,9406),(11909,9407),(11910,9408),(11912,9409),(11914,9414),(11916,9415),(11917,9416),(11918,9417),(11921,9418),(11924,9419),(11925,9421),(11926,9422),(11927,9423),(11928,9424),(11929,9425),(11930,9426),(11931,9427),(11932,9428),(11933,9429),(11934,9430),(11935,9431),(11937,9432),(11938,9433),(11939,9434),(11940,9435),(11941,9436),(11942,9437),(11943,9438),(11944,9439),(11945,9440),(11946,9441),(11947,9442),(11948,9443),(11949,9444),(11950,9445),(11951,9446),(11952,9447),(11953,9448),(11954,9449),(11955,9450),(11957,9451),(11958,9452),(11959,9453),(11960,9454),(11962,9456),(11963,9457),(11965,9458),(11966,9459),(11967,9460),(11968,9461),(11969,9464),(11970,9467),(11971,9468),(11972,9469),(11973,9470),(11974,9471),(11975,9472),(11976,9473),(11977,9474),(11978,9475),(11979,9476),(11980,9477),(11982,9478),(11983,9479),(11984,9480),(11986,9481),(11987,9482),(11988,9483),(11989,9484),(11990,9485),(11991,9486),(11992,9487),(11993,9488),(11994,9489),(11995,9492),(11996,9493),(11997,9494),(11998,9495),(11999,9496),(12000,9497),(12001,9500),(12002,9501),(12003,9502),(12004,9503),(12005,9504),(12008,9505),(12009,9506),(12010,9507),(12011,9508),(12012,9509),(12015,9511),(12017,9513),(12019,9514),(12020,9515),(12024,9516),(12027,9517),(12028,9518),(12031,9519),(12036,9520),(12037,9522),(12041,9523),(12045,9524),(12049,9525),(12052,9526),(12053,9527),(12056,9528),(12061,9529),(12062,9531),(12066,9532),(12067,9533),(12068,9534),(12069,9535),(12073,9536),(12074,9537),(12075,9538),(12077,9539),(12078,9540),(12079,9541),(12083,9542),(12084,9543),(12085,9544),(12089,9545),(12093,9546),(12098,9547),(12100,9548),(12101,9550),(12105,9551),(12106,9552),(12107,9553),(12109,9554),(12111,9555),(12112,9556),(12114,9557),(12116,9560),(12117,9561),(12119,9562),(12120,9563),(12121,9564),(12122,9565),(12123,9566),(12124,9567),(12125,9568),(12128,9569),(12130,9571),(12133,9572),(12134,9573),(12135,9574),(12138,9575),(12139,9577),(12141,9578),(12142,9579),(12144,9580),(12145,9581),(12146,9582),(12147,9583),(12148,9584),(12149,9585),(12150,9586),(12151,9587),(12152,9588),(12153,9589),(12154,9590),(12155,9592),(12156,9594),(12157,9595),(12158,9596),(12159,9597),(12160,9598),(12161,9599),(12163,9601),(12164,9604),(12165,9605),(12166,9606),(12167,9607),(12168,9608),(12169,9609),(12170,9610),(12171,9611),(12172,9613),(12173,9616),(12174,9617),(12175,9618),(12177,9620),(12178,9621),(12179,9622),(12180,9623),(12183,9624),(12184,9626),(12185,9629),(12186,9630),(12187,9631),(12188,9632),(12189,9633),(12190,9634),(12192,9635),(12194,9636),(12195,9638),(12196,9640),(12197,9641),(12198,9642),(12199,9643),(12200,9644),(12201,9645),(12205,9646),(12206,9647),(12208,9648),(12209,9649),(12210,9650),(12214,9651),(12215,9652),(12216,9653),(12220,9654),(12221,9655),(12222,9656),(12224,9657),(12225,9659),(12226,9660),(12227,9661),(12228,9662),(12229,9663),(12230,9664),(12231,9665),(12232,9666),(12233,9667),(12234,9668),(12235,9669),(12236,9670),(12237,9671),(12240,9672),(12242,9674),(12243,9675),(12245,9676),(12246,9677),(12247,9678),(12248,9679),(12249,9680),(12250,9681),(12251,9682),(12252,9683),(12253,9684),(12254,9685),(12255,9686),(12256,9687),(12257,9688),(12258,9689),(12261,9690),(12264,9692),(12266,9694),(12267,9695),(12269,9696),(12270,9697),(12271,9698),(12272,9699),(12273,9700),(12274,9701),(12275,9702),(12276,9704),(12277,9705),(12278,9706),(12279,9707),(12280,9708),(12281,9709),(12282,9710),(12284,9712),(12285,9713),(12286,9714),(12287,9715),(12288,9716),(12289,9717),(12292,9718),(12295,9720),(12297,9722),(12298,9723),(12300,9724),(12301,9725),(12302,9726),(12303,9727),(12304,9728),(12305,9729),(12306,9730),(12307,9731),(12308,9733),(12309,9734),(12310,9735),(12311,9736),(12312,9739),(12313,9740),(12314,9741),(12315,9742),(12316,9743),(12317,9744),(12318,9745),(12321,9747),(12322,9748),(12324,9749),(12327,9750),(12328,9751),(12329,9752),(12330,9753),(12331,9754),(12332,9756),(12335,9757),(12336,9758),(12339,9759),(12340,9760),(12343,9762),(12344,9763),(12349,9764),(12354,9766),(12356,9769),(12357,9770),(12358,9771),(12359,9773),(12360,9775),(12361,9776),(12362,9779),(12363,9780),(12364,9781),(12365,9782),(12366,9783),(12367,9784),(12368,9785),(12369,9786),(12370,9787),(12371,9788),(12372,9789),(12373,9790),(12374,9791),(12375,9792),(12376,9793),(12377,9794),(12378,9795),(12382,9796),(12383,9797),(12386,9798),(12387,9799),(12389,9800),(12390,9801),(12391,9802),(12392,9803),(12396,9804),(12397,9805),(12399,9806),(12400,9807),(12401,9808),(12402,9809),(12403,9810),(12404,9811),(12405,9812),(12406,9813),(12407,9814),(12408,9815),(12409,9818),(12410,9819),(12411,9820),(12412,9821),(12413,9824),(12414,9825),(12415,9826),(12416,9827),(12417,9828),(12418,9829),(12419,9830),(12420,9831),(12421,9832),(12422,9833),(12423,9834),(12424,9835),(12427,9836),(12429,9837),(12430,9838),(12431,9839),(12432,9840),(12433,9843),(12434,9844),(12435,9845),(12436,9846),(12437,9847),(12438,9848),(12439,9849),(12440,9850),(12441,9851),(12442,9852),(12443,9853),(12444,9854),(12447,9855),(12448,9856),(12449,9858),(12450,9859),(12451,9860),(12452,9861),(12453,9863),(12454,9864),(12455,9865),(12456,9866),(12457,9868),(12458,9869),(12459,9870),(12460,9871),(12461,9872),(12462,9873),(12463,9874),(12464,9875),(12465,9876),(12468,9877),(12470,9878),(12471,9880),(12472,9881),(12473,9883),(12474,9885),(12475,9886),(12476,9887),(12477,9888),(12478,9889),(12479,9890),(12482,9891),(12483,9892),(12484,9893),(12485,9894),(12486,9896),(12487,9898),(12488,9899),(12489,9901),(12493,9902),(12498,9903),(12500,9904),(12501,9906),(12502,9908),(12503,9909),(12504,9910),(12505,9911),(12506,9912),(12507,9913),(12511,9914),(12512,9915),(12513,9916),(12514,9919),(12515,9920),(12518,9921),(12521,9922),(12524,9924),(12525,9927),(12526,9928),(12527,9929),(12531,9930),(12532,9931),(12533,9932),(12537,9934),(12538,9935),(12540,9936),(12541,9937),(12542,9938),(12543,9939),(12544,9940),(12545,9941),(12546,9942),(12547,9943),(12548,9944),(12549,9945),(12550,9946),(12551,9947),(12552,9948),(12553,9949),(12556,9950),(12558,9952),(12559,9953),(12560,9954),(12561,9957),(12562,9958),(12563,9959),(12564,9961),(12565,9962),(12566,9963),(12567,9964),(12568,9965),(12569,9966),(12574,9967),(12576,9968),(12577,9970),(12578,9971),(12580,9973),(12581,9974),(12585,9975),(12587,9976),(12588,9977),(12589,9978),(12590,9979),(12591,9980),(12592,9981),(12593,9982),(12598,9983),(12601,9984),(12602,9986),(12604,9988),(12605,9989),(12606,9990),(12607,9991),(12608,9992),(12609,9993),(12610,9994),(12615,9995),(12616,9996),(12618,9997),(12619,9998),(12620,10000),(12621,10002),(12623,10006),(12624,10007),(12628,10008),(12630,10009),(12631,10010),(12635,10012),(12636,10013),(12637,10014),(12638,10015),(12640,10016),(12641,10017),(12642,10019),(12643,10022),(12644,10023),(12645,10024),(12646,10025),(12647,10026),(12651,10027),(12652,10028),(12655,10029),(12656,10030),(12659,10031),(12662,10032),(12663,10034),(12664,10035),(12665,10037),(12666,10038),(12668,10039),(12669,10040),(12670,10041),(12671,10042),(12674,10043),(12675,10044),(12679,10046),(12680,10048),(12681,10051),(12682,10052),(12683,10053),(12684,10054),(12685,10055),(12686,10056),(12687,10057),(12688,10058),(12689,10061),(12690,10062),(12691,10063),(12692,10064),(12693,10065),(12694,10066),(12696,10067),(12697,10070),(12698,10071),(12699,10072),(12700,10073),(12701,10074),(12702,10075),(12703,10076),(12708,10078),(12710,10080),(12711,10083),(12712,10084),(12714,10088),(12715,10089),(12716,10090),(12717,10091),(12718,10092),(12719,10093),(12720,10094),(12721,10095),(12723,10096),(12724,10098),(12725,10099),(12726,10100),(12727,10101),(12728,10102),(12730,10104),(12731,10106),(12732,10108),(12733,10110),(12736,10113),(12740,10114),(12741,10115),(12744,10116),(12745,10117),(12746,10118),(12747,10120),(12748,10121),(12749,10122),(12750,10123),(12751,10124),(12753,10125),(12755,10126),(12757,10127),(12758,10129),(12759,10130),(12760,10131),(12761,10132),(12762,10133),(12763,10134),(12764,10135),(12765,10137),(12766,10138),(12768,10140),(12769,10141),(12770,10142),(12771,10143),(12772,10144),(12773,10146),(12774,10147),(12775,10148),(12776,10149),(12781,10150),(12782,10151),(12783,10152),(12784,10153),(12790,10154),(12792,10155),(12793,10156),(12794,10157),(12796,10159),(12798,10160),(12799,10161),(12800,10164),(12801,10165),(12802,10166),(12803,10167),(12804,10168),(12805,10169),(12806,10170),(12807,10171),(12808,10172),(12809,10173),(12810,10174),(12811,10175),(12812,10176),(12813,10177),(12814,10178),(12815,10179),(12816,10180),(12817,10181),(12818,10182),(12819,10184),(12824,10185),(12825,10186),(12826,10187),(12827,10188),(12833,10189),(12836,10190),(12837,10191),(12838,10192),(12839,10193),(12840,10195),(12841,10196),(12842,10197),(12843,10198),(12844,10199),(12845,10200),(12847,10201),(12848,10202),(12850,10204),(12852,10205),(12853,10206),(12854,10207),(12855,10208),(12856,10209),(12857,10210),(12858,10211),(12859,10212),(12860,10213),(12861,10215),(12862,10216),(12863,10217),(12864,10218),(12865,10219),(12866,10221),(12867,10222),(12868,10223),(12869,10224),(12870,10225),(12871,10226),(12872,10228),(12875,10229),(12876,10232),(12877,10235),(12878,10236),(12879,10237),(12880,10238),(12881,10239),(12882,10240),(12883,10241),(12884,10242),(12885,10243),(12890,10244),(12891,10245),(12892,10246),(12893,10247),(12899,10248),(12901,10249),(12902,10250),(12903,10251),(12905,10253),(12907,10254),(12908,10255),(12909,10257),(12910,10258),(12911,10259),(12912,10260),(12913,10261),(12914,10262),(12916,10263),(12917,10264),(12919,10266),(12921,10267),(12922,10268),(12923,10269),(12924,10270),(12925,10271),(12926,10272),(12927,10273),(12928,10274),(12929,10276),(12930,10277),(12931,10278),(12932,10279),(12933,10280),(12934,10281),(12935,10282),(12936,10283),(12937,10284),(12938,10286),(12939,10288),(12942,10289),(12943,10291),(12944,10295),(12945,10296),(12946,10297),(12947,10298),(12948,10299),(12949,10300),(12950,10301),(12951,10302),(12952,10303),(12953,10304),(12954,10305),(12955,10306),(12956,10307),(12957,10308),(12960,10309),(12962,10311),(12963,10313),(12964,10314),(12965,10315),(12966,10316),(12967,10317),(12968,10318),(12970,10319),(12971,10320),(12972,10321),(12977,10322),(12979,10323),(12980,10324),(12981,10325),(12982,10326),(12983,10327),(12984,10328),(12985,10329),(12986,10330),(12987,10331),(12990,10332),(12993,10333),(12998,10335),(13000,10338),(13003,10339),(13004,10340),(13005,10341),(13008,10342),(13009,10343),(13010,10344),(13012,10345),(13013,10347),(13015,10348),(13016,10349),(13017,10350),(13018,10351),(13019,10352),(13020,10353),(13021,10354),(13022,10355),(13023,10356),(13024,10357),(13025,10358),(13026,10359),(13027,10360),(13028,10361),(13029,10362),(13030,10363),(13031,10365),(13032,10366),(13035,10367),(13039,10368),(13041,10369),(13044,10370),(13045,10371),(13046,10372),(13047,10373),(13048,10374),(13049,10375),(13050,10376),(13054,10377),(13055,10378),(13063,10380),(13065,10384),(13068,10385),(13069,10387),(13070,10388),(13071,10391),(13072,10392),(13073,10393),(13074,10394),(13075,10395),(13077,10396),(13079,10397),(13080,10398),(13081,10399),(13082,10400),(13083,10401),(13084,10402),(13085,10403),(13088,10404),(13091,10405),(13092,10406),(13093,10407),(13094,10408),(13097,10409),(13100,10411),(13101,10412),(13102,10413),(13103,10414),(13106,10415),(13107,10417),(13108,10419),(13109,10420),(13110,10421),(13112,10422),(13113,10424),(13114,10425),(13115,10426),(13116,10428),(13117,10429),(13118,10430),(13119,10431),(13124,10432),(13125,10433),(13126,10434),(13128,10435),(13129,10437),(13130,10438),(13131,10439),(13132,10440),(13133,10441),(13134,10442),(13135,10443),(13136,10444),(13137,10445),(13138,10446),(13139,10447),(13140,10448),(13141,10450),(13142,10451),(13143,10452),(13144,10453),(13145,10454),(13146,10455),(13147,10456),(13148,10457),(13149,10459),(13150,10460),(13151,10461),(13152,10462),(13153,10463),(13154,10464),(13155,10465),(13156,10466),(13157,10467),(13158,10468),(13159,10470),(13160,10471),(13161,10472),(13162,10473),(13163,10474),(13164,10475),(13165,10476),(13166,10478),(13167,10479),(13168,10480),(13169,10481),(13170,10482),(13171,10485),(13172,10486),(13173,10487),(13174,10488),(13176,10490),(13180,10492),(13181,10493),(13182,10494),(13183,10495),(13184,10496),(13185,10497),(13186,10498),(13187,10499),(13189,10500),(13190,10501),(13191,10502),(13192,10503),(13193,10504),(13194,10505),(13195,10507),(13197,10508),(13198,10509),(13199,10510),(13200,10511),(13201,10512),(13202,10513),(13205,10514),(13208,10515),(13209,10516),(13210,10517),(13213,10518),(13216,10519),(13217,10521),(13218,10522),(13219,10523),(13220,10524),(13221,10525),(13222,10526),(13223,10527),(13224,10528),(13225,10529),(13226,10530),(13227,10531),(13228,10532),(13229,10533),(13230,10534),(13231,10535),(13232,10536),(13233,10537),(13234,10538),(13235,10539),(13236,10540),(13237,10541),(13238,10542),(13239,10543),(13240,10544),(13242,10546),(13243,10547),(13244,10548),(13245,10549),(13246,10550),(13247,10551),(13248,10552),(13249,10553),(13250,10555),(13251,10557),(13252,10559),(13253,10560),(13254,10561),(13255,10562),(13256,10563),(13257,10564),(13258,10565),(13259,10566),(13263,10567),(13264,10568),(13265,10569),(13269,10570),(13271,10572),(13272,10575),(13273,10576),(13274,10577),(13275,10578),(13276,10579),(13277,10580),(13281,10581),(13282,10582),(13283,10583),(13284,10584),(13285,10585),(13286,10586),(13287,10588),(13288,10589),(13289,10590),(13292,10591),(13295,10593),(13296,10594),(13297,10595),(13298,10596),(13300,10597),(13301,10598),(13304,10599),(13305,10600),(13306,10601),(13307,10602),(13308,10603),(13310,10604),(13311,10605),(13314,10606),(13315,10608),(13316,10609),(13317,10610),(13318,10611),(13319,10612),(13322,10613),(13323,10614),(13324,10616),(13326,10617),(13328,10620),(13329,10621),(13330,10622),(13331,10623),(13332,10624),(13333,10625),(13334,10626),(13339,10627),(13340,10628),(13341,10629),(13347,10630),(13349,10631),(13350,10632),(13351,10633),(13353,10635),(13355,10636),(13356,10637),(13357,10640),(13358,10641),(13359,10642),(13360,10643),(13361,10644),(13362,10645),(13363,10646),(13364,10647),(13367,10648),(13370,10649),(13375,10651),(13376,10653),(13379,10654),(13380,10656),(13381,10657),(13382,10658),(13383,10659),(13384,10660),(13385,10661),(13386,10662),(13390,10663),(13391,10664),(13392,10665),(13394,10667),(13395,10668),(13396,10669),(13397,10670),(13398,10671),(13399,10672),(13400,10673),(13401,10674),(13402,10675),(13403,10676),(13404,10677),(13405,10678),(13407,10679),(13408,10680),(13409,10681),(13411,10682),(13412,10683),(13413,10684),(13414,10685),(13415,10687),(13416,10688),(13417,10689),(13419,10691),(13420,10692),(13421,10693),(13424,10694),(13428,10695),(13430,10696),(13431,10697),(13432,10698),(13433,10699),(13434,10700),(13435,10701),(13436,10702),(13437,10703),(13438,10704),(13439,10705),(13440,10706),(13442,10707),(13445,10708),(13446,10709),(13448,10710),(13449,10711),(13451,10713),(13452,10716),(13453,10717),(13454,10718),(13455,10719),(13457,10720),(13459,10722),(13460,10723),(13461,10724),(13462,10725),(13465,10726),(13466,10729),(13468,10730),(13469,10731),(13470,10732),(13471,10733),(13472,10734),(13473,10735),(13474,10736),(13475,10737),(13476,10738),(13479,10739),(13480,10740),(13481,10741),(13482,10742),(13483,10743),(13484,10744),(13485,10745),(13486,10746),(13487,10747),(13488,10748),(13489,10749),(13490,10750),(13492,10752),(13493,10753),(13494,10754),(13495,10755),(13496,10756),(13497,10757),(13498,10758),(13499,10759),(13500,10760),(13501,10761),(13502,10762),(13503,10763),(13504,10764),(13505,10765),(13506,10766),(13507,10768),(13508,10769),(13511,10770),(13512,10771),(13513,10772),(13514,10773),(13515,10774),(13516,10775),(13517,10776),(13518,10777),(13519,10778),(13520,10779),(13521,10780),(13522,10781),(13523,10782),(13524,10783),(13525,10784),(13526,10785),(13527,10786),(13531,10787),(13532,10788),(13533,10789),(13534,10790),(13538,10791),(13541,10792),(13542,10793),(13543,10794),(13545,10795),(13548,10796),(13549,10798),(13550,10799),(13551,10800),(13552,10801),(13553,10802),(13557,10803),(13560,10804),(13564,10806),(13565,10809),(13566,10810),(13567,10811),(13571,10812),(13572,10813),(13573,10814),(13574,10815),(13575,10816),(13577,10818),(13578,10819),(13579,10821),(13582,10823),(13583,10824),(13584,10825),(13586,10826),(13589,10827),(13590,10828),(13591,10829),(13593,10831),(13594,10832),(13595,10834),(13596,10838),(13599,10839),(13600,10841),(13601,10844),(13602,10845),(13603,10846),(13604,10847),(13607,10848),(13608,10849),(13610,10850),(13614,10856),(13615,10857),(13617,10858),(13619,10859),(13620,10860),(13623,10861),(13624,10863),(13625,10864),(13626,10865),(13630,10866),(13631,10875),(13632,10876),(13633,10877),(13638,10878),(13639,10882),(13640,10884),(13642,10887),(13643,10888),(13645,10889),(13647,10890),(13649,10891),(13651,10892),(13653,10895),(13655,10896),(13656,10897),(13657,10898),(13658,10899),(13659,10900),(13661,10901),(13662,10903),(13663,10904),(13664,10905),(13666,10906),(13668,10907),(13669,10909),(13670,10910),(13672,10911),(13673,10912),(13676,10913),(13677,10915),(13679,10916),(13680,10918),(13681,10919),(13682,10920),(13684,10921),(13685,10922),(13688,10923),(13690,10924),(13692,10925),(13693,10926),(13694,10927),(13696,10928),(13698,10930),(13699,10932),(13700,10933),(13701,10934),(13702,10935),(13704,10936),(13705,10938),(13707,10939),(13708,10940),(13709,10941),(13711,10942),(13713,10944),(13714,10945),(13716,10946),(13718,10947),(13720,10949),(13721,10950),(13722,10951),(13725,10953),(13726,10955),(13728,10959),(13729,10960),(13731,10961),(13732,10962),(13733,10963),(13734,10964),(13735,10965),(13736,10966),(13737,10967),(13738,10968),(13739,10969),(13740,10970),(13741,10971),(13742,10972),(13743,10973),(13744,10974),(13745,10975),(13746,10976),(13747,10977),(13748,10978),(13750,10980),(13751,10982),(13752,10983),(13753,10984),(13754,10985),(13755,10986),(13756,10987),(13757,10988),(13758,10989),(13759,10990),(13760,10991),(13761,10992),(13762,10993),(13763,10994),(13764,10995),(13765,10996),(13766,10997),(13767,10998),(13768,10999),(13769,11000),(13770,11001),(13771,11002),(13772,11003),(13773,11004),(13774,11005),(13775,11006),(13776,11007),(13777,11008),(13779,11010),(13780,11011),(13781,11012),(13782,11013),(13783,11014),(13784,11015),(13785,11017),(13786,11018),(13787,11019),(13788,11020),(13789,11021),(13790,11022),(13791,11023),(13792,11024),(13793,11025),(13794,11026),(13795,11027),(13796,11028),(13797,11029),(13798,11030),(13799,11031),(13800,11032),(13801,11033),(13802,11034),(13803,11035),(13804,11036),(13805,11037),(13806,11038),(13807,11039),(13808,11040),(13809,11041),(13810,11042),(13811,11043),(13813,11048),(13814,11049),(13815,11050),(13816,11051),(13817,11052),(13818,11053),(13819,11054),(13820,11055),(13821,11056),(13822,11057),(13823,11058),(13824,11059),(13825,11060),(13826,11061),(13827,11062),(13828,11063),(13829,11064),(13830,11065),(13831,11066),(13832,11067),(13833,11068),(13834,11069),(13835,11070),(13836,11071),(13837,11072),(13838,11073),(13839,11074),(13840,11075),(13841,11076),(13842,11077),(13843,11078),(13844,11079),(13845,11080),(13846,11081),(13847,11082),(13848,11083),(13849,11084),(13850,11085),(13851,11086),(13852,11087),(13853,11088),(13854,11089),(13855,11090),(13856,11091),(13857,11092),(13858,11093),(13859,11094),(13860,11095),(13861,11096),(13862,11097),(13863,11098),(13864,11099),(13865,11100),(13866,11101),(13867,11102),(13868,11103),(13869,11104),(13870,11105),(13871,11106),(13872,11107),(13873,11108),(13874,11109),(13875,11110),(13876,11111),(13877,11112),(13878,11113),(13879,11114),(13880,11115),(13881,11116),(13882,11117),(13883,11118),(13884,11119),(13885,11120),(13886,11121),(13887,11122),(13888,11123),(13889,11124),(13890,11125),(13891,11126),(13892,11127),(13893,11128),(13894,11129),(13895,11130),(13896,11131),(13897,11132),(13898,11133),(13899,11134),(13900,11135),(13901,11136),(13902,11137),(13903,11138),(13904,11139),(13905,11140),(13906,11141),(13907,11142),(13908,11143),(13909,11144),(13910,11145),(13911,11146),(13912,11147),(13913,11148),(13914,11149),(13915,11150),(13916,11151),(13917,11152),(13918,11153),(13919,11154),(13920,11155),(13921,11156),(13922,11157),(13923,11158),(13924,11159),(13925,11160),(13926,11161),(13927,11162),(13928,11163),(13929,11164),(13930,11165),(13931,11166),(13932,11167),(13933,11168),(13934,11169),(13935,11170),(13936,11171),(13937,11172),(13938,11173),(13939,11174),(13940,11175),(13941,11176),(13942,11177),(13943,11178),(13944,11179),(13945,11180),(13946,11181),(13947,11182),(13948,11183),(13949,11184),(13950,11185),(13951,11186),(13952,11187),(13953,11188),(13954,11189),(13955,11190),(13956,11191),(13957,11192),(13958,11193),(13959,11194),(13960,11195),(13961,11196),(13962,11197),(13963,11198),(13964,11199),(13965,11200),(13966,11201),(13967,11202),(13968,11203),(13969,11204),(13970,11205),(13971,11206),(13972,11207),(13973,11208),(13974,11209),(13975,11210),(13976,11211),(13977,11212),(13978,11213),(13979,11214),(13980,11215),(13981,11216),(13982,11217),(13983,11218),(13984,11219),(13985,11220),(13986,11221),(13987,11222),(13988,11223),(13989,11224),(13990,11225),(13991,11226),(13992,11227),(13993,11228),(13994,11229),(13995,11230),(13996,11231),(13997,11232),(13998,11233),(13999,11234),(14000,11235),(14001,11236),(14002,11237),(14003,11238),(14004,11239),(14005,11240),(14006,11241),(14007,11242),(14008,11243),(14009,11244),(14010,11245),(14011,11246),(14012,11247),(14013,11248),(14014,11249),(14015,11250),(14016,11251),(14017,11252),(14018,11253),(14019,11254),(14020,11255),(14021,11256),(14022,11257),(14023,11258),(14024,11259),(14025,11260),(14026,11261),(14027,11262),(14028,11263),(14029,11264),(14030,11265),(14031,11266),(14032,11267),(14033,11268),(14034,11269),(14035,11270),(14036,11271),(14037,11272),(14038,11273),(14039,11274),(14040,11275),(14041,11276),(14042,11277),(14043,11278),(14044,11279),(14045,11280),(14046,11281),(14047,11282),(14048,11283),(14049,11284),(14050,11285),(14051,11286),(14052,11287),(14053,11288),(14054,11289),(14055,11290),(14056,11291),(14057,11292),(14058,11293),(14059,11294),(14060,11295),(14061,11296),(14062,11297),(14063,11298),(14064,11299),(14065,11300),(14066,11301),(14067,11302),(14068,11303),(14069,11304),(14070,11305),(14071,11306),(14072,11307),(14073,11308),(14074,11309),(14075,11310),(14076,11311),(14077,11312),(14078,11313),(14079,11314),(14080,11315),(14081,11316),(14082,11317),(14083,11318),(14084,11319),(14085,11320),(14086,11321),(14087,11322),(14088,11323),(14089,11324),(14090,11325),(14091,11326),(14092,11327),(14093,11328),(14094,11329),(14095,11330),(14096,11331),(14097,11332),(14098,11333),(14099,11334),(14100,11335),(14101,11336),(14102,11337),(14103,11338),(14104,11339),(14105,11340),(14106,11341),(14107,11342),(14108,11343),(14109,11344),(14110,11345),(14111,11346),(14112,11347),(14113,11348),(14114,11349),(14115,11350),(14116,11351),(14117,11352),(14118,11353),(14119,11354),(14120,11355),(14121,11356),(14122,11357),(14123,11358),(14124,11359),(14125,11360),(14126,11361),(14127,11362),(14128,11363),(14129,11364),(14130,11365),(14131,11366),(14132,11367),(14133,11368),(14134,11369),(14135,11370),(14136,11371),(14137,11372),(14138,11373),(14139,11374),(14140,11375),(14141,11376),(14142,11377),(14143,11378),(14144,11379),(14145,11380),(14146,11381),(14147,11382),(14148,11383),(14149,11384),(14151,11388),(14152,11389),(14153,11390),(14154,11391),(14155,11392),(14156,11393),(14157,11394),(14158,11395),(14159,11396),(14160,11397),(14166,11398),(14167,11399),(14168,11400),(14169,11401),(14170,11402),(14171,11403),(14172,11404),(14173,11405),(14174,11406),(14175,11407),(14176,11408),(14177,11409),(14178,11410),(14179,11411),(14180,11412),(14181,11413),(14182,11414),(14183,11416),(14184,11417),(14185,11418),(14186,11419),(14187,11420),(14188,11421),(14189,11422),(14190,11423),(14191,11424),(14192,11425),(14193,11426),(14194,11427),(14195,11428),(14196,11429),(14197,11430),(14198,11431),(14199,11432),(14200,11433),(14201,11434),(14202,11435),(14203,11436),(14204,11437),(14205,11438),(14206,11439),(14207,11440),(14208,11441),(14209,11442),(14210,11443),(14211,11444),(14212,11445),(14213,11446),(14214,11447),(14215,11448),(14216,11449),(14217,11450),(14218,11451),(14219,11452),(14220,11453),(14221,11454),(14222,11455),(14223,11456),(14224,11457),(14225,11458),(14226,11459),(14227,11460),(14228,11461),(14229,11462),(14230,11463),(14231,11464),(14232,11465),(14233,11466),(14234,11467),(14235,11468),(14236,11469),(14237,11470),(14238,11471),(14239,11472),(14240,11473),(14241,11475),(14242,11476),(14243,11477),(14244,11478),(14245,11479),(14246,11480),(14247,11481),(14248,11482),(14249,11483),(14250,11484),(14251,11485),(14252,11486),(14253,11487),(14254,11488),(14255,11489),(14256,11490),(14257,11491),(14258,11492),(14259,11493),(14260,11494),(14261,11495),(14262,11497),(14263,11498),(14264,11499),(14265,11500),(14266,11501),(14267,11502),(14268,11503),(14269,11504),(14270,11505),(14271,11506),(14272,11507),(14273,11508),(14274,11509),(14275,11510),(14276,11511),(14277,11512),(14278,11513),(14279,11514),(14280,11515),(14281,11516),(14282,11517),(14283,11518),(14284,11519),(14285,11520),(14286,11521),(14287,11522),(14288,11523),(14289,11524),(14290,11525),(14291,11526),(14292,11527),(14293,11528),(14294,11529),(14295,11530),(14296,11531),(14297,11532),(14298,11533),(14299,11534),(14300,11535),(14301,11536),(14302,11537),(14303,11538),(14304,11539),(14305,11540),(14306,11541),(14307,11542),(14308,11543),(14309,11544),(14310,11545),(14311,11546),(14312,11547),(14313,11548),(14314,11549),(14315,11550),(14316,11551),(14317,11552),(14318,11553),(14319,11554),(14320,11555),(14321,11556),(14322,11557),(14323,11558),(14324,11559),(14325,11560),(14326,11561),(14327,11562),(14328,11563),(14329,11564),(14330,11565),(14331,11566),(14332,11567),(14333,11568),(14334,11569),(14335,11570),(14336,11571),(14337,11572),(14338,11573),(14339,11574),(14340,11575),(14341,11576),(14342,11577),(14343,11578),(14344,11579),(14345,11580),(14346,11581),(14347,11582),(14348,11583),(14349,11584),(14350,11585),(14351,11586),(14352,11587),(14353,11588),(14354,11589),(14355,11590),(14356,11591),(14357,11592),(14358,11593),(14359,11594),(14360,11596),(14361,11597),(14362,11598),(14363,11599),(14364,11600),(14365,11601),(14366,11602),(14367,11603),(14368,11604),(14369,11605),(14370,11606),(14371,11607),(14372,11609),(14373,11610),(14374,11612),(14375,11613),(14376,11614),(14377,11615),(14378,11616),(14379,11617),(14380,11618),(14381,11619),(14382,11621),(14383,11622),(14384,11623),(14385,11624),(14386,11625),(14387,11627),(14388,11628),(14389,11630),(14390,11631),(14391,11633),(14392,11634),(14393,11635),(14394,11636),(14395,11637),(14396,11638),(14397,11639),(14398,11640),(14399,11641),(14400,11642),(14401,11643),(14402,11644),(14403,11645),(14404,11646),(14405,11647),(14406,11648),(14407,11649),(14408,11651),(14409,11652),(14410,11653),(14411,11654),(14412,11655),(14413,11656),(14414,11657),(14415,11658),(14416,11659),(14417,11660),(14418,11661),(14419,11662),(14420,11663),(14421,11664),(14422,11665),(14423,11666),(14424,11667),(14425,11669),(14426,11670),(14427,11671),(14428,11672),(14429,11673),(14430,11674),(14431,11675),(14432,11676),(14433,11677),(14434,11678),(14435,11680),(14436,11681),(14437,11682),(14438,11683),(14439,11684),(14440,11685),(14441,11686),(14442,11687),(14443,11689),(14444,11690),(14445,11691),(14446,11692),(14447,11693),(14448,11695),(14449,11696),(14450,11697),(14451,11698),(14452,11699),(14453,11700),(14454,11701),(14455,11702),(14456,11703),(14457,11704),(14458,11705),(14459,11706),(14460,11708),(14461,11709),(14462,11710),(14463,11711),(14464,11712),(14465,11713),(14466,11714),(14467,11715),(14468,11716),(14470,11718),(14471,11719),(14472,11720),(14473,11721),(14474,11722),(14475,11723),(14476,11724),(14477,11725),(14478,11726),(14479,11727),(14480,11728),(14481,11729),(14482,11730),(14483,11731),(14484,11732),(14485,11733),(14486,11735),(14487,11737),(14488,11738),(14489,11739),(14490,11740),(14491,11741),(14492,11742),(14493,11743),(14494,11744),(14495,11745),(14496,11746),(14497,11747),(14498,11748),(14499,11749),(14500,11750),(14501,11751),(14502,11752),(14503,11753),(14504,11754),(14505,11755),(14506,11756),(14507,11757),(14508,11758),(14509,11759),(14510,11760),(14511,11761),(14512,11762),(14513,11763),(14514,11764),(14515,11765),(14516,11766),(14517,11767),(14518,11768),(14519,11769),(14520,11771),(14521,11772),(14522,11773),(14523,11774),(14524,11775),(14525,11776),(14526,11777),(14527,11778),(14528,11779),(14529,11780),(14530,11781),(14531,11782),(14532,11783),(14533,11784),(14534,11785),(14535,11786),(14536,11788),(14537,11789),(14538,11790),(14539,11791),(14540,11792),(14541,11794),(14542,11795),(14543,11796),(14544,11797),(14545,11798),(14546,11799),(14547,11800),(14548,11801),(14549,11802),(14550,11804),(14551,11805),(14552,11806),(14553,11807),(14554,11808),(14555,11809),(14556,11810),(14557,11811),(14558,11813),(14559,11814),(14560,11815),(14561,11816),(14562,11817),(14563,11818),(14564,11819),(14565,11820),(14566,11821),(14567,11822),(14568,11823),(14569,11824),(14570,11825),(14571,11826),(14572,11827),(14573,11828),(14574,11829),(14575,11830),(14576,11831),(14577,11832),(14578,11833),(14579,11834),(14580,11835),(14581,11836),(14582,11837),(14583,11838),(14584,11839),(14585,11840),(14586,11841),(14587,11844),(14588,11845),(14589,11846),(14590,11847),(14591,11848),(14592,11849),(14593,11850),(14594,11851),(14595,11852),(14596,11854),(14597,11855),(14598,11856),(14599,11857),(14600,11858),(14601,11859),(14602,11860),(14603,11861),(14604,11863),(14605,11864),(14606,11865),(14607,11866),(14608,11867),(14609,11868),(14610,11869),(14611,11871),(14612,11872),(14613,11873),(14614,11874),(14615,11875),(14616,11876),(14617,11877),(14618,11878),(14619,11879),(14620,11880),(14621,11881),(14622,11882),(14623,11883),(14624,11884),(14625,11885),(14626,11886),(14627,11887),(14628,11888),(14629,11889),(14630,11890),(14631,11892),(14632,11893),(14633,11894),(14634,11895),(14635,11896),(14636,11897),(14637,11898),(14638,11899),(14639,11900),(14640,11901),(14641,11902),(14642,11903),(14643,11904),(14644,11905),(14645,11906),(14646,11907),(14647,11908),(14648,11909),(14649,11910),(14650,11911),(14651,11912),(14652,11913),(14653,11914),(14654,11915),(14655,11916),(14656,11917),(14657,11918),(14658,11919),(14659,11920),(14660,11921),(14661,11922),(14662,11923),(14663,11924),(14664,11925),(14665,11926),(14666,11927),(14667,11930),(14668,11931),(14669,11932),(14670,11933),(14671,11934),(14672,11935),(14673,11936),(14674,11937),(14675,11938),(14676,11940),(14677,11941),(14678,11942),(14679,11943),(14680,11944),(14681,11945),(14682,11946),(14683,11947),(14684,11948),(14685,11951),(14686,11952),(14687,11953),(14689,11955),(14690,11957),(14691,11958),(14692,11959),(14693,11960),(14694,11961),(14695,11962),(14696,11963),(14697,11964),(14698,11965),(14699,11966),(14700,11967),(14701,11968),(14702,11970),(14703,11972),(14704,11973),(14705,11975),(14706,11976),(14707,11978),(14708,11979),(14709,11981),(14710,11982),(14711,11983),(14712,11984),(14713,11986),(14714,11987),(14715,11988),(14716,11989),(14717,11990),(14718,11991),(14719,11992),(14720,11993),(14721,11994),(14722,11996),(14723,11997),(14724,11998),(14725,11999),(14726,12001),(14727,12002),(14728,12003),(14729,12004),(14730,12005),(14731,12007),(14732,12008),(14733,12009),(14734,12010),(14735,12011),(14736,12012),(14737,12013),(14738,12014),(14739,12015),(14740,12017),(14741,12018),(14742,12019),(14743,12020),(14744,12022),(14745,12023),(14746,12024),(14747,12025),(14748,12027),(14749,12028),(14750,12029),(14751,12030),(14752,12032),(14753,12033),(14754,12034),(14755,12035),(14756,12036),(14757,12038),(14758,12039),(14759,12040),(14760,12041),(14761,12042),(14762,12044),(14763,12045),(14764,12047),(14765,12048),(14766,12050),(14767,12051),(14768,12052),(14769,12053),(14770,12054),(14771,12055),(14772,12056),(14773,12057),(14774,12058),(14775,12059),(14776,12060),(14777,12061),(14778,12062),(14779,12063),(14780,12064),(14781,12065),(14782,12067),(14783,12068),(14784,12069),(14785,12070),(14786,12071),(14787,12072),(14788,12073),(14789,12075),(14790,12076),(14791,12077),(14792,12078),(14793,12079),(14794,12080),(14795,12082),(14796,12083),(14797,12084),(14798,12085),(14799,12086),(14801,12088),(14802,12089),(14803,12090),(14804,12092),(14805,12093),(14806,12094),(14807,12096),(14808,12097),(14809,12098),(14810,12101),(14811,12102),(14812,12103),(14813,12104),(14814,12105),(14815,12106),(14816,12107),(14817,12108),(14818,12109),(14819,12110),(14820,12111),(14821,12112),(14822,12113),(14823,12114),(14824,12116),(14825,12117),(14826,12118),(14827,12119),(14828,12120),(14829,12121),(14830,12122),(14831,12123),(14832,12124),(14833,12125),(14834,12126),(14835,12127),(14837,12129),(14838,12130),(14839,12131),(14840,12134),(14841,12135),(14842,12136),(14843,12137),(14844,12138),(14845,12139),(14846,12140),(14847,12141),(14848,12142),(14849,12143),(14850,12144),(14851,12145),(14852,12147),(14853,12148),(14854,12149),(14855,12150),(14856,12151),(14857,12152),(14858,12153),(14859,12154),(14860,12155),(14862,12157),(14863,12158),(14864,12159),(14865,12161),(14866,12162),(14867,12163),(14868,12164),(14869,12165),(14870,12166),(14871,12167),(14872,12169),(14873,12170),(14874,12171),(14875,12173),(14876,12174),(14877,12175),(14878,12176),(14879,12177),(14880,12178),(14881,12179),(14882,12180),(14883,12181),(14884,12182),(14885,12183),(14886,12184),(14887,12185),(14888,12186),(14889,12187),(14891,12189),(14892,12190),(14893,12191),(14894,12193),(14895,12194),(14896,12195),(14897,12196),(14898,12197),(14899,12198),(14900,12199),(14901,12200),(14902,12201),(14903,12202),(14904,12203),(14905,12204),(14906,12205),(14907,12206),(14908,12207),(14909,12208),(14910,12209),(14911,12210),(14912,12211),(14913,12212),(14914,12213),(14915,12214),(14916,12215),(14917,12216),(14918,12217),(14919,12218),(14920,12219),(14921,12220),(14922,12221),(14923,12222),(14924,12223),(14925,12224),(14926,12225),(14927,12226),(14928,12227),(14929,12228),(14930,12229),(14931,12230),(14932,12231),(14933,12233),(14934,12234),(14935,12235),(14936,12237),(14937,12238),(14938,12239),(14939,12240),(14940,12241),(14941,12242),(14942,12243),(14943,12244),(14944,12245),(14945,12246),(14946,12247),(14947,12248),(14948,12249),(14949,12250),(14950,12251),(14951,12252),(14952,12254),(14953,12255),(14954,12256),(14955,12257),(14956,12258),(14957,12259),(14958,12261),(14959,12263),(14960,12264),(14961,12265),(14962,12266),(14963,12267),(14964,12268),(14965,12270),(14966,12271),(14967,12272),(14968,12273),(14969,12274),(14970,12275),(14971,12276),(14972,12277),(14973,12278),(14974,12279),(14975,12280),(14976,12282),(14977,12283),(14978,12284),(14979,12285),(14980,12286),(14981,12287),(14982,12288),(14983,12289),(14984,12290),(14985,12291),(14986,12292),(14987,12293),(14988,12294),(14989,12295),(14990,12296),(14991,12297),(14992,12298),(14993,12299),(14994,12300),(14995,12301),(14996,12302),(14997,12303),(14998,12304),(14999,12305),(15000,12306),(15001,12307),(15002,12308),(15003,12309),(15004,12310),(15005,12311),(15006,12312),(15007,12313),(15008,12314),(15009,12315),(15010,12316),(15011,12317),(15012,12318),(15013,12319),(15014,12320),(15015,12321),(15016,12322),(15017,12323),(15018,12324),(15019,12325),(15020,12326),(15021,12327),(15022,12328),(15023,12329),(15024,12330),(15025,12331),(15026,12332),(15027,12333),(15028,12334),(15029,12335),(15030,12336),(15031,12337),(15032,12338),(15033,12339),(15034,12340),(15035,12341),(15036,12342),(15037,12343),(15038,12344),(15039,12345),(15040,12346),(15041,12347),(15042,12348),(15043,12349),(15044,12350),(15045,12351),(15046,12352),(15047,12353),(15048,12354),(15049,12355),(15050,12356),(15051,12357),(15052,12358),(15053,12359),(15054,12360),(15055,12361),(15056,12362),(15057,12363),(15058,12364),(15059,12365),(15060,12366),(15061,12367),(15062,12368),(15063,12369),(15064,12370),(15065,12371),(15066,12372),(15067,12373),(15068,12374),(15069,12375),(15070,12376),(15071,12377),(15072,12378),(15073,12379),(15074,12380),(15075,12381),(15076,12382),(15077,12383),(15078,12384),(15079,12385),(15080,12386),(15081,12387),(15082,12388),(15083,12389),(15084,12390),(15085,12391),(15086,12392),(15087,12393),(15088,12394),(15089,12395),(15090,12396),(15091,12397),(15092,12398),(15093,12399),(15094,12400),(15095,12401),(15096,12402),(15097,12403),(15098,12404),(15099,12405),(15100,12406),(15101,12407),(15102,12408),(15103,12409),(15104,12410),(15105,12411),(15106,12412),(15107,12413),(15108,12414),(15109,12415),(15110,12416),(15111,12417),(15112,12418),(15113,12419),(15114,12420),(15115,12421),(15116,12422),(15117,12423),(15118,12424),(15119,12425),(15120,12426),(15121,12427),(15122,12428),(15123,12429),(15124,12430),(15125,12431),(15126,12432),(15127,12433),(15128,12434),(15129,12435),(15130,12436),(15131,12437),(15132,12438),(15133,12439),(15134,12440),(15135,12441),(15136,12442),(15137,12443),(15138,12444),(15139,12445),(15140,12446),(15141,12447),(15142,12448),(15143,12449),(15144,12451),(15145,12452),(15146,12453),(15147,12454),(15148,12455),(15149,12457),(15150,12459),(15151,12460),(15152,12461),(15153,12462),(15154,12463),(15155,12464),(15156,12466),(15157,12467),(15158,12468),(15159,12469),(15160,12470),(15161,12471),(15162,12472),(15163,12473),(15164,12474),(15165,12475),(15166,12476),(15167,12477),(15168,12478),(15169,12479),(15170,12480),(15171,12481),(15172,12482),(15173,12483),(15174,12484),(15175,12485),(15176,12486),(15177,12487),(15178,12488),(15179,12489),(15180,12490),(15181,12491),(15182,12492),(15183,12493),(15184,12494),(15185,12495),(15186,12496),(15187,12497),(15188,12498),(15189,12499),(15190,12500),(15191,12501),(15192,12502),(15193,12503),(15194,12504),(15195,12505),(15196,12506),(15197,12507),(15198,12508),(15199,12509),(15200,12510),(15201,12511),(15202,12512),(15203,12513),(15204,12514),(15205,12515),(15206,12516),(15207,12517),(15208,12518),(15209,12519),(15210,12520),(15211,12521),(15212,12522),(15213,12523),(15214,12524),(15215,12525),(15216,12526),(15217,12527),(15218,12528),(15219,12529),(15220,12530),(15221,12531),(15223,12533),(15224,12534),(15226,12541),(15228,12542),(15230,12543),(15231,12544),(15232,12545),(15235,12546),(15236,12547),(15237,12548),(15238,12549),(15239,12550),(15242,12552),(15243,12554),(15245,12557),(15246,12558),(15248,12559),(15250,12560),(15252,12563),(15253,12564),(15254,12565),(15256,12566),(15257,12567),(15258,12568),(15259,12569),(15262,12570),(15263,12571),(15264,12572),(15266,12573),(15268,12574),(15269,12575),(15270,12576),(15271,12577),(15274,12578),(15275,12580),(15277,12583),(15278,12585),(15280,12588),(15281,12589),(15282,12590),(15283,12591),(15284,12592),(15287,12593),(15288,12594),(15290,12598),(15292,12599),(15293,12600),(15296,12601),(15297,12602),(15298,12603),(15299,12604),(15302,12606),(15304,12608),(15305,12610),(15306,12611),(15307,12612),(15308,12613),(15309,12614),(15310,12615),(15311,12616),(15312,12617),(15313,12618),(15314,12619),(15315,12621),(15316,12624),(15320,12627),(15321,12628),(15322,12629),(15323,12630),(15324,12631),(15325,12632),(15326,12633),(15327,12634),(15328,12635),(15329,12636),(15330,12637),(15331,12638),(15332,12639),(15333,12640),(15334,12641),(15335,12642),(15336,12643),(15337,12644),(15338,12645),(15339,12646),(15340,12647),(15341,12648),(15342,12649),(15343,12650),(15344,12651),(15345,12652),(15346,12653),(15347,12654),(15348,12655),(15349,12656),(15350,12657),(15351,12658),(15352,12659),(15353,12660),(15354,12661),(15355,12662),(15356,12663),(15357,12664),(15358,12665),(15359,12666),(15360,12667),(15361,12668),(15362,12669),(15363,12670),(15364,12671),(15365,12672),(15366,12673),(15367,12674),(15368,12675),(15369,12676),(15370,12677),(15371,12678),(15372,12679),(15373,12680),(15374,12682),(15375,12683),(15376,12684),(15377,12685),(15378,12686),(15382,12687),(15386,12688),(15388,12689),(15390,12690),(15392,12692),(15393,12693),(15394,12694),(15397,12695),(15399,12697),(15402,12698),(15403,12700),(15404,12701),(15410,12702),(15411,12703),(15412,12704),(15413,12705),(15414,12706),(15415,12707),(15416,12708),(15417,12709),(15418,12710),(15419,12711),(15420,12712),(15421,12713),(15422,12714),(15423,12716),(15424,12717),(15426,12718),(15427,12719),(15428,12720),(15429,12721),(15430,12722),(15431,12723),(15432,12724),(15433,12725),(15434,12726),(15435,12727),(15436,12728),(15437,12729),(15438,12730),(15439,12731),(15440,12732),(15441,12733),(15442,12735),(15444,12736),(15446,12737),(15448,12738),(15450,12739),(15452,12740),(15454,12741),(15456,12742),(15458,12743),(15460,12744),(15462,12745),(15464,12746),(15466,12747),(15468,12748),(15470,12749),(15472,12750),(15474,12751),(15476,12752),(15478,12753),(15480,12754),(15482,12755),(15484,12756),(15486,12757),(15488,12758),(15490,12759),(15492,12760),(15494,12761),(15496,12762),(15498,12763),(15499,12764),(15500,12766),(15501,12767),(15502,12768),(15504,12769),(15505,12771),(15507,12772),(15509,12773),(15511,12774),(15513,12775),(15515,12776),(15517,12777),(15518,12778),(15519,12780),(15521,12781),(15523,12782),(15525,12783),(15527,12784),(15528,12785),(15529,12787),(15531,12790),(15532,12791),(15533,12792),(15534,12793),(15535,12794),(15536,12795),(15537,12796),(15538,12797),(15539,12798),(15540,12799),(15541,12800),(15542,12801),(15543,12802),(15544,12803),(15545,12804),(15546,12805),(15547,12806),(15548,12807),(15549,12808),(15550,12809),(15551,12810),(15552,12811),(15553,12812),(15554,12813),(15555,12814),(15556,12815),(15557,12816),(15558,12817),(15559,12818),(15560,12819),(15561,12820),(15562,12821),(15563,12822),(15564,12823),(15565,12824),(15566,12825),(15567,12826),(15568,12827),(15569,12828),(15570,12829),(15571,12830),(15572,12831),(15573,12832),(15575,12835),(15577,12836),(15578,12837),(15579,12838),(15580,12839),(15581,12840),(15582,12841),(15583,12842),(15584,12843),(15585,12844),(15586,12845),(15587,12846),(15588,12847),(15589,12848),(15590,12850),(15591,12851),(15592,12852),(15593,12853),(15594,12854),(15595,12855),(15596,12856),(15597,12857),(15598,12858),(15600,12859),(15601,12860),(15602,12861),(15603,12862),(15604,12863),(15605,12864),(15606,12865),(15607,12866),(15608,12867),(15609,12868),(15611,12869),(15613,12870),(15615,12871),(15616,12872),(15618,12873),(15621,12874),(15623,12876),(15624,12877),(15626,12878),(15629,12879),(15631,12881),(15632,12882),(15634,12883),(15635,12884),(15638,12885),(15640,12888),(15641,12890),(15642,12891),(15643,12894),(15644,12895),(15645,12896),(15646,12897),(15647,12898),(15648,12899),(15649,12900),(15650,12901),(15651,12902),(15652,12903),(15653,12904),(15654,12905),(15655,12906),(15656,12907),(15657,12908),(15658,12909),(15659,12910),(15660,12911),(15661,12912),(15662,12913),(15663,12914),(15664,12915),(15665,12916),(15666,12917),(15667,12918),(15668,12919),(15669,12920),(15670,12921),(15671,12922),(15672,12923),(15673,12924),(15674,12925),(15676,12926),(15677,12927),(15678,12928),(15679,12929),(15680,12930),(15681,12931),(15682,12932),(15683,12933),(15689,12934),(15691,12935),(15692,12936),(15693,12937),(15694,12938),(15695,12939),(15696,12940),(15698,12941),(15702,12942),(15705,12943),(15709,12944),(15710,12945),(15714,12946),(15715,12948),(15716,12949),(15717,12950),(15719,12951),(15721,12952),(15724,12953),(15725,12954),(15726,12957),(15727,12958),(15728,12959),(15729,12960),(15730,12961),(15731,12962),(15732,12963),(15733,12964),(15734,12965),(15735,12966),(15736,12967),(15737,12968),(15739,12969),(15740,12970),(15741,12971),(15742,12972),(15743,12973),(15744,12974),(15745,12975),(15746,12976),(15747,12977),(15748,12978),(15749,12979),(15750,12980),(15751,12981),(15752,12982),(15753,12983),(15754,12984),(15755,12985),(15756,12986),(15757,12987),(15758,12988),(15759,12989),(15760,12990),(15761,12991),(15762,12992),(15764,12993),(15765,12994),(15767,12995),(15768,12996),(15769,12997),(15770,12998),(15771,12999),(15772,13000),(15773,13001),(15774,13002),(15775,13003),(15776,13004),(15777,13005),(15778,13006),(15779,13007),(15782,13008),(15783,13009),(15785,13010),(15786,13011),(15787,13012),(15788,13013),(15789,13014),(15790,13015),(15791,13016),(15792,13017),(15793,13018),(15794,13019),(15795,13020),(15796,13021),(15797,13022),(15798,13023),(15799,13024),(15800,13025),(15801,13026),(15802,13027),(15803,13028),(15804,13029),(15805,13030),(15806,13031),(15807,13032),(15808,13033),(15809,13034),(15810,13035),(15811,13036),(15812,13037),(15813,13038),(15814,13039),(15815,13040),(15816,13041),(15817,13042),(15818,13043),(15819,13044),(15820,13045),(15821,13046),(15822,13047),(15823,13048),(15824,13049),(15825,13050),(15826,13051),(15827,13052),(15828,13053),(15829,13054),(15830,13055),(15831,13056),(15832,13057),(15833,13058),(15834,13059),(15835,13060),(15836,13061),(15837,13062),(15838,13063),(15839,13064),(15840,13065),(15841,13066),(15842,13067),(15843,13068),(15844,13069),(15845,13070),(15846,13071),(15847,13072),(15848,13073),(15849,13074),(15850,13075),(15851,13076),(15852,13077),(15853,13078),(15854,13079),(15855,13080),(15856,13081),(15857,13082),(15858,13083),(15859,13084),(15860,13085),(15861,13086),(15862,13087),(15863,13088),(15864,13089),(15865,13090),(15866,13091),(15867,13092),(15868,13093),(15869,13094),(15870,13095),(15871,13096),(15872,13097),(15873,13098),(15874,13099),(15875,13100),(15876,13101),(15877,13102),(15878,13103),(15879,13104),(15880,13105),(15881,13106),(15882,13107),(15883,13108),(15884,13109),(15885,13110),(15886,13111),(15887,13114),(15888,13115),(15889,13116),(15890,13117),(15891,13118),(15892,13119),(15893,13120),(15894,13122),(15895,13123),(15896,13124),(15897,13125),(15898,13126),(15899,13127),(15900,13128),(15901,13129),(15902,13130),(15903,13131),(15904,13132),(15905,13133),(15906,13134),(15907,13136),(15908,13137),(15909,13138),(15910,13139),(15911,13140),(15912,13141),(15913,13142),(15914,13143),(15915,13144),(15916,13145),(15917,13146),(15918,13147),(15921,13148),(15922,13149),(15923,13150),(15924,13151),(15925,13152),(15926,13153),(15927,13155),(15928,13156),(15929,13157),(15930,13159),(15931,13160),(15932,13161),(15933,13163),(15934,13164),(15935,13165),(15936,13166),(15937,13167),(15940,13168),(15941,13169),(15942,13170),(15944,13172),(15945,13173),(15946,13174),(15947,13175),(15948,13176),(15949,13177),(15950,13178),(15951,13179),(15952,13180),(15953,13181),(15954,13182),(15955,13183),(15956,13184),(15957,13185),(15958,13186),(15959,13187),(15960,13188),(15961,13189),(15962,13190),(15963,13191),(15964,13192),(15966,13194),(15967,13195),(15968,13197),(15969,13198),(15970,13199),(15971,13200),(15972,13201),(15973,13202),(15974,13204),(15975,13205),(15976,13206),(15977,13208),(15978,13209),(15979,13210),(15980,13212),(15981,13213),(15982,13214),(15983,13215),(15984,13216),(15985,13217),(15986,13218),(15987,13220),(15988,13221),(15989,13222),(15990,13224),(15991,13225),(15992,13226),(15993,13228),(15994,13229),(15995,13230),(15996,13231),(15997,13232),(15998,13233),(15999,13234),(16000,13236),(16001,13237),(16002,13238),(16003,13240),(16004,13241),(16005,13242),(16006,13244),(16008,13246),(16009,13247),(16010,13249),(16011,13251),(16012,13252),(16013,13253),(16014,13254),(16015,13256),(16016,13257),(16017,13258),(16018,13259),(16019,13260),(16020,13261),(16021,13262),(16022,13263),(16023,13264),(16024,13265),(16025,13266),(16026,13267),(16027,13268),(16028,13269),(16029,13270),(16030,13271),(16031,13273),(16032,13274),(16033,13275),(16035,13277),(16036,13278),(16037,13280),(16039,13282),(16041,13284),(16042,13285),(16043,13286),(16044,13287),(16045,13288),(16046,13289),(16047,13290),(16048,13291),(16050,13293),(16051,13294),(16052,13295),(16054,13297),(16055,13298),(16056,13300),(16057,13301),(16058,13302),(16059,13303),(16060,13304),(16061,13305),(16062,13306),(16063,13308),(16064,13309),(16065,13310),(16066,13312),(16067,13313),(16068,13314),(16069,13315),(16070,13317),(16071,13318),(16073,13319),(16074,13320),(16075,13321),(16076,13322),(16077,13323),(16079,13324),(16080,13325),(16082,13327),(16083,13328),(16084,13329),(16085,13330),(16086,13331),(16087,13332),(16089,13333),(16091,13334),(16092,13335),(16093,13336),(16094,13338),(16095,13339),(16096,13340),(16097,13341),(16098,13343),(16099,13344),(16100,13345),(16101,13346),(16102,13347),(16103,13348),(16104,13349),(16105,13350),(16107,13353),(16108,13354),(16109,13356),(16110,13357),(16112,13360),(16113,13361),(16115,13364),(16116,13365),(16117,13366),(16118,13367),(16119,13369),(16120,13371),(16121,13374),(16122,13375),(16123,13376),(16124,13377),(16125,13378),(16126,13380),(16127,13381),(16128,13382),(16129,13383),(16130,13384),(16131,13385),(16132,13386),(16133,13387),(16135,13388),(16136,13390),(16137,13391),(16138,13392),(16139,13393),(16141,13394),(16142,13396),(16143,13397),(16144,13398),(16146,13399),(16147,13403),(16148,13404),(16149,13405),(16150,13406),(16152,13407),(16153,13408),(16154,13409),(16155,13410),(16157,13411),(16158,13412),(16159,13413),(16160,13414),(16162,13415),(16166,13417),(16169,13418),(16172,13419),(16174,13424),(16175,13425),(16176,13426),(16177,13427),(16178,13428),(16179,13429),(16180,13431),(16181,13432),(16182,13433),(16184,13434),(16187,13435),(16188,13437),(16190,13439),(16191,13440),(16192,13441),(16194,13442),(16197,13443),(16198,13446),(16199,13447),(16200,13448),(16201,13449),(16202,13452),(16203,13453),(16204,13454),(16205,13455),(16206,13457),(16207,13458),(16208,13459),(16209,13460),(16210,13464),(16211,13465),(16212,13466),(16213,13467),(16214,13468),(16215,13469),(16216,13470),(16217,13471),(16218,13472),(16219,13473),(16220,13474),(16221,13475),(16222,13476),(16223,13477),(16224,13478),(16225,13479),(16231,13481),(16232,13482),(16233,13483),(16235,13485),(16236,13486),(16237,13487),(16238,13488),(16239,13489),(16240,13491),(16242,13492),(16243,13493),(16244,13494),(16245,13495),(16246,13497),(16247,13498),(16248,13500),(16249,13501),(16250,13502),(16251,13505),(16252,13506),(16253,13507),(16254,13508),(16255,13509),(16256,13510),(16257,13511),(16258,13512),(16259,13514),(16260,13517),(16261,13518),(16262,13519),(16263,13520),(16264,13521),(16267,13522),(16268,13524),(16269,13525),(16270,13526),(16271,13527),(16272,13531),(16273,13532),(16274,13533),(16275,13534),(16276,13535),(16277,13536),(16279,13538),(16280,13539),(16281,13541),(16282,13542),(16283,13543),(16284,13544),(16285,13545),(16286,13546),(16287,13547),(16288,13548),(16289,13549),(16290,13550),(16292,13551),(16295,13552),(16296,13554),(16297,13556),(16298,13557),(16299,13558),(16300,13559),(16302,13560),(16305,13561),(16306,13563),(16307,13565),(16308,13566),(16310,13568),(16311,13569),(16312,13570),(16314,13571),(16316,13573),(16317,13574),(16320,13575),(16321,13577),(16322,13578),(16325,13579),(16326,13580),(16329,13581),(16330,13582),(16332,13586),(16333,13587),(16334,13588),(16335,13589),(16336,13590),(16338,13591),(16339,13592),(16340,13594),(16341,13597),(16342,13598),(16343,13599),(16344,13600),(16345,13601),(16346,13602),(16347,13603),(16349,13604),(16352,13605),(16353,13607),(16354,13609),(16355,13610),(16356,13611),(16357,13612),(16359,13613),(16362,13614),(16363,13616),(16364,13618),(16365,13621),(16366,13622),(16367,13623),(16369,13624),(16370,13628),(16373,13629),(16380,13630),(16384,13631),(16393,13632),(16398,13633),(16402,13634),(16410,13635),(16421,13636),(16434,13637),(16436,13638),(16444,13639),(16447,13640),(16453,13641),(16457,13642),(16458,13643),(16463,13644),(16467,13645),(16473,13646),(16478,13647),(16482,13648),(16496,13649),(16498,13650),(16503,13651),(16505,13652),(16509,13653),(16516,13654),(16521,13655),(16527,13656),(16528,13657),(16529,13659),(16531,13660)]
if __name__ == '__main__':
    _run_main(main, 2)
