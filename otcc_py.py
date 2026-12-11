#!/usr/bin/env python3
import bisect as _bisect, os as _os, struct as _struct, sys as _sys
_len,_int,_str_t,_bytes,_bytearray = len,int,str,bytes,bytearray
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

__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_SP','_BRK','_FB','_BM','_FS','_FE','_STRS','_fbin','_fadd','_fdel','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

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
    _printf("import bisect as _bisect, os as _os, struct as _struct, sys as _sys\n")
    _printf("_len,_int,_str_t,_bytes,_bytearray = len,int,str,bytes,bytearray\n")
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
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_HEAP_USED','_MEM_RES','_MEM_SINCE','_MEM_AV','_MEM_AV0','_mem_avail','_asan_mem_chk','_STK_SZ','_STK_USED','_BLK','_STRS','_BKIND','_BINFO','_LIVE','_mem_err','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_sfree','_slot','_str','_malloc','_calloc','_realloc','_free','_check_leaks','_pchk2','_plt','_ple','_pgt','_pge','_pdiff_t','_bchk','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    elif has_heap:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_SP','_BRK','_FB','_BM','_FS','_FE','_STRS','_fbin','_fadd','_fdel','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_SP','_BRK','_STRS','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_galloc','_salloc','_slot','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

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
    if u_mem:
        _printf("import os as _os,struct as _struct,sys as _sys\n")
    else:
        if 1 if u_out or u_argv else 0:
            _printf("import os as _os,sys as _sys\n")
        else:
            _printf("import sys as _sys\n")
    _printf("_len,_int,_str_t,_bytes,_bytearray,_isinstance,_hasattr,_chr,_ord,_format,_open,_frozenset,_min,_enumerate,_OSError,_ValueError,_IndexError,_BrokenPipeError,_KeyboardInterrupt,_TypeError,_Exception=len,int,str,bytes,bytearray,isinstance,hasattr,chr,ord,format,open,frozenset,min,enumerate,OSError,ValueError,IndexError,BrokenPipeError,KeyboardInterrupt,TypeError,Exception\n")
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
        _printf("_OUT=_bytearray()\n_LINEBUF=-1\n")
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
            _printf("  if _LINEBUF==1 and _OUT:_flush_out()\n")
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
    arg_mod_idx = -1
    ai = 1
    while ai < argc:
        if 1 if _rb(_rq(argv + ai * 8) + 0) == 45 and _rb(_rq(argv + ai * 8) + 1) == 45 else 0:
            if 1 if _rb(_rq(argv + ai * 8) + 2) == 109 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0:
                out_mode = 1
                if ai + 1 < argc:
                    ai += 1
                    arg_mod_idx = ai
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 109 and _rb(_rq(argv + ai * 8) + 3) == 101 else 0) and _rb(_rq(argv + ai * 8) + 4) == 109 else 0) and _rb(_rq(argv + ai * 8) + 5) == 45 else 0) and _rb(_rq(argv + ai * 8) + 6) == 114 else 0) and _rb(_rq(argv + ai * 8) + 7) == 101 else 0) and _rb(_rq(argv + ai * 8) + 8) == 115 else 0) and _rb(_rq(argv + ai * 8) + 9) == 101 else 0) and _rb(_rq(argv + ai * 8) + 10) == 114 else 0) and _rb(_rq(argv + ai * 8) + 11) == 118 else 0) and _rb(_rq(argv + ai * 8) + 12) == 101 else 0) and _rb(_rq(argv + ai * 8) + 13) == 61 else 0:
                _L2_rv = 0
                _L3_rk = 14
                if 1 if _rb(_rq(argv + ai * 8) + _L3_rk) < 48 or _rb(_rq(argv + ai * 8) + _L3_rk) > 57 else 0:
                    _fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", _rq(argv + ai * 8))
                    return 1
                while 1 if _rb(_rq(argv + ai * 8) + _L3_rk) >= 48 and _rb(_rq(argv + ai * 8) + _L3_rk) <= 57 else 0:
                    _L2_rv = _L2_rv * 10 + (_rb(_rq(argv + ai * 8) + _L3_rk) - 48)
                    _L3_rk += 1
                if _rb(_rq(argv + ai * 8) + _L3_rk) != 0:
                    _fprintf(stderr, "error: invalid --mem-reserve value '%s'\n", _rq(argv + ai * 8))
                    return 1
                opt_mem_reserve_mb = _L2_rv
            elif _rb(_rq(argv + ai * 8) + 2) == 117:
                out_mode = 2
            elif 1 if _rb(_rq(argv + ai * 8) + 2) == 115 and _rb(_rq(argv + ai * 8) + 3) == 114 else 0:
                if ai + 1 < argc:
                    ai += 1
                    arg_src_idx = ai
            elif 1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 115 and _rb(_rq(argv + ai * 8) + 3) == 116 else 0) and _rb(_rq(argv + ai * 8) + 4) == 114 else 0:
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
            elif 1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 97 and _rb(_rq(argv + ai * 8) + 3) == 115 else 0) and _rb(_rq(argv + ai * 8) + 4) == 97 else 0) and _rb(_rq(argv + ai * 8) + 5) == 110 else 0) and _rb(_rq(argv + ai * 8) + 6) == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 110 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0) and _rb(_rq(argv + ai * 8) + 4) == 45 else 0) and _rb(_rq(argv + ai * 8) + 5) == 97 else 0:
                opt_no_asan = 1
            elif 1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 110 and _rb(_rq(argv + ai * 8) + 3) == 111 else 0) and _rb(_rq(argv + ai * 8) + 4) == 45 else 0) and _rb(_rq(argv + ai * 8) + 5) == 105 else 0:
                opt_no_inline = 1
            elif 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 102 and _rb(_rq(argv + ai * 8) + 3) == 108 else 0) and _rb(_rq(argv + ai * 8) + 4) == 111 else 0) and _rb(_rq(argv + ai * 8) + 5) == 97 else 0) and _rb(_rq(argv + ai * 8) + 6) == 116 else 0) and _rb(_rq(argv + ai * 8) + 7) == 45 else 0) and _rb(_rq(argv + ai * 8) + 8) == 101 else 0) and _rb(_rq(argv + ai * 8) + 9) == 118 else 0) and _rb(_rq(argv + ai * 8) + 10) == 97 else 0) and _rb(_rq(argv + ai * 8) + 11) == 108 else 0) and _rb(_rq(argv + ai * 8) + 12) == 61 else 0) and _rb(_rq(argv + ai * 8) + 13) == 100 else 0:
                opt_float_eval_double = 1
            elif 1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 104 and _rb(_rq(argv + ai * 8) + 3) == 101 else 0) and _rb(_rq(argv + ai * 8) + 4) == 97 else 0) and _rb(_rq(argv + ai * 8) + 5) == 112 else 0) and _rb(_rq(argv + ai * 8) + 6) == 61 else 0:
                _L4_hv = 0
                _L5_hk = 7
                if 1 if _rb(_rq(argv + ai * 8) + _L5_hk) < 48 or _rb(_rq(argv + ai * 8) + _L5_hk) > 57 else 0:
                    _fprintf(stderr, "error: invalid --heap value '%s'\n", _rq(argv + ai * 8))
                    return 1
                while 1 if _rb(_rq(argv + ai * 8) + _L5_hk) >= 48 and _rb(_rq(argv + ai * 8) + _L5_hk) <= 57 else 0:
                    _L4_hv = _L4_hv * 10 + (_rb(_rq(argv + ai * 8) + _L5_hk) - 48)
                    _L5_hk += 1
                if 1 if _rb(_rq(argv + ai * 8) + _L5_hk) != 0 or _L4_hv < 1 else 0:
                    _fprintf(stderr, "error: --heap must be >= 1\n")
                    return 1
                opt_heap_mb = _L4_hv
            elif 1 if (1 if (1 if (1 if (1 if _rb(_rq(argv + ai * 8) + 2) == 115 and _rb(_rq(argv + ai * 8) + 3) == 116 else 0) and _rb(_rq(argv + ai * 8) + 4) == 97 else 0) and _rb(_rq(argv + ai * 8) + 5) == 99 else 0) and _rb(_rq(argv + ai * 8) + 6) == 107 else 0) and _rb(_rq(argv + ai * 8) + 7) == 61 else 0:
                _L6_sv = 0
                _L7_sk = 8
                if 1 if _rb(_rq(argv + ai * 8) + _L7_sk) < 48 or _rb(_rq(argv + ai * 8) + _L7_sk) > 57 else 0:
                    _fprintf(stderr, "error: invalid --stack value '%s'\n", _rq(argv + ai * 8))
                    return 1
                while 1 if _rb(_rq(argv + ai * 8) + _L7_sk) >= 48 and _rb(_rq(argv + ai * 8) + _L7_sk) <= 57 else 0:
                    _L6_sv = _L6_sv * 10 + (_rb(_rq(argv + ai * 8) + _L7_sk) - 48)
                    _L7_sk += 1
                if 1 if _rb(_rq(argv + ai * 8) + _L7_sk) != 0 or _L6_sv < 1 else 0:
                    _fprintf(stderr, "error: --stack must be >= 1\n")
                    return 1
                opt_stack_mb = _L6_sv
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
            if 1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if (1 if opt == 102 and _rb(_rq(argv + ai * 8) + 2) == 115 else 0) and _rb(_rq(argv + ai * 8) + 3) == 97 else 0) and _rb(_rq(argv + ai * 8) + 4) == 110 else 0) and _rb(_rq(argv + ai * 8) + 5) == 105 else 0) and _rb(_rq(argv + ai * 8) + 6) == 116 else 0) and _rb(_rq(argv + ai * 8) + 7) == 105 else 0) and _rb(_rq(argv + ai * 8) + 8) == 122 else 0) and _rb(_rq(argv + ai * 8) + 9) == 101 else 0) and _rb(_rq(argv + ai * 8) + 10) == 61 else 0) and _rb(_rq(argv + ai * 8) + 11) == 97 else 0) and _rb(_rq(argv + ai * 8) + 12) == 100 else 0) and _rb(_rq(argv + ai * 8) + 13) == 100 else 0) and _rb(_rq(argv + ai * 8) + 14) == 114 else 0) and _rb(_rq(argv + ai * 8) + 15) == 101 else 0) and _rb(_rq(argv + ai * 8) + 16) == 115 else 0) and _rb(_rq(argv + ai * 8) + 17) == 115 else 0) and _rb(_rq(argv + ai * 8) + 18) == 0 else 0:
                opt_no_asan = 0
            elif 1 if (1 if opt == 68 or opt == 85 else 0) or opt == 73 else 0:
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
                _fprintf(stderr, "error: unknown option '%s'\n", _rq(argv + ai * 8))
                return 1
        else:
            arg_file_idx = ai
        ai += 1
    if arg_mod_idx >= 0:
        self_mod = pool_len
        _L9_k = 0
        while _rb(_rq(argv + arg_mod_idx * 8) + _L9_k) != 0:
            pool_push(_rb(_rq(argv + arg_mod_idx * 8) + ((_L9_k := _L9_k + 1) - 1)))
        pool_push(0)
    cur_file = pool_len
    if arg_src_idx >= 0:
        _L10_k = 0
        while _rb(_rq(argv + arg_src_idx * 8) + _L10_k) != 0:
            pool_push(_rb(_rq(argv + arg_src_idx * 8) + ((_L10_k := _L10_k + 1) - 1)))
        pool_push(0)
    elif arg_file_idx >= 0:
        _L11_k = 0
        while _rb(_rq(argv + arg_file_idx * 8) + _L11_k) != 0:
            pool_push(_rb(_rq(argv + arg_file_idx * 8) + ((_L11_k := _L11_k + 1) - 1)))
        pool_push(0)
    elif self_mod >= 0:
        _L12_k = self_mod
        while _ri(pool + _L12_k * 4) != 0:
            pool_push(_ri(pool + ((_L12_k := _L12_k + 1) - 1) * 4))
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
            _L13_ch = ___fgetc(fp)
            if _L13_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            _wi(src + ((src_len := src_len + 1) - 1) * 4, _L13_ch)
        ___fclose(fp)
    else:
        while 1:
            _L14_ch = _getchar()
            if _L14_ch < 0:
                break
            if src_len >= src_cap:
                src_cap = src_cap * 2
                src = grow_i32(src, src_len, src_cap)
            _wi(src + ((src_len := src_len + 1) - 1) * 4, _L14_ch)
    src_pos = 0
    src_line = 1
    if 1 if (1 if (1 if src_len >= 3 and _ri(src + 0 * 4) == 239 else 0) and _ri(src + 1 * 4) == 187 else 0) and _ri(src + 2 * 4) == 191 else 0:
        src_pos = 3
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
        _L15_ci = 0
        while _L15_ci < fn_cap:
            _wi(fn_out_s + _L15_ci * 4, -1)
            _wi(fn_out_e + _L15_ci * 4, -1)
            _wi(fn_live + _L15_ci * 4, 0)
            _L15_ci += 1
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
                _L16_first_ex = 1
                fi = 0
                while fi < n_fn:
                    if 1 if _ri(fn_def + fi * 4) == 1 and (0 if _ri(fn_stat + fi * 4) else 1) else 0:
                        if 0 if _L16_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ri(fn_name + fi * 4))
                        _putchar(39)
                        _L16_first_ex = 0
                    fi += 1
                _L17_gi = 0
                while _L17_gi < n_glb:
                    if 0 if _ri(glb_stat + _L17_gi * 4) else 1:
                        if 0 if _L16_first_ex else 1:
                            _putchar(44)
                        _putchar(39)
                        print_py_ident(_ri(glb_name + _L17_gi * 4))
                        _putchar(39)
                        _L16_first_ex = 0
                    _L17_gi += 1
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
    if err_count > 0:
        return 1
    return 0

_LMAP = [(308,381),(309,382),(310,383),(311,384),(312,386),(313,387),(315,388),(316,389),(318,392),(319,393),(320,394),(321,395),(322,397),(323,398),(325,399),(326,400),(328,403),(330,404),(331,405),(332,406),(333,408),(335,411),(337,412),(338,413),(339,414),(340,416),(342,419),(344,420),(345,421),(346,422),(347,424),(349,428),(350,429),(352,430),(353,431),(354,432),(356,433),(358,434),(359,436),(361,439),(362,440),(364,443),(365,444),(367,445),(369,446),(371,447),(373,448),(375,449),(377,450),(379,451),(381,452),(383,453),(385,454),(387,455),(389,456),(391,457),(393,458),(395,459),(397,460),(399,461),(401,464),(402,465),(403,466),(404,467),(406,468),(408,469),(410,470),(411,472),(412,473),(414,474),(416,475),(417,477),(418,478),(420,479),(422,480),(424,481),(426,482),(427,484),(428,485),(430,486),(432,487),(434,488),(435,490),(436,491),(438,492),(440,493),(442,494),(444,495),(446,496),(447,498),(451,499),(455,500),(456,501),(458,502),(460,503),(461,505),(465,506),(469,507),(473,508),(477,509),(481,510),(485,511),(487,514),(489,515),(490,516),(491,517),(492,518),(493,519),(494,520),(495,522),(496,524),(497,525),(498,526),(499,527),(500,528),(501,529),(502,530),(503,532),(504,533),(505,534),(506,535),(507,536),(508,537),(509,538),(510,539),(512,542),(514,543),(515,544),(516,545),(517,546),(518,547),(519,549),(520,550),(521,551),(522,552),(524,553),(525,555),(526,556),(527,557),(528,558),(529,559),(530,560),(531,561),(532,563),(533,564),(534,565),(535,566),(536,567),(537,568),(538,569),(539,570),(541,573),(543,574),(544,575),(545,576),(546,578),(547,579),(549,582),(550,583),(552,586),(554,587),(555,588),(556,589),(559,590),(560,591),(562,595),(564,596),(565,597),(566,598),(569,599),(570,600),(572,604),(573,605),(574,606),(575,607),(576,608),(581,609),(586,610),(587,612),(588,614),(590,615),(592,618),(593,619),(594,620),(597,623),(598,624),(599,625),(601,626),(603,627),(606,630),(607,631),(608,632),(610,633),(612,634),(614,635),(616,636),(619,639),(621,640),(622,641),(623,642),(624,643),(625,645),(626,646),(628,648),(630,652),(631,653),(632,654),(633,655),(634,656),(636,660),(637,661),(638,662),(639,663),(642,664),(643,666),(645,667),(647,670),(648,671),(649,672),(650,673),(651,674),(653,678),(654,679),(655,680),(656,681),(657,682),(659,686),(660,687),(661,690),(663,691),(665,692),(667,693),(669,694),(671,695),(673,696),(675,697),(677,698),(679,699),(681,700),(683,701),(685,702),(687,703),(689,704),(691,705),(693,706),(695,707),(697,708),(699,709),(701,710),(703,717),(704,718),(705,719),(706,720),(708,721),(709,723),(711,726),(713,727),(714,728),(717,730),(718,731),(720,735),(722,736),(723,737),(724,738),(725,739),(726,740),(727,742),(728,743),(729,744),(731,748),(732,749),(733,750),(734,751),(735,752),(737,756),(738,757),(739,758),(741,761),(743,762),(744,763),(745,764),(746,765),(748,767),(750,771),(752,772),(753,773),(754,774),(756,777),(757,778),(758,779),(759,780),(761,781),(762,783),(764,786),(766,787),(768,788),(769,789),(770,790),(771,791),(772,792),(773,794),(774,795),(776,799),(778,800),(780,801),(781,802),(782,803),(783,804),(784,805),(785,807),(786,808),(788,812),(789,813),(791,814),(793,815),(795,816),(799,817),(801,818),(803,819),(805,820),(807,821),(809,822),(811,823),(813,824),(815,825),(817,826),(819,827),(821,828),(823,829),(825,830),(827,831),(829,832),(831,833),(833,834),(835,835),(837,836),(839,837),(841,838),(843,839),(845,840),(847,841),(849,842),(852,843),(854,846),(856,847),(858,848),(859,849),(860,850),(861,851),(862,852),(863,853),(864,855),(865,856),(866,857),(867,858),(868,859),(870,862),(872,863),(873,864),(874,865),(876,866),(877,868),(878,869),(879,870),(880,871),(881,873),(882,874),(883,875),(884,876),(885,877),(887,880),(888,881),(889,882),(890,883),(891,884),(892,885),(893,886),(894,888),(896,891),(897,892),(898,893),(899,894),(900,895),(901,896),(902,897),(903,898),(905,899),(906,901),(907,902),(908,903),(909,904),(910,905),(911,908),(912,909),(913,911),(914,912),(915,913),(916,914),(917,916),(918,917),(919,919),(920,920),(921,921),(922,922),(923,923),(924,926),(926,929),(927,930),(928,931),(929,932),(930,933),(931,934),(932,936),(934,937),(935,938),(936,940),(937,941),(938,942),(939,943),(940,944),(941,947),(943,948),(945,951),(946,952),(947,953),(948,954),(949,955),(950,956),(952,960),(953,961),(954,962),(955,963),(956,964),(958,966),(960,970),(961,971),(962,972),(963,973),(964,974),(966,975),(967,977),(969,980),(970,981),(971,982),(972,983),(973,984),(974,985),(977,986),(980,987),(983,988),(986,989),(989,990),(990,991),(991,992),(992,993),(994,994),(995,995),(997,997),(998,999),(999,1001),(1001,1004),(1002,1005),(1003,1006),(1004,1007),(1006,1011),(1007,1012),(1009,1013),(1011,1014),(1013,1015),(1015,1018),(1016,1019),(1018,1020),(1020,1023),(1021,1024),(1023,1025),(1025,1026),(1027,1027),(1029,1030),(1030,1031),(1032,1032),(1034,1033),(1036,1036),(1037,1037),(1039,1040),(1041,1041),(1042,1042),(1043,1043),(1045,1044),(1047,1045),(1049,1046),(1051,1047),(1053,1048),(1055,1049),(1057,1050),(1058,1051),(1059,1052),(1060,1053),(1061,1054),(1062,1055),(1063,1056),(1064,1058),(1065,1060),(1066,1061),(1067,1062),(1068,1063),(1069,1064),(1070,1066),(1071,1068),(1073,1072),(1074,1073),(1075,1074),(1076,1075),(1078,1076),(1079,1078),(1081,1081),(1082,1082),(1083,1083),(1085,1084),(1087,1087),(1089,1088),(1090,1089),(1091,1090),(1092,1091),(1093,1092),(1094,1093),(1095,1095),(1096,1096),(1097,1097),(1098,1098),(1099,1099),(1100,1100),(1101,1101),(1102,1103),(1103,1104),(1104,1105),(1105,1106),(1106,1107),(1107,1108),(1108,1109),(1109,1110),(1111,1113),(1112,1114),(1113,1115),(1114,1116),(1117,1117),(1118,1118),(1119,1119),(1120,1120),(1123,1121),(1124,1122),(1126,1125),(1127,1126),(1128,1127),(1131,1130),(1133,1131),(1136,1134),(1138,1135),(1140,1136),(1141,1137),(1142,1138),(1144,1142),(1146,1143),(1147,1144),(1148,1145),(1149,1146),(1150,1148),(1151,1149),(1153,1152),(1155,1153),(1157,1154),(1158,1155),(1159,1156),(1160,1157),(1161,1158),(1163,1162),(1165,1163),(1166,1164),(1167,1165),(1168,1166),(1169,1167),(1170,1169),(1171,1170),(1172,1171),(1173,1172),(1174,1174),(1175,1175),(1176,1176),(1177,1177),(1178,1179),(1179,1180),(1180,1181),(1181,1182),(1183,1183),(1184,1185),(1185,1186),(1187,1188),(1188,1189),(1189,1190),(1190,1192),(1191,1194),(1193,1198),(1194,1199),(1196,1200),(1197,1201),(1199,1202),(1201,1203),(1203,1208),(1205,1209),(1206,1210),(1208,1211),(1209,1212),(1210,1213),(1211,1215),(1212,1216),(1213,1217),(1214,1218),(1215,1219),(1217,1220),(1218,1221),(1219,1222),(1220,1223),(1221,1225),(1222,1226),(1223,1228),(1224,1229),(1225,1230),(1226,1231),(1227,1232),(1228,1234),(1229,1235),(1230,1236),(1231,1237),(1232,1238),(1233,1239),(1234,1241),(1236,1243),(1237,1244),(1238,1246),(1239,1247),(1240,1248),(1241,1250),(1242,1251),(1244,1252),(1245,1253),(1246,1255),(1247,1256),(1248,1257),(1249,1258),(1250,1259),(1251,1260),(1252,1261),(1253,1262),(1254,1263),(1255,1264),(1256,1266),(1257,1267),(1258,1268),(1259,1269),(1260,1271),(1262,1272),(1263,1273),(1264,1274),(1265,1275),(1266,1276),(1267,1277),(1268,1279),(1269,1280),(1270,1281),(1271,1283),(1274,1285),(1275,1286),(1276,1287),(1277,1288),(1278,1291),(1279,1292),(1280,1293),(1281,1294),(1284,1295),(1285,1296),(1286,1298),(1287,1299),(1288,1300),(1289,1302),(1290,1303),(1291,1304),(1292,1306),(1293,1307),(1294,1309),(1295,1310),(1296,1311),(1297,1312),(1298,1313),(1299,1314),(1300,1315),(1301,1316),(1302,1317),(1303,1318),(1304,1319),(1305,1321),(1306,1322),(1307,1323),(1308,1325),(1309,1326),(1310,1327),(1311,1328),(1312,1329),(1313,1330),(1314,1331),(1315,1332),(1316,1334),(1317,1336),(1318,1337),(1319,1339),(1320,1340),(1321,1341),(1322,1343),(1323,1344),(1325,1347),(1327,1348),(1328,1349),(1330,1350),(1331,1351),(1332,1352),(1333,1354),(1334,1355),(1335,1356),(1336,1357),(1337,1358),(1339,1359),(1340,1361),(1343,1362),(1346,1363),(1351,1364),(1353,1367),(1355,1368),(1356,1369),(1357,1370),(1358,1371),(1359,1372),(1361,1373),(1362,1374),(1363,1375),(1364,1376),(1365,1377),(1366,1378),(1368,1379),(1369,1380),(1370,1381),(1373,1382),(1375,1384),(1376,1385),(1377,1386),(1378,1387),(1379,1389),(1380,1390),(1381,1391),(1382,1392),(1383,1393),(1385,1395),(1386,1398),(1388,1400),(1389,1403),(1390,1404),(1392,1407),(1394,1408),(1395,1409),(1396,1410),(1397,1411),(1398,1412),(1400,1413),(1401,1414),(1402,1415),(1403,1416),(1404,1417),(1405,1418),(1407,1419),(1408,1420),(1409,1421),(1411,1423),(1412,1425),(1414,1427),(1415,1430),(1416,1431),(1418,1434),(1420,1435),(1421,1436),(1422,1437),(1423,1438),(1424,1439),(1426,1440),(1427,1441),(1428,1442),(1429,1443),(1430,1444),(1431,1445),(1433,1446),(1436,1447),(1437,1448),(1438,1449),(1439,1450),(1440,1451),(1442,1452),(1445,1453),(1447,1455),(1448,1458),(1449,1459),(1451,1462),(1453,1463),(1454,1464),(1455,1465),(1456,1466),(1457,1467),(1459,1468),(1460,1469),(1461,1470),(1462,1471),(1465,1472),(1468,1473),(1471,1474),(1475,1475),(1476,1476),(1477,1477),(1478,1478),(1479,1479),(1481,1480),(1483,1481),(1486,1482),(1488,1484),(1490,1485),(1492,1486),(1495,1487),(1496,1489),(1497,1491),(1498,1492),(1500,1495),(1502,1496),(1503,1497),(1504,1498),(1505,1499),(1506,1500),(1508,1501),(1509,1502),(1510,1503),(1511,1504),(1512,1505),(1513,1506),(1514,1507),(1515,1508),(1516,1509),(1517,1510),(1518,1511),(1519,1512),(1521,1514),(1522,1517),(1523,1518),(1525,1521),(1527,1522),(1528,1523),(1529,1524),(1530,1525),(1531,1526),(1533,1527),(1534,1528),(1535,1529),(1536,1530),(1537,1531),(1538,1532),(1539,1533),(1541,1535),(1542,1538),(1543,1539),(1545,1542),(1547,1543),(1548,1544),(1549,1545),(1550,1546),(1551,1547),(1553,1548),(1554,1549),(1555,1550),(1556,1551),(1557,1552),(1559,1554),(1560,1557),(1561,1558),(1563,1561),(1565,1562),(1566,1563),(1567,1564),(1568,1565),(1569,1566),(1571,1567),(1572,1568),(1573,1569),(1574,1570),(1575,1571),(1576,1572),(1577,1573),(1579,1575),(1580,1578),(1581,1579),(1583,1582),(1585,1583),(1586,1584),(1587,1585),(1588,1586),(1589,1587),(1591,1588),(1592,1589),(1593,1590),(1594,1591),(1595,1592),(1596,1593),(1598,1594),(1599,1595),(1600,1596),(1601,1597),(1603,1599),(1604,1602),(1605,1603),(1607,1606),(1609,1607),(1610,1608),(1611,1609),(1612,1610),(1613,1611),(1615,1612),(1616,1613),(1617,1614),(1618,1615),(1619,1616),(1620,1617),(1622,1618),(1623,1619),(1624,1620),(1625,1621),(1627,1623),(1628,1626),(1629,1627),(1631,1630),(1633,1631),(1634,1632),(1635,1633),(1637,1634),(1638,1635),(1639,1636),(1640,1637),(1641,1638),(1643,1639),(1644,1640),(1645,1641),(1646,1642),(1648,1643),(1649,1644),(1650,1645),(1651,1646),(1652,1648),(1653,1649),(1655,1650),(1656,1651),(1657,1652),(1658,1653),(1659,1654),(1660,1656),(1661,1657),(1663,1660),(1665,1661),(1666,1662),(1667,1663),(1668,1665),(1670,1668),(1672,1669),(1673,1670),(1674,1671),(1675,1672),(1676,1673),(1677,1674),(1678,1675),(1679,1676),(1680,1677),(1681,1678),(1682,1679),(1683,1680),(1684,1681),(1685,1682),(1686,1683),(1687,1684),(1688,1685),(1689,1688),(1690,1690),(1691,1691),(1692,1692),(1693,1693),(1694,1694),(1695,1695),(1697,1696),(1698,1697),(1699,1699),(1700,1700),(1701,1701),(1702,1702),(1703,1703),(1706,1704),(1707,1705),(1708,1706),(1710,1707),(1711,1708),(1712,1710),(1713,1711),(1714,1712),(1715,1713),(1716,1714),(1717,1715),(1719,1716),(1720,1717),(1721,1720),(1722,1721),(1723,1722),(1725,1723),(1726,1724),(1727,1726),(1728,1728),(1729,1729),(1730,1730),(1731,1731),(1732,1732),(1734,1733),(1735,1734),(1736,1735),(1738,1737),(1739,1738),(1742,1740),(1743,1742),(1744,1743),(1746,1747),(1748,1748),(1749,1749),(1750,1750),(1751,1751),(1752,1752),(1753,1753),(1754,1754),(1755,1755),(1756,1756),(1757,1757),(1760,1759),(1761,1760),(1764,1762),(1765,1763),(1766,1764),(1767,1765),(1769,1766),(1770,1768),(1771,1769),(1772,1770),(1775,1771),(1777,1773),(1778,1774),(1779,1776),(1780,1778),(1781,1779),(1782,1780),(1785,1781),(1787,1782),(1788,1783),(1789,1784),(1792,1785),(1793,1786),(1794,1787),(1797,1788),(1798,1789),(1799,1790),(1800,1793),(1801,1795),(1804,1796),(1805,1797),(1806,1799),(1807,1800),(1808,1801),(1809,1802),(1810,1803),(1811,1805),(1815,1806),(1819,1807),(1820,1808),(1821,1809),(1822,1810),(1823,1811),(1824,1812),(1825,1813),(1826,1814),(1827,1815),(1828,1816),(1829,1820),(1833,1821),(1834,1822),(1835,1823),(1836,1824),(1838,1829),(1839,1830),(1840,1831),(1841,1832),(1843,1833),(1844,1835),(1846,1838),(1847,1839),(1848,1840),(1849,1841),(1852,1842),(1853,1843),(1855,1846),(1857,1847),(1859,1848),(1860,1849),(1862,1850),(1864,1851),(1866,1852),(1868,1853),(1870,1854),(1872,1855),(1874,1856),(1876,1857),(1878,1858),(1880,1859),(1882,1860),(1884,1861),(1885,1862),(1886,1863),(1887,1864),(1888,1866),(1889,1867),(1890,1868),(1891,1869),(1892,1870),(1893,1871),(1894,1872),(1895,1873),(1896,1874),(1897,1875),(1898,1876),(1899,1877),(1900,1879),(1901,1880),(1902,1881),(1903,1882),(1904,1883),(1905,1884),(1906,1885),(1907,1886),(1908,1887),(1909,1888),(1910,1889),(1911,1890),(1912,1892),(1913,1893),(1914,1894),(1915,1895),(1916,1896),(1917,1897),(1918,1898),(1919,1899),(1920,1900),(1921,1901),(1922,1902),(1923,1903),(1924,1905),(1925,1906),(1926,1907),(1927,1908),(1928,1909),(1929,1910),(1930,1911),(1932,1914),(1933,1915),(1934,1916),(1938,1917),(1939,1918),(1942,1919),(1943,1920),(1944,1921),(1945,1922),(1946,1923),(1949,1924),(1950,1925),(1951,1926),(1952,1927),(1953,1928),(1955,1931),(1957,1932),(1958,1933),(1960,1934),(1961,1935),(1962,1936),(1963,1937),(1964,1938),(1965,1939),(1966,1940),(1967,1941),(1968,1942),(1969,1943),(1970,1944),(1971,1945),(1972,1946),(1973,1947),(1974,1948),(1975,1949),(1976,1950),(1977,1951),(1978,1952),(1979,1953),(1981,1957),(1983,1958),(1984,1959),(1985,1960),(1986,1961),(1987,1962),(1988,1963),(1989,1964),(1990,1965),(1991,1966),(1992,1967),(1993,1968),(1994,1969),(1995,1971),(1996,1972),(1997,1973),(1998,1974),(1999,1975),(2000,1976),(2001,1977),(2002,1978),(2003,1979),(2004,1980),(2005,1981),(2006,1983),(2007,1984),(2008,1985),(2009,1986),(2010,1987),(2011,1988),(2013,1989),(2014,1990),(2015,1991),(2016,1992),(2017,1993),(2018,1995),(2019,1996),(2020,1997),(2021,1998),(2022,1999),(2023,2000),(2024,2001),(2025,2002),(2026,2003),(2027,2004),(2030,2006),(2031,2009),(2032,2010),(2033,2011),(2034,2012),(2035,2013),(2036,2015),(2037,2016),(2039,2017),(2040,2018),(2041,2019),(2042,2020),(2043,2021),(2044,2022),(2045,2023),(2047,2025),(2048,2026),(2049,2027),(2050,2028),(2051,2029),(2052,2030),(2053,2031),(2055,2033),(2056,2034),(2057,2035),(2058,2036),(2059,2037),(2060,2038),(2061,2039),(2062,2040),(2065,2042),(2066,2043),(2069,2045),(2070,2046),(2071,2047),(2072,2048),(2074,2049),(2075,2051),(2079,2052),(2081,2053),(2082,2055),(2083,2056),(2084,2057),(2086,2058),(2087,2059),(2088,2060),(2089,2061),(2090,2062),(2091,2063),(2092,2064),(2093,2067),(2094,2069),(2095,2070),(2096,2072),(2098,2073),(2099,2074),(2100,2075),(2102,2079),(2103,2080),(2104,2081),(2105,2082),(2106,2083),(2107,2085),(2108,2086),(2109,2087),(2110,2088),(2111,2089),(2112,2090),(2113,2091),(2114,2092),(2115,2093),(2116,2094),(2117,2095),(2118,2097),(2119,2098),(2120,2099),(2122,2100),(2123,2103),(2124,2104),(2125,2105),(2126,2106),(2128,2107),(2129,2109),(2130,2110),(2131,2111),(2132,2112),(2133,2113),(2134,2115),(2135,2117),(2136,2118),(2137,2119),(2138,2120),(2139,2121),(2140,2123),(2141,2126),(2142,2127),(2143,2128),(2144,2129),(2145,2130),(2146,2131),(2148,2132),(2149,2134),(2150,2135),(2151,2136),(2152,2137),(2155,2138),(2156,2139),(2158,2140),(2159,2141),(2160,2143),(2161,2144),(2162,2146),(2163,2147),(2164,2148),(2165,2149),(2166,2150),(2168,2151),(2170,2152),(2171,2153),(2173,2154),(2174,2155),(2175,2156),(2176,2158),(2177,2159),(2178,2160),(2179,2161),(2180,2162),(2181,2163),(2182,2164),(2183,2165),(2184,2167),(2185,2168),(2186,2169),(2187,2170),(2188,2171),(2189,2172),(2191,2173),(2192,2174),(2193,2175),(2194,2177),(2195,2178),(2196,2180),(2197,2181),(2201,2182),(2204,2183),(2206,2184),(2208,2185),(2212,2186),(2214,2187),(2215,2188),(2216,2189),(2217,2190),(2221,2191),(2224,2192),(2226,2193),(2228,2194),(2229,2195),(2230,2196),(2231,2197),(2232,2198),(2233,2199),(2234,2200),(2235,2201),(2236,2203),(2237,2204),(2239,2205),(2240,2206),(2241,2207),(2242,2208),(2243,2209),(2244,2211),(2245,2215),(2247,2218),(2248,2219),(2250,2220),(2252,2221),(2254,2222),(2256,2223),(2258,2226),(2259,2227),(2261,2228),(2263,2229),(2265,2230),(2267,2231),(2269,2234),(2271,2235),(2272,2236),(2277,2237),(2278,2239),(2279,2240),(2280,2241),(2281,2242),(2282,2243),(2283,2244),(2284,2245),(2285,2246),(2286,2248),(2287,2249),(2290,2250),(2291,2251),(2292,2252),(2293,2253),(2295,2255),(2296,2256),(2297,2257),(2298,2258),(2300,2262),(2302,2263),(2303,2264),(2304,2265),(2305,2266),(2306,2267),(2307,2268),(2309,2271),(2311,2272),(2312,2273),(2315,2274),(2321,2277),(2322,2278),(2324,2279),(2326,2282),(2327,2283),(2329,2284),(2331,2287),(2332,2288),(2334,2289),(2336,2292),(2337,2293),(2338,2294),(2339,2295),(2341,2297),(2343,2301),(2344,2302),(2346,2305),(2348,2306),(2349,2307),(2350,2308),(2351,2309),(2352,2310),(2354,2312),(2355,2314),(2356,2316),(2357,2317),(2358,2318),(2359,2319),(2360,2320),(2361,2321),(2362,2322),(2363,2323),(2364,2324),(2365,2325),(2366,2326),(2367,2328),(2369,2330),(2370,2332),(2371,2334),(2372,2335),(2373,2336),(2374,2337),(2375,2338),(2377,2339),(2379,2340),(2380,2342),(2381,2343),(2382,2344),(2383,2345),(2384,2346),(2385,2347),(2386,2348),(2387,2349),(2388,2350),(2389,2352),(2390,2353),(2391,2355),(2392,2356),(2393,2357),(2394,2359),(2395,2360),(2396,2361),(2397,2363),(2398,2364),(2400,2365),(2401,2367),(2402,2368),(2403,2369),(2404,2370),(2406,2371),(2407,2373),(2409,2374),(2410,2376),(2411,2379),(2412,2382),(2413,2383),(2414,2384),(2415,2385),(2416,2386),(2417,2387),(2418,2388),(2419,2389),(2420,2390),(2422,2391),(2424,2393),(2425,2394),(2426,2395),(2427,2396),(2428,2398),(2429,2399),(2430,2400),(2431,2401),(2432,2402),(2433,2403),(2434,2406),(2435,2407),(2436,2408),(2437,2409),(2438,2410),(2439,2411),(2440,2413),(2441,2414),(2442,2415),(2443,2418),(2444,2419),(2445,2420),(2446,2421),(2447,2422),(2450,2423),(2452,2425),(2453,2426),(2454,2427),(2455,2428),(2456,2429),(2457,2431),(2458,2432),(2459,2433),(2460,2434),(2461,2435),(2462,2436),(2463,2437),(2464,2438),(2467,2439),(2468,2440),(2469,2442),(2470,2443),(2471,2444),(2472,2445),(2473,2446),(2474,2447),(2475,2448),(2478,2449),(2479,2450),(2481,2453),(2482,2454),(2483,2455),(2485,2456),(2486,2457),(2489,2458),(2490,2459),(2491,2462),(2492,2463),(2493,2464),(2494,2465),(2495,2466),(2496,2467),(2497,2468),(2500,2469),(2503,2470),(2504,2471),(2507,2472),(2508,2474),(2509,2475),(2510,2476),(2511,2477),(2512,2479),(2513,2480),(2514,2481),(2515,2482),(2516,2483),(2517,2484),(2519,2486),(2520,2487),(2523,2488),(2527,2489),(2530,2490),(2532,2492),(2534,2494),(2535,2496),(2536,2497),(2537,2501),(2538,2502),(2539,2503),(2540,2504),(2541,2505),(2542,2506),(2544,2508),(2545,2509),(2546,2511),(2548,2512),(2550,2513),(2551,2514),(2552,2515),(2553,2516),(2554,2517),(2555,2521),(2556,2522),(2557,2523),(2558,2524),(2559,2525),(2560,2526),(2561,2527),(2562,2528),(2563,2529),(2564,2530),(2566,2531),(2567,2533),(2568,2534),(2569,2535),(2571,2536),(2572,2538),(2573,2539),(2575,2541),(2576,2542),(2578,2543),(2579,2545),(2580,2547),(2582,2548),(2583,2549),(2584,2550),(2585,2551),(2587,2552),(2589,2553),(2590,2555),(2591,2556),(2592,2557),(2593,2558),(2594,2559),(2595,2560),(2596,2561),(2597,2562),(2598,2564),(2599,2565),(2601,2566),(2602,2568),(2603,2569),(2604,2570),(2605,2571),(2607,2572),(2608,2574),(2610,2575),(2611,2577),(2612,2579),(2613,2580),(2614,2581),(2615,2583),(2616,2584),(2617,2585),(2618,2586),(2619,2587),(2620,2588),(2621,2589),(2623,2590),(2624,2591),(2625,2592),(2626,2594),(2627,2595),(2628,2596),(2629,2597),(2630,2598),(2631,2599),(2632,2600),(2633,2601),(2634,2602),(2635,2603),(2636,2604),(2638,2605),(2641,2607),(2642,2609),(2643,2611),(2644,2612),(2645,2613),(2646,2614),(2647,2615),(2648,2616),(2649,2617),(2650,2618),(2651,2619),(2652,2620),(2653,2621),(2654,2622),(2655,2623),(2657,2624),(2658,2625),(2659,2627),(2660,2629),(2661,2631),(2662,2632),(2663,2636),(2664,2637),(2665,2638),(2666,2639),(2667,2640),(2668,2641),(2670,2642),(2673,2643),(2674,2644),(2675,2645),(2676,2647),(2677,2648),(2678,2649),(2679,2650),(2680,2651),(2681,2652),(2682,2653),(2683,2654),(2684,2655),(2685,2656),(2688,2657),(2691,2659),(2693,2660),(2694,2661),(2695,2662),(2696,2665),(2699,2666),(2700,2667),(2701,2668),(2702,2671),(2703,2672),(2704,2673),(2705,2674),(2706,2675),(2707,2676),(2708,2677),(2709,2678),(2710,2680),(2711,2681),(2712,2682),(2713,2683),(2714,2684),(2715,2685),(2716,2686),(2717,2687),(2718,2688),(2719,2689),(2720,2690),(2721,2693),(2722,2694),(2723,2695),(2724,2699),(2725,2700),(2727,2701),(2731,2702),(2735,2703),(2739,2704),(2743,2705),(2747,2706),(2751,2707),(2752,2708),(2754,2709),(2758,2710),(2762,2711),(2766,2712),(2770,2713),(2774,2714),(2778,2715),(2782,2716),(2786,2717),(2790,2718),(2794,2719),(2798,2720),(2802,2721),(2806,2722),(2810,2724),(2811,2725),(2812,2726),(2814,2730),(2815,2731),(2816,2732),(2817,2733),(2818,2734),(2819,2735),(2820,2736),(2821,2737),(2822,2738),(2823,2740),(2825,2746),(2826,2747),(2827,2748),(2828,2749),(2830,2750),(2831,2752),(2833,2755),(2835,2756),(2836,2757),(2837,2758),(2838,2759),(2839,2760),(2840,2761),(2841,2762),(2842,2764),(2843,2765),(2844,2766),(2845,2767),(2846,2768),(2847,2769),(2849,2772),(2851,2773),(2852,2774),(2853,2775),(2854,2776),(2855,2777),(2856,2779),(2857,2780),(2858,2781),(2859,2782),(2860,2783),(2862,2786),(2863,2787),(2865,2788),(2867,2791),(2868,2792),(2869,2793),(2870,2794),(2871,2795),(2872,2796),(2873,2798),(2875,2801),(2876,2802),(2878,2803),(2880,2804),(2882,2807),(2883,2808),(2884,2809),(2886,2811),(2887,2812),(2888,2813),(2890,2817),(2891,2818),(2892,2819),(2897,2820),(2899,2822),(2904,2823),(2905,2824),(2906,2825),(2908,2829),(2910,2830),(2911,2831),(2912,2832),(2913,2834),(2915,2837),(2916,2838),(2918,2839),(2920,2840),(2922,2841),(2924,2842),(2926,2845),(2927,2846),(2929,2847),(2931,2848),(2933,2851),(2934,2852),(2936,2855),(2937,2856),(2939,2859),(2940,2860),(2942,2861),(2944,2862),(2946,2865),(2947,2866),(2949,2867),(2951,2868),(2953,2869),(2955,2870),(2957,2871),(2959,2872),(2961,2875),(2962,2876),(2964,2877),(2966,2878),(2967,2879),(2969,2880),(2971,2881),(2973,2882),(2975,2883),(2977,2886),(2978,2887),(2980,2890),(2981,2891),(2983,2894),(2984,2895),(2986,2898),(2987,2899),(2989,2902),(2990,2903),(2992,2906),(2993,2907),(2994,2908),(2995,2909),(2996,2910),(2997,2912),(2999,2915),(3000,2916),(3002,2917),(3003,2918),(3005,2919),(3007,2920),(3009,2921),(3011,2922),(3013,2923),(3015,2924),(3017,2925),(3018,2926),(3019,2927),(3020,2928),(3022,2929),(3024,2930),(3026,2931),(3027,2933),(3029,2936),(3030,2937),(3031,2938),(3032,2939),(3033,2941),(3034,2942),(3035,2943),(3037,2946),(3038,2947),(3039,2948),(3040,2949),(3041,2951),(3046,2952),(3047,2953),(3048,2954),(3050,2957),(3051,2958),(3052,2959),(3056,2960),(3057,2961),(3059,2964),(3060,2965),(3061,2966),(3065,2967),(3066,2968),(3068,2969),(3069,2970),(3071,2973),(3073,2974),(3074,2975),(3075,2976),(3077,2977),(3078,2979),(3079,2980),(3080,2981),(3081,2983),(3082,2984),(3083,2985),(3085,2988),(3087,2989),(3088,2990),(3089,2991),(3092,2992),(3093,2993),(3094,2994),(3096,2995),(3098,2998),(3099,2999),(3100,3000),(3101,3001),(3102,3003),(3103,3004),(3104,3005),(3108,3007),(3113,3011),(3114,3012),(3116,3015),(3117,3016),(3119,3020),(3120,3021),(3122,3022),(3124,3023),(3126,3027),(3127,3028),(3129,3029),(3131,3030),(3132,3031),(3133,3032),(3135,3033),(3136,3034),(3137,3035),(3138,3036),(3139,3037),(3140,3038),(3141,3039),(3143,3040),(3145,3041),(3146,3043),(3147,3044),(3148,3045),(3149,3046),(3150,3047),(3151,3048),(3152,3049),(3154,3050),(3156,3052),(3158,3055),(3159,3056),(3161,3057),(3163,3058),(3164,3059),(3165,3060),(3166,3061),(3167,3062),(3168,3063),(3170,3064),(3171,3066),(3173,3067),(3175,3068),(3177,3072),(3178,3073),(3180,3076),(3181,3077),(3183,3078),(3185,3081),(3186,3082),(3188,3083),(3189,3084),(3191,3085),(3193,3088),(3194,3089),(3195,3090),(3196,3091),(3198,3092),(3200,3093),(3201,3095),(3203,3096),(3205,3099),(3206,3100),(3208,3101),(3209,3102),(3210,3103),(3212,3104),(3214,3105),(3215,3107),(3217,3108),(3218,3109),(3220,3112),(3221,3113),(3223,3114),(3225,3115),(3227,3118),(3228,3119),(3230,3120),(3232,3121),(3234,3124),(3235,3125),(3237,3126),(3239,3127),(3241,3130),(3242,3131),(3244,3132),(3246,3135),(3247,3136),(3248,3137),(3250,3138),(3252,3139),(3254,3142),(3256,3143),(3257,3144),(3258,3145),(3259,3146),(3261,3148),(3262,3149),(3263,3150),(3265,3154),(3266,3155),(3267,3156),(3268,3157),(3269,3158),(3270,3159),(3271,3160),(3272,3161),(3273,3163),(3275,3167),(3276,3168),(3277,3169),(3278,3170),(3279,3171),(3280,3172),(3281,3173),(3282,3174),(3283,3176),(3285,3180),(3286,3181),(3291,3182),(3294,3183),(3296,3184),(3297,3185),(3298,3186),(3300,3188),(3301,3189),(3302,3190),(3304,3194),(3305,3195),(3308,3196),(3311,3197),(3312,3198),(3313,3199),(3314,3200),(3316,3202),(3317,3203),(3318,3204),(3320,3208),(3321,3209),(3326,3210),(3329,3211),(3331,3212),(3332,3213),(3333,3214),(3335,3216),(3336,3217),(3337,3218),(3339,3222),(3340,3223),(3343,3224),(3346,3225),(3347,3226),(3348,3227),(3349,3228),(3351,3230),(3352,3231),(3353,3232),(3355,3237),(3357,3238),(3358,3239),(3359,3240),(3360,3241),(3364,3242),(3365,3243),(3366,3244),(3372,3245),(3374,3247),(3375,3248),(3376,3249),(3377,3250),(3379,3253),(3380,3254),(3384,3255),(3385,3256),(3386,3257),(3389,3258),(3390,3259),(3391,3260),(3396,3261),(3400,3262),(3402,3264),(3403,3265),(3404,3266),(3405,3267),(3406,3268),(3407,3269),(3408,3270),(3409,3271),(3410,3272),(3412,3277),(3413,3278),(3414,3279),(3415,3280),(3416,3281),(3419,3282),(3420,3283),(3426,3285),(3431,3286),(3432,3287),(3435,3290),(3436,3291),(3439,3292),(3440,3293),(3443,3294),(3444,3295),(3452,3297),(3453,3298),(3458,3299),(3459,3300),(3461,3301),(3463,3302),(3466,3308),(3468,3309),(3469,3310),(3470,3311),(3471,3313),(3472,3314),(3473,3315),(3474,3316),(3476,3319),(3478,3320),(3480,3321),(3481,3322),(3482,3323),(3483,3324),(3485,3325),(3487,3326),(3489,3330),(3491,3331),(3492,3332),(3493,3333),(3494,3335),(3495,3336),(3498,3337),(3501,3338),(3502,3339),(3504,3340),(3505,3341),(3508,3342),(3509,3343),(3511,3344),(3514,3345),(3515,3346),(3516,3348),(3517,3349),(3519,3350),(3522,3351),(3523,3352),(3524,3354),(3525,3355),(3526,3356),(3529,3357),(3530,3358),(3532,3359),(3535,3360),(3536,3361),(3537,3363),(3538,3364),(3543,3365),(3546,3366),(3547,3367),(3548,3368),(3553,3370),(3554,3372),(3555,3373),(3556,3374),(3557,3376),(3558,3377),(3560,3378),(3561,3379),(3562,3380),(3563,3381),(3564,3382),(3565,3384),(3566,3385),(3567,3386),(3568,3387),(3573,3388),(3574,3390),(3575,3391),(3576,3392),(3577,3393),(3578,3394),(3579,3396),(3580,3397),(3582,3400),(3583,3401),(3584,3402),(3587,3403),(3588,3404),(3589,3406),(3590,3407),(3591,3408),(3592,3409),(3593,3411),(3594,3412),(3596,3413),(3597,3414),(3598,3415),(3599,3417),(3600,3418),(3601,3419),(3606,3420),(3607,3422),(3608,3423),(3610,3425),(3612,3430),(3614,3431),(3615,3432),(3616,3433),(3617,3434),(3618,3435),(3619,3436),(3620,3437),(3621,3438),(3622,3440),(3623,3441),(3624,3442),(3625,3443),(3628,3444),(3629,3445),(3634,3446),(3639,3447),(3642,3448),(3644,3449),(3646,3450),(3647,3451),(3650,3452),(3653,3453),(3655,3454),(3660,3455),(3661,3456),(3662,3458),(3663,3459),(3665,3460),(3666,3461),(3667,3462),(3668,3463),(3672,3464),(3674,3465),(3675,3466),(3680,3467),(3685,3468),(3688,3469),(3690,3470),(3691,3471),(3692,3472),(3693,3473),(3696,3474),(3698,3475),(3701,3476),(3706,3477),(3707,3478),(3708,3480),(3709,3481),(3710,3482),(3711,3483),(3712,3484),(3715,3485),(3716,3486),(3718,3487),(3723,3488),(3728,3489),(3731,3490),(3736,3491),(3740,3492),(3741,3493),(3744,3494),(3745,3495),(3747,3496),(3752,3497),(3757,3498),(3760,3499),(3765,3500),(3769,3501),(3770,3502),(3773,3503),(3774,3504),(3776,3505),(3781,3506),(3786,3507),(3789,3508),(3794,3509),(3797,3510),(3802,3512),(3805,3513),(3806,3514),(3811,3515),(3816,3516),(3819,3517),(3824,3518),(3825,3520),(3826,3521),(3827,3522),(3829,3523),(3830,3524),(3831,3525),(3832,3526),(3833,3527),(3834,3528),(3836,3529),(3837,3530),(3838,3531),(3840,3536),(3842,3537),(3843,3538),(3844,3539),(3845,3540),(3846,3541),(3847,3542),(3848,3543),(3849,3544),(3850,3545),(3851,3546),(3852,3547),(3853,3548),(3854,3550),(3855,3551),(3856,3552),(3857,3553),(3858,3554),(3861,3555),(3862,3557),(3863,3558),(3869,3559),(3870,3561),(3871,3562),(3872,3563),(3873,3564),(3874,3565),(3877,3566),(3878,3567),(3879,3568),(3880,3569),(3881,3570),(3882,3571),(3888,3573),(3897,3574),(3899,3575),(3900,3576),(3903,3577),(3906,3578),(3908,3579),(3913,3580),(3914,3581),(3915,3584),(3916,3585),(3918,3586),(3919,3587),(3920,3588),(3921,3589),(3922,3591),(3923,3592),(3925,3593),(3927,3594),(3928,3595),(3929,3596),(3930,3597),(3942,3598),(3954,3599),(3966,3600),(3967,3601),(3968,3602),(3976,3604),(3984,3607),(3985,3608),(3986,3609),(3987,3610),(3988,3611),(3994,3613),(4003,3614),(4005,3615),(4006,3616),(4009,3617),(4011,3618),(4014,3619),(4019,3620),(4020,3621),(4021,3624),(4022,3625),(4023,3626),(4024,3627),(4025,3628),(4029,3629),(4030,3630),(4033,3631),(4037,3632),(4040,3634),(4044,3636),(4045,3637),(4046,3638),(4050,3639),(4051,3640),(4054,3641),(4058,3642),(4061,3644),(4065,3646),(4066,3647),(4067,3648),(4071,3649),(4072,3650),(4075,3651),(4079,3652),(4082,3654),(4086,3656),(4087,3657),(4093,3658),(4099,3659),(4105,3660),(4106,3661),(4107,3662),(4113,3663),(4114,3664),(4115,3665),(4116,3666),(4125,3667),(4126,3668),(4127,3669),(4131,3670),(4132,3671),(4136,3672),(4140,3673),(4143,3675),(4147,3677),(4148,3678),(4149,3679),(4158,3680),(4159,3681),(4160,3682),(4164,3683),(4165,3684),(4169,3685),(4173,3686),(4176,3688),(4180,3690),(4181,3691),(4185,3692),(4186,3693),(4191,3695),(4195,3697),(4196,3699),(4197,3700),(4198,3701),(4200,3702),(4201,3703),(4203,3706),(4204,3707),(4205,3708),(4206,3709),(4207,3710),(4208,3713),(4209,3714),(4210,3715),(4216,3717),(4225,3718),(4226,3719),(4227,3721),(4228,3722),(4229,3723),(4231,3724),(4232,3725),(4233,3726),(4234,3727),(4235,3728),(4236,3729),(4238,3730),(4239,3731),(4240,3732),(4242,3735),(4244,3736),(4245,3737),(4246,3738),(4247,3739),(4248,3740),(4249,3741),(4250,3742),(4251,3743),(4252,3744),(4253,3745),(4254,3746),(4255,3747),(4256,3748),(4257,3749),(4258,3750),(4259,3751),(4260,3752),(4261,3753),(4262,3754),(4263,3755),(4264,3756),(4265,3758),(4268,3759),(4270,3760),(4272,3761),(4274,3762),(4277,3763),(4280,3764),(4283,3765),(4288,3766),(4292,3767),(4295,3768),(4296,3769),(4297,3770),(4298,3771),(4299,3772),(4300,3773),(4301,3774),(4302,3775),(4303,3777),(4304,3779),(4306,3780),(4307,3781),(4308,3782),(4309,3783),(4310,3785),(4311,3786),(4312,3787),(4313,3788),(4314,3789),(4315,3790),(4316,3791),(4317,3792),(4318,3793),(4319,3794),(4320,3795),(4321,3796),(4322,3797),(4323,3798),(4324,3799),(4325,3800),(4326,3802),(4327,3804),(4329,3805),(4331,3806),(4333,3807),(4335,3808),(4337,3809),(4339,3812),(4340,3813),(4345,3816),(4346,3817),(4351,3818),(4356,3819),(4357,3820),(4358,3821),(4362,3822),(4366,3823),(4372,3824),(4376,3827),(4377,3828),(4380,3829),(4383,3830),(4384,3831),(4385,3832),(4387,3833),(4389,3834),(4392,3835),(4394,3839),(4395,3840),(4396,3841),(4397,3842),(4399,3843),(4400,3845),(4402,3848),(4403,3849),(4404,3850),(4405,3851),(4407,3852),(4408,3854),(4410,3857),(4411,3858),(4412,3859),(4413,3860),(4415,3861),(4416,3863),(4418,3866),(4420,3867),(4422,3868),(4423,3869),(4424,3870),(4425,3872),(4427,3875),(4431,3876),(4432,3877),(4433,3878),(4434,3879),(4435,3880),(4436,3881),(4437,3882),(4438,3883),(4441,3884),(4444,3885),(4445,3886),(4446,3887),(4447,3888),(4448,3889),(4449,3890),(4450,3892),(4451,3893),(4455,3896),(4459,3897),(4460,3898),(4461,3899),(4462,3900),(4463,3901),(4464,3902),(4465,3903),(4466,3904),(4469,3905),(4472,3906),(4473,3907),(4474,3908),(4475,3909),(4476,3910),(4477,3911),(4478,3913),(4479,3914),(4483,3917),(4485,3918),(4486,3919),(4487,3920),(4488,3922),(4490,3925),(4491,3926),(4492,3927),(4496,3930),(4499,3931),(4502,3932),(4505,3933),(4507,3934),(4510,3935),(4516,3938),(4517,3939),(4518,3940),(4522,3943),(4523,3944),(4524,3945),(4528,3948),(4529,3949),(4532,3950),(4535,3951),(4536,3952),(4537,3953),(4539,3954),(4541,3955),(4544,3956),(4546,3959),(4548,3960),(4549,3961),(4550,3962),(4551,3963),(4553,3964),(4555,3965),(4557,3966),(4559,3967),(4561,3969),(4562,3970),(4563,3971),(4564,3972),(4565,3973),(4566,3974),(4567,3975),(4568,3976),(4569,3977),(4570,3978),(4571,3979),(4572,3980),(4573,3981),(4574,3982),(4575,3983),(4576,3985),(4577,3986),(4578,3987),(4579,3988),(4580,3989),(4581,3990),(4582,3991),(4583,3992),(4584,3993),(4585,3994),(4586,3995),(4587,3996),(4588,3997),(4590,3999),(4591,4000),(4592,4001),(4593,4003),(4594,4004),(4597,4007),(4598,4008),(4600,4011),(4601,4012),(4602,4013),(4603,4014),(4605,4015),(4606,4017),(4608,4020),(4609,4021),(4610,4022),(4611,4023),(4613,4024),(4614,4026),(4616,4029),(4618,4030),(4619,4031),(4620,4032),(4621,4033),(4622,4034),(4623,4035),(4624,4036),(4626,4037),(4627,4039),(4628,4040),(4629,4041),(4631,4042),(4633,4043),(4634,4045),(4635,4046),(4636,4047),(4637,4048),(4638,4049),(4641,4050),(4642,4052),(4644,4053),(4645,4054),(4646,4056),(4647,4057),(4648,4058),(4649,4059),(4650,4060),(4651,4061),(4653,4062),(4654,4063),(4655,4064),(4656,4065),(4657,4066),(4658,4067),(4659,4068),(4660,4069),(4661,4070),(4662,4071),(4663,4073),(4664,4074),(4665,4075),(4667,4076),(4668,4077),(4669,4078),(4670,4079),(4671,4080),(4672,4081),(4673,4082),(4674,4084),(4676,4087),(4677,4089),(4678,4090),(4679,4091),(4680,4094),(4684,4095),(4685,4096),(4686,4097),(4687,4099),(4689,4100),(4691,4104),(4692,4105),(4693,4106),(4694,4107),(4696,4109),(4697,4110),(4699,4111),(4701,4114),(4702,4115),(4703,4116),(4704,4117),(4705,4118),(4707,4120),(4708,4121),(4710,4122),(4711,4123),(4713,4124),(4715,4127),(4716,4128),(4717,4129),(4719,4130),(4720,4131),(4722,4132),(4724,4135),(4726,4136),(4727,4137),(4728,4138),(4729,4139),(4730,4140),(4731,4141),(4732,4142),(4733,4143),(4734,4144),(4735,4145),(4736,4146),(4737,4147),(4738,4149),(4739,4150),(4740,4151),(4741,4152),(4742,4153),(4743,4154),(4744,4156),(4745,4157),(4746,4158),(4747,4159),(4748,4160),(4749,4161),(4750,4162),(4752,4165),(4753,4166),(4754,4167),(4755,4168),(4756,4170),(4757,4171),(4759,4172),(4760,4173),(4761,4174),(4763,4176),(4764,4178),(4766,4181),(4768,4182),(4769,4183),(4770,4184),(4771,4185),(4772,4186),(4775,4187),(4776,4188),(4777,4189),(4778,4190),(4779,4191),(4780,4192),(4781,4193),(4782,4194),(4783,4195),(4784,4196),(4785,4197),(4786,4198),(4787,4199),(4788,4200),(4789,4201),(4790,4202),(4791,4203),(4792,4204),(4793,4205),(4794,4207),(4795,4208),(4796,4209),(4797,4210),(4798,4211),(4799,4213),(4800,4214),(4802,4215),(4803,4216),(4804,4217),(4805,4219),(4806,4220),(4808,4221),(4809,4222),(4810,4223),(4811,4225),(4812,4226),(4814,4227),(4815,4228),(4816,4229),(4817,4231),(4818,4232),(4819,4233),(4820,4234),(4821,4236),(4822,4237),(4823,4238),(4824,4240),(4825,4241),(4826,4242),(4827,4244),(4828,4245),(4830,4246),(4833,4247),(4834,4248),(4835,4249),(4836,4250),(4838,4251),(4839,4252),(4841,4253),(4843,4254),(4844,4257),(4845,4259),(4846,4260),(4847,4261),(4848,4262),(4849,4263),(4850,4264),(4851,4265),(4852,4266),(4853,4267),(4854,4269),(4855,4270),(4856,4273),(4857,4274),(4858,4275),(4859,4277),(4860,4278),(4861,4279),(4862,4281),(4863,4282),(4864,4283),(4865,4284),(4866,4285),(4867,4286),(4868,4287),(4869,4288),(4870,4290),(4871,4291),(4872,4292),(4873,4293),(4874,4294),(4875,4296),(4877,4299),(4878,4300),(4879,4301),(4880,4302),(4881,4303),(4882,4304),(4885,4305),(4886,4307),(4887,4308),(4888,4309),(4889,4310),(4890,4311),(4892,4313),(4894,4317),(4895,4318),(4896,4319),(4897,4321),(4898,4322),(4899,4324),(4901,4327),(4902,4328),(4903,4329),(4904,4330),(4906,4331),(4907,4333),(4909,4337),(4910,4338),(4911,4339),(4914,4340),(4916,4341),(4917,4342),(4918,4343),(4920,4344),(4922,4346),(4924,4347),(4926,4351),(4927,4352),(4929,4353),(4930,4354),(4931,4355),(4932,4358),(4934,4361),(4935,4362),(4936,4363),(4937,4364),(4939,4365),(4940,4367),(4942,4373),(4944,4374),(4945,4375),(4946,4376),(4947,4377),(4948,4378),(4949,4379),(4950,4380),(4951,4381),(4952,4382),(4953,4383),(4954,4384),(4955,4385),(4956,4386),(4957,4387),(4958,4388),(4959,4390),(4960,4391),(4961,4392),(4962,4393),(4963,4394),(4964,4395),(4965,4396),(4966,4397),(4967,4398),(4968,4399),(4969,4400),(4970,4401),(4971,4402),(4972,4403),(4973,4404),(4974,4405),(4975,4406),(4976,4408),(4977,4409),(4978,4410),(4979,4411),(4980,4412),(4981,4414),(4982,4415),(4983,4416),(4984,4417),(4985,4418),(4986,4420),(4987,4421),(4988,4422),(4989,4423),(4990,4424),(4991,4425),(4992,4426),(4993,4427),(4994,4428),(4995,4429),(4997,4430),(4999,4432),(5000,4433),(5002,4435),(5003,4436),(5004,4437),(5005,4438),(5007,4439),(5008,4440),(5010,4441),(5012,4442),(5013,4445),(5014,4447),(5015,4448),(5016,4449),(5017,4450),(5018,4451),(5019,4452),(5021,4453),(5022,4455),(5023,4456),(5024,4457),(5025,4458),(5030,4460),(5031,4463),(5032,4464),(5033,4465),(5034,4466),(5036,4467),(5037,4468),(5038,4469),(5039,4470),(5040,4471),(5041,4472),(5042,4473),(5043,4474),(5044,4475),(5045,4476),(5046,4477),(5047,4478),(5048,4479),(5049,4481),(5050,4482),(5051,4483),(5053,4484),(5055,4485),(5061,4486),(5062,4487),(5065,4489),(5068,4492),(5070,4494),(5072,4495),(5073,4496),(5075,4497),(5077,4498),(5079,4499),(5082,4500),(5085,4501),(5087,4505),(5088,4506),(5089,4507),(5090,4508),(5091,4509),(5092,4510),(5093,4511),(5094,4512),(5095,4513),(5096,4514),(5097,4515),(5098,4516),(5099,4517),(5100,4518),(5101,4520),(5102,4521),(5103,4522),(5105,4523),(5107,4524),(5113,4525),(5114,4526),(5116,4528),(5117,4530),(5118,4531),(5121,4532),(5122,4533),(5123,4534),(5124,4535),(5125,4537),(5126,4538),(5127,4539),(5128,4540),(5129,4542),(5130,4543),(5131,4544),(5132,4545),(5133,4546),(5134,4547),(5135,4548),(5136,4549),(5137,4550),(5138,4551),(5142,4552),(5143,4553),(5144,4554),(5146,4556),(5148,4557),(5150,4561),(5151,4562),(5152,4563),(5153,4565),(5154,4566),(5155,4569),(5156,4570),(5157,4571),(5158,4572),(5159,4573),(5160,4574),(5161,4576),(5162,4578),(5163,4579),(5164,4580),(5165,4581),(5166,4583),(5167,4585),(5168,4587),(5169,4588),(5172,4589),(5176,4590),(5183,4593),(5184,4594),(5185,4595),(5186,4596),(5187,4597),(5189,4598),(5190,4600),(5192,4603),(5194,4604),(5195,4605),(5196,4606),(5197,4607),(5198,4608),(5199,4609),(5200,4610),(5201,4611),(5202,4612),(5203,4613),(5204,4614),(5205,4615),(5206,4616),(5208,4618),(5209,4619),(5210,4620),(5211,4621),(5212,4623),(5213,4624),(5214,4626),(5215,4628),(5216,4629),(5217,4630),(5218,4631),(5219,4632),(5220,4633),(5221,4634),(5222,4635),(5223,4636),(5224,4637),(5225,4638),(5226,4639),(5227,4640),(5228,4641),(5229,4642),(5230,4643),(5231,4644),(5232,4645),(5233,4646),(5234,4647),(5235,4648),(5236,4649),(5237,4650),(5238,4651),(5239,4652),(5240,4653),(5241,4654),(5242,4655),(5243,4656),(5244,4657),(5249,4660),(5250,4661),(5253,4662),(5254,4663),(5255,4664),(5256,4665),(5257,4666),(5258,4667),(5259,4668),(5260,4669),(5261,4670),(5262,4671),(5263,4672),(5264,4673),(5265,4674),(5266,4675),(5267,4676),(5268,4677),(5269,4678),(5270,4679),(5271,4680),(5272,4681),(5273,4682),(5275,4685),(5276,4686),(5278,4687),(5280,4688),(5282,4689),(5284,4690),(5286,4691),(5288,4692),(5290,4693),(5291,4694),(5293,4695),(5295,4698),(5296,4699),(5297,4700),(5299,4701),(5301,4704),(5302,4705),(5303,4706),(5304,4707),(5305,4708),(5307,4710),(5308,4711),(5310,4712),(5311,4713),(5313,4714),(5315,4717),(5316,4718),(5317,4719),(5318,4720),(5319,4721),(5321,4723),(5322,4724),(5324,4725),(5326,4728),(5327,4729),(5328,4730),(5329,4731),(5330,4732),(5332,4734),(5333,4735),(5335,4736),(5337,4739),(5338,4740),(5339,4741),(5340,4742),(5341,4743),(5343,4745),(5344,4746),(5346,4747),(5348,4750),(5349,4751),(5350,4752),(5351,4753),(5353,4754),(5355,4755),(5357,4756),(5358,4758),(5359,4759),(5361,4760),(5363,4761),(5365,4762),(5366,4764),(5367,4765),(5369,4766),(5371,4767),(5372,4769),(5373,4770),(5375,4771),(5377,4772),(5379,4773),(5381,4774),(5382,4776),(5383,4777),(5385,4778),(5386,4780),(5387,4781),(5389,4782),(5391,4783),(5392,4785),(5393,4786),(5395,4787),(5396,4789),(5397,4790),(5399,4791),(5401,4792),(5403,4793),(5404,4795),(5405,4796),(5407,4797),(5409,4798),(5410,4800),(5412,4803),(5413,4804),(5415,4805),(5417,4806),(5419,4807),(5421,4808),(5423,4809),(5425,4810),(5427,4811),(5429,4812),(5431,4813),(5433,4814),(5435,4815),(5437,4816),(5439,4817),(5441,4818),(5443,4819),(5445,4820),(5447,4821),(5449,4822),(5451,4829),(5453,4830),(5454,4831),(5455,4832),(5456,4833),(5457,4834),(5458,4835),(5459,4836),(5460,4837),(5462,4839),(5463,4841),(5464,4842),(5465,4843),(5468,4844),(5469,4845),(5470,4846),(5471,4847),(5472,4848),(5474,4849),(5477,4850),(5479,4851),(5480,4852),(5481,4854),(5482,4855),(5483,4856),(5486,4857),(5487,4858),(5488,4859),(5489,4860),(5491,4861),(5492,4862),(5493,4863),(5494,4864),(5495,4865),(5496,4866),(5497,4867),(5500,4868),(5504,4869),(5505,4870),(5506,4871),(5507,4872),(5508,4873),(5509,4874),(5510,4875),(5512,4876),(5513,4877),(5514,4878),(5517,4879),(5519,4880),(5521,4881),(5522,4882),(5525,4883),(5527,4884),(5529,4886),(5530,4887),(5531,4888),(5532,4889),(5533,4890),(5534,4891),(5535,4892),(5536,4893),(5537,4894),(5538,4895),(5539,4896),(5540,4897),(5547,4898),(5548,4900),(5549,4901),(5550,4902),(5551,4903),(5552,4905),(5553,4906),(5554,4907),(5555,4908),(5556,4909),(5557,4910),(5558,4911),(5559,4912),(5560,4913),(5563,4914),(5564,4915),(5565,4916),(5570,4917),(5575,4919),(5576,4920),(5579,4921),(5580,4922),(5581,4923),(5586,4924),(5589,4925),(5590,4928),(5591,4929),(5593,4930),(5594,4931),(5595,4932),(5596,4933),(5597,4934),(5598,4935),(5599,4936),(5601,4937),(5604,4938),(5605,4939),(5606,4941),(5607,4942),(5608,4943),(5609,4944),(5610,4945),(5611,4946),(5612,4947),(5613,4948),(5614,4949),(5615,4950),(5618,4951),(5619,4952),(5620,4953),(5621,4954),(5622,4955),(5623,4956),(5624,4957),(5625,4958),(5626,4959),(5627,4960),(5628,4961),(5629,4962),(5630,4963),(5631,4964),(5632,4965),(5633,4966),(5634,4967),(5635,4968),(5640,4969),(5643,4970),(5644,4971),(5645,4973),(5646,4974),(5648,4975),(5649,4976),(5652,4977),(5655,4978),(5656,4979),(5657,4980),(5658,4981),(5659,4982),(5660,4984),(5661,4985),(5662,4986),(5663,4987),(5664,4988),(5665,4989),(5666,4990),(5667,4991),(5668,4992),(5669,4993),(5670,4994),(5671,4995),(5672,4996),(5673,4997),(5674,5000),(5675,5001),(5676,5003),(5677,5004),(5678,5005),(5680,5006),(5681,5007),(5683,5008),(5686,5009),(5688,5010),(5689,5011),(5690,5012),(5691,5013),(5692,5014),(5693,5015),(5694,5016),(5695,5017),(5696,5018),(5697,5019),(5698,5020),(5700,5021),(5701,5022),(5702,5023),(5705,5024),(5707,5025),(5709,5026),(5710,5027),(5713,5028),(5715,5029),(5717,5031),(5718,5032),(5719,5033),(5720,5034),(5721,5035),(5722,5036),(5723,5037),(5724,5038),(5725,5039),(5726,5040),(5727,5041),(5728,5042),(5737,5043),(5738,5045),(5739,5046),(5740,5047),(5741,5048),(5742,5050),(5743,5051),(5744,5052),(5745,5053),(5746,5054),(5747,5055),(5748,5056),(5749,5057),(5750,5058),(5755,5059),(5756,5060),(5757,5061),(5762,5062),(5767,5064),(5768,5065),(5771,5066),(5772,5067),(5773,5068),(5778,5069),(5781,5070),(5782,5073),(5783,5074),(5785,5075),(5786,5076),(5788,5077),(5791,5078),(5793,5079),(5794,5080),(5795,5081),(5796,5082),(5797,5083),(5798,5085),(5799,5086),(5800,5087),(5801,5090),(5802,5091),(5803,5092),(5805,5093),(5807,5094),(5809,5095),(5811,5096),(5812,5097),(5813,5098),(5814,5099),(5815,5100),(5816,5101),(5819,5102),(5820,5103),(5821,5104),(5824,5106),(5827,5107),(5830,5110),(5831,5111),(5832,5112),(5834,5113),(5837,5114),(5838,5115),(5839,5116),(5840,5117),(5841,5118),(5842,5119),(5845,5121),(5846,5122),(5849,5123),(5852,5124),(5853,5125),(5854,5127),(5857,5128),(5859,5129),(5861,5130),(5863,5131),(5864,5132),(5865,5133),(5866,5134),(5867,5138),(5868,5139),(5869,5140),(5870,5141),(5871,5142),(5872,5143),(5873,5144),(5874,5145),(5875,5146),(5876,5147),(5877,5148),(5878,5149),(5879,5150),(5880,5151),(5881,5152),(5882,5153),(5883,5154),(5884,5155),(5885,5157),(5886,5158),(5887,5159),(5888,5160),(5889,5161),(5890,5162),(5891,5163),(5892,5164),(5893,5165),(5894,5166),(5895,5167),(5896,5168),(5897,5169),(5898,5170),(5900,5171),(5902,5172),(5905,5173),(5907,5174),(5908,5175),(5909,5176),(5912,5177),(5913,5180),(5914,5181),(5915,5182),(5916,5183),(5917,5185),(5918,5186),(5919,5187),(5920,5188),(5921,5189),(5922,5190),(5923,5191),(5924,5192),(5925,5193),(5926,5194),(5927,5195),(5928,5196),(5929,5197),(5930,5198),(5931,5199),(5934,5200),(5935,5203),(5936,5204),(5937,5205),(5938,5206),(5939,5207),(5940,5208),(5941,5209),(5942,5211),(5943,5212),(5944,5213),(5945,5214),(5946,5215),(5947,5217),(5948,5218),(5949,5219),(5950,5221),(5951,5222),(5952,5223),(5953,5224),(5954,5225),(5955,5227),(5957,5229),(5958,5230),(5959,5231),(5960,5232),(5961,5233),(5962,5234),(5963,5235),(5964,5236),(5965,5237),(5966,5238),(5967,5239),(5968,5240),(5969,5241),(5971,5242),(5975,5243),(5978,5244),(5979,5245),(5980,5246),(5981,5247),(5982,5248),(5983,5251),(5984,5252),(5985,5253),(5986,5254),(5987,5255),(5988,5256),(5989,5257),(5990,5258),(5991,5259),(5992,5260),(5993,5261),(5994,5262),(5995,5263),(5996,5264),(5997,5265),(5998,5266),(5999,5267),(6000,5268),(6001,5269),(6002,5270),(6004,5271),(6005,5273),(6006,5274),(6007,5275),(6008,5276),(6009,5277),(6010,5278),(6011,5279),(6012,5280),(6013,5281),(6014,5283),(6015,5284),(6016,5285),(6017,5286),(6018,5287),(6019,5288),(6021,5289),(6023,5290),(6024,5292),(6025,5293),(6027,5294),(6029,5295),(6031,5297),(6032,5298),(6033,5299),(6034,5300),(6035,5301),(6036,5302),(6037,5303),(6038,5304),(6039,5305),(6040,5306),(6041,5307),(6042,5308),(6043,5309),(6044,5310),(6045,5311),(6046,5312),(6047,5314),(6048,5315),(6049,5316),(6050,5317),(6051,5318),(6052,5319),(6053,5320),(6054,5321),(6055,5322),(6056,5323),(6057,5324),(6058,5325),(6059,5326),(6060,5327),(6065,5328),(6066,5329),(6067,5330),(6068,5331),(6069,5332),(6070,5333),(6072,5335),(6073,5336),(6074,5337),(6075,5338),(6076,5339),(6077,5340),(6078,5341),(6079,5342),(6080,5343),(6081,5344),(6082,5345),(6083,5347),(6084,5348),(6085,5349),(6086,5350),(6087,5351),(6088,5352),(6089,5353),(6092,5354),(6093,5355),(6097,5357),(6100,5359),(6101,5360),(6102,5364),(6105,5365),(6108,5366),(6109,5367),(6110,5368),(6111,5369),(6112,5370),(6113,5371),(6114,5372),(6115,5373),(6116,5374),(6117,5375),(6118,5376),(6119,5377),(6120,5378),(6121,5379),(6124,5380),(6125,5381),(6126,5382),(6127,5383),(6128,5384),(6131,5385),(6134,5387),(6135,5388),(6136,5389),(6137,5390),(6138,5391),(6139,5392),(6140,5393),(6141,5394),(6142,5395),(6147,5396),(6148,5399),(6149,5400),(6150,5401),(6151,5402),(6152,5403),(6153,5404),(6154,5405),(6155,5406),(6160,5407),(6161,5409),(6162,5410),(6163,5411),(6164,5412),(6165,5414),(6167,5415),(6168,5416),(6169,5417),(6171,5418),(6172,5419),(6173,5420),(6174,5421),(6175,5422),(6177,5423),(6179,5424),(6180,5425),(6181,5426),(6182,5427),(6183,5428),(6184,5431),(6185,5432),(6186,5433),(6187,5434),(6188,5435),(6189,5436),(6190,5437),(6191,5438),(6194,5439),(6196,5440),(6198,5442),(6200,5443),(6201,5444),(6202,5445),(6203,5446),(6204,5447),(6205,5448),(6206,5449),(6207,5450),(6210,5452),(6211,5454),(6212,5455),(6213,5456),(6214,5457),(6217,5458),(6218,5459),(6220,5460),(6223,5462),(6224,5464),(6225,5466),(6226,5467),(6229,5468),(6230,5470),(6231,5472),(6232,5473),(6233,5474),(6234,5475),(6236,5476),(6237,5477),(6238,5478),(6239,5479),(6241,5480),(6242,5481),(6243,5482),(6246,5483),(6247,5484),(6249,5486),(6252,5488),(6253,5489),(6254,5490),(6255,5491),(6256,5495),(6257,5496),(6258,5497),(6259,5498),(6260,5499),(6261,5500),(6262,5501),(6263,5502),(6264,5503),(6265,5504),(6266,5505),(6267,5506),(6268,5507),(6269,5508),(6271,5509),(6272,5510),(6273,5511),(6274,5512),(6275,5513),(6278,5514),(6279,5515),(6282,5516),(6283,5517),(6286,5518),(6290,5519),(6294,5521),(6295,5522),(6296,5523),(6297,5524),(6298,5525),(6303,5526),(6305,5527),(6306,5528),(6308,5529),(6309,5530),(6312,5531),(6313,5532),(6314,5533),(6315,5534),(6316,5535),(6317,5536),(6322,5537),(6324,5538),(6325,5539),(6327,5540),(6330,5541),(6331,5542),(6334,5543),(6335,5544),(6336,5545),(6338,5546),(6339,5547),(6340,5548),(6342,5549),(6343,5550),(6344,5551),(6346,5552),(6349,5553),(6350,5554),(6352,5555),(6353,5556),(6356,5557),(6357,5558),(6359,5559),(6360,5560),(6362,5561),(6363,5562),(6364,5563),(6368,5564),(6369,5565),(6370,5566),(6373,5567),(6374,5568),(6378,5569),(6380,5570),(6383,5571),(6385,5573),(6387,5574),(6388,5575),(6389,5576),(6390,5577),(6393,5578),(6394,5579),(6397,5580),(6398,5582),(6399,5583),(6400,5584),(6404,5586),(6405,5587),(6406,5588),(6407,5589),(6408,5590),(6409,5591),(6411,5592),(6412,5593),(6413,5594),(6416,5595),(6418,5596),(6420,5597),(6421,5598),(6424,5599),(6426,5600),(6428,5602),(6429,5603),(6430,5604),(6431,5605),(6432,5606),(6433,5607),(6434,5608),(6435,5609),(6436,5610),(6437,5611),(6438,5612),(6439,5613),(6444,5614),(6445,5616),(6446,5617),(6447,5618),(6448,5619),(6449,5621),(6450,5622),(6451,5623),(6452,5624),(6453,5625),(6454,5626),(6455,5627),(6456,5628),(6457,5629),(6458,5630),(6459,5631),(6460,5632),(6465,5633),(6470,5635),(6471,5636),(6474,5637),(6475,5638),(6476,5639),(6481,5640),(6484,5641),(6485,5644),(6486,5645),(6488,5646),(6489,5647),(6490,5648),(6491,5649),(6492,5650),(6493,5651),(6495,5652),(6498,5653),(6499,5654),(6500,5658),(6501,5659),(6502,5660),(6503,5661),(6504,5662),(6505,5663),(6506,5664),(6507,5665),(6508,5666),(6509,5667),(6510,5668),(6511,5669),(6512,5670),(6513,5671),(6514,5672),(6515,5673),(6516,5674),(6517,5675),(6521,5676),(6522,5677),(6523,5679),(6524,5682),(6525,5683),(6526,5684),(6527,5685),(6528,5686),(6535,5688),(6536,5690),(6537,5691),(6538,5693),(6539,5694),(6540,5695),(6541,5696),(6542,5697),(6543,5698),(6544,5699),(6545,5700),(6547,5701),(6548,5702),(6549,5703),(6550,5704),(6551,5705),(6552,5706),(6553,5707),(6554,5708),(6555,5709),(6557,5710),(6559,5711),(6560,5712),(6562,5714),(6563,5715),(6564,5716),(6565,5717),(6566,5718),(6567,5719),(6569,5720),(6570,5721),(6571,5722),(6572,5725),(6573,5726),(6574,5727),(6575,5728),(6576,5730),(6577,5731),(6578,5732),(6579,5733),(6580,5734),(6581,5735),(6582,5736),(6583,5737),(6585,5738),(6586,5739),(6587,5740),(6588,5741),(6590,5742),(6592,5744),(6593,5745),(6594,5746),(6596,5749),(6597,5750),(6598,5751),(6600,5752),(6601,5753),(6602,5754),(6603,5755),(6604,5756),(6605,5757),(6607,5758),(6610,5759),(6611,5760),(6612,5762),(6613,5763),(6614,5764),(6616,5765),(6617,5766),(6618,5767),(6619,5768),(6620,5769),(6621,5770),(6623,5771),(6626,5772),(6627,5773),(6628,5775),(6629,5776),(6631,5777),(6632,5778),(6633,5779),(6634,5780),(6635,5781),(6636,5782),(6638,5783),(6639,5784),(6640,5785),(6641,5789),(6642,5790),(6643,5791),(6644,5792),(6645,5793),(6646,5794),(6647,5795),(6648,5796),(6649,5797),(6651,5798),(6652,5799),(6653,5800),(6654,5801),(6655,5802),(6656,5803),(6657,5804),(6660,5805),(6662,5806),(6663,5807),(6664,5808),(6665,5809),(6666,5810),(6667,5812),(6668,5814),(6669,5819),(6670,5820),(6671,5821),(6672,5822),(6673,5823),(6674,5824),(6675,5825),(6676,5826),(6680,5827),(6681,5828),(6683,5830),(6684,5832),(6685,5833),(6686,5834),(6687,5835),(6688,5836),(6689,5837),(6691,5838),(6692,5839),(6694,5840),(6697,5841),(6698,5842),(6699,5843),(6700,5844),(6702,5845),(6703,5846),(6704,5847),(6707,5848),(6708,5849),(6710,5851),(6713,5853),(6714,5854),(6715,5855),(6716,5858),(6717,5859),(6718,5860),(6719,5861),(6720,5862),(6721,5863),(6723,5866),(6727,5867),(6728,5868),(6729,5869),(6730,5870),(6731,5871),(6732,5872),(6735,5873),(6739,5874),(6740,5875),(6741,5876),(6742,5877),(6744,5878),(6745,5879),(6750,5880),(6751,5881),(6752,5882),(6758,5883),(6759,5885),(6760,5886),(6761,5887),(6762,5888),(6764,5889),(6765,5891),(6766,5892),(6768,5893),(6770,5894),(6773,5895),(6775,5897),(6778,5898),(6785,5899),(6786,5900),(6787,5901),(6788,5902),(6789,5903),(6790,5904),(6792,5907),(6793,5908),(6794,5909),(6795,5910),(6796,5911),(6797,5912),(6798,5914),(6799,5915),(6800,5916),(6801,5917),(6802,5918),(6804,5919),(6805,5920),(6807,5921),(6810,5922),(6812,5923),(6813,5924),(6814,5925),(6815,5926),(6816,5927),(6817,5929),(6818,5930),(6819,5931),(6820,5932),(6821,5933),(6822,5934),(6823,5935),(6824,5936),(6825,5937),(6830,5938),(6831,5939),(6832,5940),(6838,5941),(6839,5942),(6841,5943),(6842,5944),(6843,5945),(6844,5946),(6846,5947),(6847,5948),(6849,5950),(6851,5952),(6852,5953),(6853,5954),(6854,5955),(6855,5956),(6856,5957),(6857,5958),(6859,5959),(6862,5960),(6863,5961),(6864,5962),(6865,5963),(6866,5964),(6867,5965),(6869,5966),(6870,5967),(6873,5968),(6876,5969),(6877,5970),(6878,5971),(6879,5972),(6880,5973),(6881,5975),(6882,5976),(6883,5977),(6886,5978),(6888,5980),(6889,5981),(6890,5982),(6891,5983),(6893,5984),(6894,5985),(6895,5986),(6897,5987),(6900,5988),(6901,5989),(6902,5990),(6903,5991),(6904,5992),(6905,5994),(6906,5995),(6907,5996),(6909,5997),(6910,5998),(6911,5999),(6912,6000),(6913,6001),(6918,6002),(6919,6005),(6920,6006),(6921,6007),(6923,6008),(6925,6010),(6926,6011),(6927,6012),(6928,6013),(6930,6015),(6931,6017),(6932,6018),(6933,6019),(6935,6020),(6936,6021),(6937,6022),(6939,6023),(6940,6024),(6944,6026),(6945,6028),(6946,6029),(6947,6030),(6948,6031),(6949,6032),(6951,6034),(6952,6035),(6958,6036),(6961,6037),(6964,6038),(6965,6039),(6966,6042),(6967,6043),(6969,6045),(6970,6046),(6971,6047),(6972,6050),(6973,6051),(6974,6052),(6975,6053),(6976,6054),(6977,6055),(6978,6056),(6979,6057),(6981,6058),(6982,6059),(6983,6060),(6984,6061),(6985,6062),(6986,6063),(6987,6064),(6994,6066),(6995,6068),(6996,6069),(6997,6070),(6998,6071),(6999,6072),(7000,6073),(7001,6074),(7002,6075),(7003,6076),(7004,6077),(7005,6078),(7006,6079),(7007,6080),(7008,6081),(7010,6082),(7011,6083),(7013,6085),(7014,6086),(7015,6087),(7016,6088),(7017,6089),(7018,6090),(7019,6091),(7020,6092),(7022,6093),(7023,6094),(7026,6097),(7027,6098),(7028,6099),(7029,6100),(7030,6101),(7032,6102),(7033,6103),(7036,6104),(7037,6108),(7038,6109),(7039,6110),(7040,6111),(7044,6112),(7047,6113),(7048,6114),(7049,6115),(7050,6116),(7051,6117),(7052,6119),(7053,6120),(7054,6121),(7055,6122),(7056,6123),(7057,6124),(7058,6125),(7059,6126),(7060,6127),(7061,6128),(7062,6129),(7063,6130),(7064,6131),(7065,6132),(7066,6133),(7067,6134),(7068,6138),(7069,6139),(7070,6140),(7071,6141),(7072,6142),(7073,6143),(7074,6144),(7075,6145),(7076,6146),(7077,6147),(7078,6148),(7082,6149),(7085,6151),(7086,6152),(7088,6154),(7092,6155),(7095,6156),(7096,6157),(7097,6158),(7098,6159),(7099,6160),(7100,6162),(7101,6163),(7102,6164),(7103,6165),(7104,6166),(7108,6167),(7111,6168),(7112,6170),(7113,6171),(7114,6172),(7115,6174),(7116,6175),(7117,6176),(7118,6177),(7119,6178),(7120,6179),(7121,6180),(7122,6181),(7124,6182),(7127,6183),(7128,6184),(7129,6185),(7130,6187),(7132,6188),(7133,6189),(7135,6190),(7138,6191),(7139,6192),(7146,6193),(7153,6194),(7154,6195),(7156,6196),(7161,6197),(7165,6199),(7166,6200),(7167,6201),(7168,6202),(7170,6203),(7175,6204),(7178,6206),(7179,6207),(7180,6208),(7182,6209),(7183,6210),(7184,6211),(7185,6212),(7186,6213),(7187,6214),(7188,6215),(7189,6217),(7190,6218),(7191,6219),(7192,6220),(7193,6221),(7194,6222),(7195,6224),(7196,6225),(7197,6226),(7198,6227),(7199,6228),(7200,6229),(7201,6230),(7202,6231),(7203,6232),(7204,6233),(7205,6234),(7206,6235),(7207,6236),(7209,6237),(7210,6238),(7211,6239),(7212,6240),(7213,6241),(7214,6242),(7217,6243),(7219,6244),(7220,6245),(7221,6247),(7222,6248),(7223,6249),(7224,6250),(7225,6251),(7226,6252),(7227,6253),(7228,6254),(7229,6255),(7230,6256),(7231,6257),(7232,6258),(7233,6259),(7234,6260),(7236,6261),(7237,6262),(7238,6263),(7239,6264),(7240,6265),(7241,6266),(7242,6267),(7245,6268),(7246,6269),(7247,6271),(7248,6272),(7249,6273),(7250,6274),(7251,6275),(7252,6276),(7253,6277),(7254,6278),(7255,6279),(7256,6280),(7257,6281),(7258,6282),(7259,6283),(7260,6284),(7261,6285),(7262,6286),(7263,6287),(7264,6288),(7265,6289),(7267,6290),(7270,6291),(7271,6292),(7272,6294),(7273,6295),(7274,6296),(7275,6297),(7276,6298),(7277,6299),(7278,6300),(7280,6301),(7281,6302),(7282,6303),(7283,6304),(7284,6305),(7285,6306),(7287,6307),(7290,6308),(7291,6309),(7292,6311),(7293,6312),(7294,6313),(7296,6314),(7297,6315),(7298,6316),(7299,6317),(7300,6318),(7301,6319),(7303,6320),(7304,6321),(7305,6322),(7306,6324),(7307,6325),(7308,6326),(7309,6328),(7310,6329),(7311,6330),(7312,6331),(7313,6332),(7314,6334),(7315,6335),(7316,6336),(7317,6337),(7318,6338),(7319,6339),(7320,6340),(7321,6341),(7322,6344),(7323,6345),(7324,6346),(7325,6347),(7326,6348),(7327,6349),(7328,6350),(7329,6351),(7330,6352),(7331,6353),(7334,6354),(7335,6357),(7338,6359),(7339,6360),(7340,6361),(7341,6363),(7342,6364),(7343,6365),(7344,6366),(7345,6367),(7346,6368),(7347,6369),(7348,6370),(7349,6371),(7356,6373),(7357,6375),(7358,6376),(7359,6377),(7360,6378),(7361,6379),(7362,6380),(7363,6381),(7364,6382),(7365,6383),(7366,6384),(7367,6385),(7368,6386),(7369,6387),(7370,6388),(7372,6389),(7373,6390),(7374,6391),(7375,6393),(7376,6394),(7377,6395),(7378,6396),(7379,6397),(7380,6398),(7381,6399),(7382,6400),(7384,6401),(7385,6402),(7387,6403),(7388,6405),(7389,6408),(7390,6409),(7391,6410),(7392,6411),(7393,6412),(7394,6413),(7395,6414),(7396,6415),(7397,6416),(7400,6417),(7401,6418),(7402,6419),(7403,6420),(7404,6421),(7405,6422),(7406,6423),(7407,6424),(7410,6425),(7411,6426),(7412,6427),(7413,6428),(7414,6429),(7415,6430),(7416,6431),(7417,6432),(7419,6433),(7422,6434),(7423,6435),(7425,6436),(7426,6437),(7427,6438),(7428,6439),(7429,6440),(7430,6441),(7433,6442),(7434,6443),(7437,6444),(7438,6445),(7439,6446),(7441,6447),(7442,6448),(7443,6449),(7444,6450),(7445,6451),(7446,6452),(7450,6453),(7451,6454),(7452,6455),(7455,6456),(7456,6457),(7460,6458),(7463,6460),(7464,6461),(7465,6462),(7466,6463),(7467,6464),(7470,6465),(7471,6466),(7472,6468),(7473,6469),(7474,6470),(7476,6471),(7477,6472),(7478,6473),(7479,6474),(7480,6475),(7481,6476),(7483,6477),(7489,6478),(7490,6479),(7491,6481),(7495,6485),(7497,6486),(7498,6487),(7500,6488),(7501,6489),(7502,6490),(7503,6491),(7504,6493),(7505,6495),(7506,6496),(7507,6497),(7508,6498),(7509,6500),(7510,6501),(7512,6504),(7514,6505),(7515,6506),(7516,6507),(7518,6508),(7519,6509),(7520,6510),(7521,6511),(7522,6512),(7524,6513),(7527,6514),(7529,6515),(7530,6516),(7532,6517),(7533,6518),(7534,6519),(7535,6520),(7536,6521),(7537,6522),(7538,6523),(7540,6524),(7543,6525),(7545,6526),(7546,6527),(7547,6528),(7549,6529),(7551,6530),(7552,6531),(7553,6532),(7554,6533),(7556,6534),(7559,6535),(7562,6537),(7565,6538),(7567,6541),(7568,6542),(7569,6543),(7574,6544),(7576,6546),(7578,6547),(7583,6548),(7584,6551),(7585,6552),(7589,6553),(7597,6554),(7598,6555),(7599,6557),(7600,6558),(7601,6561),(7602,6562),(7604,6563),(7605,6564),(7609,6565),(7615,6567),(7616,6568),(7620,6569),(7627,6572),(7628,6573),(7632,6574),(7638,6576),(7639,6577),(7643,6578),(7649,6583),(7652,6584),(7653,6585),(7654,6586),(7656,6587),(7658,6588),(7665,6589),(7672,6590),(7674,6592),(7675,6593),(7676,6594),(7679,6595),(7680,6596),(7684,6599),(7685,6600),(7686,6601),(7687,6602),(7688,6603),(7689,6604),(7692,6608),(7693,6609),(7695,6610),(7696,6611),(7697,6612),(7700,6613),(7701,6614),(7702,6615),(7705,6617),(7708,6619),(7709,6620),(7713,6621),(7714,6622),(7717,6623),(7721,6624),(7724,6626),(7727,6627),(7728,6629),(7729,6630),(7730,6631),(7734,6632),(7735,6634),(7736,6635),(7739,6636),(7740,6637),(7742,6638),(7745,6639),(7746,6640),(7747,6641),(7748,6642),(7752,6643),(7753,6645),(7755,6647),(7756,6648),(7759,6649),(7760,6650),(7762,6651),(7765,6652),(7766,6653),(7767,6654),(7768,6656),(7769,6657),(7770,6658),(7771,6659),(7772,6660),(7773,6661),(7776,6662),(7778,6663),(7779,6664),(7781,6665),(7782,6667),(7783,6668),(7785,6669),(7786,6670),(7787,6671),(7788,6672),(7789,6673),(7791,6674),(7794,6675),(7796,6676),(7798,6679),(7800,6680),(7801,6681),(7802,6682),(7804,6683),(7805,6684),(7806,6685),(7807,6686),(7808,6687),(7810,6688),(7813,6689),(7815,6690),(7816,6691),(7817,6692),(7818,6693),(7819,6694),(7820,6695),(7822,6696),(7823,6697),(7824,6698),(7825,6699),(7828,6700),(7830,6701),(7831,6702),(7835,6703),(7836,6704),(7837,6705),(7838,6706),(7839,6707),(7840,6708),(7843,6709),(7845,6711),(7846,6712),(7847,6714),(7848,6715),(7849,6716),(7850,6717),(7851,6718),(7852,6720),(7853,6721),(7854,6722),(7855,6723),(7856,6724),(7858,6725),(7863,6726),(7864,6727),(7868,6728),(7869,6729),(7870,6730),(7871,6731),(7872,6732),(7873,6733),(7874,6734),(7875,6735),(7876,6736),(7877,6737),(7878,6738),(7880,6740),(7882,6742),(7883,6743),(7884,6744),(7885,6745),(7886,6746),(7888,6747),(7893,6748),(7894,6749),(7895,6750),(7896,6751),(7897,6752),(7898,6753),(7899,6754),(7907,6755),(7908,6756),(7909,6757),(7912,6758),(7914,6760),(7915,6761),(7918,6762),(7922,6763),(7923,6765),(7924,6766),(7925,6767),(7928,6768),(7929,6769),(7930,6770),(7931,6771),(7933,6772),(7939,6774),(7940,6775),(7941,6776),(7943,6777),(7945,6778),(7946,6779),(7947,6780),(7949,6781),(7954,6782),(7957,6784),(7962,6785),(7963,6787),(7964,6788),(7970,6789),(7978,6790),(7979,6791),(7980,6793),(7981,6794),(7982,6795),(7984,6796),(7985,6797),(7989,6798),(7995,6800),(7996,6801),(8000,6802),(8006,6804),(8009,6805),(8010,6806),(8011,6807),(8014,6808),(8015,6809),(8018,6812),(8019,6813),(8021,6814),(8022,6815),(8027,6816),(8028,6817),(8029,6818),(8032,6820),(8035,6822),(8036,6823),(8040,6824),(8041,6825),(8046,6826),(8050,6827),(8053,6829),(8058,6830),(8059,6832),(8060,6833),(8061,6834),(8064,6835),(8065,6836),(8066,6837),(8069,6838),(8071,6839),(8072,6840),(8074,6841),(8075,6844),(8076,6845),(8078,6846),(8079,6847),(8080,6848),(8081,6849),(8082,6850),(8084,6851),(8087,6852),(8089,6853),(8091,6856),(8093,6857),(8094,6858),(8095,6859),(8097,6860),(8098,6861),(8099,6862),(8100,6863),(8101,6864),(8103,6865),(8106,6866),(8108,6867),(8109,6868),(8111,6869),(8112,6870),(8113,6871),(8114,6873),(8115,6874),(8116,6875),(8118,6876),(8119,6877),(8120,6878),(8121,6880),(8122,6881),(8123,6882),(8127,6883),(8133,6885),(8136,6886),(8137,6887),(8138,6888),(8139,6889),(8143,6892),(8146,6895),(8147,6896),(8149,6897),(8150,6898),(8151,6899),(8152,6900),(8155,6901),(8156,6902),(8163,6904),(8166,6905),(8167,6906),(8176,6909),(8179,6910),(8180,6911),(8188,6913),(8189,6914),(8194,6916),(8195,6917),(8198,6918),(8199,6919),(8200,6920),(8201,6921),(8202,6922),(8206,6923),(8209,6924),(8210,6925),(8213,6928),(8214,6929),(8215,6930),(8216,6931),(8217,6932),(8218,6933),(8221,6934),(8223,6935),(8224,6936),(8226,6937),(8227,6939),(8228,6940),(8230,6941),(8231,6942),(8232,6943),(8233,6944),(8234,6945),(8236,6946),(8239,6947),(8241,6948),(8243,6951),(8245,6952),(8246,6953),(8247,6954),(8249,6955),(8250,6956),(8251,6957),(8252,6958),(8253,6959),(8255,6960),(8258,6961),(8260,6962),(8261,6963),(8263,6964),(8264,6965),(8265,6966),(8266,6967),(8267,6968),(8268,6969),(8269,6970),(8270,6971),(8271,6973),(8276,6974),(8280,6975),(8281,6976),(8282,6977),(8284,6978),(8286,6979),(8289,6980),(8290,6981),(8295,6982),(8296,6983),(8301,6984),(8309,6985),(8310,6987),(8311,6988),(8312,6989),(8314,6990),(8316,6991),(8317,6992),(8318,6993),(8319,6994),(8321,6995),(8323,6996),(8326,6997),(8327,6998),(8328,6999),(8329,7000),(8331,7001),(8332,7002),(8337,7003),(8345,7004),(8346,7006),(8347,7007),(8348,7008),(8349,7009),(8350,7010),(8351,7011),(8352,7012),(8353,7013),(8354,7016),(8355,7017),(8356,7018),(8357,7019),(8358,7020),(8360,7022),(8361,7024),(8363,7025),(8365,7026),(8368,7027),(8369,7028),(8370,7029),(8371,7030),(8372,7031),(8374,7033),(8375,7035),(8376,7036),(8377,7037),(8378,7038),(8379,7039),(8380,7040),(8381,7041),(8384,7042),(8389,7044),(8390,7045),(8392,7046),(8393,7047),(8394,7048),(8395,7049),(8396,7050),(8398,7051),(8401,7052),(8403,7053),(8406,7054),(8408,7057),(8410,7058),(8411,7059),(8412,7060),(8414,7061),(8415,7062),(8416,7063),(8417,7064),(8418,7065),(8420,7066),(8423,7067),(8425,7068),(8426,7069),(8428,7070),(8429,7071),(8430,7072),(8431,7073),(8432,7074),(8433,7075),(8434,7076),(8435,7077),(8440,7078),(8444,7079),(8445,7080),(8446,7081),(8448,7082),(8450,7083),(8451,7084),(8452,7085),(8453,7086),(8456,7087),(8457,7088),(8458,7089),(8459,7090),(8461,7091),(8462,7092),(8467,7093),(8475,7094),(8476,7096),(8477,7097),(8478,7098),(8479,7099),(8480,7100),(8481,7101),(8482,7102),(8483,7103),(8484,7106),(8485,7107),(8486,7108),(8487,7109),(8488,7110),(8490,7112),(8491,7114),(8494,7115),(8495,7116),(8496,7117),(8497,7118),(8498,7119),(8500,7121),(8501,7123),(8502,7124),(8503,7125),(8504,7126),(8505,7127),(8506,7128),(8507,7129),(8510,7130),(8515,7132),(8516,7133),(8518,7134),(8519,7135),(8520,7136),(8521,7137),(8522,7138),(8524,7139),(8527,7140),(8529,7141),(8532,7142),(8534,7145),(8536,7146),(8537,7147),(8538,7148),(8540,7149),(8541,7150),(8542,7151),(8543,7152),(8544,7153),(8546,7154),(8549,7155),(8551,7156),(8552,7157),(8554,7158),(8555,7159),(8556,7160),(8557,7161),(8558,7162),(8559,7163),(8561,7164),(8564,7165),(8566,7166),(8567,7167),(8568,7169),(8569,7170),(8570,7171),(8573,7172),(8574,7173),(8578,7175),(8579,7176),(8583,7178),(8584,7179),(8587,7180),(8588,7181),(8589,7182),(8592,7183),(8593,7184),(8594,7185),(8597,7186),(8599,7187),(8600,7188),(8605,7189),(8606,7190),(8612,7192),(8613,7193),(8614,7194),(8615,7195),(8616,7196),(8619,7197),(8620,7198),(8623,7199),(8624,7200),(8627,7201),(8628,7202),(8631,7206),(8632,7207),(8633,7208),(8634,7209),(8635,7210),(8636,7211),(8639,7212),(8641,7213),(8642,7214),(8644,7215),(8645,7217),(8646,7218),(8648,7219),(8649,7220),(8650,7221),(8651,7222),(8652,7223),(8654,7224),(8657,7225),(8659,7226),(8661,7229),(8663,7230),(8664,7231),(8665,7232),(8667,7233),(8668,7234),(8669,7235),(8670,7236),(8671,7237),(8673,7238),(8676,7239),(8678,7240),(8679,7241),(8681,7242),(8682,7243),(8683,7244),(8684,7245),(8685,7246),(8686,7247),(8689,7248),(8691,7249),(8692,7250),(8693,7251),(8696,7252),(8697,7253),(8701,7255),(8702,7256),(8706,7258),(8707,7259),(8710,7260),(8711,7261),(8712,7262),(8715,7263),(8716,7264),(8717,7265),(8718,7266),(8719,7267),(8722,7268),(8723,7269),(8724,7270),(8725,7271),(8728,7272),(8729,7273),(8732,7276),(8733,7277),(8734,7278),(8735,7279),(8736,7280),(8737,7281),(8740,7282),(8742,7283),(8743,7284),(8745,7285),(8746,7287),(8747,7288),(8749,7289),(8750,7290),(8751,7291),(8752,7292),(8753,7293),(8755,7294),(8758,7295),(8760,7296),(8762,7299),(8764,7300),(8765,7301),(8766,7302),(8768,7303),(8769,7304),(8770,7305),(8771,7306),(8772,7307),(8774,7308),(8777,7309),(8779,7310),(8780,7311),(8782,7312),(8783,7313),(8784,7314),(8785,7315),(8786,7316),(8787,7317),(8790,7318),(8792,7319),(8793,7320),(8794,7321),(8797,7322),(8798,7323),(8802,7325),(8803,7326),(8807,7328),(8808,7329),(8811,7330),(8812,7331),(8813,7332),(8816,7333),(8817,7334),(8818,7335),(8819,7336),(8820,7337),(8823,7338),(8824,7339),(8825,7340),(8826,7341),(8829,7342),(8830,7343),(8833,7346),(8834,7347),(8835,7348),(8836,7349),(8837,7350),(8838,7351),(8841,7352),(8843,7353),(8844,7354),(8846,7355),(8847,7357),(8848,7358),(8850,7359),(8851,7360),(8852,7361),(8853,7362),(8854,7363),(8856,7364),(8859,7365),(8861,7366),(8863,7369),(8865,7370),(8866,7371),(8867,7372),(8869,7373),(8870,7374),(8871,7375),(8872,7376),(8873,7377),(8875,7378),(8878,7379),(8880,7380),(8881,7381),(8883,7382),(8888,7383),(8889,7384),(8890,7385),(8891,7386),(8892,7387),(8893,7388),(8894,7389),(8895,7390),(8896,7391),(8897,7392),(8898,7393),(8899,7394),(8900,7395),(8901,7396),(8902,7397),(8903,7398),(8904,7399),(8905,7400),(8906,7401),(8909,7402),(8914,7403),(8915,7405),(8916,7406),(8918,7407),(8919,7408),(8920,7409),(8921,7410),(8922,7411),(8924,7412),(8927,7413),(8929,7414),(8931,7417),(8933,7418),(8934,7419),(8935,7420),(8937,7421),(8938,7422),(8939,7423),(8940,7424),(8941,7425),(8943,7426),(8946,7427),(8948,7428),(8949,7429),(8951,7430),(8956,7431),(8957,7432),(8958,7433),(8959,7434),(8960,7435),(8961,7436),(8962,7437),(8963,7438),(8964,7439),(8965,7440),(8966,7441),(8967,7442),(8968,7443),(8969,7444),(8970,7445),(8971,7446),(8972,7447),(8973,7448),(8974,7449),(8977,7450),(8982,7451),(8983,7453),(8984,7454),(8986,7455),(8987,7456),(8988,7457),(8989,7458),(8990,7459),(8992,7460),(8995,7461),(8997,7462),(8999,7465),(9001,7466),(9002,7467),(9003,7468),(9005,7469),(9006,7470),(9007,7471),(9008,7472),(9009,7473),(9011,7474),(9014,7475),(9016,7476),(9017,7477),(9022,7478),(9023,7479),(9024,7480),(9025,7481),(9026,7482),(9027,7483),(9029,7484),(9030,7485),(9031,7486),(9032,7487),(9035,7488),(9036,7489),(9037,7490),(9038,7491),(9039,7492),(9040,7493),(9042,7494),(9043,7495),(9044,7496),(9045,7497),(9048,7498),(9049,7499),(9052,7501),(9053,7502),(9054,7503),(9055,7504),(9057,7505),(9059,7507),(9060,7508),(9063,7509),(9064,7510),(9065,7511),(9066,7512),(9067,7513),(9070,7514),(9071,7515),(9072,7516),(9073,7517),(9075,7518),(9076,7519),(9077,7520),(9078,7521),(9080,7522),(9081,7523),(9082,7524),(9083,7525),(9084,7526),(9085,7527),(9087,7529),(9090,7531),(9091,7532),(9092,7533),(9093,7534),(9094,7536),(9095,7537),(9097,7538),(9098,7539),(9099,7540),(9100,7541),(9101,7542),(9103,7543),(9106,7544),(9108,7545),(9110,7548),(9112,7549),(9113,7550),(9114,7551),(9115,7552),(9116,7553),(9117,7554),(9118,7555),(9119,7556),(9120,7557),(9121,7558),(9122,7559),(9123,7560),(9125,7561),(9128,7562),(9129,7563),(9130,7564),(9132,7565),(9133,7567),(9134,7568),(9135,7569),(9136,7570),(9137,7571),(9138,7572),(9139,7573),(9140,7574),(9142,7575),(9145,7576),(9149,7577),(9153,7578),(9154,7580),(9155,7581),(9157,7582),(9158,7583),(9159,7584),(9160,7585),(9161,7586),(9162,7587),(9165,7588),(9166,7589),(9167,7590),(9168,7592),(9169,7593),(9170,7595),(9171,7596),(9172,7597),(9173,7598),(9174,7599),(9177,7600),(9178,7601),(9179,7602),(9180,7603),(9181,7604),(9182,7605),(9183,7606),(9184,7607),(9185,7608),(9187,7609),(9189,7610),(9190,7612),(9191,7613),(9192,7614),(9193,7615),(9194,7616),(9195,7617),(9196,7618),(9197,7619),(9198,7620),(9199,7621),(9200,7622),(9202,7623),(9205,7624),(9206,7625),(9207,7626),(9209,7627),(9216,7628),(9217,7630),(9218,7631),(9219,7632),(9220,7633),(9221,7634),(9222,7635),(9223,7636),(9224,7637),(9225,7638),(9226,7639),(9227,7640),(9228,7641),(9230,7642),(9233,7643),(9237,7644),(9241,7645),(9242,7647),(9243,7648),(9245,7649),(9246,7650),(9247,7651),(9248,7652),(9249,7653),(9250,7654),(9253,7655),(9254,7656),(9255,7657),(9256,7660),(9257,7661),(9258,7663),(9259,7664),(9260,7665),(9261,7666),(9262,7667),(9263,7668),(9264,7669),(9265,7670),(9267,7671),(9269,7672),(9270,7674),(9271,7675),(9272,7676),(9273,7677),(9274,7678),(9275,7679),(9276,7680),(9278,7681),(9280,7682),(9281,7684),(9282,7686),(9283,7687),(9284,7688),(9285,7689),(9286,7690),(9290,7691),(9291,7692),(9296,7693),(9298,7694),(9299,7695),(9300,7696),(9301,7697),(9302,7698),(9303,7699),(9306,7700),(9307,7701),(9308,7702),(9309,7703),(9311,7704),(9316,7705),(9318,7707),(9319,7708),(9320,7709),(9321,7710),(9322,7711),(9323,7712),(9324,7713),(9326,7714),(9329,7716),(9330,7717),(9331,7718),(9332,7719),(9333,7720),(9334,7721),(9335,7722),(9336,7723),(9338,7724),(9340,7727),(9342,7729),(9343,7731),(9344,7732),(9345,7733),(9346,7734),(9348,7735),(9351,7736),(9352,7737),(9353,7738),(9355,7739),(9362,7740),(9363,7742),(9364,7743),(9365,7744),(9366,7745),(9367,7746),(9368,7747),(9369,7748),(9370,7749),(9371,7750),(9372,7751),(9373,7752),(9374,7753),(9376,7754),(9379,7755),(9383,7756),(9387,7757),(9388,7759),(9389,7760),(9391,7761),(9392,7762),(9393,7763),(9394,7764),(9395,7765),(9396,7766),(9399,7767),(9400,7768),(9401,7769),(9402,7772),(9403,7773),(9404,7775),(9405,7776),(9406,7777),(9407,7778),(9408,7781),(9409,7782),(9410,7783),(9411,7784),(9412,7785),(9413,7786),(9414,7787),(9415,7788),(9416,7789),(9417,7791),(9419,7792),(9420,7793),(9421,7794),(9424,7795),(9425,7796),(9429,7797),(9430,7798),(9431,7799),(9432,7800),(9433,7801),(9434,7802),(9435,7803),(9436,7804),(9437,7805),(9438,7806),(9439,7807),(9440,7808),(9441,7809),(9442,7810),(9444,7812),(9446,7815),(9447,7816),(9455,7817),(9456,7818),(9457,7819),(9458,7820),(9459,7821),(9461,7822),(9463,7823),(9465,7824),(9466,7825),(9478,7826),(9490,7827),(9503,7829),(9504,7830),(9512,7832),(9520,7835),(9521,7836),(9522,7837),(9523,7838),(9524,7839),(9525,7840),(9528,7841),(9529,7842),(9530,7843),(9531,7844),(9532,7845),(9534,7846),(9537,7847),(9538,7848),(9539,7849),(9540,7850),(9541,7851),(9542,7852),(9543,7853),(9547,7854),(9548,7855),(9552,7856),(9556,7857),(9557,7858),(9558,7859),(9562,7860),(9563,7861),(9567,7862),(9571,7863),(9573,7865),(9577,7866),(9578,7867),(9579,7868),(9586,7870),(9587,7871),(9589,7872),(9592,7873),(9593,7874),(9594,7876),(9598,7877),(9599,7879),(9600,7880),(9601,7881),(9602,7882),(9603,7883),(9605,7885),(9606,7887),(9607,7888),(9608,7889),(9609,7890),(9612,7891),(9613,7892),(9621,7893),(9622,7894),(9623,7895),(9627,7897),(9629,7900),(9631,7901),(9636,7902),(9641,7903),(9646,7904),(9654,7905),(9662,7906),(9667,7907),(9672,7908),(9677,7909),(9683,7910),(9687,7911),(9688,7912),(9689,7913),(9690,7914),(9691,7915),(9693,7917),(9694,7921),(9695,7922),(9696,7923),(9700,7924),(9701,7925),(9703,7926),(9704,7927),(9706,7929),(9707,7930),(9708,7931),(9709,7932),(9710,7933),(9711,7935),(9712,7936),(9713,7937),(9715,7938),(9716,7939),(9717,7940),(9718,7941),(9719,7942),(9722,7943),(9728,7944),(9729,7945),(9730,7949),(9731,7950),(9732,7951),(9733,7952),(9734,7953),(9735,7954),(9736,7955),(9737,7956),(9739,7957),(9741,7958),(9742,7960),(9743,7961),(9746,7962),(9747,7964),(9748,7965),(9749,7966),(9750,7967),(9751,7968),(9752,7969),(9753,7970),(9761,7971),(9762,7972),(9763,7973),(9766,7974),(9768,7975),(9769,7976),(9770,7977),(9771,7978),(9772,7979),(9773,7980),(9776,7981),(9777,7982),(9778,7983),(9779,7984),(9781,7985),(9784,7986),(9786,7987),(9789,7989),(9790,7990),(9791,7991),(9792,7992),(9793,7993),(9794,7994),(9795,7995),(9798,7996),(9799,7997),(9801,7999),(9802,8000),(9803,8001),(9804,8002),(9805,8003),(9806,8004),(9807,8005),(9808,8006),(9811,8007),(9813,8010),(9815,8012),(9816,8014),(9817,8015),(9818,8016),(9819,8017),(9821,8018),(9824,8019),(9825,8020),(9826,8021),(9828,8022),(9835,8023),(9836,8025),(9837,8026),(9838,8027),(9839,8028),(9840,8029),(9841,8030),(9842,8031),(9843,8032),(9844,8033),(9845,8034),(9846,8035),(9847,8036),(9849,8037),(9852,8038),(9856,8039),(9860,8040),(9861,8042),(9862,8043),(9864,8044),(9865,8045),(9866,8046),(9867,8047),(9868,8048),(9869,8049),(9872,8050),(9873,8051),(9874,8052),(9875,8057),(9876,8059),(9878,8062),(9880,8063),(9881,8064),(9883,8065),(9884,8066),(9885,8067),(9886,8068),(9887,8069),(9888,8070),(9889,8071),(9890,8072),(9891,8073),(9892,8074),(9893,8075),(9896,8076),(9897,8078),(9898,8079),(9899,8080),(9900,8081),(9901,8082),(9904,8083),(9905,8084),(9906,8086),(9907,8087),(9908,8088),(9909,8089),(9910,8090),(9911,8091),(9913,8092),(9914,8093),(9916,8097),(9918,8098),(9919,8099),(9920,8100),(9921,8101),(9922,8102),(9923,8103),(9924,8104),(9925,8105),(9926,8106),(9927,8107),(9929,8108),(9932,8109),(9933,8110),(9934,8111),(9935,8112),(9939,8113),(9940,8114),(9941,8115),(9945,8116),(9946,8117),(9947,8118),(9948,8120),(9949,8121),(9950,8123),(9951,8124),(9952,8125),(9953,8126),(9954,8127),(9957,8128),(9958,8129),(9959,8130),(9960,8131),(9961,8132),(9962,8133),(9963,8134),(9964,8135),(9966,8136),(9968,8137),(9969,8139),(9970,8140),(9971,8141),(9972,8142),(9973,8143),(9974,8144),(9975,8145),(9976,8146),(9977,8147),(9978,8148),(9980,8149),(9983,8150),(9984,8151),(9985,8152),(9986,8153),(9987,8154),(9991,8155),(9992,8156),(9993,8157),(9997,8158),(9998,8159),(9999,8160),(10000,8163),(10001,8164),(10002,8166),(10003,8167),(10004,8168),(10005,8169),(10006,8172),(10007,8173),(10008,8174),(10011,8176),(10012,8177),(10014,8179),(10015,8180),(10016,8181),(10017,8182),(10018,8183),(10020,8184),(10022,8185),(10023,8187),(10024,8188),(10025,8189),(10026,8190),(10027,8191),(10028,8192),(10029,8193),(10030,8194),(10031,8195),(10032,8196),(10033,8197),(10034,8198),(10035,8199),(10038,8200),(10041,8201),(10042,8203),(10043,8204),(10045,8205),(10046,8206),(10047,8207),(10048,8209),(10051,8210),(10052,8213),(10053,8214),(10055,8215),(10056,8221),(10057,8222),(10058,8223),(10059,8224),(10060,8225),(10061,8226),(10062,8227),(10063,8228),(10064,8229),(10065,8230),(10066,8231),(10067,8232),(10068,8233),(10069,8234),(10070,8235),(10074,8236),(10076,8237),(10077,8238),(10078,8239),(10081,8240),(10085,8241),(10086,8242),(10087,8243),(10092,8244),(10096,8245),(10097,8246),(10098,8247),(10103,8248),(10107,8249),(10108,8250),(10112,8251),(10117,8252),(10121,8253),(10124,8254),(10126,8256),(10131,8257),(10135,8259),(10136,8260),(10137,8262),(10138,8263),(10139,8264),(10140,8265),(10144,8266),(10145,8267),(10146,8268),(10147,8269),(10148,8270),(10151,8271),(10152,8272),(10153,8273),(10154,8274),(10155,8275),(10157,8276),(10158,8277),(10161,8278),(10162,8279),(10164,8280),(10165,8281),(10168,8282),(10169,8283),(10170,8284),(10173,8285),(10174,8286),(10177,8287),(10179,8289),(10182,8290),(10183,8292),(10184,8297),(10185,8298),(10186,8299),(10187,8300),(10188,8301),(10189,8302),(10190,8303),(10191,8304),(10192,8305),(10193,8307),(10195,8308),(10198,8309),(10199,8310),(10203,8311),(10204,8312),(10205,8313),(10206,8314),(10207,8315),(10208,8316),(10209,8317),(10210,8318),(10211,8319),(10212,8320),(10213,8321),(10214,8322),(10218,8323),(10220,8324),(10221,8325),(10224,8326),(10227,8328),(10228,8329),(10234,8330),(10235,8331),(10236,8332),(10237,8333),(10239,8334),(10241,8335),(10243,8336),(10244,8337),(10256,8338),(10268,8339),(10281,8341),(10282,8342),(10290,8344),(10298,8347),(10299,8348),(10300,8349),(10301,8350),(10302,8351),(10305,8352),(10306,8353),(10307,8354),(10309,8355),(10311,8356),(10316,8357),(10318,8359),(10320,8360),(10325,8361),(10330,8362),(10335,8363),(10343,8364),(10351,8365),(10356,8366),(10361,8367),(10366,8368),(10372,8369),(10376,8370),(10377,8371),(10378,8372),(10382,8373),(10387,8374),(10388,8375),(10394,8376),(10398,8377),(10401,8378),(10405,8379),(10406,8380),(10410,8381),(10416,8382),(10417,8383),(10419,8385),(10420,8389),(10421,8390),(10422,8392),(10423,8393),(10424,8394),(10425,8395),(10426,8396),(10427,8397),(10428,8398),(10429,8399),(10430,8400),(10431,8401),(10432,8402),(10433,8403),(10434,8404),(10435,8405),(10436,8406),(10438,8408),(10440,8412),(10441,8413),(10443,8416),(10444,8417),(10445,8418),(10446,8419),(10447,8420),(10448,8421),(10450,8422),(10452,8423),(10454,8424),(10455,8425),(10467,8426),(10479,8427),(10492,8429),(10493,8430),(10501,8432),(10509,8435),(10510,8436),(10511,8437),(10512,8439),(10513,8440),(10517,8441),(10529,8442),(10545,8443),(10558,8444),(10560,8446),(10561,8447),(10565,8448),(10577,8449),(10593,8450),(10606,8451),(10608,8453),(10609,8454),(10621,8455),(10637,8456),(10650,8457),(10652,8459),(10653,8460),(10661,8461),(10662,8462),(10666,8463),(10671,8464),(10672,8465),(10675,8467),(10677,8470),(10678,8471),(10686,8472),(10690,8473),(10692,8475),(10693,8476),(10701,8477),(10713,8478),(10725,8479),(10742,8480),(10744,8482),(10745,8483),(10753,8484),(10765,8485),(10782,8486),(10784,8488),(10785,8489),(10802,8490),(10804,8492),(10805,8493),(10817,8494),(10834,8495),(10837,8498),(10849,8499),(10866,8500),(10868,8502),(10869,8506),(10870,8507),(10871,8508),(10872,8509),(10873,8510),(10874,8511),(10875,8512),(10877,8513),(10879,8514),(10880,8516),(10881,8517),(10884,8518),(10885,8520),(10886,8521),(10887,8522),(10888,8523),(10889,8524),(10890,8525),(10891,8526),(10899,8527),(10900,8528),(10901,8529),(10902,8530),(10904,8531),(10905,8532),(10906,8533),(10907,8534),(10908,8535),(10909,8536),(10912,8537),(10913,8538),(10914,8539),(10915,8540),(10917,8541),(10919,8542),(10921,8543),(10924,8545),(10925,8546),(10926,8547),(10927,8548),(10928,8549),(10929,8550),(10930,8551),(10932,8552),(10933,8553),(10935,8555),(10936,8556),(10937,8557),(10938,8558),(10939,8559),(10940,8560),(10941,8561),(10942,8562),(10944,8563),(10946,8566),(10948,8568),(10949,8570),(10950,8571),(10951,8572),(10953,8573),(10956,8574),(10957,8575),(10958,8576),(10959,8577),(10960,8578),(10964,8579),(10965,8580),(10966,8581),(10970,8582),(10971,8583),(10972,8584),(10973,8589),(10974,8592),(10975,8593),(10976,8594),(10978,8597),(10980,8598),(10981,8599),(10982,8600),(10983,8601),(10984,8602),(10985,8603),(10986,8604),(10987,8605),(10988,8606),(10990,8608),(10991,8609),(10992,8611),(10993,8612),(10994,8613),(10995,8614),(10996,8615),(10997,8616),(10998,8618),(10999,8620),(11000,8621),(11001,8622),(11002,8623),(11003,8624),(11005,8626),(11007,8634),(11008,8635),(11009,8636),(11010,8637),(11011,8638),(11012,8639),(11013,8641),(11015,8642),(11016,8643),(11017,8644),(11019,8647),(11020,8648),(11023,8649),(11026,8650),(11029,8651),(11032,8652),(11034,8655),(11035,8656),(11036,8657),(11037,8658),(11039,8659),(11040,8660),(11042,8661),(11044,8663),(11046,8666),(11047,8667),(11048,8668),(11049,8669),(11051,8670),(11052,8671),(11053,8673),(11055,8676),(11056,8677),(11057,8678),(11058,8679),(11060,8680),(11061,8681),(11062,8683),(11064,8686),(11065,8687),(11066,8688),(11067,8689),(11069,8690),(11070,8691),(11072,8692),(11075,8693),(11076,8695),(11078,8699),(11079,8700),(11080,8701),(11081,8702),(11084,8703),(11085,8704),(11086,8705),(11087,8706),(11088,8707),(11089,8708),(11090,8709),(11091,8710),(11093,8712),(11094,8713),(11095,8714),(11096,8715),(11099,8716),(11100,8717),(11101,8719),(11102,8721),(11103,8722),(11104,8723),(11105,8724),(11106,8725),(11107,8726),(11109,8727),(11112,8728),(11113,8729),(11114,8731),(11117,8732),(11119,8734),(11120,8735),(11123,8736),(11124,8737),(11125,8739),(11130,8740),(11131,8742),(11132,8743),(11133,8744),(11136,8748),(11139,8749),(11140,8750),(11141,8751),(11142,8752),(11143,8753),(11144,8754),(11145,8755),(11150,8756),(11151,8757),(11152,8758),(11153,8759),(11159,8760),(11161,8761),(11162,8762),(11163,8763),(11165,8765),(11167,8766),(11168,8767),(11169,8769),(11170,8770),(11171,8771),(11172,8772),(11173,8773),(11174,8774),(11176,8775),(11177,8776),(11179,8778),(11181,8779),(11182,8780),(11183,8781),(11184,8782),(11185,8784),(11188,8785),(11189,8787),(11193,8790),(11194,8791),(11195,8792),(11196,8793),(11197,8794),(11199,8795),(11201,8796),(11203,8800),(11207,8801),(11208,8802),(11209,8803),(11210,8804),(11211,8805),(11212,8806),(11213,8807),(11214,8808),(11215,8809),(11216,8810),(11217,8811),(11222,8812),(11223,8813),(11224,8814),(11225,8815),(11231,8816),(11233,8817),(11234,8818),(11235,8819),(11237,8821),(11239,8822),(11240,8823),(11241,8825),(11242,8826),(11243,8827),(11244,8828),(11245,8829),(11248,8830),(11249,8832),(11250,8833),(11251,8834),(11252,8835),(11253,8836),(11254,8837),(11255,8838),(11259,8839),(11260,8840),(11261,8841),(11263,8843),(11264,8844),(11265,8845),(11266,8846),(11267,8847),(11268,8848),(11269,8849),(11270,8850),(11271,8851),(11272,8852),(11273,8853),(11274,8854),(11276,8855),(11277,8856),(11278,8857),(11280,8858),(11281,8859),(11282,8860),(11283,8861),(11284,8863),(11285,8864),(11286,8865),(11288,8867),(11289,8868),(11290,8869),(11291,8870),(11292,8871),(11293,8872),(11294,8873),(11295,8874),(11296,8875),(11297,8876),(11298,8877),(11299,8878),(11300,8879),(11301,8880),(11302,8881),(11303,8882),(11304,8883),(11305,8884),(11306,8885),(11307,8886),(11308,8887),(11309,8888),(11310,8889),(11311,8890),(11313,8891),(11315,8892),(11318,8893),(11319,8894),(11320,8895),(11324,8896),(11327,8897),(11328,8898),(11329,8899),(11331,8900),(11333,8901),(11334,8903),(11335,8904),(11336,8905),(11337,8906),(11338,8907),(11339,8908),(11340,8909),(11342,8910),(11345,8911),(11346,8912),(11348,8913),(11349,8914),(11350,8915),(11352,8917),(11353,8919),(11354,8921),(11357,8922),(11358,8923),(11359,8924),(11360,8925),(11364,8926),(11367,8927),(11370,8929),(11372,8933),(11374,8934),(11378,8937),(11379,8938),(11380,8939),(11381,8940),(11382,8941),(11383,8942),(11384,8943),(11385,8944),(11387,8945),(11390,8946),(11391,8947),(11392,8948),(11393,8949),(11394,8950),(11395,8951),(11398,8952),(11399,8955),(11400,8956),(11401,8957),(11402,8958),(11403,8959),(11404,8960),(11405,8962),(11406,8963),(11408,8965),(11409,8968),(11410,8969),(11411,8970),(11415,8971),(11416,8972),(11419,8973),(11420,8974),(11421,8975),(11422,8976),(11426,8978),(11428,8979),(11431,8980),(11432,8983),(11433,8984),(11436,8985),(11437,8987),(11438,8988),(11439,8989),(11440,8990),(11441,8991),(11442,8992),(11443,8993),(11444,8994),(11445,8995),(11447,8996),(11449,8997),(11451,8998),(11454,8999),(11455,9000),(11456,9001),(11457,9002),(11458,9003),(11463,9004),(11466,9005),(11467,9006),(11468,9007),(11470,9008),(11473,9009),(11474,9011),(11475,9012),(11476,9013),(11477,9014),(11478,9015),(11479,9016),(11480,9017),(11482,9018),(11485,9019),(11486,9020),(11488,9021),(11489,9022),(11490,9023),(11492,9025),(11493,9027),(11494,9029),(11496,9030),(11499,9031),(11500,9032),(11501,9033),(11502,9034),(11503,9035),(11504,9036),(11509,9037),(11512,9038),(11516,9040),(11518,9044),(11520,9045),(11522,9046),(11525,9047),(11526,9048),(11527,9050),(11528,9051),(11529,9052),(11530,9053),(11531,9054),(11533,9055),(11536,9056),(11537,9057),(11538,9058),(11542,9059),(11543,9060),(11546,9061),(11548,9062),(11551,9063),(11552,9064),(11554,9066),(11555,9067),(11559,9068),(11562,9069),(11563,9070),(11564,9072),(11565,9073),(11566,9074),(11567,9075),(11568,9076),(11570,9077),(11573,9078),(11574,9079),(11575,9080),(11576,9081),(11577,9082),(11578,9083),(11579,9084),(11580,9085),(11581,9086),(11584,9087),(11585,9088),(11589,9090),(11591,9094),(11592,9095),(11593,9096),(11594,9097),(11596,9100),(11599,9101),(11602,9102),(11603,9103),(11604,9105),(11605,9106),(11608,9107),(11609,9109),(11611,9110),(11615,9113),(11617,9114),(11618,9115),(11619,9116),(11620,9117),(11621,9118),(11622,9119),(11623,9120),(11626,9121),(11627,9122),(11630,9123),(11633,9124),(11634,9125),(11636,9127),(11637,9128),(11638,9129),(11639,9130),(11640,9132),(11641,9133),(11642,9134),(11643,9135),(11645,9138),(11646,9139),(11648,9140),(11650,9141),(11651,9142),(11652,9143),(11653,9144),(11654,9145),(11656,9146),(11658,9147),(11660,9148),(11661,9150),(11663,9153),(11664,9154),(11665,9155),(11666,9156),(11667,9157),(11668,9158),(11670,9159),(11672,9160),(11673,9162),(11674,9164),(11676,9165),(11677,9166),(11678,9167),(11679,9168),(11680,9169),(11682,9170),(11684,9171),(11686,9172),(11688,9173),(11689,9175),(11691,9178),(11692,9179),(11693,9180),(11694,9181),(11695,9182),(11696,9183),(11697,9184),(11698,9185),(11699,9186),(11700,9187),(11702,9188),(11703,9189),(11704,9190),(11705,9192),(11706,9193),(11707,9194),(11708,9196),(11709,9197),(11710,9198),(11711,9199),(11713,9200),(11714,9201),(11715,9202),(11717,9205),(11718,9206),(11719,9207),(11720,9209),(11721,9210),(11722,9212),(11724,9215),(11725,9216),(11726,9217),(11727,9218),(11728,9219),(11729,9220),(11730,9221),(11731,9222),(11737,9223),(11743,9224),(11747,9225),(11748,9226),(11749,9227),(11750,9228),(11751,9229),(11752,9231),(11753,9232),(11754,9233),(11755,9235),(11756,9236),(11757,9237),(11758,9238),(11759,9239),(11760,9241),(11761,9242),(11762,9243),(11763,9244),(11764,9245),(11765,9246),(11766,9247),(11769,9248),(11772,9249),(11773,9251),(11775,9253),(11776,9255),(11779,9257),(11780,9259),(11782,9262),(11783,9263),(11785,9264),(11786,9265),(11787,9266),(11788,9267),(11790,9268),(11792,9269),(11794,9273),(11795,9274),(11796,9275),(11797,9276),(11798,9277),(11799,9278),(11801,9279),(11803,9280),(11804,9282),(11805,9284),(11808,9285),(11809,9286),(11812,9287),(11815,9288),(11816,9290),(11817,9291),(11820,9292),(11821,9294),(11822,9295),(11824,9296),(11827,9297),(11829,9298),(11830,9300),(11832,9301),(11835,9304),(11837,9305),(11838,9306),(11839,9307),(11840,9308),(11841,9309),(11842,9310),(11845,9312),(11846,9313),(11847,9314),(11848,9315),(11849,9316),(11851,9317),(11853,9322),(11855,9323),(11856,9324),(11857,9325),(11860,9326),(11863,9327),(11864,9329),(11865,9330),(11866,9331),(11867,9332),(11868,9333),(11869,9334),(11870,9335),(11871,9336),(11872,9337),(11873,9338),(11874,9339),(11876,9340),(11877,9341),(11878,9342),(11879,9343),(11880,9344),(11881,9345),(11882,9346),(11883,9347),(11884,9348),(11885,9349),(11886,9350),(11887,9351),(11888,9352),(11889,9353),(11890,9354),(11891,9355),(11892,9356),(11893,9357),(11894,9358),(11896,9359),(11897,9360),(11898,9361),(11899,9362),(11901,9364),(11902,9365),(11904,9366),(11905,9367),(11906,9368),(11907,9369),(11908,9372),(11909,9375),(11910,9376),(11911,9377),(11912,9378),(11913,9379),(11914,9380),(11915,9381),(11916,9382),(11917,9383),(11918,9384),(11919,9385),(11921,9386),(11922,9387),(11923,9388),(11925,9389),(11926,9390),(11927,9391),(11928,9392),(11929,9393),(11930,9394),(11931,9395),(11932,9396),(11933,9397),(11934,9400),(11935,9401),(11936,9402),(11937,9403),(11938,9404),(11939,9405),(11940,9408),(11941,9409),(11942,9410),(11943,9411),(11944,9412),(11947,9413),(11948,9414),(11949,9415),(11950,9416),(11951,9417),(11954,9419),(11956,9421),(11958,9422),(11959,9423),(11963,9424),(11966,9425),(11967,9426),(11970,9427),(11975,9428),(11976,9430),(11980,9431),(11984,9432),(11988,9433),(11991,9434),(11992,9435),(11995,9436),(12000,9437),(12001,9439),(12005,9440),(12006,9441),(12007,9442),(12008,9443),(12012,9444),(12013,9445),(12014,9446),(12016,9447),(12017,9448),(12018,9449),(12022,9450),(12023,9451),(12024,9452),(12028,9453),(12032,9454),(12037,9455),(12039,9456),(12040,9458),(12044,9459),(12045,9460),(12046,9461),(12048,9462),(12050,9463),(12051,9464),(12053,9465),(12055,9468),(12056,9469),(12058,9470),(12059,9471),(12060,9472),(12061,9473),(12062,9474),(12063,9475),(12064,9476),(12067,9477),(12069,9479),(12072,9480),(12073,9481),(12074,9482),(12077,9483),(12078,9485),(12080,9486),(12081,9487),(12083,9488),(12084,9489),(12085,9490),(12086,9491),(12087,9492),(12088,9493),(12089,9494),(12090,9495),(12091,9496),(12092,9497),(12093,9498),(12094,9500),(12095,9502),(12096,9503),(12097,9504),(12098,9505),(12099,9506),(12100,9507),(12102,9509),(12103,9512),(12104,9513),(12105,9514),(12106,9515),(12107,9516),(12108,9517),(12109,9518),(12110,9519),(12111,9521),(12112,9524),(12113,9525),(12114,9526),(12116,9528),(12117,9529),(12118,9530),(12119,9531),(12122,9532),(12123,9534),(12124,9537),(12125,9538),(12126,9539),(12127,9540),(12128,9541),(12129,9542),(12131,9543),(12133,9544),(12134,9546),(12135,9548),(12136,9549),(12137,9550),(12138,9551),(12139,9552),(12140,9553),(12144,9554),(12145,9555),(12147,9556),(12148,9557),(12149,9558),(12153,9559),(12154,9560),(12155,9561),(12159,9562),(12160,9563),(12161,9564),(12163,9565),(12164,9567),(12165,9568),(12166,9569),(12167,9570),(12168,9571),(12169,9572),(12170,9573),(12171,9574),(12172,9575),(12173,9576),(12174,9577),(12175,9578),(12176,9579),(12179,9580),(12181,9582),(12182,9583),(12184,9584),(12185,9585),(12186,9586),(12187,9587),(12188,9588),(12189,9589),(12190,9590),(12191,9591),(12192,9592),(12193,9593),(12194,9594),(12195,9595),(12196,9596),(12197,9597),(12200,9598),(12203,9600),(12205,9602),(12206,9603),(12208,9604),(12209,9605),(12210,9606),(12211,9607),(12212,9608),(12213,9609),(12214,9610),(12215,9612),(12216,9613),(12217,9614),(12218,9615),(12219,9616),(12220,9617),(12221,9618),(12223,9620),(12224,9621),(12225,9622),(12226,9623),(12227,9624),(12228,9625),(12231,9626),(12234,9628),(12236,9630),(12237,9631),(12239,9632),(12240,9633),(12241,9634),(12242,9635),(12243,9636),(12244,9637),(12245,9638),(12246,9639),(12247,9641),(12248,9642),(12249,9643),(12250,9644),(12251,9647),(12252,9648),(12253,9649),(12254,9650),(12255,9651),(12256,9652),(12257,9653),(12260,9655),(12261,9656),(12263,9657),(12266,9658),(12267,9659),(12268,9660),(12269,9661),(12270,9662),(12271,9664),(12274,9665),(12275,9666),(12278,9667),(12279,9668),(12282,9670),(12283,9671),(12288,9672),(12293,9674),(12295,9677),(12296,9678),(12297,9679),(12298,9681),(12299,9683),(12300,9684),(12301,9687),(12302,9688),(12303,9689),(12304,9690),(12305,9691),(12306,9692),(12307,9693),(12308,9694),(12309,9695),(12310,9696),(12311,9697),(12312,9698),(12313,9699),(12314,9700),(12315,9701),(12316,9702),(12317,9703),(12321,9704),(12322,9705),(12325,9706),(12326,9707),(12328,9708),(12329,9709),(12330,9710),(12331,9711),(12335,9712),(12336,9713),(12338,9714),(12339,9715),(12340,9716),(12341,9717),(12342,9718),(12343,9719),(12344,9720),(12345,9721),(12346,9722),(12347,9723),(12348,9726),(12349,9727),(12350,9728),(12351,9729),(12352,9732),(12353,9733),(12354,9734),(12355,9735),(12356,9736),(12357,9737),(12358,9738),(12359,9739),(12360,9740),(12361,9741),(12362,9742),(12363,9743),(12366,9744),(12368,9745),(12369,9746),(12370,9747),(12371,9748),(12372,9751),(12373,9752),(12374,9753),(12375,9754),(12376,9755),(12377,9756),(12378,9757),(12379,9758),(12380,9759),(12381,9760),(12382,9761),(12383,9762),(12386,9763),(12387,9764),(12388,9766),(12389,9767),(12390,9768),(12391,9769),(12392,9771),(12393,9772),(12394,9773),(12395,9774),(12396,9776),(12397,9777),(12398,9778),(12399,9779),(12400,9780),(12401,9781),(12402,9782),(12403,9783),(12404,9784),(12407,9785),(12409,9786),(12410,9788),(12411,9789),(12412,9791),(12413,9793),(12414,9794),(12415,9795),(12416,9796),(12417,9797),(12418,9798),(12421,9799),(12422,9800),(12423,9801),(12424,9802),(12425,9804),(12426,9806),(12427,9807),(12428,9809),(12432,9810),(12437,9811),(12439,9812),(12440,9814),(12441,9816),(12442,9817),(12443,9818),(12444,9819),(12445,9820),(12446,9821),(12450,9822),(12451,9823),(12452,9824),(12453,9827),(12454,9828),(12457,9829),(12460,9830),(12463,9832),(12464,9835),(12465,9836),(12466,9837),(12470,9838),(12471,9839),(12472,9840),(12476,9842),(12477,9843),(12479,9844),(12480,9845),(12481,9846),(12482,9847),(12483,9848),(12484,9849),(12485,9850),(12486,9851),(12487,9852),(12488,9853),(12489,9854),(12490,9855),(12491,9856),(12492,9857),(12495,9858),(12497,9860),(12498,9861),(12499,9862),(12500,9865),(12501,9866),(12502,9867),(12503,9869),(12504,9870),(12505,9871),(12506,9872),(12507,9873),(12508,9874),(12513,9875),(12515,9876),(12516,9878),(12517,9879),(12519,9881),(12520,9882),(12524,9883),(12526,9884),(12527,9885),(12528,9886),(12529,9887),(12530,9888),(12531,9889),(12532,9890),(12537,9891),(12540,9892),(12541,9894),(12543,9896),(12544,9897),(12545,9898),(12546,9899),(12547,9900),(12548,9901),(12549,9902),(12554,9903),(12555,9904),(12557,9905),(12558,9906),(12559,9908),(12560,9910),(12562,9914),(12563,9915),(12567,9916),(12569,9917),(12570,9918),(12574,9920),(12575,9921),(12576,9922),(12577,9923),(12579,9924),(12580,9925),(12581,9927),(12582,9930),(12583,9931),(12584,9932),(12585,9933),(12586,9934),(12590,9935),(12591,9936),(12594,9937),(12595,9938),(12598,9939),(12601,9940),(12602,9942),(12603,9943),(12604,9945),(12605,9946),(12607,9947),(12608,9948),(12609,9949),(12610,9950),(12613,9951),(12614,9952),(12618,9954),(12619,9956),(12620,9959),(12621,9960),(12622,9961),(12623,9962),(12624,9963),(12625,9964),(12626,9965),(12627,9966),(12628,9969),(12629,9970),(12630,9971),(12631,9972),(12632,9973),(12633,9974),(12635,9975),(12636,9978),(12637,9979),(12638,9980),(12639,9981),(12640,9982),(12641,9983),(12642,9984),(12647,9986),(12649,9988),(12650,9991),(12651,9992),(12653,9996),(12654,9997),(12655,9998),(12656,9999),(12657,10000),(12658,10001),(12659,10002),(12660,10003),(12662,10004),(12663,10006),(12664,10007),(12665,10008),(12666,10009),(12667,10010),(12669,10012),(12670,10014),(12671,10016),(12672,10018),(12675,10021),(12679,10022),(12680,10023),(12683,10024),(12684,10025),(12685,10026),(12686,10028),(12687,10029),(12688,10030),(12689,10031),(12690,10032),(12692,10033),(12694,10034),(12696,10035),(12697,10037),(12698,10038),(12699,10039),(12700,10040),(12701,10041),(12702,10042),(12703,10043),(12704,10045),(12705,10046),(12707,10048),(12708,10049),(12709,10050),(12710,10051),(12711,10052),(12712,10054),(12713,10055),(12714,10056),(12715,10057),(12720,10058),(12721,10059),(12722,10060),(12723,10061),(12729,10062),(12731,10063),(12732,10064),(12733,10065),(12735,10067),(12737,10068),(12738,10069),(12739,10072),(12740,10073),(12741,10074),(12742,10075),(12743,10076),(12744,10077),(12745,10078),(12746,10079),(12747,10080),(12748,10081),(12749,10082),(12750,10083),(12751,10084),(12752,10085),(12753,10086),(12754,10087),(12755,10088),(12756,10089),(12757,10090),(12758,10092),(12763,10093),(12764,10094),(12765,10095),(12766,10096),(12772,10097),(12775,10098),(12776,10099),(12777,10100),(12778,10101),(12779,10103),(12780,10104),(12781,10105),(12782,10106),(12783,10107),(12784,10108),(12786,10109),(12787,10110),(12789,10112),(12791,10113),(12792,10114),(12793,10115),(12794,10116),(12795,10117),(12796,10118),(12797,10119),(12798,10120),(12799,10121),(12800,10123),(12801,10124),(12802,10125),(12803,10126),(12804,10127),(12805,10129),(12806,10130),(12807,10131),(12808,10132),(12809,10133),(12810,10134),(12811,10136),(12814,10137),(12815,10140),(12816,10143),(12817,10144),(12818,10145),(12819,10146),(12820,10147),(12821,10148),(12822,10149),(12823,10150),(12824,10151),(12829,10152),(12830,10153),(12831,10154),(12832,10155),(12838,10156),(12840,10157),(12841,10158),(12842,10159),(12844,10161),(12846,10162),(12847,10163),(12848,10165),(12849,10166),(12850,10167),(12851,10168),(12852,10169),(12853,10170),(12855,10171),(12856,10172),(12858,10174),(12860,10175),(12861,10176),(12862,10177),(12863,10178),(12864,10179),(12865,10180),(12866,10181),(12867,10182),(12868,10184),(12869,10185),(12870,10186),(12871,10187),(12872,10188),(12873,10189),(12874,10190),(12875,10191),(12876,10192),(12877,10194),(12878,10196),(12881,10197),(12882,10199),(12883,10203),(12884,10204),(12885,10205),(12886,10206),(12887,10207),(12888,10208),(12889,10209),(12890,10210),(12891,10211),(12892,10212),(12893,10213),(12894,10214),(12895,10215),(12896,10216),(12899,10217),(12901,10219),(12902,10221),(12903,10222),(12904,10223),(12905,10224),(12906,10225),(12907,10226),(12909,10227),(12910,10228),(12911,10229),(12916,10230),(12918,10231),(12919,10232),(12920,10233),(12921,10234),(12922,10235),(12923,10236),(12924,10237),(12925,10238),(12926,10239),(12929,10240),(12932,10241),(12937,10243),(12939,10246),(12942,10247),(12943,10248),(12944,10249),(12947,10250),(12948,10251),(12949,10252),(12951,10253),(12952,10255),(12954,10256),(12955,10257),(12956,10258),(12957,10259),(12958,10260),(12959,10261),(12960,10262),(12961,10263),(12962,10264),(12963,10265),(12964,10266),(12965,10267),(12966,10268),(12967,10269),(12968,10270),(12969,10271),(12970,10273),(12971,10274),(12974,10275),(12978,10276),(12980,10277),(12983,10278),(12984,10279),(12985,10280),(12986,10281),(12987,10282),(12988,10283),(12989,10284),(12993,10285),(12994,10286),(13002,10288),(13004,10292),(13007,10293),(13008,10295),(13009,10296),(13010,10299),(13011,10300),(13012,10301),(13013,10302),(13014,10303),(13016,10304),(13018,10305),(13019,10306),(13020,10307),(13021,10308),(13022,10309),(13023,10310),(13024,10311),(13027,10312),(13030,10313),(13031,10314),(13032,10315),(13033,10316),(13036,10317),(13039,10319),(13040,10320),(13041,10321),(13042,10322),(13045,10323),(13046,10325),(13047,10327),(13048,10328),(13049,10329),(13051,10330),(13052,10332),(13053,10333),(13054,10334),(13055,10336),(13056,10337),(13057,10338),(13058,10339),(13063,10340),(13064,10341),(13065,10342),(13067,10343),(13068,10345),(13069,10346),(13070,10347),(13071,10348),(13072,10349),(13073,10350),(13074,10351),(13075,10352),(13076,10353),(13077,10354),(13078,10355),(13079,10356),(13080,10358),(13081,10359),(13082,10360),(13083,10361),(13084,10362),(13085,10363),(13086,10364),(13087,10365),(13088,10367),(13089,10368),(13090,10369),(13091,10370),(13092,10371),(13093,10372),(13094,10373),(13095,10374),(13096,10375),(13097,10376),(13098,10378),(13099,10379),(13100,10380),(13101,10381),(13102,10382),(13103,10383),(13104,10384),(13105,10386),(13106,10387),(13107,10388),(13108,10389),(13109,10390),(13110,10393),(13111,10394),(13112,10395),(13113,10396),(13115,10398),(13119,10400),(13120,10401),(13121,10402),(13122,10403),(13123,10404),(13124,10405),(13125,10406),(13126,10407),(13128,10408),(13129,10409),(13130,10410),(13131,10411),(13132,10412),(13133,10413),(13134,10415),(13136,10416),(13137,10417),(13138,10418),(13139,10419),(13140,10420),(13141,10421),(13144,10422),(13147,10423),(13148,10424),(13149,10425),(13152,10426),(13155,10427),(13156,10429),(13157,10430),(13158,10431),(13159,10432),(13160,10433),(13161,10434),(13162,10435),(13163,10436),(13164,10437),(13165,10438),(13166,10439),(13167,10440),(13168,10441),(13169,10442),(13170,10443),(13171,10444),(13172,10445),(13173,10446),(13174,10447),(13175,10448),(13176,10449),(13177,10450),(13178,10451),(13179,10452),(13181,10454),(13182,10455),(13183,10456),(13184,10457),(13185,10458),(13186,10459),(13187,10460),(13188,10461),(13189,10463),(13190,10465),(13191,10467),(13192,10468),(13193,10469),(13194,10470),(13195,10471),(13196,10472),(13197,10473),(13198,10474),(13202,10475),(13203,10476),(13204,10477),(13208,10478),(13210,10480),(13211,10483),(13212,10484),(13213,10485),(13214,10486),(13215,10487),(13216,10488),(13220,10489),(13221,10490),(13222,10491),(13223,10492),(13224,10493),(13225,10494),(13226,10496),(13227,10497),(13228,10498),(13231,10499),(13234,10501),(13235,10502),(13236,10503),(13237,10504),(13239,10505),(13240,10506),(13243,10507),(13244,10508),(13245,10509),(13246,10510),(13247,10511),(13249,10512),(13250,10513),(13253,10514),(13254,10516),(13255,10517),(13256,10518),(13257,10519),(13258,10520),(13261,10521),(13262,10522),(13263,10524),(13265,10525),(13267,10528),(13268,10529),(13269,10530),(13270,10531),(13271,10532),(13272,10533),(13273,10534),(13278,10535),(13279,10536),(13280,10537),(13286,10538),(13288,10539),(13289,10540),(13290,10541),(13292,10543),(13294,10544),(13295,10545),(13296,10548),(13297,10549),(13298,10550),(13299,10551),(13300,10552),(13301,10553),(13302,10554),(13303,10555),(13306,10556),(13309,10557),(13314,10559),(13315,10561),(13318,10562),(13319,10564),(13320,10565),(13321,10566),(13322,10567),(13323,10568),(13324,10569),(13325,10570),(13329,10571),(13330,10572),(13331,10573),(13333,10575),(13334,10576),(13335,10577),(13336,10578),(13337,10579),(13338,10580),(13339,10581),(13340,10582),(13341,10583),(13342,10584),(13343,10585),(13344,10586),(13346,10587),(13347,10588),(13348,10589),(13350,10590),(13351,10591),(13352,10592),(13353,10593),(13354,10595),(13355,10596),(13356,10597),(13358,10599),(13359,10600),(13360,10601),(13363,10602),(13367,10603),(13369,10604),(13370,10605),(13371,10606),(13372,10607),(13373,10608),(13374,10609),(13375,10610),(13376,10611),(13377,10612),(13378,10613),(13379,10614),(13381,10615),(13384,10616),(13385,10617),(13387,10618),(13388,10619),(13390,10621),(13391,10624),(13392,10625),(13393,10626),(13394,10627),(13396,10628),(13398,10630),(13399,10631),(13400,10632),(13401,10633),(13404,10634),(13405,10637),(13407,10638),(13408,10639),(13409,10640),(13410,10641),(13411,10642),(13412,10643),(13413,10644),(13414,10645),(13415,10646),(13418,10647),(13419,10648),(13420,10649),(13421,10650),(13422,10651),(13423,10652),(13424,10653),(13425,10654),(13426,10655),(13427,10656),(13428,10657),(13429,10658),(13431,10660),(13432,10661),(13433,10662),(13434,10663),(13435,10664),(13436,10665),(13437,10666),(13438,10667),(13439,10668),(13440,10669),(13441,10670),(13442,10671),(13443,10672),(13444,10673),(13445,10674),(13446,10676),(13447,10677),(13450,10678),(13451,10679),(13452,10680),(13453,10681),(13454,10682),(13455,10683),(13456,10684),(13457,10685),(13458,10686),(13459,10687),(13460,10688),(13461,10689),(13462,10690),(13463,10691),(13464,10692),(13465,10693),(13466,10694),(13470,10695),(13471,10696),(13472,10697),(13473,10698),(13477,10699),(13480,10700),(13481,10701),(13482,10702),(13484,10703),(13487,10704),(13488,10706),(13489,10707),(13490,10708),(13491,10709),(13492,10710),(13496,10711),(13499,10712),(13503,10714),(13504,10717),(13505,10718),(13506,10719),(13510,10720),(13511,10721),(13512,10722),(13513,10723),(13514,10724),(13516,10726),(13517,10727),(13518,10729),(13521,10731),(13522,10732),(13523,10733),(13525,10734),(13528,10735),(13529,10736),(13530,10737),(13532,10739),(13533,10740),(13534,10742),(13535,10746),(13538,10747),(13539,10749),(13540,10752),(13541,10753),(13542,10754),(13543,10755),(13546,10756),(13547,10757),(13549,10758),(13553,10764),(13554,10765),(13556,10766),(13558,10767),(13559,10768),(13562,10769),(13563,10771),(13564,10772),(13565,10773),(13569,10774),(13570,10783),(13571,10784),(13572,10785),(13577,10786),(13578,10790),(13579,10792),(13581,10795),(13582,10796),(13584,10797),(13586,10798),(13588,10799),(13590,10800),(13592,10803),(13594,10804),(13595,10805),(13596,10806),(13597,10807),(13598,10808),(13600,10809),(13601,10811),(13602,10812),(13603,10813),(13605,10814),(13607,10815),(13608,10817),(13609,10818),(13611,10819),(13612,10820),(13615,10821),(13616,10823),(13618,10824),(13619,10826),(13620,10827),(13621,10828),(13623,10829),(13624,10830),(13627,10831),(13629,10832),(13631,10833),(13632,10834),(13633,10835),(13635,10836),(13637,10838),(13638,10840),(13639,10841),(13640,10842),(13641,10843),(13643,10844),(13644,10846),(13646,10847),(13647,10848),(13648,10849),(13650,10850),(13652,10852),(13653,10853),(13655,10854),(13657,10855),(13659,10857),(13660,10858),(13661,10859),(13664,10861),(13665,10863),(13667,10867),(13668,10868),(13670,10869),(13671,10870),(13672,10871),(13673,10872),(13674,10873),(13675,10874),(13676,10875),(13677,10876),(13678,10877),(13679,10878),(13680,10879),(13681,10880),(13682,10881),(13683,10882),(13684,10883),(13685,10884),(13686,10885),(13687,10886),(13689,10888),(13690,10890),(13691,10891),(13692,10892),(13693,10893),(13694,10894),(13695,10895),(13696,10896),(13697,10897),(13698,10898),(13699,10899),(13700,10900),(13701,10901),(13702,10902),(13703,10903),(13704,10904),(13705,10905),(13706,10906),(13707,10907),(13708,10908),(13709,10909),(13710,10910),(13711,10911),(13712,10912),(13713,10913),(13714,10914),(13715,10915),(13716,10916),(13718,10918),(13719,10919),(13720,10920),(13721,10921),(13722,10922),(13723,10923),(13724,10925),(13725,10926),(13726,10927),(13727,10928),(13728,10929),(13729,10930),(13730,10931),(13731,10932),(13732,10933),(13733,10934),(13734,10935),(13735,10936),(13736,10937),(13737,10938),(13738,10939),(13739,10940),(13740,10941),(13741,10942),(13742,10943),(13743,10944),(13744,10945),(13745,10946),(13746,10947),(13747,10948),(13748,10949),(13749,10950),(13750,10951),(13751,10952),(13752,10953),(13753,10954),(13754,10955),(13755,10956),(13756,10957),(13757,10958),(13758,10959),(13759,10960),(13760,10961),(13761,10962),(13762,10963),(13763,10964),(13764,10965),(13765,10966),(13766,10967),(13767,10968),(13768,10969),(13769,10970),(13770,10971),(13771,10972),(13772,10973),(13773,10974),(13774,10975),(13775,10976),(13776,10977),(13777,10978),(13778,10979),(13779,10980),(13780,10981),(13781,10982),(13782,10983),(13783,10984),(13784,10985),(13785,10986),(13786,10987),(13787,10988),(13788,10989),(13789,10990),(13790,10991),(13791,10992),(13792,10993),(13793,10994),(13794,10995),(13795,10996),(13796,10997),(13797,10998),(13798,10999),(13799,11000),(13800,11001),(13801,11002),(13802,11003),(13803,11004),(13804,11005),(13805,11006),(13806,11007),(13807,11008),(13808,11009),(13809,11010),(13810,11011),(13811,11012),(13812,11013),(13813,11014),(13814,11015),(13815,11016),(13816,11017),(13817,11018),(13818,11019),(13819,11020),(13820,11021),(13821,11022),(13822,11023),(13823,11024),(13824,11025),(13825,11026),(13826,11027),(13827,11028),(13828,11029),(13829,11030),(13830,11031),(13831,11032),(13832,11033),(13833,11034),(13834,11035),(13835,11036),(13836,11037),(13837,11038),(13838,11039),(13839,11040),(13840,11041),(13841,11042),(13842,11043),(13843,11044),(13844,11045),(13845,11046),(13846,11047),(13847,11048),(13848,11049),(13849,11050),(13850,11051),(13851,11052),(13852,11053),(13853,11054),(13854,11055),(13855,11056),(13856,11057),(13857,11058),(13858,11059),(13859,11060),(13860,11061),(13862,11064),(13863,11065),(13864,11066),(13865,11067),(13866,11068),(13867,11069),(13868,11070),(13869,11071),(13870,11072),(13871,11073),(13877,11074),(13878,11075),(13879,11076),(13880,11077),(13881,11078),(13882,11079),(13883,11080),(13884,11081),(13885,11082),(13886,11083),(13887,11084),(13888,11085),(13889,11086),(13890,11087),(13891,11088),(13892,11089),(13893,11090),(13894,11091),(13895,11092),(13896,11093),(13897,11094),(13898,11095),(13899,11096),(13900,11097),(13901,11098),(13902,11099),(13903,11100),(13904,11101),(13905,11102),(13906,11103),(13907,11104),(13908,11105),(13909,11106),(13910,11107),(13911,11108),(13912,11109),(13913,11110),(13914,11111),(13915,11112),(13916,11113),(13917,11114),(13918,11115),(13919,11116),(13920,11117),(13921,11118),(13922,11119),(13923,11120),(13924,11121),(13925,11122),(13926,11123),(13927,11124),(13928,11125),(13929,11126),(13930,11127),(13931,11128),(13932,11129),(13933,11130),(13934,11131),(13935,11132),(13936,11133),(13937,11134),(13938,11135),(13939,11136),(13940,11137),(13941,11138),(13942,11139),(13943,11140),(13944,11141),(13945,11142),(13946,11143),(13947,11144),(13948,11146),(13949,11147),(13950,11148),(13951,11149),(13952,11150),(13953,11151),(13954,11152),(13955,11153),(13956,11154),(13957,11155),(13958,11156),(13959,11157),(13960,11158),(13961,11159),(13962,11160),(13963,11161),(13964,11162),(13965,11163),(13966,11164),(13967,11165),(13968,11166),(13969,11168),(13970,11169),(13971,11170),(13972,11171),(13973,11172),(13974,11173),(13975,11174),(13976,11175),(13977,11176),(13978,11177),(13979,11178),(13980,11179),(13981,11180),(13982,11181),(13983,11182),(13984,11183),(13985,11184),(13986,11185),(13987,11186),(13988,11187),(13989,11188),(13990,11189),(13991,11190),(13992,11191),(13993,11192),(13994,11193),(13995,11194),(13996,11195),(13997,11196),(13998,11197),(13999,11198),(14000,11199),(14001,11200),(14002,11201),(14003,11202),(14004,11203),(14005,11204),(14006,11205),(14007,11206),(14008,11207),(14009,11208),(14010,11209),(14011,11210),(14012,11211),(14013,11212),(14014,11213),(14015,11214),(14016,11215),(14017,11216),(14018,11217),(14019,11218),(14020,11219),(14021,11220),(14022,11221),(14023,11222),(14024,11223),(14025,11224),(14026,11225),(14027,11226),(14028,11227),(14029,11228),(14030,11229),(14031,11230),(14032,11231),(14033,11232),(14034,11233),(14035,11234),(14036,11235),(14037,11236),(14038,11237),(14039,11238),(14040,11239),(14041,11240),(14042,11241),(14043,11242),(14044,11243),(14045,11244),(14046,11245),(14047,11246),(14048,11247),(14049,11248),(14050,11249),(14051,11250),(14052,11251),(14053,11252),(14054,11253),(14055,11254),(14056,11255),(14057,11256),(14058,11257),(14059,11258),(14060,11259),(14061,11260),(14062,11261),(14063,11262),(14064,11263),(14065,11264),(14066,11265),(14067,11267),(14068,11268),(14069,11269),(14070,11270),(14071,11271),(14072,11272),(14073,11273),(14074,11274),(14075,11275),(14076,11276),(14077,11277),(14078,11278),(14079,11280),(14080,11281),(14081,11283),(14082,11284),(14083,11285),(14084,11286),(14085,11287),(14086,11288),(14087,11289),(14088,11290),(14089,11292),(14090,11293),(14091,11294),(14092,11295),(14093,11296),(14094,11298),(14095,11299),(14096,11301),(14097,11302),(14098,11304),(14099,11305),(14100,11306),(14101,11307),(14102,11308),(14103,11309),(14104,11310),(14105,11311),(14106,11312),(14107,11313),(14108,11314),(14109,11315),(14110,11316),(14111,11317),(14112,11318),(14113,11319),(14114,11320),(14115,11322),(14116,11323),(14117,11324),(14118,11325),(14119,11326),(14120,11327),(14121,11328),(14122,11329),(14123,11330),(14124,11331),(14125,11332),(14126,11333),(14127,11334),(14128,11335),(14129,11336),(14130,11337),(14131,11338),(14132,11340),(14133,11341),(14134,11342),(14135,11343),(14136,11344),(14137,11345),(14138,11346),(14139,11347),(14140,11348),(14141,11349),(14142,11351),(14143,11352),(14144,11353),(14145,11354),(14146,11355),(14147,11356),(14148,11357),(14149,11358),(14150,11360),(14151,11361),(14152,11362),(14153,11363),(14154,11364),(14155,11366),(14156,11367),(14157,11368),(14158,11369),(14159,11370),(14160,11371),(14161,11372),(14162,11373),(14163,11374),(14164,11375),(14165,11376),(14166,11377),(14167,11379),(14168,11380),(14169,11381),(14170,11382),(14171,11383),(14172,11384),(14173,11385),(14174,11386),(14175,11387),(14177,11389),(14178,11390),(14179,11391),(14180,11392),(14181,11393),(14182,11394),(14183,11395),(14184,11396),(14185,11397),(14186,11398),(14187,11399),(14188,11400),(14189,11401),(14190,11402),(14191,11403),(14192,11404),(14193,11406),(14194,11408),(14195,11409),(14196,11410),(14197,11411),(14198,11412),(14199,11413),(14200,11414),(14201,11415),(14202,11416),(14203,11417),(14204,11418),(14205,11419),(14206,11420),(14207,11421),(14208,11422),(14209,11423),(14210,11424),(14211,11425),(14212,11426),(14213,11427),(14214,11428),(14215,11429),(14216,11430),(14217,11431),(14218,11432),(14219,11433),(14220,11434),(14221,11435),(14222,11436),(14223,11437),(14224,11438),(14225,11439),(14226,11440),(14227,11442),(14228,11443),(14229,11444),(14230,11445),(14231,11446),(14232,11447),(14233,11448),(14234,11449),(14235,11450),(14236,11451),(14237,11452),(14238,11453),(14239,11454),(14240,11455),(14241,11456),(14242,11457),(14243,11459),(14244,11460),(14245,11461),(14246,11462),(14247,11463),(14248,11465),(14249,11466),(14250,11467),(14251,11468),(14252,11469),(14253,11470),(14254,11471),(14255,11472),(14256,11473),(14257,11475),(14258,11476),(14259,11477),(14260,11478),(14261,11479),(14262,11480),(14263,11481),(14264,11482),(14265,11484),(14266,11485),(14267,11486),(14268,11487),(14269,11488),(14270,11489),(14271,11490),(14272,11491),(14273,11492),(14274,11493),(14275,11494),(14276,11495),(14277,11496),(14278,11497),(14279,11498),(14280,11499),(14281,11500),(14282,11501),(14283,11502),(14284,11503),(14285,11504),(14286,11505),(14287,11506),(14288,11507),(14289,11508),(14290,11509),(14291,11510),(14292,11511),(14293,11512),(14294,11515),(14295,11516),(14296,11517),(14297,11518),(14298,11519),(14299,11520),(14300,11521),(14301,11522),(14302,11523),(14303,11525),(14304,11526),(14305,11527),(14306,11528),(14307,11529),(14308,11530),(14309,11531),(14310,11532),(14311,11534),(14312,11535),(14313,11536),(14314,11537),(14315,11538),(14316,11539),(14317,11540),(14318,11542),(14319,11543),(14320,11544),(14321,11545),(14322,11546),(14323,11547),(14324,11548),(14325,11549),(14326,11550),(14327,11551),(14328,11552),(14329,11553),(14330,11554),(14331,11555),(14332,11556),(14333,11557),(14334,11558),(14335,11559),(14336,11560),(14337,11561),(14338,11563),(14339,11564),(14340,11565),(14341,11566),(14342,11567),(14343,11568),(14344,11569),(14345,11570),(14346,11571),(14347,11572),(14348,11573),(14349,11574),(14350,11575),(14351,11576),(14352,11577),(14353,11578),(14354,11579),(14355,11580),(14356,11581),(14357,11582),(14358,11583),(14359,11584),(14360,11585),(14361,11586),(14362,11587),(14363,11588),(14364,11589),(14365,11590),(14366,11591),(14367,11592),(14368,11593),(14369,11594),(14370,11595),(14371,11596),(14372,11597),(14373,11598),(14374,11601),(14375,11602),(14376,11603),(14377,11604),(14378,11605),(14379,11606),(14380,11607),(14381,11608),(14382,11609),(14383,11611),(14384,11612),(14385,11613),(14386,11614),(14387,11615),(14388,11616),(14389,11617),(14390,11618),(14391,11619),(14392,11622),(14393,11623),(14394,11624),(14396,11626),(14397,11628),(14398,11629),(14399,11630),(14400,11631),(14401,11632),(14402,11633),(14403,11634),(14404,11635),(14405,11636),(14406,11637),(14407,11638),(14408,11639),(14409,11641),(14410,11643),(14411,11644),(14412,11646),(14413,11647),(14414,11649),(14415,11650),(14416,11652),(14417,11653),(14418,11654),(14419,11655),(14420,11657),(14421,11658),(14422,11659),(14423,11660),(14424,11661),(14425,11662),(14426,11663),(14427,11664),(14428,11665),(14429,11667),(14430,11668),(14431,11669),(14432,11670),(14433,11672),(14434,11673),(14435,11674),(14436,11675),(14437,11676),(14438,11678),(14439,11679),(14440,11680),(14441,11681),(14442,11682),(14443,11683),(14444,11684),(14445,11685),(14446,11686),(14447,11688),(14448,11689),(14449,11690),(14450,11691),(14451,11693),(14452,11694),(14453,11695),(14454,11696),(14455,11698),(14456,11699),(14457,11700),(14458,11701),(14459,11703),(14460,11704),(14461,11705),(14462,11706),(14463,11707),(14464,11709),(14465,11710),(14466,11711),(14467,11712),(14468,11713),(14469,11715),(14470,11716),(14471,11718),(14472,11719),(14473,11721),(14474,11722),(14475,11723),(14476,11724),(14477,11725),(14478,11726),(14479,11727),(14480,11728),(14481,11729),(14482,11730),(14483,11731),(14484,11732),(14485,11733),(14486,11734),(14487,11735),(14488,11736),(14489,11738),(14490,11739),(14491,11740),(14492,11741),(14493,11742),(14494,11743),(14495,11744),(14496,11746),(14497,11747),(14498,11748),(14499,11749),(14500,11750),(14501,11751),(14502,11753),(14503,11754),(14504,11755),(14505,11756),(14506,11757),(14508,11759),(14509,11760),(14510,11761),(14511,11763),(14512,11764),(14513,11765),(14514,11767),(14515,11768),(14516,11769),(14517,11772),(14518,11773),(14519,11774),(14520,11775),(14521,11776),(14522,11777),(14523,11778),(14524,11779),(14525,11780),(14526,11781),(14527,11782),(14528,11783),(14529,11784),(14530,11785),(14531,11787),(14532,11788),(14533,11789),(14534,11790),(14535,11791),(14536,11792),(14537,11793),(14538,11794),(14539,11795),(14540,11796),(14541,11797),(14542,11798),(14544,11800),(14545,11801),(14546,11802),(14547,11805),(14548,11806),(14549,11807),(14550,11808),(14551,11809),(14552,11810),(14553,11811),(14554,11812),(14555,11813),(14556,11814),(14557,11815),(14558,11816),(14559,11818),(14560,11819),(14561,11820),(14562,11821),(14563,11822),(14564,11823),(14565,11824),(14566,11825),(14567,11826),(14569,11828),(14570,11829),(14571,11830),(14572,11832),(14573,11833),(14574,11834),(14575,11835),(14576,11836),(14577,11837),(14578,11838),(14579,11840),(14580,11841),(14581,11842),(14582,11844),(14583,11845),(14584,11846),(14585,11848),(14586,11849),(14587,11850),(14588,11852),(14589,11853),(14590,11854),(14591,11855),(14592,11856),(14593,11857),(14594,11858),(14595,11859),(14596,11860),(14597,11861),(14598,11862),(14599,11863),(14600,11864),(14601,11865),(14602,11866),(14603,11867),(14604,11869),(14605,11870),(14606,11871),(14607,11872),(14608,11873),(14609,11874),(14610,11876),(14611,11877),(14612,11878),(14613,11879),(14614,11880),(14615,11881),(14616,11882),(14617,11883),(14618,11884),(14619,11885),(14620,11886),(14621,11887),(14622,11888),(14623,11889),(14624,11890),(14625,11891),(14626,11892),(14627,11893),(14628,11894),(14629,11895),(14630,11896),(14631,11897),(14632,11898),(14633,11899),(14634,11900),(14635,11901),(14636,11902),(14637,11903),(14638,11904),(14639,11905),(14640,11906),(14641,11907),(14642,11908),(14643,11909),(14644,11910),(14645,11911),(14646,11912),(14647,11913),(14648,11914),(14649,11915),(14650,11916),(14651,11917),(14652,11918),(14653,11919),(14654,11920),(14655,11921),(14656,11922),(14657,11923),(14658,11924),(14659,11925),(14660,11926),(14661,11927),(14662,11928),(14663,11929),(14664,11930),(14665,11931),(14666,11932),(14667,11933),(14668,11934),(14669,11935),(14670,11936),(14671,11937),(14672,11938),(14673,11939),(14674,11940),(14675,11941),(14676,11942),(14677,11943),(14678,11944),(14679,11945),(14680,11946),(14681,11947),(14682,11948),(14683,11949),(14684,11951),(14685,11952),(14686,11953),(14687,11954),(14688,11955),(14689,11956),(14690,11958),(14691,11959),(14692,11960),(14693,11961),(14694,11962),(14695,11963),(14696,11964),(14697,11965),(14698,11966),(14699,11967),(14700,11969),(14701,11970),(14702,11971),(14703,11972),(14704,11973),(14705,11975),(14706,11977),(14707,11978),(14708,11979),(14709,11980),(14710,11981),(14711,11982),(14712,11984),(14713,11985),(14714,11986),(14715,11987),(14716,11988),(14717,11989),(14718,11990),(14719,11991),(14720,11992),(14721,11993),(14722,11994),(14723,11995),(14724,11996),(14725,11997),(14726,11998),(14727,11999),(14728,12000),(14729,12001),(14730,12002),(14731,12003),(14732,12004),(14733,12005),(14734,12006),(14735,12007),(14736,12008),(14737,12009),(14738,12010),(14739,12011),(14740,12012),(14741,12013),(14742,12014),(14743,12015),(14744,12016),(14745,12017),(14746,12018),(14747,12019),(14748,12020),(14749,12021),(14750,12022),(14751,12023),(14752,12024),(14753,12025),(14754,12026),(14755,12027),(14756,12028),(14757,12029),(14758,12030),(14759,12031),(14760,12032),(14761,12033),(14762,12034),(14763,12035),(14764,12036),(14765,12037),(14766,12038),(14767,12039),(14768,12040),(14769,12041),(14770,12042),(14771,12043),(14772,12044),(14773,12045),(14774,12046),(14775,12047),(14776,12048),(14777,12049),(14779,12051),(14780,12052),(14782,12059),(14784,12060),(14786,12061),(14787,12062),(14788,12063),(14791,12064),(14792,12065),(14793,12066),(14794,12067),(14795,12068),(14798,12070),(14799,12072),(14801,12075),(14802,12076),(14804,12077),(14806,12078),(14808,12081),(14809,12082),(14810,12083),(14812,12084),(14813,12085),(14814,12086),(14815,12087),(14818,12088),(14819,12089),(14820,12090),(14822,12091),(14824,12092),(14825,12093),(14826,12094),(14827,12095),(14830,12096),(14831,12098),(14833,12101),(14834,12103),(14836,12106),(14837,12107),(14838,12108),(14839,12109),(14840,12110),(14843,12111),(14844,12112),(14846,12116),(14848,12117),(14849,12118),(14852,12119),(14853,12120),(14854,12121),(14855,12122),(14858,12124),(14860,12126),(14861,12128),(14862,12129),(14863,12130),(14864,12131),(14865,12132),(14866,12133),(14867,12134),(14868,12135),(14869,12136),(14870,12137),(14871,12139),(14872,12142),(14876,12145),(14877,12146),(14878,12147),(14879,12148),(14880,12149),(14881,12150),(14882,12151),(14883,12152),(14884,12153),(14885,12154),(14886,12155),(14887,12156),(14888,12157),(14889,12158),(14890,12159),(14891,12160),(14892,12161),(14893,12162),(14894,12163),(14895,12164),(14896,12165),(14897,12166),(14898,12167),(14899,12168),(14900,12169),(14901,12170),(14902,12171),(14903,12172),(14904,12173),(14905,12174),(14906,12175),(14907,12176),(14908,12177),(14909,12178),(14910,12179),(14911,12180),(14912,12181),(14913,12182),(14914,12183),(14915,12184),(14916,12185),(14917,12186),(14918,12187),(14919,12188),(14920,12189),(14921,12190),(14922,12191),(14923,12192),(14924,12193),(14925,12194),(14926,12195),(14927,12196),(14928,12197),(14929,12199),(14930,12200),(14931,12201),(14932,12202),(14933,12203),(14937,12204),(14939,12205),(14941,12206),(14943,12208),(14944,12209),(14945,12210),(14947,12212),(14950,12213),(14951,12215),(14952,12216),(14958,12217),(14959,12218),(14960,12219),(14961,12220),(14962,12221),(14963,12222),(14964,12223),(14965,12224),(14966,12225),(14967,12226),(14968,12227),(14969,12228),(14970,12229),(14971,12231),(14972,12232),(14974,12233),(14975,12234),(14976,12235),(14977,12236),(14978,12237),(14979,12238),(14980,12239),(14981,12240),(14982,12241),(14983,12242),(14984,12243),(14985,12244),(14986,12245),(14987,12246),(14988,12247),(14989,12248),(14990,12250),(14992,12251),(14994,12252),(14996,12253),(14998,12254),(15000,12255),(15002,12256),(15004,12257),(15006,12258),(15008,12259),(15010,12260),(15012,12261),(15014,12262),(15016,12263),(15018,12264),(15020,12265),(15022,12266),(15024,12267),(15026,12268),(15028,12269),(15030,12270),(15032,12271),(15034,12272),(15036,12273),(15038,12274),(15040,12275),(15042,12276),(15044,12277),(15046,12278),(15047,12279),(15048,12281),(15049,12282),(15050,12283),(15052,12284),(15053,12286),(15055,12287),(15057,12288),(15059,12289),(15061,12290),(15063,12291),(15065,12292),(15066,12293),(15067,12295),(15069,12296),(15071,12297),(15073,12298),(15074,12299),(15075,12301),(15077,12304),(15079,12305),(15080,12306),(15081,12307),(15082,12308),(15083,12309),(15084,12310),(15085,12311),(15086,12312),(15087,12313),(15088,12314),(15089,12315),(15090,12316),(15091,12317),(15092,12319),(15093,12320),(15094,12321),(15095,12322),(15096,12323),(15097,12324),(15098,12325),(15099,12326),(15100,12327),(15102,12328),(15103,12329),(15104,12330),(15105,12331),(15106,12332),(15107,12333),(15108,12334),(15109,12335),(15110,12336),(15111,12337),(15113,12338),(15115,12339),(15117,12340),(15118,12341),(15120,12342),(15123,12343),(15125,12345),(15126,12346),(15128,12347),(15131,12348),(15133,12350),(15134,12351),(15136,12352),(15137,12353),(15140,12354),(15142,12357),(15143,12359),(15144,12360),(15145,12363),(15146,12364),(15147,12365),(15148,12366),(15149,12367),(15150,12368),(15151,12369),(15152,12370),(15153,12371),(15154,12372),(15155,12373),(15156,12374),(15157,12375),(15158,12376),(15159,12377),(15160,12378),(15161,12379),(15162,12380),(15163,12381),(15164,12382),(15165,12383),(15166,12384),(15167,12385),(15168,12386),(15169,12387),(15170,12388),(15171,12389),(15172,12390),(15173,12391),(15174,12392),(15175,12393),(15176,12394),(15178,12395),(15179,12396),(15180,12397),(15181,12398),(15182,12399),(15183,12400),(15184,12401),(15185,12402),(15191,12403),(15193,12404),(15194,12405),(15195,12406),(15196,12407),(15197,12408),(15198,12409),(15200,12410),(15204,12411),(15207,12412),(15211,12413),(15212,12414),(15216,12415),(15217,12417),(15218,12418),(15219,12419),(15221,12420),(15223,12421),(15226,12422),(15227,12423),(15228,12426),(15229,12427),(15230,12428),(15231,12429),(15232,12430),(15233,12431),(15234,12432),(15235,12433),(15236,12434),(15237,12435),(15238,12436),(15239,12437),(15241,12438),(15242,12439),(15243,12440),(15244,12441),(15245,12442),(15246,12443),(15247,12444),(15248,12445),(15249,12446),(15250,12447),(15251,12448),(15252,12449),(15253,12450),(15254,12451),(15255,12452),(15256,12453),(15257,12454),(15258,12455),(15259,12456),(15260,12457),(15261,12458),(15262,12459),(15263,12460),(15264,12461),(15266,12462),(15267,12463),(15269,12464),(15270,12465),(15271,12466),(15272,12467),(15273,12468),(15274,12469),(15275,12470),(15276,12471),(15277,12472),(15278,12473),(15279,12474),(15280,12475),(15281,12476),(15284,12477),(15285,12478),(15287,12479),(15288,12480),(15289,12481),(15290,12482),(15291,12483),(15292,12484),(15293,12485),(15294,12486),(15295,12487),(15296,12488),(15297,12489),(15298,12490),(15299,12491),(15300,12492),(15301,12493),(15302,12494),(15303,12495),(15304,12496),(15305,12497),(15306,12498),(15307,12499),(15308,12500),(15309,12501),(15310,12502),(15311,12503),(15312,12504),(15313,12505),(15314,12506),(15315,12507),(15316,12508),(15317,12509),(15318,12510),(15319,12511),(15320,12512),(15321,12513),(15322,12514),(15323,12515),(15324,12516),(15325,12517),(15326,12518),(15327,12519),(15328,12520),(15329,12521),(15330,12522),(15331,12523),(15332,12524),(15333,12525),(15334,12526),(15335,12527),(15336,12528),(15337,12529),(15338,12530),(15339,12531),(15340,12532),(15341,12533),(15342,12534),(15343,12535),(15344,12536),(15345,12537),(15346,12538),(15347,12539),(15348,12540),(15349,12541),(15350,12542),(15351,12543),(15352,12544),(15353,12545),(15354,12546),(15355,12547),(15356,12548),(15357,12549),(15358,12550),(15359,12551),(15360,12552),(15361,12553),(15362,12554),(15363,12555),(15364,12556),(15365,12557),(15366,12558),(15367,12559),(15368,12560),(15369,12561),(15370,12562),(15371,12563),(15372,12564),(15373,12565),(15374,12566),(15375,12567),(15376,12568),(15377,12569),(15378,12570),(15379,12571),(15380,12572),(15381,12573),(15382,12574),(15383,12575),(15384,12576),(15385,12577),(15386,12578),(15387,12579),(15388,12580),(15389,12583),(15390,12584),(15391,12585),(15392,12586),(15393,12587),(15394,12588),(15395,12589),(15396,12591),(15397,12592),(15398,12593),(15399,12594),(15400,12595),(15401,12596),(15402,12597),(15403,12598),(15404,12599),(15407,12600),(15408,12601),(15409,12602),(15410,12603),(15411,12604),(15412,12605),(15413,12607),(15414,12608),(15415,12609),(15416,12611),(15417,12612),(15418,12613),(15419,12615),(15420,12616),(15421,12617),(15422,12618),(15423,12619),(15426,12620),(15427,12621),(15428,12622),(15429,12623),(15430,12624),(15431,12625),(15432,12626),(15433,12627),(15434,12628),(15435,12629),(15436,12630),(15437,12631),(15438,12632),(15439,12633),(15440,12634),(15441,12635),(15442,12636),(15443,12637),(15444,12638),(15445,12639),(15446,12640),(15447,12641),(15448,12642),(15449,12643),(15450,12644),(15451,12645),(15452,12647),(15453,12648),(15454,12649),(15455,12651),(15456,12652),(15457,12653),(15458,12655),(15459,12656),(15460,12657),(15461,12658),(15462,12659),(15463,12660),(15464,12661),(15465,12663),(15466,12664),(15467,12665),(15468,12667),(15469,12668),(15470,12669),(15471,12671),(15472,12672),(15473,12673),(15474,12674),(15475,12675),(15476,12676),(15477,12677),(15478,12679),(15479,12680),(15480,12681),(15481,12683),(15482,12684),(15483,12685),(15484,12687),(15486,12689),(15487,12690),(15488,12692),(15489,12693),(15490,12694),(15491,12695),(15492,12696),(15493,12697),(15494,12698),(15495,12699),(15496,12700),(15497,12701),(15498,12702),(15499,12704),(15500,12705),(15501,12706),(15502,12708),(15503,12709),(15504,12710),(15505,12711),(15506,12713),(15507,12714),(15509,12715),(15510,12716),(15511,12717),(15512,12718),(15513,12719),(15515,12720),(15516,12721),(15518,12723),(15519,12724),(15520,12725),(15521,12726),(15522,12727),(15523,12728),(15525,12729),(15527,12730),(15528,12731),(15529,12732),(15530,12734),(15531,12735),(15532,12736),(15533,12737),(15534,12739),(15535,12740),(15536,12741),(15537,12742),(15538,12743),(15539,12744),(15540,12745),(15541,12746),(15543,12749),(15544,12750),(15545,12752),(15546,12753),(15548,12756),(15549,12757),(15551,12760),(15552,12762),(15553,12765),(15554,12766),(15555,12767),(15556,12768),(15557,12769),(15558,12771),(15559,12775),(15560,12776),(15561,12777),(15562,12778),(15564,12779),(15565,12780),(15566,12781),(15567,12782),(15569,12783),(15570,12784),(15571,12785),(15572,12786),(15574,12787),(15578,12789),(15581,12790),(15584,12791),(15586,12796),(15587,12797),(15588,12798),(15589,12799),(15590,12800),(15591,12801),(15592,12803),(15593,12804),(15594,12805),(15596,12806),(15599,12807),(15600,12809),(15602,12811),(15603,12812),(15604,12813),(15606,12814),(15609,12815),(15610,12818),(15611,12819),(15612,12820),(15613,12821),(15614,12824),(15615,12825),(15616,12826),(15617,12827),(15618,12828),(15619,12829),(15620,12830),(15621,12831),(15622,12832),(15623,12833),(15624,12834),(15625,12835),(15626,12836),(15627,12837),(15628,12838),(15629,12839),(15635,12841),(15636,12842),(15637,12843),(15639,12845),(15640,12846),(15641,12847),(15642,12848),(15643,12849),(15644,12851),(15646,12852),(15647,12853),(15648,12854),(15649,12855),(15650,12857),(15651,12858),(15652,12860),(15653,12861),(15654,12862),(15655,12865),(15656,12866),(15657,12867),(15658,12868),(15659,12869),(15660,12870),(15661,12871),(15662,12872),(15663,12874),(15664,12877),(15665,12878),(15666,12879),(15667,12880),(15668,12881),(15671,12882),(15672,12884),(15673,12885),(15674,12886),(15675,12887),(15676,12891),(15677,12892),(15678,12893),(15679,12894),(15680,12895),(15681,12896),(15683,12898),(15684,12899),(15685,12901),(15686,12902),(15687,12903),(15688,12904),(15689,12905),(15690,12906),(15691,12907),(15692,12908),(15693,12909),(15694,12910),(15696,12911),(15699,12912),(15700,12914),(15701,12916),(15702,12917),(15703,12918),(15704,12919),(15706,12920),(15709,12921),(15710,12923),(15711,12925),(15712,12926),(15714,12928),(15715,12929),(15716,12930),(15718,12931),(15720,12933),(15721,12934),(15724,12935),(15725,12937),(15726,12938),(15729,12939),(15730,12940),(15733,12941),(15734,12942),(15736,12946),(15737,12947),(15738,12948),(15739,12949),(15740,12950),(15742,12951),(15743,12952),(15744,12954),(15745,12957),(15746,12958),(15747,12959),(15748,12960),(15749,12961),(15750,12962),(15751,12963),(15753,12964),(15756,12965),(15757,12967),(15758,12969),(15759,12970),(15760,12971),(15761,12972),(15763,12973),(15766,12974),(15767,12976),(15768,12978),(15769,12981),(15770,12982),(15771,12983),(15773,12984),(15774,12988),(15777,12989),(15784,12990),(15788,12991),(15797,12992),(15802,12993),(15806,12994),(15814,12995),(15825,12996),(15838,12997),(15840,12998),(15848,12999),(15851,13000),(15857,13001),(15861,13002),(15862,13003),(15867,13004),(15871,13005),(15877,13006),(15882,13007),(15886,13008),(15900,13009),(15902,13010),(15907,13011),(15909,13012),(15913,13013),(15920,13014),(15925,13015),(15931,13016),(15933,13017)]
if __name__ == '__main__':
    _run_main(main, 2)
