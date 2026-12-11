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
    _printf("_S_f = _struct.Struct('<f'); _pf = _S_f.pack_into; _uf = _S_f.unpack_from\n")
    _printf("_S_d = _struct.Struct('<d'); _pd = _S_d.pack_into; _ud = _S_d.unpack_from\n")
    if 0 if opt_no_asan else 1:
        _printf("def _rf(p):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and 0 <= o and o + 4 <= _len(b) and not (o & 3): return _f32(_uf(b, o)[0])\n")
        _printf("    _mem_err(p, bid, o, 4, 0)\n")
        _printf("def _wf(p, v):\n")
        _printf("    bid = p >> 32; o = (p & 4294967295) - 2147483648\n")
        _printf("    if 0 < bid < _len(_BLK):\n")
        _printf("        b = _BLK[bid]\n")
        _printf("        if b is not None and _BKIND[bid] != 4 and 0 <= o and o + 4 <= _len(b) and not (o & 3): _pf(b, o, v); return _f32(v)\n")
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
        _printf("def _rf(p): return _f32(_uf(_M, p)[0])\n")
        _printf("def _wf(p, v): _pf(_M, p, v); return _f32(v)\n")
        _printf("def _rF(p): return _ud(_M, p)[0]\n")
        _printf("def _wF(p, v): _pd(_M, p, v); return _float_t(v)\n")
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

_LMAP = [(308,381),(309,382),(310,383),(311,384),(312,386),(313,387),(315,388),(316,389),(318,392),(319,393),(320,394),(321,395),(322,397),(323,398),(325,399),(326,400),(328,403),(330,404),(331,405),(332,406),(333,408),(335,411),(337,412),(338,413),(339,414),(340,416),(342,419),(344,420),(345,421),(346,422),(347,424),(349,428),(350,429),(352,430),(353,431),(354,432),(356,433),(358,434),(359,436),(361,439),(362,440),(364,443),(365,444),(367,445),(369,446),(371,447),(373,448),(375,449),(377,450),(379,451),(381,452),(383,453),(385,454),(387,455),(389,456),(391,457),(393,458),(395,459),(397,460),(399,461),(401,464),(402,465),(403,466),(404,467),(406,468),(408,469),(410,470),(411,472),(412,473),(414,474),(416,475),(417,477),(418,478),(420,479),(422,480),(424,481),(426,482),(427,484),(428,485),(430,486),(432,487),(434,488),(435,490),(436,491),(438,492),(440,493),(442,494),(444,495),(446,496),(447,498),(451,499),(455,500),(456,501),(458,502),(460,503),(461,505),(465,506),(469,507),(473,508),(477,509),(481,510),(485,511),(487,514),(489,515),(490,516),(491,517),(492,518),(493,519),(494,520),(495,522),(496,524),(497,525),(498,526),(499,527),(500,528),(501,529),(502,530),(503,532),(504,533),(505,534),(506,535),(507,536),(508,537),(509,538),(510,539),(512,542),(514,543),(515,544),(516,545),(517,546),(518,547),(519,549),(520,550),(521,551),(522,552),(524,553),(525,555),(526,556),(527,557),(528,558),(529,559),(530,560),(531,561),(532,563),(533,564),(534,565),(535,566),(536,567),(537,568),(538,569),(539,570),(541,573),(543,574),(544,575),(545,576),(546,578),(547,579),(549,582),(550,583),(552,586),(554,587),(555,588),(556,589),(559,590),(560,591),(562,595),(564,596),(565,597),(566,598),(569,599),(570,600),(572,604),(573,605),(574,606),(575,607),(576,608),(581,609),(586,610),(587,612),(588,614),(590,615),(592,618),(593,619),(594,620),(597,623),(598,624),(599,625),(601,626),(603,627),(606,630),(607,631),(608,632),(610,633),(612,634),(614,635),(616,636),(619,639),(621,640),(622,641),(623,642),(624,643),(625,645),(626,646),(628,648),(630,652),(631,653),(632,654),(633,655),(634,656),(636,660),(637,661),(638,662),(639,663),(642,664),(643,666),(645,667),(647,670),(648,671),(649,672),(650,673),(651,674),(653,678),(654,679),(655,680),(656,681),(657,682),(659,686),(660,687),(661,690),(663,691),(665,692),(667,693),(669,694),(671,695),(673,696),(675,697),(677,698),(679,699),(681,700),(683,701),(685,702),(687,703),(689,704),(691,705),(693,706),(695,707),(697,708),(699,709),(701,710),(703,717),(704,718),(705,719),(706,720),(708,721),(709,723),(711,726),(713,727),(714,728),(717,730),(718,731),(720,735),(722,736),(723,737),(724,738),(725,739),(726,740),(727,742),(728,743),(729,744),(731,748),(732,749),(733,750),(734,751),(735,752),(737,756),(738,757),(739,758),(741,761),(743,762),(744,763),(745,764),(746,765),(748,767),(750,771),(752,772),(753,773),(754,774),(756,777),(757,778),(758,779),(759,780),(761,781),(762,783),(764,786),(766,787),(768,788),(769,789),(770,790),(771,791),(772,792),(773,794),(774,795),(776,799),(778,800),(780,801),(781,802),(782,803),(783,804),(784,805),(785,807),(786,808),(788,812),(789,813),(791,814),(793,815),(795,816),(799,817),(801,818),(803,819),(805,820),(807,821),(809,822),(811,823),(813,824),(815,825),(817,826),(819,827),(821,828),(823,829),(825,830),(827,831),(829,832),(831,833),(833,834),(835,835),(837,836),(839,837),(841,838),(843,839),(845,840),(847,841),(849,842),(852,843),(854,846),(856,847),(858,848),(859,849),(860,850),(861,851),(862,852),(863,853),(864,855),(865,856),(866,857),(867,858),(868,859),(870,862),(872,863),(873,864),(874,865),(876,866),(877,868),(878,869),(879,870),(880,871),(881,873),(882,874),(883,875),(884,876),(885,877),(887,880),(888,881),(889,882),(890,883),(891,884),(892,885),(893,886),(894,888),(896,891),(897,892),(898,893),(899,894),(900,895),(901,896),(902,897),(903,898),(905,899),(906,901),(907,902),(908,903),(909,904),(910,905),(911,908),(912,909),(913,911),(914,912),(915,913),(916,914),(917,916),(918,917),(919,919),(920,920),(921,921),(922,922),(923,923),(924,926),(926,929),(927,930),(928,931),(929,932),(930,933),(931,934),(932,936),(934,937),(935,938),(936,940),(937,941),(938,942),(939,943),(940,944),(941,947),(943,948),(945,951),(946,952),(947,953),(948,954),(949,955),(950,956),(952,960),(953,961),(954,962),(955,963),(956,964),(958,966),(960,970),(961,971),(962,972),(963,973),(964,974),(966,975),(967,977),(969,980),(970,981),(971,982),(972,983),(973,984),(974,985),(977,986),(980,987),(983,988),(986,989),(989,990),(990,991),(991,992),(992,993),(994,994),(995,995),(997,997),(998,999),(999,1001),(1001,1004),(1002,1005),(1003,1006),(1004,1007),(1006,1011),(1007,1012),(1009,1013),(1011,1014),(1013,1015),(1015,1018),(1016,1019),(1018,1020),(1020,1023),(1021,1024),(1023,1025),(1025,1026),(1027,1027),(1029,1030),(1030,1031),(1032,1032),(1034,1033),(1036,1036),(1037,1037),(1039,1040),(1041,1041),(1042,1042),(1043,1043),(1045,1044),(1047,1045),(1049,1046),(1051,1047),(1053,1048),(1055,1049),(1057,1050),(1058,1051),(1059,1052),(1060,1053),(1061,1054),(1062,1055),(1063,1056),(1064,1058),(1065,1060),(1066,1061),(1067,1062),(1068,1063),(1069,1064),(1070,1066),(1071,1068),(1073,1072),(1074,1073),(1075,1074),(1076,1075),(1078,1076),(1079,1078),(1081,1081),(1082,1082),(1083,1083),(1085,1084),(1087,1087),(1089,1088),(1090,1089),(1091,1090),(1092,1091),(1093,1092),(1094,1093),(1095,1095),(1096,1096),(1097,1097),(1098,1098),(1099,1099),(1100,1100),(1101,1101),(1102,1103),(1103,1104),(1104,1105),(1105,1106),(1106,1107),(1107,1108),(1108,1109),(1109,1110),(1111,1113),(1112,1114),(1113,1115),(1114,1116),(1117,1117),(1118,1118),(1119,1119),(1120,1120),(1123,1121),(1124,1122),(1126,1125),(1127,1126),(1128,1127),(1131,1130),(1133,1131),(1136,1134),(1138,1135),(1140,1136),(1141,1137),(1142,1138),(1144,1142),(1146,1143),(1147,1144),(1148,1145),(1149,1146),(1150,1148),(1151,1149),(1153,1152),(1155,1153),(1157,1154),(1158,1155),(1159,1156),(1160,1157),(1161,1158),(1163,1162),(1165,1163),(1166,1164),(1167,1165),(1168,1166),(1169,1167),(1170,1169),(1171,1170),(1172,1171),(1173,1172),(1174,1174),(1175,1175),(1176,1176),(1177,1177),(1178,1179),(1179,1180),(1180,1181),(1181,1182),(1183,1183),(1184,1185),(1185,1186),(1187,1188),(1188,1189),(1189,1190),(1190,1192),(1191,1194),(1193,1198),(1194,1199),(1196,1200),(1197,1201),(1199,1202),(1201,1203),(1203,1208),(1205,1209),(1206,1210),(1208,1211),(1209,1212),(1210,1213),(1211,1215),(1212,1216),(1213,1217),(1214,1218),(1215,1219),(1217,1220),(1218,1221),(1219,1222),(1220,1223),(1221,1225),(1222,1226),(1223,1228),(1224,1229),(1225,1230),(1226,1231),(1227,1232),(1228,1234),(1229,1235),(1230,1236),(1231,1237),(1232,1238),(1233,1239),(1234,1241),(1236,1243),(1237,1244),(1238,1246),(1239,1247),(1240,1248),(1241,1250),(1242,1251),(1244,1252),(1245,1253),(1246,1255),(1247,1256),(1248,1257),(1249,1258),(1250,1259),(1251,1260),(1252,1261),(1253,1262),(1254,1263),(1255,1264),(1256,1266),(1257,1267),(1258,1268),(1259,1269),(1260,1271),(1262,1272),(1263,1273),(1264,1274),(1265,1275),(1266,1276),(1267,1277),(1268,1279),(1269,1280),(1270,1281),(1271,1283),(1274,1285),(1275,1286),(1276,1287),(1277,1288),(1278,1291),(1279,1292),(1280,1293),(1281,1294),(1284,1295),(1285,1296),(1286,1298),(1287,1299),(1288,1300),(1289,1302),(1290,1303),(1291,1304),(1292,1306),(1293,1307),(1294,1309),(1295,1310),(1296,1311),(1297,1312),(1298,1313),(1299,1314),(1300,1315),(1301,1316),(1302,1317),(1303,1318),(1304,1319),(1305,1321),(1306,1322),(1307,1323),(1308,1325),(1309,1326),(1310,1327),(1311,1328),(1312,1329),(1313,1330),(1314,1331),(1315,1332),(1316,1334),(1317,1336),(1318,1337),(1319,1339),(1320,1340),(1321,1341),(1322,1343),(1323,1344),(1325,1347),(1327,1348),(1328,1349),(1330,1350),(1331,1351),(1332,1352),(1333,1354),(1334,1355),(1335,1356),(1336,1357),(1337,1358),(1339,1359),(1340,1361),(1343,1362),(1346,1363),(1351,1364),(1353,1367),(1355,1368),(1356,1369),(1357,1370),(1358,1371),(1359,1372),(1361,1373),(1362,1374),(1363,1375),(1364,1376),(1365,1377),(1366,1378),(1368,1379),(1369,1380),(1370,1381),(1373,1382),(1375,1384),(1376,1385),(1377,1386),(1378,1387),(1379,1389),(1380,1390),(1381,1391),(1382,1392),(1383,1393),(1385,1395),(1386,1398),(1388,1400),(1389,1403),(1390,1404),(1392,1407),(1394,1408),(1395,1409),(1396,1410),(1397,1411),(1398,1412),(1400,1413),(1401,1414),(1402,1415),(1403,1416),(1404,1417),(1405,1418),(1407,1419),(1408,1420),(1409,1421),(1411,1423),(1412,1425),(1414,1427),(1415,1430),(1416,1431),(1418,1434),(1420,1435),(1421,1436),(1422,1437),(1423,1438),(1424,1439),(1426,1440),(1427,1441),(1428,1442),(1429,1443),(1430,1444),(1431,1445),(1433,1446),(1436,1447),(1437,1448),(1438,1449),(1439,1450),(1440,1451),(1442,1452),(1445,1453),(1447,1455),(1448,1458),(1449,1459),(1451,1462),(1453,1463),(1454,1464),(1455,1465),(1456,1466),(1457,1467),(1459,1468),(1460,1469),(1461,1470),(1462,1471),(1465,1472),(1468,1473),(1471,1474),(1475,1475),(1476,1476),(1477,1477),(1478,1478),(1479,1479),(1481,1480),(1483,1481),(1486,1482),(1488,1484),(1490,1485),(1492,1486),(1495,1487),(1496,1489),(1497,1491),(1498,1492),(1500,1495),(1502,1496),(1503,1497),(1504,1498),(1505,1499),(1506,1500),(1508,1501),(1509,1502),(1510,1503),(1511,1504),(1512,1505),(1513,1506),(1514,1507),(1515,1508),(1516,1509),(1517,1510),(1518,1511),(1519,1512),(1521,1514),(1522,1517),(1523,1518),(1525,1521),(1527,1522),(1528,1523),(1529,1524),(1530,1525),(1531,1526),(1533,1527),(1534,1528),(1535,1529),(1536,1530),(1537,1531),(1538,1532),(1539,1533),(1541,1535),(1542,1538),(1543,1539),(1545,1542),(1547,1543),(1548,1544),(1549,1545),(1550,1546),(1551,1547),(1553,1548),(1554,1549),(1555,1550),(1556,1551),(1557,1552),(1559,1554),(1560,1557),(1561,1558),(1563,1561),(1565,1562),(1566,1563),(1567,1564),(1568,1565),(1569,1566),(1571,1567),(1572,1568),(1573,1569),(1574,1570),(1575,1571),(1576,1572),(1577,1573),(1579,1575),(1580,1578),(1581,1579),(1583,1582),(1585,1583),(1586,1584),(1587,1585),(1588,1586),(1589,1587),(1591,1588),(1592,1589),(1593,1590),(1594,1591),(1595,1592),(1596,1593),(1598,1594),(1599,1595),(1600,1596),(1601,1597),(1603,1599),(1604,1602),(1605,1603),(1607,1606),(1609,1607),(1610,1608),(1611,1609),(1612,1610),(1613,1611),(1615,1612),(1616,1613),(1617,1614),(1618,1615),(1619,1616),(1620,1617),(1622,1618),(1623,1619),(1624,1620),(1625,1621),(1627,1623),(1628,1626),(1629,1627),(1631,1630),(1633,1631),(1634,1632),(1635,1633),(1637,1634),(1638,1635),(1639,1636),(1640,1637),(1641,1638),(1643,1639),(1644,1640),(1645,1641),(1646,1642),(1648,1643),(1649,1644),(1650,1645),(1651,1646),(1652,1648),(1653,1649),(1655,1650),(1656,1651),(1657,1652),(1658,1653),(1659,1654),(1660,1656),(1661,1657),(1663,1660),(1665,1661),(1666,1662),(1667,1663),(1668,1665),(1670,1668),(1672,1669),(1673,1670),(1674,1671),(1675,1672),(1676,1673),(1677,1674),(1678,1675),(1679,1676),(1680,1677),(1681,1678),(1682,1679),(1683,1680),(1684,1681),(1685,1682),(1686,1683),(1687,1684),(1688,1685),(1689,1688),(1690,1690),(1691,1691),(1692,1692),(1693,1693),(1694,1694),(1695,1695),(1697,1696),(1698,1697),(1699,1699),(1700,1700),(1701,1701),(1702,1702),(1703,1703),(1706,1704),(1707,1705),(1708,1706),(1710,1707),(1711,1708),(1712,1710),(1713,1711),(1714,1712),(1715,1713),(1716,1714),(1717,1715),(1719,1716),(1720,1717),(1721,1720),(1722,1721),(1723,1722),(1725,1723),(1726,1724),(1727,1726),(1728,1728),(1729,1729),(1730,1730),(1731,1731),(1732,1732),(1734,1733),(1735,1734),(1736,1735),(1738,1737),(1739,1738),(1742,1740),(1743,1742),(1744,1743),(1746,1747),(1748,1748),(1749,1749),(1750,1750),(1751,1751),(1752,1752),(1753,1753),(1754,1754),(1755,1755),(1756,1756),(1757,1757),(1760,1759),(1761,1760),(1764,1762),(1765,1763),(1766,1764),(1767,1765),(1769,1766),(1770,1768),(1771,1769),(1772,1770),(1775,1771),(1777,1773),(1778,1774),(1779,1776),(1780,1778),(1781,1779),(1782,1780),(1785,1781),(1787,1782),(1788,1783),(1789,1784),(1792,1785),(1793,1786),(1794,1787),(1797,1788),(1798,1789),(1799,1790),(1800,1793),(1801,1795),(1804,1796),(1805,1797),(1806,1799),(1807,1800),(1808,1801),(1809,1802),(1810,1803),(1811,1805),(1815,1806),(1819,1807),(1820,1808),(1821,1809),(1822,1810),(1823,1811),(1824,1812),(1825,1813),(1826,1814),(1827,1815),(1828,1816),(1829,1820),(1833,1821),(1834,1822),(1835,1823),(1836,1824),(1838,1829),(1839,1830),(1840,1831),(1841,1832),(1843,1833),(1844,1835),(1846,1838),(1847,1839),(1848,1840),(1849,1841),(1852,1842),(1853,1843),(1855,1846),(1857,1847),(1859,1848),(1860,1849),(1862,1850),(1864,1851),(1866,1852),(1868,1853),(1870,1854),(1872,1855),(1874,1856),(1876,1857),(1878,1858),(1880,1859),(1882,1860),(1884,1861),(1885,1862),(1886,1863),(1887,1864),(1888,1866),(1889,1867),(1890,1868),(1891,1869),(1892,1870),(1893,1871),(1894,1872),(1895,1873),(1896,1874),(1897,1875),(1898,1876),(1899,1877),(1900,1879),(1901,1880),(1902,1881),(1903,1882),(1904,1883),(1905,1884),(1906,1885),(1907,1886),(1908,1887),(1909,1888),(1910,1889),(1911,1890),(1912,1892),(1913,1893),(1914,1894),(1915,1895),(1916,1896),(1917,1897),(1918,1898),(1919,1899),(1920,1900),(1921,1901),(1922,1902),(1923,1903),(1924,1905),(1925,1906),(1926,1907),(1927,1908),(1928,1909),(1929,1910),(1930,1911),(1932,1914),(1933,1915),(1934,1916),(1938,1917),(1939,1918),(1942,1919),(1943,1920),(1944,1921),(1945,1922),(1946,1923),(1949,1924),(1950,1925),(1951,1926),(1952,1927),(1953,1928),(1955,1931),(1957,1932),(1958,1933),(1960,1934),(1961,1935),(1962,1936),(1963,1937),(1964,1938),(1965,1939),(1966,1940),(1967,1941),(1968,1942),(1969,1943),(1970,1944),(1971,1945),(1972,1946),(1973,1947),(1974,1948),(1975,1949),(1976,1950),(1977,1951),(1978,1952),(1979,1953),(1981,1957),(1983,1958),(1984,1959),(1985,1960),(1986,1961),(1987,1962),(1988,1963),(1989,1964),(1990,1965),(1991,1966),(1992,1967),(1993,1968),(1994,1969),(1995,1971),(1996,1972),(1997,1973),(1998,1974),(1999,1975),(2000,1976),(2001,1977),(2002,1978),(2003,1979),(2004,1980),(2005,1981),(2006,1983),(2007,1984),(2008,1985),(2009,1986),(2010,1987),(2011,1988),(2013,1989),(2014,1990),(2015,1991),(2016,1992),(2017,1993),(2018,1995),(2019,1996),(2020,1997),(2021,1998),(2022,1999),(2023,2000),(2024,2001),(2025,2002),(2026,2003),(2027,2004),(2030,2006),(2031,2009),(2032,2010),(2033,2011),(2034,2012),(2035,2013),(2036,2015),(2037,2016),(2039,2017),(2040,2018),(2041,2019),(2042,2020),(2043,2021),(2044,2022),(2045,2023),(2047,2025),(2048,2026),(2049,2027),(2050,2028),(2051,2029),(2052,2030),(2053,2031),(2055,2033),(2056,2034),(2057,2035),(2058,2036),(2059,2037),(2060,2038),(2061,2039),(2062,2040),(2065,2042),(2066,2043),(2069,2045),(2070,2046),(2071,2047),(2072,2048),(2074,2049),(2075,2051),(2079,2052),(2081,2053),(2082,2055),(2083,2056),(2084,2057),(2086,2058),(2087,2059),(2088,2060),(2089,2061),(2090,2062),(2091,2063),(2092,2064),(2093,2067),(2094,2069),(2095,2070),(2096,2072),(2098,2073),(2099,2074),(2100,2075),(2102,2079),(2103,2080),(2104,2081),(2105,2082),(2106,2083),(2107,2085),(2108,2086),(2109,2087),(2110,2088),(2111,2089),(2112,2090),(2113,2091),(2114,2092),(2115,2093),(2116,2094),(2117,2095),(2118,2097),(2119,2098),(2120,2099),(2122,2100),(2123,2103),(2124,2104),(2125,2105),(2126,2106),(2128,2107),(2129,2109),(2130,2110),(2131,2111),(2132,2112),(2133,2113),(2134,2115),(2135,2117),(2136,2118),(2137,2119),(2138,2120),(2139,2121),(2140,2123),(2141,2126),(2142,2127),(2143,2128),(2144,2129),(2145,2130),(2146,2131),(2148,2132),(2149,2134),(2150,2135),(2151,2136),(2152,2137),(2155,2138),(2156,2139),(2158,2140),(2159,2141),(2160,2143),(2161,2144),(2162,2146),(2163,2147),(2164,2148),(2165,2149),(2166,2150),(2168,2151),(2170,2152),(2171,2153),(2173,2154),(2174,2155),(2175,2156),(2176,2158),(2177,2159),(2178,2160),(2179,2161),(2180,2162),(2181,2163),(2182,2164),(2183,2165),(2184,2167),(2185,2168),(2186,2169),(2187,2170),(2188,2171),(2189,2172),(2191,2173),(2192,2174),(2193,2175),(2194,2177),(2195,2178),(2196,2180),(2197,2181),(2201,2182),(2204,2183),(2206,2184),(2208,2185),(2212,2186),(2214,2187),(2215,2188),(2216,2189),(2217,2190),(2221,2191),(2224,2192),(2226,2193),(2228,2194),(2229,2195),(2230,2196),(2231,2197),(2232,2198),(2233,2199),(2234,2200),(2235,2201),(2236,2203),(2237,2204),(2239,2205),(2240,2206),(2241,2207),(2242,2208),(2243,2209),(2244,2211),(2245,2215),(2247,2218),(2248,2219),(2250,2220),(2252,2221),(2254,2222),(2256,2223),(2258,2226),(2259,2227),(2261,2228),(2263,2229),(2265,2230),(2267,2231),(2269,2234),(2271,2235),(2272,2236),(2277,2237),(2278,2239),(2279,2240),(2280,2241),(2281,2242),(2282,2243),(2283,2244),(2284,2245),(2285,2246),(2286,2248),(2287,2249),(2290,2250),(2291,2251),(2292,2252),(2293,2253),(2295,2255),(2296,2256),(2297,2257),(2298,2258),(2300,2262),(2302,2263),(2303,2264),(2304,2265),(2305,2266),(2306,2267),(2307,2268),(2309,2271),(2311,2272),(2312,2273),(2315,2274),(2321,2277),(2322,2278),(2324,2279),(2326,2282),(2327,2283),(2329,2284),(2331,2287),(2332,2288),(2334,2289),(2336,2292),(2337,2293),(2338,2294),(2339,2295),(2341,2297),(2343,2301),(2344,2302),(2346,2305),(2348,2306),(2349,2307),(2350,2308),(2351,2309),(2352,2310),(2354,2312),(2355,2314),(2356,2316),(2357,2317),(2358,2318),(2359,2319),(2360,2320),(2361,2321),(2362,2322),(2363,2323),(2364,2324),(2365,2325),(2366,2326),(2367,2328),(2369,2330),(2370,2332),(2371,2334),(2372,2335),(2373,2336),(2374,2337),(2375,2338),(2377,2339),(2379,2340),(2380,2342),(2381,2343),(2382,2344),(2383,2345),(2384,2346),(2385,2347),(2386,2348),(2387,2349),(2388,2350),(2389,2352),(2390,2353),(2391,2355),(2392,2356),(2393,2357),(2394,2359),(2395,2360),(2396,2361),(2397,2363),(2398,2364),(2400,2365),(2401,2367),(2402,2368),(2403,2369),(2404,2370),(2406,2371),(2407,2373),(2409,2374),(2410,2376),(2411,2379),(2412,2382),(2413,2383),(2414,2384),(2415,2385),(2416,2386),(2417,2387),(2418,2388),(2419,2389),(2420,2390),(2422,2391),(2424,2393),(2425,2394),(2426,2395),(2427,2396),(2428,2398),(2429,2399),(2430,2400),(2431,2401),(2432,2402),(2433,2403),(2434,2406),(2435,2407),(2436,2408),(2437,2409),(2438,2410),(2439,2411),(2440,2413),(2441,2414),(2442,2415),(2443,2418),(2444,2419),(2445,2420),(2446,2421),(2447,2422),(2450,2423),(2452,2425),(2453,2426),(2454,2427),(2455,2428),(2456,2429),(2457,2431),(2458,2432),(2459,2433),(2460,2434),(2461,2435),(2462,2436),(2463,2437),(2464,2438),(2467,2439),(2468,2440),(2469,2442),(2470,2443),(2471,2444),(2472,2445),(2473,2446),(2474,2447),(2475,2448),(2478,2449),(2479,2450),(2481,2453),(2482,2454),(2483,2455),(2485,2456),(2486,2457),(2489,2458),(2490,2459),(2491,2462),(2492,2463),(2493,2464),(2494,2465),(2495,2466),(2496,2467),(2497,2468),(2500,2469),(2503,2470),(2504,2471),(2507,2472),(2508,2474),(2509,2475),(2510,2476),(2511,2477),(2512,2479),(2513,2480),(2514,2481),(2515,2482),(2516,2483),(2517,2484),(2519,2486),(2520,2487),(2523,2488),(2527,2489),(2530,2490),(2532,2492),(2534,2494),(2535,2496),(2536,2497),(2537,2501),(2538,2502),(2539,2503),(2540,2504),(2541,2505),(2542,2506),(2544,2508),(2545,2509),(2546,2511),(2548,2512),(2550,2513),(2551,2514),(2552,2515),(2553,2516),(2554,2517),(2555,2521),(2556,2522),(2557,2523),(2558,2524),(2559,2525),(2560,2526),(2561,2527),(2562,2528),(2563,2529),(2564,2530),(2566,2531),(2567,2533),(2568,2534),(2569,2535),(2571,2536),(2572,2538),(2573,2539),(2575,2541),(2576,2542),(2578,2543),(2579,2545),(2580,2547),(2582,2548),(2583,2549),(2584,2550),(2585,2551),(2587,2552),(2589,2553),(2590,2555),(2591,2556),(2592,2557),(2593,2558),(2594,2559),(2595,2560),(2596,2561),(2597,2562),(2598,2564),(2599,2565),(2601,2566),(2602,2568),(2603,2569),(2604,2570),(2605,2571),(2607,2572),(2608,2574),(2610,2575),(2611,2577),(2612,2579),(2613,2580),(2614,2581),(2615,2583),(2616,2584),(2617,2585),(2618,2586),(2619,2587),(2620,2588),(2621,2589),(2623,2590),(2624,2591),(2625,2592),(2626,2594),(2627,2595),(2628,2596),(2629,2597),(2630,2598),(2631,2599),(2632,2600),(2633,2601),(2634,2602),(2635,2603),(2636,2604),(2638,2605),(2641,2607),(2642,2609),(2643,2611),(2644,2612),(2645,2613),(2646,2614),(2647,2615),(2648,2616),(2649,2617),(2650,2618),(2651,2619),(2652,2620),(2653,2621),(2654,2622),(2655,2623),(2657,2624),(2658,2625),(2659,2627),(2660,2629),(2661,2631),(2662,2632),(2663,2636),(2664,2637),(2665,2638),(2666,2639),(2667,2640),(2668,2641),(2670,2642),(2673,2643),(2674,2644),(2675,2645),(2676,2647),(2677,2648),(2678,2649),(2679,2650),(2680,2651),(2681,2652),(2682,2653),(2683,2654),(2684,2655),(2685,2656),(2688,2657),(2691,2659),(2693,2660),(2694,2661),(2695,2662),(2696,2665),(2699,2666),(2700,2667),(2701,2668),(2702,2671),(2703,2672),(2704,2673),(2705,2674),(2706,2675),(2707,2676),(2708,2677),(2709,2678),(2710,2680),(2711,2681),(2712,2682),(2713,2683),(2714,2684),(2715,2685),(2716,2686),(2717,2687),(2718,2688),(2719,2689),(2720,2690),(2721,2693),(2722,2694),(2723,2695),(2724,2699),(2725,2700),(2727,2701),(2731,2702),(2735,2703),(2739,2704),(2743,2705),(2747,2706),(2751,2707),(2752,2708),(2754,2709),(2758,2710),(2762,2711),(2766,2712),(2770,2713),(2774,2714),(2778,2715),(2782,2716),(2786,2717),(2790,2718),(2794,2719),(2798,2720),(2802,2721),(2806,2722),(2810,2724),(2811,2725),(2812,2726),(2814,2730),(2815,2731),(2816,2732),(2817,2733),(2818,2734),(2819,2735),(2820,2736),(2821,2737),(2822,2738),(2823,2740),(2825,2746),(2826,2747),(2827,2748),(2828,2749),(2830,2750),(2831,2752),(2833,2755),(2835,2756),(2836,2757),(2837,2758),(2838,2759),(2839,2760),(2840,2761),(2841,2762),(2842,2764),(2843,2765),(2844,2766),(2845,2767),(2846,2768),(2847,2769),(2849,2772),(2851,2773),(2852,2774),(2853,2775),(2854,2776),(2855,2777),(2856,2779),(2857,2780),(2858,2781),(2859,2782),(2860,2783),(2862,2786),(2863,2787),(2865,2788),(2867,2791),(2868,2792),(2869,2793),(2870,2794),(2871,2795),(2872,2796),(2873,2798),(2875,2801),(2876,2802),(2878,2803),(2880,2804),(2882,2807),(2883,2808),(2884,2809),(2886,2811),(2887,2812),(2888,2813),(2890,2817),(2891,2818),(2892,2819),(2897,2820),(2899,2822),(2904,2823),(2905,2824),(2906,2825),(2908,2829),(2910,2830),(2911,2831),(2912,2832),(2913,2834),(2915,2837),(2916,2838),(2918,2839),(2920,2840),(2922,2841),(2924,2842),(2926,2845),(2927,2846),(2929,2847),(2931,2848),(2933,2851),(2934,2852),(2936,2855),(2937,2856),(2939,2859),(2940,2860),(2942,2861),(2944,2862),(2946,2865),(2947,2866),(2949,2867),(2951,2868),(2953,2869),(2955,2870),(2957,2871),(2959,2872),(2961,2875),(2962,2876),(2964,2877),(2966,2878),(2967,2879),(2969,2880),(2971,2881),(2973,2882),(2975,2883),(2977,2886),(2978,2887),(2980,2890),(2981,2891),(2983,2894),(2984,2895),(2986,2898),(2987,2899),(2989,2902),(2990,2903),(2992,2906),(2993,2907),(2994,2908),(2995,2909),(2996,2910),(2997,2912),(2999,2915),(3000,2916),(3002,2917),(3003,2918),(3005,2919),(3007,2920),(3009,2921),(3011,2922),(3013,2923),(3015,2924),(3017,2925),(3018,2926),(3019,2927),(3020,2928),(3022,2929),(3024,2930),(3026,2931),(3027,2933),(3029,2936),(3030,2937),(3031,2938),(3032,2939),(3033,2941),(3034,2942),(3035,2943),(3037,2946),(3038,2947),(3039,2948),(3040,2949),(3041,2951),(3046,2952),(3047,2953),(3048,2954),(3050,2957),(3051,2958),(3052,2959),(3056,2960),(3057,2961),(3059,2964),(3060,2965),(3061,2966),(3065,2967),(3066,2968),(3068,2969),(3069,2970),(3071,2973),(3073,2974),(3074,2975),(3075,2976),(3077,2977),(3078,2979),(3079,2980),(3080,2981),(3081,2983),(3082,2984),(3083,2985),(3085,2988),(3087,2989),(3088,2990),(3089,2991),(3092,2992),(3093,2993),(3094,2994),(3096,2995),(3098,2998),(3099,2999),(3100,3000),(3101,3001),(3102,3003),(3103,3004),(3104,3005),(3108,3007),(3113,3011),(3114,3012),(3117,3013),(3118,3014),(3119,3015),(3122,3017),(3124,3021),(3125,3022),(3128,3023),(3129,3024),(3130,3025),(3134,3027),(3137,3032),(3138,3033),(3140,3034),(3142,3035),(3144,3039),(3145,3040),(3147,3041),(3149,3042),(3150,3043),(3151,3044),(3153,3045),(3154,3046),(3155,3047),(3156,3048),(3157,3049),(3158,3050),(3159,3051),(3161,3052),(3163,3053),(3164,3055),(3165,3056),(3166,3057),(3167,3058),(3168,3059),(3169,3060),(3170,3061),(3172,3062),(3174,3064),(3176,3067),(3177,3068),(3179,3069),(3181,3070),(3182,3071),(3183,3072),(3184,3073),(3185,3074),(3186,3075),(3188,3076),(3189,3078),(3191,3079),(3193,3080),(3195,3084),(3196,3085),(3198,3088),(3199,3089),(3201,3090),(3203,3093),(3204,3094),(3206,3095),(3207,3096),(3209,3097),(3211,3100),(3212,3101),(3213,3102),(3214,3103),(3216,3104),(3218,3105),(3219,3107),(3221,3108),(3223,3111),(3224,3112),(3226,3113),(3227,3114),(3228,3115),(3230,3116),(3232,3117),(3233,3119),(3235,3120),(3236,3121),(3238,3124),(3239,3125),(3241,3126),(3243,3127),(3245,3130),(3246,3131),(3248,3132),(3250,3133),(3252,3136),(3253,3137),(3255,3138),(3257,3139),(3259,3142),(3260,3143),(3262,3144),(3264,3147),(3265,3148),(3266,3149),(3268,3150),(3270,3151),(3272,3154),(3274,3155),(3275,3156),(3276,3157),(3277,3158),(3279,3160),(3280,3161),(3281,3162),(3283,3166),(3284,3167),(3285,3168),(3286,3169),(3287,3170),(3288,3171),(3289,3172),(3290,3173),(3291,3175),(3293,3179),(3294,3180),(3295,3181),(3296,3182),(3297,3183),(3298,3184),(3299,3185),(3300,3186),(3301,3188),(3303,3192),(3304,3193),(3309,3194),(3312,3195),(3314,3196),(3315,3197),(3316,3198),(3318,3200),(3319,3201),(3320,3202),(3322,3206),(3323,3207),(3326,3208),(3329,3209),(3330,3210),(3331,3211),(3332,3212),(3334,3214),(3335,3215),(3336,3216),(3338,3220),(3339,3221),(3344,3222),(3347,3223),(3349,3224),(3350,3225),(3351,3226),(3353,3228),(3354,3229),(3355,3230),(3357,3234),(3358,3235),(3361,3236),(3364,3237),(3365,3238),(3366,3239),(3367,3240),(3369,3242),(3370,3243),(3371,3244),(3373,3249),(3375,3250),(3376,3251),(3377,3252),(3378,3253),(3382,3254),(3383,3255),(3384,3256),(3390,3257),(3392,3259),(3393,3260),(3394,3261),(3395,3262),(3397,3265),(3398,3266),(3402,3267),(3403,3268),(3404,3269),(3407,3270),(3408,3271),(3409,3272),(3414,3273),(3418,3274),(3420,3276),(3421,3277),(3422,3278),(3423,3279),(3424,3280),(3425,3281),(3426,3282),(3427,3283),(3428,3284),(3430,3289),(3431,3290),(3432,3291),(3433,3292),(3434,3293),(3437,3294),(3438,3295),(3444,3297),(3449,3298),(3450,3299),(3453,3302),(3454,3303),(3457,3304),(3458,3305),(3461,3306),(3462,3307),(3470,3309),(3471,3310),(3476,3311),(3477,3312),(3479,3313),(3481,3314),(3484,3320),(3486,3321),(3487,3322),(3488,3323),(3489,3325),(3490,3326),(3491,3327),(3492,3328),(3494,3331),(3496,3332),(3498,3333),(3499,3334),(3500,3335),(3501,3336),(3503,3337),(3505,3338),(3507,3342),(3509,3343),(3510,3344),(3511,3345),(3512,3347),(3513,3348),(3516,3349),(3519,3350),(3520,3351),(3522,3352),(3523,3353),(3526,3354),(3527,3355),(3529,3356),(3532,3357),(3533,3358),(3534,3360),(3535,3361),(3537,3362),(3540,3363),(3541,3364),(3542,3366),(3543,3367),(3544,3368),(3547,3369),(3548,3370),(3550,3371),(3553,3372),(3554,3373),(3555,3375),(3556,3376),(3561,3377),(3564,3378),(3565,3379),(3566,3380),(3571,3382),(3572,3384),(3573,3385),(3574,3386),(3575,3388),(3576,3389),(3578,3390),(3579,3391),(3580,3392),(3581,3393),(3582,3394),(3583,3396),(3584,3397),(3585,3398),(3586,3399),(3591,3400),(3592,3402),(3593,3403),(3594,3404),(3595,3405),(3596,3406),(3597,3408),(3598,3409),(3600,3412),(3601,3413),(3602,3414),(3605,3415),(3606,3416),(3607,3418),(3608,3419),(3609,3420),(3610,3421),(3611,3423),(3612,3424),(3614,3425),(3615,3426),(3616,3427),(3617,3429),(3618,3430),(3619,3431),(3624,3432),(3625,3434),(3626,3435),(3628,3437),(3630,3442),(3632,3443),(3633,3444),(3634,3445),(3635,3446),(3636,3447),(3637,3448),(3638,3449),(3639,3450),(3640,3452),(3641,3453),(3642,3454),(3643,3455),(3646,3456),(3647,3457),(3652,3458),(3657,3459),(3660,3460),(3662,3461),(3664,3462),(3665,3463),(3668,3464),(3671,3465),(3673,3466),(3678,3467),(3679,3468),(3680,3470),(3681,3471),(3683,3472),(3684,3473),(3685,3474),(3688,3475),(3689,3476),(3694,3477),(3699,3478),(3702,3479),(3704,3480),(3705,3481),(3706,3482),(3707,3483),(3710,3484),(3712,3485),(3715,3486),(3720,3487),(3721,3488),(3722,3490),(3723,3491),(3724,3492),(3725,3493),(3726,3494),(3729,3495),(3730,3496),(3732,3497),(3737,3498),(3742,3499),(3745,3500),(3750,3501),(3754,3502),(3755,3503),(3758,3504),(3759,3505),(3761,3506),(3766,3507),(3771,3508),(3774,3509),(3779,3510),(3783,3511),(3784,3512),(3787,3513),(3788,3514),(3790,3515),(3795,3516),(3800,3517),(3803,3518),(3808,3519),(3811,3520),(3816,3522),(3819,3523),(3820,3524),(3825,3525),(3830,3526),(3833,3527),(3838,3528),(3839,3530),(3840,3531),(3841,3532),(3843,3533),(3844,3534),(3845,3535),(3846,3536),(3847,3537),(3848,3538),(3850,3539),(3851,3540),(3852,3541),(3854,3546),(3856,3547),(3857,3548),(3858,3549),(3859,3550),(3860,3551),(3861,3552),(3862,3553),(3863,3554),(3864,3555),(3865,3556),(3866,3557),(3867,3558),(3868,3560),(3869,3561),(3870,3562),(3871,3563),(3872,3564),(3875,3565),(3876,3567),(3877,3568),(3883,3569),(3884,3571),(3885,3572),(3886,3573),(3887,3574),(3888,3575),(3891,3576),(3892,3577),(3893,3578),(3894,3579),(3895,3580),(3896,3581),(3902,3583),(3911,3584),(3913,3585),(3914,3586),(3917,3587),(3920,3588),(3922,3589),(3927,3590),(3928,3591),(3929,3594),(3930,3595),(3932,3596),(3933,3597),(3934,3598),(3935,3599),(3936,3601),(3937,3602),(3939,3603),(3941,3604),(3942,3605),(3943,3606),(3948,3607),(3953,3608),(3958,3609),(3959,3610),(3960,3611),(3968,3613),(3972,3616),(3973,3617),(3974,3618),(3975,3619),(3976,3620),(3982,3622),(3991,3623),(3993,3624),(3994,3625),(3997,3626),(3999,3627),(4002,3628),(4007,3629),(4008,3630),(4009,3633),(4010,3634),(4011,3635),(4012,3636),(4013,3637),(4017,3638),(4018,3639),(4021,3640),(4025,3641),(4028,3643),(4032,3645),(4033,3646),(4034,3647),(4038,3648),(4039,3649),(4042,3650),(4046,3651),(4049,3653),(4053,3655),(4054,3656),(4055,3657),(4059,3658),(4060,3659),(4063,3660),(4067,3661),(4070,3663),(4074,3665),(4075,3666),(4081,3667),(4087,3668),(4093,3669),(4094,3670),(4095,3671),(4101,3672),(4102,3673),(4103,3674),(4104,3675),(4113,3676),(4114,3677),(4115,3678),(4119,3679),(4120,3680),(4124,3681),(4128,3682),(4131,3684),(4135,3686),(4136,3687),(4137,3688),(4146,3689),(4147,3690),(4148,3691),(4152,3692),(4153,3693),(4157,3694),(4161,3695),(4164,3697),(4168,3699),(4169,3700),(4173,3701),(4174,3702),(4179,3704),(4183,3706),(4184,3708),(4185,3709),(4186,3710),(4188,3711),(4189,3712),(4191,3715),(4192,3716),(4193,3717),(4194,3718),(4195,3719),(4196,3722),(4197,3723),(4198,3724),(4204,3726),(4213,3727),(4214,3728),(4215,3730),(4216,3731),(4217,3732),(4219,3733),(4220,3734),(4221,3735),(4222,3736),(4223,3737),(4224,3738),(4226,3739),(4227,3740),(4228,3741),(4230,3744),(4232,3745),(4233,3746),(4234,3747),(4235,3748),(4236,3749),(4237,3750),(4238,3751),(4239,3752),(4240,3753),(4241,3754),(4242,3755),(4243,3756),(4244,3757),(4245,3758),(4246,3759),(4247,3760),(4248,3761),(4249,3762),(4250,3763),(4251,3764),(4252,3765),(4253,3767),(4256,3768),(4258,3769),(4260,3770),(4262,3771),(4265,3772),(4268,3773),(4271,3774),(4276,3775),(4280,3776),(4283,3777),(4284,3778),(4285,3779),(4286,3780),(4287,3781),(4288,3782),(4289,3783),(4290,3784),(4291,3786),(4292,3788),(4294,3789),(4295,3790),(4296,3791),(4297,3792),(4298,3794),(4299,3795),(4300,3796),(4301,3797),(4302,3798),(4303,3799),(4304,3800),(4305,3801),(4306,3802),(4307,3803),(4308,3804),(4309,3805),(4310,3806),(4311,3807),(4312,3808),(4313,3809),(4314,3811),(4315,3813),(4317,3814),(4319,3815),(4321,3816),(4323,3817),(4325,3818),(4327,3821),(4328,3822),(4333,3825),(4334,3826),(4339,3827),(4344,3828),(4345,3829),(4346,3830),(4350,3831),(4354,3832),(4360,3833),(4364,3836),(4365,3837),(4368,3838),(4371,3839),(4372,3840),(4373,3841),(4375,3842),(4377,3843),(4380,3844),(4382,3848),(4383,3849),(4384,3850),(4385,3851),(4387,3852),(4388,3854),(4390,3857),(4391,3858),(4392,3859),(4393,3860),(4395,3861),(4396,3863),(4398,3866),(4399,3867),(4400,3868),(4401,3869),(4403,3870),(4404,3872),(4406,3875),(4408,3876),(4410,3877),(4411,3878),(4412,3879),(4413,3881),(4415,3884),(4419,3885),(4420,3886),(4421,3887),(4422,3888),(4423,3889),(4424,3890),(4425,3891),(4426,3892),(4429,3893),(4432,3894),(4433,3895),(4434,3896),(4435,3897),(4436,3898),(4437,3899),(4438,3901),(4439,3902),(4443,3905),(4447,3906),(4448,3907),(4449,3908),(4450,3909),(4451,3910),(4452,3911),(4453,3912),(4454,3913),(4457,3914),(4460,3915),(4461,3916),(4462,3917),(4463,3918),(4464,3919),(4465,3920),(4466,3922),(4467,3923),(4471,3926),(4473,3927),(4474,3928),(4475,3929),(4476,3931),(4478,3934),(4479,3935),(4480,3936),(4484,3939),(4487,3940),(4490,3941),(4493,3942),(4495,3943),(4498,3944),(4504,3947),(4505,3948),(4506,3949),(4510,3952),(4511,3953),(4512,3954),(4516,3957),(4517,3958),(4520,3959),(4523,3960),(4524,3961),(4525,3962),(4527,3963),(4529,3964),(4532,3965),(4534,3968),(4536,3969),(4537,3970),(4538,3971),(4539,3972),(4541,3973),(4543,3974),(4545,3975),(4547,3976),(4549,3978),(4550,3979),(4551,3980),(4552,3981),(4553,3982),(4554,3983),(4555,3984),(4556,3985),(4557,3986),(4558,3987),(4559,3988),(4560,3989),(4561,3990),(4562,3991),(4563,3992),(4564,3994),(4565,3995),(4566,3996),(4567,3997),(4568,3998),(4569,3999),(4570,4000),(4571,4001),(4572,4002),(4573,4003),(4574,4004),(4575,4005),(4576,4006),(4578,4008),(4579,4009),(4580,4010),(4581,4012),(4582,4013),(4585,4016),(4586,4017),(4588,4020),(4589,4021),(4590,4022),(4591,4023),(4593,4024),(4594,4026),(4596,4029),(4597,4030),(4598,4031),(4599,4032),(4601,4033),(4602,4035),(4604,4038),(4606,4039),(4607,4040),(4608,4041),(4609,4042),(4610,4043),(4611,4044),(4612,4045),(4614,4046),(4615,4048),(4616,4049),(4617,4050),(4619,4051),(4621,4052),(4622,4054),(4623,4055),(4624,4056),(4625,4057),(4626,4058),(4629,4059),(4630,4061),(4632,4062),(4633,4063),(4634,4065),(4635,4066),(4636,4067),(4637,4068),(4638,4069),(4639,4070),(4641,4071),(4642,4072),(4643,4073),(4644,4074),(4645,4075),(4646,4076),(4647,4077),(4648,4078),(4649,4079),(4650,4080),(4651,4082),(4652,4083),(4653,4084),(4655,4085),(4656,4086),(4657,4087),(4658,4088),(4659,4089),(4660,4090),(4661,4091),(4662,4093),(4664,4096),(4665,4098),(4666,4099),(4667,4100),(4668,4103),(4672,4104),(4673,4105),(4674,4106),(4675,4108),(4677,4109),(4679,4113),(4680,4114),(4681,4115),(4682,4116),(4684,4118),(4685,4119),(4687,4120),(4689,4123),(4690,4124),(4691,4125),(4692,4126),(4693,4127),(4695,4129),(4696,4130),(4698,4131),(4699,4132),(4701,4133),(4703,4136),(4704,4137),(4705,4138),(4707,4139),(4708,4140),(4710,4141),(4712,4144),(4714,4145),(4715,4146),(4716,4147),(4717,4148),(4718,4149),(4719,4150),(4720,4151),(4721,4152),(4722,4153),(4723,4154),(4724,4155),(4725,4156),(4726,4158),(4727,4159),(4728,4160),(4729,4161),(4730,4162),(4731,4163),(4732,4165),(4733,4166),(4734,4167),(4735,4168),(4736,4169),(4737,4170),(4738,4171),(4740,4174),(4741,4175),(4742,4176),(4743,4177),(4744,4179),(4745,4180),(4747,4181),(4748,4182),(4749,4183),(4751,4185),(4752,4187),(4754,4190),(4756,4191),(4757,4192),(4758,4193),(4759,4194),(4760,4195),(4763,4196),(4764,4197),(4765,4198),(4766,4199),(4767,4200),(4768,4201),(4769,4202),(4770,4203),(4771,4204),(4772,4205),(4773,4206),(4774,4207),(4775,4208),(4776,4209),(4777,4210),(4778,4211),(4779,4212),(4780,4213),(4781,4214),(4782,4216),(4783,4217),(4784,4218),(4785,4219),(4786,4220),(4787,4222),(4788,4223),(4790,4224),(4791,4225),(4792,4226),(4793,4228),(4794,4229),(4796,4230),(4797,4231),(4798,4232),(4799,4234),(4800,4235),(4802,4236),(4803,4237),(4804,4238),(4805,4240),(4806,4241),(4807,4242),(4808,4243),(4809,4245),(4810,4246),(4811,4247),(4812,4249),(4813,4250),(4814,4251),(4815,4253),(4816,4254),(4818,4255),(4821,4256),(4822,4257),(4823,4258),(4824,4259),(4826,4260),(4827,4261),(4829,4262),(4831,4263),(4832,4266),(4833,4268),(4834,4269),(4835,4270),(4836,4271),(4837,4272),(4838,4273),(4839,4274),(4840,4275),(4841,4276),(4842,4278),(4843,4279),(4844,4282),(4845,4283),(4846,4284),(4847,4286),(4848,4287),(4849,4288),(4850,4290),(4851,4291),(4852,4292),(4853,4293),(4854,4294),(4855,4295),(4856,4296),(4857,4297),(4858,4299),(4859,4300),(4860,4301),(4861,4302),(4862,4303),(4863,4305),(4865,4308),(4866,4309),(4867,4310),(4868,4311),(4869,4312),(4870,4313),(4873,4314),(4874,4316),(4875,4317),(4876,4318),(4877,4319),(4878,4320),(4880,4322),(4882,4326),(4883,4327),(4884,4328),(4885,4330),(4886,4331),(4887,4333),(4889,4336),(4890,4337),(4891,4338),(4892,4339),(4894,4340),(4895,4342),(4897,4346),(4898,4347),(4899,4348),(4902,4349),(4904,4350),(4905,4351),(4906,4352),(4908,4353),(4910,4355),(4912,4356),(4914,4360),(4915,4361),(4917,4362),(4918,4363),(4919,4364),(4920,4367),(4922,4370),(4923,4371),(4924,4372),(4925,4373),(4927,4374),(4928,4376),(4930,4382),(4932,4383),(4933,4384),(4934,4385),(4935,4386),(4936,4387),(4937,4388),(4938,4389),(4939,4390),(4940,4391),(4941,4392),(4942,4393),(4943,4394),(4944,4395),(4945,4396),(4946,4397),(4947,4399),(4948,4400),(4949,4401),(4950,4402),(4951,4403),(4952,4404),(4953,4405),(4954,4406),(4955,4407),(4956,4408),(4957,4409),(4958,4410),(4959,4411),(4960,4412),(4961,4413),(4962,4414),(4963,4415),(4964,4417),(4965,4418),(4966,4419),(4967,4420),(4968,4421),(4969,4423),(4970,4424),(4971,4425),(4972,4426),(4973,4427),(4974,4429),(4975,4430),(4976,4431),(4977,4432),(4978,4433),(4979,4434),(4980,4435),(4981,4436),(4982,4437),(4983,4438),(4985,4439),(4987,4441),(4988,4442),(4990,4444),(4991,4445),(4992,4446),(4993,4447),(4995,4448),(4996,4449),(4998,4450),(5000,4451),(5001,4454),(5002,4456),(5003,4457),(5004,4458),(5005,4459),(5006,4460),(5007,4461),(5009,4462),(5010,4464),(5011,4465),(5012,4466),(5013,4467),(5018,4469),(5019,4472),(5020,4473),(5021,4474),(5022,4475),(5024,4476),(5025,4477),(5026,4478),(5027,4479),(5028,4480),(5029,4481),(5030,4482),(5031,4483),(5032,4484),(5033,4485),(5034,4486),(5035,4487),(5036,4488),(5037,4490),(5038,4491),(5039,4492),(5041,4493),(5043,4494),(5049,4495),(5050,4496),(5053,4498),(5056,4501),(5058,4503),(5060,4504),(5061,4505),(5063,4506),(5065,4507),(5067,4508),(5070,4509),(5073,4510),(5075,4514),(5076,4515),(5077,4516),(5078,4517),(5079,4518),(5080,4519),(5081,4520),(5082,4521),(5083,4522),(5084,4523),(5085,4524),(5086,4525),(5087,4526),(5088,4527),(5089,4529),(5090,4530),(5091,4531),(5093,4532),(5095,4533),(5101,4534),(5102,4535),(5104,4537),(5105,4539),(5106,4540),(5109,4541),(5110,4542),(5111,4543),(5112,4544),(5113,4546),(5114,4547),(5115,4548),(5116,4549),(5117,4551),(5118,4552),(5119,4553),(5120,4554),(5121,4555),(5122,4556),(5123,4557),(5124,4558),(5125,4559),(5126,4560),(5130,4561),(5131,4562),(5132,4563),(5134,4565),(5136,4566),(5138,4570),(5139,4571),(5140,4572),(5141,4574),(5142,4575),(5143,4578),(5144,4579),(5145,4580),(5146,4581),(5147,4582),(5148,4583),(5149,4585),(5150,4587),(5151,4588),(5152,4589),(5153,4590),(5154,4592),(5155,4594),(5156,4596),(5157,4597),(5160,4598),(5164,4599),(5171,4602),(5172,4603),(5173,4604),(5174,4605),(5175,4606),(5177,4607),(5178,4609),(5180,4612),(5182,4613),(5183,4614),(5184,4615),(5185,4616),(5186,4617),(5187,4618),(5188,4619),(5189,4620),(5190,4621),(5191,4622),(5192,4623),(5193,4624),(5194,4625),(5196,4627),(5197,4628),(5198,4629),(5199,4630),(5200,4632),(5201,4633),(5202,4635),(5203,4637),(5204,4638),(5205,4639),(5206,4640),(5207,4641),(5208,4642),(5209,4643),(5210,4644),(5211,4645),(5212,4646),(5213,4647),(5214,4648),(5215,4649),(5216,4650),(5217,4651),(5218,4652),(5219,4653),(5220,4654),(5221,4655),(5222,4656),(5223,4657),(5224,4658),(5225,4659),(5226,4660),(5227,4661),(5228,4662),(5229,4663),(5230,4664),(5231,4665),(5232,4666),(5237,4669),(5238,4670),(5241,4671),(5242,4672),(5243,4673),(5244,4674),(5245,4675),(5246,4676),(5247,4677),(5248,4678),(5249,4679),(5250,4680),(5251,4681),(5252,4682),(5253,4683),(5254,4684),(5255,4685),(5256,4686),(5257,4687),(5258,4688),(5259,4689),(5260,4690),(5261,4691),(5263,4694),(5264,4695),(5266,4696),(5268,4697),(5270,4698),(5272,4699),(5274,4700),(5276,4701),(5278,4702),(5279,4703),(5281,4704),(5283,4707),(5284,4708),(5285,4709),(5287,4710),(5289,4713),(5290,4714),(5291,4715),(5292,4716),(5293,4717),(5295,4719),(5296,4720),(5298,4721),(5299,4722),(5301,4723),(5303,4726),(5304,4727),(5305,4728),(5306,4729),(5307,4730),(5309,4732),(5310,4733),(5312,4734),(5314,4737),(5315,4738),(5316,4739),(5317,4740),(5318,4741),(5320,4743),(5321,4744),(5323,4745),(5325,4748),(5326,4749),(5327,4750),(5328,4751),(5329,4752),(5331,4754),(5332,4755),(5334,4756),(5336,4759),(5337,4760),(5338,4761),(5339,4762),(5341,4763),(5343,4764),(5345,4765),(5346,4767),(5347,4768),(5349,4769),(5351,4770),(5353,4771),(5354,4773),(5355,4774),(5357,4775),(5359,4776),(5360,4778),(5361,4779),(5363,4780),(5365,4781),(5367,4782),(5369,4783),(5370,4785),(5371,4786),(5373,4787),(5374,4789),(5375,4790),(5377,4791),(5379,4792),(5380,4794),(5381,4795),(5383,4796),(5384,4798),(5385,4799),(5387,4800),(5389,4801),(5391,4802),(5392,4804),(5393,4805),(5395,4806),(5397,4807),(5398,4809),(5400,4812),(5401,4813),(5403,4814),(5405,4815),(5407,4816),(5409,4817),(5411,4818),(5413,4819),(5415,4820),(5417,4821),(5419,4822),(5421,4823),(5423,4824),(5425,4825),(5427,4826),(5429,4827),(5431,4828),(5433,4829),(5435,4830),(5437,4831),(5439,4838),(5441,4839),(5442,4840),(5443,4841),(5444,4842),(5445,4843),(5446,4844),(5447,4845),(5448,4846),(5450,4848),(5451,4850),(5452,4851),(5453,4852),(5456,4853),(5457,4854),(5458,4855),(5459,4856),(5460,4857),(5462,4858),(5465,4859),(5467,4860),(5468,4861),(5469,4863),(5470,4864),(5471,4865),(5474,4866),(5475,4867),(5476,4868),(5477,4869),(5479,4870),(5480,4871),(5481,4872),(5482,4873),(5483,4874),(5484,4875),(5485,4876),(5488,4877),(5492,4878),(5493,4879),(5494,4880),(5495,4881),(5496,4882),(5497,4883),(5498,4884),(5500,4885),(5501,4886),(5502,4887),(5505,4888),(5507,4889),(5509,4890),(5510,4891),(5513,4892),(5515,4893),(5517,4895),(5518,4896),(5519,4897),(5520,4898),(5521,4899),(5522,4900),(5523,4901),(5524,4902),(5525,4903),(5526,4904),(5527,4905),(5528,4906),(5535,4907),(5536,4909),(5537,4910),(5538,4911),(5539,4912),(5540,4914),(5541,4915),(5542,4916),(5543,4917),(5544,4918),(5545,4919),(5546,4920),(5547,4921),(5548,4922),(5551,4923),(5552,4924),(5553,4925),(5558,4926),(5563,4928),(5564,4929),(5567,4930),(5568,4931),(5569,4932),(5574,4933),(5577,4934),(5578,4937),(5579,4938),(5581,4939),(5582,4940),(5583,4941),(5584,4942),(5585,4943),(5586,4944),(5587,4945),(5589,4946),(5592,4947),(5593,4948),(5594,4950),(5595,4951),(5596,4952),(5597,4953),(5598,4954),(5599,4955),(5600,4956),(5601,4957),(5602,4958),(5603,4959),(5606,4960),(5607,4961),(5608,4962),(5609,4963),(5610,4964),(5611,4965),(5612,4966),(5613,4967),(5614,4968),(5615,4969),(5616,4970),(5617,4971),(5618,4972),(5619,4973),(5620,4974),(5621,4975),(5622,4976),(5623,4977),(5628,4978),(5631,4979),(5632,4980),(5633,4982),(5634,4983),(5636,4984),(5637,4985),(5640,4986),(5643,4987),(5644,4988),(5645,4989),(5646,4990),(5647,4991),(5648,4993),(5649,4994),(5650,4995),(5651,4996),(5652,4997),(5653,4998),(5654,4999),(5655,5000),(5656,5001),(5657,5002),(5658,5003),(5659,5004),(5660,5005),(5661,5006),(5662,5009),(5663,5010),(5664,5012),(5665,5013),(5666,5014),(5668,5015),(5669,5016),(5671,5017),(5674,5018),(5676,5019),(5677,5020),(5678,5021),(5679,5022),(5680,5023),(5681,5024),(5682,5025),(5683,5026),(5684,5027),(5685,5028),(5686,5029),(5688,5030),(5689,5031),(5690,5032),(5693,5033),(5695,5034),(5697,5035),(5698,5036),(5701,5037),(5703,5038),(5705,5040),(5706,5041),(5707,5042),(5708,5043),(5709,5044),(5710,5045),(5711,5046),(5712,5047),(5713,5048),(5714,5049),(5715,5050),(5716,5051),(5725,5052),(5726,5054),(5727,5055),(5728,5056),(5729,5057),(5730,5059),(5731,5060),(5732,5061),(5733,5062),(5734,5063),(5735,5064),(5736,5065),(5737,5066),(5738,5067),(5743,5068),(5744,5069),(5745,5070),(5750,5071),(5755,5073),(5756,5074),(5759,5075),(5760,5076),(5761,5077),(5766,5078),(5769,5079),(5770,5082),(5771,5083),(5773,5084),(5774,5085),(5776,5086),(5779,5087),(5781,5088),(5782,5089),(5783,5090),(5784,5091),(5785,5092),(5786,5094),(5787,5095),(5788,5096),(5789,5099),(5790,5100),(5791,5101),(5793,5102),(5795,5103),(5797,5104),(5799,5105),(5800,5106),(5801,5107),(5802,5108),(5803,5109),(5804,5110),(5807,5111),(5808,5112),(5809,5113),(5812,5115),(5815,5116),(5818,5119),(5819,5120),(5820,5121),(5822,5122),(5825,5123),(5826,5124),(5827,5125),(5828,5126),(5829,5127),(5830,5128),(5833,5130),(5834,5131),(5837,5132),(5840,5133),(5841,5134),(5842,5136),(5845,5137),(5847,5138),(5849,5139),(5851,5140),(5852,5141),(5853,5142),(5854,5143),(5855,5147),(5856,5148),(5857,5149),(5858,5150),(5859,5151),(5860,5152),(5861,5153),(5862,5154),(5863,5155),(5864,5156),(5865,5157),(5866,5158),(5867,5159),(5868,5160),(5869,5161),(5870,5162),(5871,5163),(5872,5164),(5873,5166),(5874,5167),(5875,5168),(5876,5169),(5877,5170),(5878,5171),(5879,5172),(5880,5173),(5881,5174),(5882,5175),(5883,5176),(5884,5177),(5885,5178),(5886,5179),(5888,5180),(5890,5181),(5893,5182),(5895,5183),(5896,5184),(5897,5185),(5900,5186),(5901,5189),(5902,5190),(5903,5191),(5904,5192),(5905,5194),(5906,5195),(5907,5196),(5908,5197),(5909,5198),(5910,5199),(5911,5200),(5912,5201),(5913,5202),(5914,5203),(5915,5204),(5916,5205),(5917,5206),(5918,5207),(5919,5208),(5922,5209),(5923,5212),(5924,5213),(5925,5214),(5926,5215),(5927,5216),(5928,5217),(5929,5218),(5930,5220),(5931,5221),(5932,5222),(5933,5223),(5934,5224),(5935,5226),(5936,5227),(5937,5228),(5938,5230),(5939,5231),(5940,5232),(5941,5233),(5942,5234),(5943,5236),(5945,5238),(5946,5239),(5947,5240),(5948,5241),(5949,5242),(5950,5243),(5951,5244),(5952,5245),(5953,5246),(5954,5247),(5955,5248),(5956,5249),(5957,5250),(5959,5251),(5963,5252),(5966,5253),(5967,5254),(5968,5255),(5969,5256),(5970,5257),(5971,5260),(5972,5261),(5973,5262),(5974,5263),(5975,5264),(5976,5265),(5977,5266),(5978,5267),(5979,5268),(5980,5269),(5981,5270),(5982,5271),(5983,5272),(5984,5273),(5985,5274),(5986,5275),(5987,5276),(5988,5277),(5989,5278),(5990,5279),(5992,5280),(5993,5282),(5994,5283),(5995,5284),(5996,5285),(5997,5286),(5998,5287),(5999,5288),(6000,5289),(6001,5290),(6002,5292),(6003,5293),(6004,5294),(6005,5295),(6006,5296),(6007,5297),(6009,5298),(6011,5299),(6012,5301),(6013,5302),(6015,5303),(6017,5304),(6019,5306),(6020,5307),(6021,5308),(6022,5309),(6023,5310),(6024,5311),(6025,5312),(6026,5313),(6027,5314),(6028,5315),(6029,5316),(6030,5317),(6031,5318),(6032,5319),(6033,5320),(6034,5321),(6035,5323),(6036,5324),(6037,5325),(6038,5326),(6039,5327),(6040,5328),(6041,5329),(6042,5330),(6043,5331),(6044,5332),(6045,5333),(6046,5334),(6047,5335),(6048,5336),(6053,5337),(6054,5338),(6055,5339),(6056,5340),(6057,5341),(6058,5342),(6060,5344),(6061,5345),(6062,5346),(6063,5347),(6064,5348),(6065,5349),(6066,5350),(6067,5351),(6068,5352),(6069,5353),(6070,5354),(6071,5356),(6072,5357),(6073,5358),(6074,5359),(6075,5360),(6076,5361),(6077,5362),(6080,5363),(6081,5364),(6085,5366),(6088,5368),(6089,5369),(6090,5373),(6093,5374),(6096,5375),(6097,5376),(6098,5377),(6099,5378),(6100,5379),(6101,5380),(6102,5381),(6103,5382),(6104,5383),(6105,5384),(6106,5385),(6107,5386),(6108,5387),(6109,5388),(6112,5389),(6113,5390),(6114,5391),(6115,5392),(6116,5393),(6119,5394),(6122,5396),(6123,5397),(6124,5398),(6125,5399),(6126,5400),(6127,5401),(6128,5402),(6129,5403),(6130,5404),(6135,5405),(6136,5408),(6137,5409),(6138,5410),(6139,5411),(6140,5412),(6141,5413),(6142,5414),(6143,5415),(6148,5416),(6149,5418),(6150,5419),(6151,5420),(6152,5421),(6153,5423),(6155,5424),(6156,5425),(6157,5426),(6159,5427),(6160,5428),(6161,5429),(6162,5430),(6163,5431),(6165,5432),(6167,5433),(6168,5434),(6169,5435),(6170,5436),(6171,5437),(6172,5440),(6173,5441),(6174,5442),(6175,5443),(6176,5444),(6177,5445),(6178,5446),(6179,5447),(6182,5448),(6184,5449),(6186,5451),(6188,5452),(6189,5453),(6190,5454),(6191,5455),(6192,5456),(6193,5457),(6194,5458),(6195,5459),(6198,5461),(6199,5463),(6200,5464),(6201,5465),(6202,5466),(6205,5467),(6206,5468),(6208,5469),(6211,5471),(6212,5473),(6213,5475),(6214,5476),(6217,5477),(6218,5479),(6219,5481),(6220,5482),(6221,5483),(6222,5484),(6224,5485),(6225,5486),(6226,5487),(6227,5488),(6229,5489),(6230,5490),(6231,5491),(6234,5492),(6235,5493),(6237,5495),(6240,5497),(6241,5498),(6242,5499),(6243,5500),(6244,5504),(6245,5505),(6246,5506),(6247,5507),(6248,5508),(6249,5509),(6250,5510),(6251,5511),(6252,5512),(6253,5513),(6254,5514),(6255,5515),(6256,5516),(6257,5517),(6259,5518),(6260,5519),(6261,5520),(6262,5521),(6263,5522),(6266,5523),(6267,5524),(6270,5525),(6271,5526),(6274,5527),(6278,5528),(6282,5530),(6283,5531),(6284,5532),(6285,5533),(6286,5534),(6291,5535),(6293,5536),(6294,5537),(6296,5538),(6297,5539),(6300,5540),(6301,5541),(6302,5542),(6303,5543),(6304,5544),(6305,5545),(6310,5546),(6312,5547),(6313,5548),(6315,5549),(6316,5550),(6319,5551),(6320,5552),(6323,5553),(6324,5554),(6325,5555),(6326,5556),(6328,5557),(6329,5558),(6330,5559),(6332,5560),(6335,5561),(6336,5562),(6338,5563),(6339,5564),(6342,5565),(6343,5566),(6345,5567),(6346,5568),(6348,5569),(6349,5570),(6350,5571),(6354,5572),(6355,5573),(6356,5574),(6359,5575),(6360,5576),(6364,5577),(6366,5578),(6369,5579),(6371,5581),(6373,5582),(6374,5583),(6375,5584),(6376,5585),(6379,5586),(6380,5587),(6383,5588),(6384,5590),(6385,5591),(6386,5592),(6390,5594),(6391,5595),(6392,5596),(6393,5597),(6394,5598),(6395,5599),(6397,5600),(6398,5601),(6399,5602),(6402,5603),(6404,5604),(6406,5605),(6407,5606),(6410,5607),(6412,5608),(6414,5610),(6415,5611),(6416,5612),(6417,5613),(6418,5614),(6419,5615),(6420,5616),(6421,5617),(6422,5618),(6423,5619),(6424,5620),(6425,5621),(6430,5622),(6431,5624),(6432,5625),(6433,5626),(6434,5627),(6435,5629),(6436,5630),(6437,5631),(6438,5632),(6439,5633),(6440,5634),(6441,5635),(6442,5636),(6443,5637),(6444,5638),(6445,5639),(6446,5640),(6451,5641),(6456,5643),(6457,5644),(6460,5645),(6461,5646),(6462,5647),(6467,5648),(6470,5649),(6471,5652),(6472,5653),(6474,5654),(6475,5655),(6476,5656),(6477,5657),(6478,5658),(6479,5659),(6481,5660),(6484,5661),(6485,5662),(6486,5666),(6487,5667),(6488,5668),(6489,5669),(6490,5670),(6491,5671),(6492,5672),(6493,5673),(6494,5674),(6495,5675),(6496,5676),(6497,5677),(6498,5678),(6499,5679),(6500,5680),(6501,5681),(6502,5682),(6503,5683),(6507,5684),(6508,5685),(6509,5687),(6510,5690),(6511,5691),(6512,5692),(6513,5693),(6514,5694),(6521,5696),(6522,5698),(6523,5699),(6524,5701),(6525,5702),(6526,5703),(6527,5704),(6528,5705),(6529,5706),(6530,5707),(6531,5708),(6533,5709),(6534,5710),(6535,5711),(6536,5712),(6537,5713),(6538,5714),(6539,5715),(6540,5716),(6541,5717),(6543,5718),(6545,5719),(6546,5720),(6548,5722),(6549,5723),(6550,5724),(6551,5725),(6552,5726),(6553,5727),(6555,5728),(6556,5729),(6557,5730),(6558,5733),(6559,5734),(6560,5735),(6561,5736),(6562,5738),(6563,5739),(6564,5740),(6565,5741),(6566,5742),(6567,5743),(6568,5744),(6569,5745),(6571,5746),(6572,5747),(6573,5748),(6574,5749),(6576,5750),(6578,5752),(6579,5753),(6580,5754),(6582,5757),(6583,5758),(6584,5759),(6586,5760),(6587,5761),(6588,5762),(6589,5763),(6590,5764),(6591,5765),(6593,5766),(6596,5767),(6597,5768),(6598,5770),(6599,5771),(6600,5772),(6602,5773),(6603,5774),(6604,5775),(6605,5776),(6606,5777),(6607,5778),(6609,5779),(6612,5780),(6613,5781),(6614,5783),(6615,5784),(6617,5785),(6618,5786),(6619,5787),(6620,5788),(6621,5789),(6622,5790),(6624,5791),(6625,5792),(6626,5793),(6627,5797),(6628,5798),(6629,5799),(6630,5800),(6631,5801),(6632,5802),(6633,5803),(6634,5804),(6635,5805),(6637,5806),(6638,5807),(6639,5808),(6640,5809),(6641,5810),(6642,5811),(6643,5812),(6646,5813),(6648,5814),(6649,5815),(6650,5816),(6651,5817),(6652,5818),(6653,5820),(6654,5822),(6655,5827),(6656,5828),(6657,5829),(6658,5830),(6659,5831),(6660,5832),(6661,5833),(6662,5834),(6666,5835),(6667,5836),(6669,5838),(6670,5840),(6671,5841),(6672,5842),(6673,5843),(6674,5844),(6675,5845),(6677,5846),(6678,5847),(6680,5848),(6683,5849),(6684,5850),(6685,5851),(6686,5852),(6688,5853),(6689,5854),(6690,5855),(6693,5856),(6694,5857),(6696,5859),(6699,5861),(6700,5862),(6701,5863),(6702,5866),(6703,5867),(6704,5868),(6705,5869),(6706,5870),(6707,5871),(6709,5874),(6713,5875),(6714,5876),(6715,5877),(6716,5878),(6717,5879),(6718,5880),(6721,5881),(6725,5882),(6726,5883),(6727,5884),(6728,5885),(6730,5886),(6731,5887),(6736,5888),(6737,5889),(6738,5890),(6744,5891),(6745,5893),(6746,5894),(6747,5895),(6748,5896),(6750,5897),(6751,5899),(6752,5900),(6754,5901),(6756,5902),(6759,5903),(6761,5905),(6764,5906),(6771,5907),(6772,5908),(6773,5909),(6774,5910),(6775,5911),(6776,5912),(6778,5915),(6779,5916),(6780,5917),(6781,5918),(6782,5919),(6783,5920),(6784,5922),(6785,5923),(6786,5924),(6787,5925),(6788,5926),(6790,5927),(6791,5928),(6793,5929),(6796,5930),(6798,5931),(6799,5932),(6800,5933),(6801,5934),(6802,5935),(6803,5937),(6804,5938),(6805,5939),(6806,5940),(6807,5941),(6808,5942),(6809,5943),(6810,5944),(6811,5945),(6816,5946),(6817,5947),(6818,5948),(6824,5949),(6825,5950),(6827,5951),(6828,5952),(6829,5953),(6830,5954),(6832,5955),(6833,5956),(6835,5958),(6837,5960),(6838,5961),(6839,5962),(6840,5963),(6841,5964),(6842,5965),(6843,5966),(6845,5967),(6848,5968),(6849,5969),(6850,5970),(6851,5971),(6852,5972),(6853,5973),(6855,5974),(6856,5975),(6859,5976),(6862,5977),(6863,5978),(6864,5979),(6865,5980),(6866,5981),(6867,5983),(6868,5984),(6869,5985),(6872,5986),(6874,5988),(6875,5989),(6876,5990),(6877,5991),(6879,5992),(6880,5993),(6881,5994),(6883,5995),(6886,5996),(6887,5997),(6888,5998),(6889,5999),(6890,6000),(6891,6002),(6892,6003),(6893,6004),(6895,6005),(6896,6006),(6897,6007),(6898,6008),(6899,6009),(6904,6010),(6905,6013),(6906,6014),(6907,6015),(6909,6016),(6911,6018),(6912,6019),(6913,6020),(6914,6021),(6916,6023),(6917,6025),(6918,6026),(6919,6027),(6921,6028),(6922,6029),(6923,6030),(6925,6031),(6926,6032),(6930,6034),(6931,6036),(6932,6037),(6933,6038),(6934,6039),(6935,6040),(6937,6042),(6938,6043),(6944,6044),(6947,6045),(6950,6046),(6951,6047),(6952,6050),(6953,6051),(6955,6053),(6956,6054),(6957,6055),(6958,6058),(6959,6059),(6960,6060),(6961,6061),(6962,6062),(6963,6063),(6964,6064),(6965,6065),(6967,6066),(6968,6067),(6969,6068),(6970,6069),(6971,6070),(6972,6071),(6973,6072),(6980,6074),(6981,6076),(6982,6077),(6983,6078),(6984,6079),(6985,6080),(6986,6081),(6987,6082),(6988,6083),(6989,6084),(6990,6085),(6991,6086),(6992,6087),(6993,6088),(6994,6089),(6996,6090),(6997,6091),(6999,6093),(7000,6094),(7001,6095),(7002,6096),(7003,6097),(7004,6098),(7005,6099),(7006,6100),(7008,6101),(7009,6102),(7012,6105),(7013,6106),(7014,6107),(7015,6108),(7016,6109),(7018,6110),(7019,6111),(7022,6112),(7023,6116),(7024,6117),(7025,6118),(7026,6119),(7030,6120),(7033,6121),(7034,6122),(7035,6123),(7036,6124),(7037,6125),(7038,6127),(7039,6128),(7040,6129),(7041,6130),(7042,6131),(7043,6132),(7044,6133),(7045,6134),(7046,6135),(7047,6136),(7048,6137),(7049,6138),(7050,6139),(7051,6140),(7052,6141),(7053,6142),(7054,6146),(7055,6147),(7056,6148),(7057,6149),(7058,6150),(7059,6151),(7060,6152),(7061,6153),(7062,6154),(7063,6155),(7064,6156),(7068,6157),(7071,6159),(7072,6160),(7074,6162),(7078,6163),(7081,6164),(7082,6165),(7083,6166),(7084,6167),(7085,6168),(7086,6170),(7087,6171),(7088,6172),(7089,6173),(7090,6174),(7094,6175),(7097,6176),(7098,6178),(7099,6179),(7100,6180),(7101,6182),(7102,6183),(7103,6184),(7104,6185),(7105,6186),(7106,6187),(7107,6188),(7108,6189),(7110,6190),(7113,6191),(7114,6192),(7115,6193),(7116,6195),(7118,6196),(7119,6197),(7121,6198),(7124,6199),(7125,6200),(7132,6201),(7139,6202),(7140,6203),(7142,6204),(7147,6205),(7151,6207),(7152,6208),(7153,6209),(7154,6210),(7156,6211),(7161,6212),(7164,6214),(7165,6215),(7166,6216),(7168,6217),(7169,6218),(7170,6219),(7171,6220),(7172,6221),(7173,6222),(7174,6223),(7175,6225),(7176,6226),(7177,6227),(7178,6228),(7179,6229),(7180,6230),(7181,6232),(7182,6233),(7183,6234),(7184,6235),(7185,6236),(7186,6237),(7187,6238),(7188,6239),(7189,6240),(7190,6241),(7191,6242),(7192,6243),(7193,6244),(7195,6245),(7196,6246),(7197,6247),(7198,6248),(7199,6249),(7200,6250),(7203,6251),(7205,6252),(7206,6253),(7207,6255),(7208,6256),(7209,6257),(7210,6258),(7211,6259),(7212,6260),(7213,6261),(7214,6262),(7215,6263),(7216,6264),(7217,6265),(7218,6266),(7219,6267),(7220,6268),(7222,6269),(7223,6270),(7224,6271),(7225,6272),(7226,6273),(7227,6274),(7228,6275),(7231,6276),(7232,6277),(7233,6279),(7234,6280),(7235,6281),(7236,6282),(7237,6283),(7238,6284),(7239,6285),(7240,6286),(7241,6287),(7242,6288),(7243,6289),(7244,6290),(7245,6291),(7246,6292),(7247,6293),(7248,6294),(7249,6295),(7250,6296),(7251,6297),(7253,6298),(7256,6299),(7257,6300),(7258,6302),(7259,6303),(7260,6304),(7261,6305),(7262,6306),(7263,6307),(7264,6308),(7266,6309),(7267,6310),(7268,6311),(7269,6312),(7270,6313),(7271,6314),(7273,6315),(7276,6316),(7277,6317),(7278,6319),(7279,6320),(7280,6321),(7282,6322),(7283,6323),(7284,6324),(7285,6325),(7286,6326),(7287,6327),(7289,6328),(7290,6329),(7291,6330),(7292,6332),(7293,6333),(7294,6334),(7295,6336),(7296,6337),(7297,6338),(7298,6339),(7299,6340),(7300,6342),(7301,6343),(7302,6344),(7303,6345),(7304,6346),(7305,6347),(7306,6348),(7307,6349),(7308,6352),(7309,6353),(7310,6354),(7311,6355),(7312,6356),(7313,6357),(7314,6358),(7315,6359),(7316,6360),(7317,6361),(7320,6362),(7321,6365),(7324,6367),(7325,6368),(7326,6369),(7327,6371),(7328,6372),(7329,6373),(7330,6374),(7331,6375),(7332,6376),(7333,6377),(7334,6378),(7335,6379),(7342,6381),(7343,6383),(7344,6384),(7345,6385),(7346,6386),(7347,6387),(7348,6388),(7349,6389),(7350,6390),(7351,6391),(7352,6392),(7353,6393),(7354,6394),(7355,6395),(7356,6396),(7358,6397),(7359,6398),(7360,6399),(7361,6401),(7362,6402),(7363,6403),(7364,6404),(7365,6405),(7366,6406),(7367,6407),(7368,6408),(7370,6409),(7371,6410),(7373,6411),(7374,6413),(7375,6416),(7376,6417),(7377,6418),(7378,6419),(7379,6420),(7380,6421),(7381,6422),(7382,6423),(7383,6424),(7386,6425),(7387,6426),(7388,6427),(7389,6428),(7390,6429),(7391,6430),(7392,6431),(7393,6432),(7396,6433),(7397,6434),(7398,6435),(7399,6436),(7400,6437),(7401,6438),(7402,6439),(7403,6440),(7405,6441),(7408,6442),(7409,6443),(7411,6444),(7412,6445),(7413,6446),(7414,6447),(7415,6448),(7416,6449),(7417,6450),(7420,6451),(7421,6452),(7424,6453),(7425,6454),(7426,6455),(7427,6456),(7428,6457),(7429,6458),(7430,6459),(7434,6460),(7435,6461),(7436,6462),(7439,6463),(7440,6464),(7444,6465),(7447,6467),(7448,6468),(7449,6469),(7450,6470),(7451,6471),(7454,6472),(7455,6473),(7456,6475),(7457,6476),(7458,6477),(7460,6478),(7461,6479),(7462,6480),(7463,6481),(7464,6482),(7465,6483),(7467,6484),(7473,6485),(7474,6486),(7475,6488),(7479,6492),(7481,6493),(7482,6494),(7484,6495),(7485,6496),(7486,6497),(7487,6498),(7488,6500),(7489,6502),(7490,6503),(7491,6504),(7492,6505),(7493,6507),(7494,6508),(7496,6511),(7498,6512),(7499,6513),(7500,6514),(7502,6515),(7503,6516),(7504,6517),(7505,6518),(7506,6519),(7508,6520),(7511,6521),(7513,6522),(7514,6523),(7516,6524),(7517,6525),(7518,6526),(7519,6527),(7520,6528),(7521,6529),(7522,6530),(7524,6531),(7527,6532),(7529,6533),(7530,6534),(7531,6535),(7533,6536),(7535,6537),(7536,6538),(7537,6539),(7540,6540),(7542,6542),(7543,6543),(7544,6544),(7549,6545),(7551,6547),(7554,6548),(7555,6551),(7556,6552),(7560,6553),(7568,6554),(7569,6555),(7570,6557),(7571,6558),(7572,6561),(7573,6562),(7575,6563),(7576,6564),(7580,6565),(7586,6567),(7587,6568),(7591,6569),(7598,6572),(7599,6573),(7603,6574),(7609,6576),(7610,6577),(7614,6578),(7620,6583),(7623,6584),(7624,6585),(7625,6586),(7627,6587),(7629,6588),(7636,6589),(7643,6590),(7645,6592),(7646,6593),(7647,6594),(7650,6595),(7651,6596),(7655,6599),(7656,6600),(7657,6601),(7658,6602),(7659,6603),(7660,6604),(7663,6608),(7664,6609),(7666,6610),(7667,6611),(7668,6612),(7671,6613),(7672,6614),(7673,6615),(7676,6617),(7679,6619),(7680,6620),(7684,6621),(7685,6622),(7688,6623),(7692,6624),(7695,6626),(7698,6627),(7699,6629),(7700,6630),(7701,6631),(7705,6632),(7706,6634),(7707,6635),(7710,6636),(7711,6637),(7713,6638),(7716,6639),(7717,6640),(7718,6641),(7719,6642),(7723,6643),(7724,6645),(7726,6647),(7727,6648),(7730,6649),(7731,6650),(7733,6651),(7736,6652),(7737,6653),(7738,6654),(7739,6656),(7740,6657),(7741,6658),(7742,6659),(7743,6660),(7744,6661),(7747,6662),(7749,6663),(7750,6664),(7752,6665),(7753,6667),(7754,6668),(7756,6669),(7757,6670),(7758,6671),(7759,6672),(7760,6673),(7762,6674),(7765,6675),(7767,6676),(7769,6679),(7771,6680),(7772,6681),(7773,6682),(7775,6683),(7776,6684),(7777,6685),(7778,6686),(7779,6687),(7781,6688),(7784,6689),(7786,6690),(7787,6691),(7788,6692),(7789,6693),(7790,6694),(7791,6695),(7793,6696),(7794,6697),(7795,6698),(7796,6699),(7799,6700),(7801,6701),(7802,6702),(7806,6703),(7807,6704),(7808,6705),(7809,6706),(7810,6707),(7811,6708),(7814,6709),(7816,6711),(7817,6712),(7818,6714),(7819,6715),(7820,6716),(7821,6717),(7822,6718),(7823,6720),(7824,6721),(7825,6722),(7826,6723),(7827,6724),(7829,6725),(7834,6726),(7835,6727),(7839,6728),(7840,6729),(7841,6730),(7842,6731),(7843,6732),(7844,6733),(7845,6734),(7846,6735),(7847,6736),(7848,6737),(7849,6738),(7851,6740),(7853,6742),(7854,6743),(7855,6744),(7856,6745),(7857,6746),(7859,6747),(7864,6748),(7865,6749),(7866,6750),(7867,6751),(7868,6752),(7869,6753),(7870,6754),(7878,6755),(7879,6756),(7880,6757),(7883,6758),(7885,6760),(7886,6761),(7889,6762),(7893,6763),(7894,6765),(7895,6766),(7896,6767),(7899,6768),(7900,6769),(7901,6770),(7902,6771),(7904,6772),(7910,6774),(7911,6775),(7912,6776),(7914,6777),(7916,6778),(7917,6779),(7922,6780),(7923,6781),(7929,6782),(7938,6783),(7939,6784),(7940,6786),(7941,6787),(7942,6788),(7944,6789),(7945,6790),(7949,6791),(7955,6793),(7956,6794),(7960,6795),(7966,6797),(7969,6798),(7970,6799),(7971,6800),(7974,6801),(7975,6802),(7978,6805),(7979,6806),(7981,6807),(7982,6808),(7987,6809),(7988,6810),(7989,6811),(7992,6813),(7995,6815),(7996,6816),(8000,6817),(8001,6818),(8006,6819),(8010,6820),(8013,6822),(8018,6823),(8019,6825),(8020,6826),(8021,6827),(8024,6828),(8025,6829),(8026,6830),(8029,6831),(8031,6832),(8032,6833),(8034,6834),(8035,6837),(8036,6838),(8038,6839),(8039,6840),(8040,6841),(8041,6842),(8042,6843),(8044,6844),(8047,6845),(8049,6846),(8051,6849),(8053,6850),(8054,6851),(8055,6852),(8057,6853),(8058,6854),(8059,6855),(8060,6856),(8061,6857),(8063,6858),(8066,6859),(8068,6860),(8069,6861),(8071,6862),(8072,6863),(8073,6864),(8074,6866),(8075,6867),(8076,6868),(8078,6869),(8079,6870),(8080,6871),(8081,6873),(8082,6874),(8083,6875),(8087,6876),(8093,6878),(8096,6879),(8097,6880),(8098,6881),(8099,6882),(8103,6885),(8106,6888),(8107,6889),(8109,6890),(8110,6891),(8111,6892),(8112,6893),(8115,6894),(8116,6895),(8123,6897),(8126,6898),(8127,6899),(8136,6902),(8139,6903),(8140,6904),(8148,6906),(8149,6907),(8154,6909),(8155,6910),(8158,6911),(8159,6912),(8160,6913),(8161,6914),(8162,6915),(8166,6916),(8169,6917),(8170,6918),(8173,6921),(8174,6922),(8175,6923),(8176,6924),(8177,6925),(8178,6926),(8181,6927),(8183,6928),(8184,6929),(8186,6930),(8187,6932),(8188,6933),(8190,6934),(8191,6935),(8192,6936),(8193,6937),(8194,6938),(8196,6939),(8199,6940),(8201,6941),(8203,6944),(8205,6945),(8206,6946),(8207,6947),(8209,6948),(8210,6949),(8211,6950),(8212,6951),(8213,6952),(8215,6953),(8218,6954),(8220,6955),(8221,6956),(8223,6957),(8224,6958),(8225,6959),(8226,6960),(8227,6961),(8228,6962),(8229,6963),(8230,6964),(8231,6966),(8236,6967),(8240,6968),(8241,6969),(8242,6970),(8244,6971),(8246,6972),(8249,6973),(8250,6974),(8255,6975),(8256,6976),(8261,6977),(8269,6978),(8270,6980),(8271,6981),(8272,6982),(8274,6983),(8276,6984),(8277,6985),(8278,6986),(8279,6987),(8281,6988),(8283,6989),(8286,6990),(8287,6991),(8288,6992),(8289,6993),(8291,6994),(8292,6995),(8297,6996),(8305,6997),(8306,6999),(8307,7000),(8308,7001),(8309,7002),(8310,7003),(8311,7004),(8312,7005),(8313,7006),(8314,7009),(8315,7010),(8316,7011),(8317,7012),(8318,7013),(8320,7015),(8321,7017),(8323,7018),(8325,7019),(8328,7020),(8329,7021),(8330,7022),(8331,7023),(8332,7024),(8334,7026),(8335,7028),(8336,7029),(8337,7030),(8338,7031),(8339,7032),(8340,7033),(8341,7034),(8344,7035),(8349,7037),(8350,7038),(8352,7039),(8353,7040),(8354,7041),(8355,7042),(8356,7043),(8358,7044),(8361,7045),(8363,7046),(8366,7047),(8368,7050),(8370,7051),(8371,7052),(8372,7053),(8374,7054),(8375,7055),(8376,7056),(8377,7057),(8378,7058),(8380,7059),(8383,7060),(8385,7061),(8386,7062),(8388,7063),(8389,7064),(8390,7065),(8391,7066),(8392,7067),(8393,7068),(8394,7069),(8395,7070),(8400,7071),(8404,7072),(8405,7073),(8406,7074),(8408,7075),(8410,7076),(8411,7077),(8412,7078),(8413,7079),(8416,7080),(8417,7081),(8418,7082),(8419,7083),(8421,7084),(8422,7085),(8427,7086),(8435,7087),(8436,7089),(8437,7090),(8438,7091),(8439,7092),(8440,7093),(8441,7094),(8442,7095),(8443,7096),(8444,7099),(8445,7100),(8446,7101),(8447,7102),(8448,7103),(8450,7105),(8451,7107),(8454,7108),(8455,7109),(8456,7110),(8457,7111),(8458,7112),(8460,7114),(8461,7116),(8462,7117),(8463,7118),(8464,7119),(8465,7120),(8466,7121),(8467,7122),(8470,7123),(8475,7125),(8476,7126),(8478,7127),(8479,7128),(8480,7129),(8481,7130),(8482,7131),(8484,7132),(8487,7133),(8489,7134),(8492,7135),(8494,7138),(8496,7139),(8497,7140),(8498,7141),(8500,7142),(8501,7143),(8502,7144),(8503,7145),(8504,7146),(8506,7147),(8509,7148),(8511,7149),(8512,7150),(8514,7151),(8515,7152),(8516,7153),(8517,7154),(8518,7155),(8519,7156),(8521,7157),(8524,7158),(8526,7159),(8527,7160),(8528,7162),(8529,7163),(8530,7164),(8533,7165),(8534,7166),(8538,7168),(8539,7169),(8543,7171),(8544,7172),(8547,7173),(8548,7174),(8549,7175),(8552,7176),(8553,7177),(8554,7178),(8557,7179),(8559,7180),(8560,7181),(8565,7182),(8566,7183),(8572,7185),(8573,7186),(8574,7187),(8575,7188),(8576,7189),(8579,7190),(8580,7191),(8583,7192),(8584,7193),(8587,7194),(8588,7195),(8591,7199),(8592,7200),(8593,7201),(8594,7202),(8595,7203),(8596,7204),(8599,7205),(8601,7206),(8602,7207),(8604,7208),(8605,7210),(8606,7211),(8608,7212),(8609,7213),(8610,7214),(8611,7215),(8612,7216),(8614,7217),(8617,7218),(8619,7219),(8621,7222),(8623,7223),(8624,7224),(8625,7225),(8627,7226),(8628,7227),(8629,7228),(8630,7229),(8631,7230),(8633,7231),(8636,7232),(8638,7233),(8639,7234),(8641,7235),(8642,7236),(8643,7237),(8644,7238),(8645,7239),(8646,7240),(8649,7241),(8651,7242),(8652,7243),(8653,7244),(8656,7245),(8657,7246),(8661,7248),(8662,7249),(8666,7251),(8667,7252),(8670,7253),(8671,7254),(8672,7255),(8675,7256),(8676,7257),(8677,7258),(8678,7259),(8679,7260),(8682,7261),(8683,7262),(8684,7263),(8685,7264),(8688,7265),(8689,7266),(8692,7269),(8693,7270),(8694,7271),(8695,7272),(8696,7273),(8697,7274),(8700,7275),(8702,7276),(8703,7277),(8705,7278),(8706,7280),(8707,7281),(8709,7282),(8710,7283),(8711,7284),(8712,7285),(8713,7286),(8715,7287),(8718,7288),(8720,7289),(8722,7292),(8724,7293),(8725,7294),(8726,7295),(8728,7296),(8729,7297),(8730,7298),(8731,7299),(8732,7300),(8734,7301),(8737,7302),(8739,7303),(8740,7304),(8742,7305),(8743,7306),(8744,7307),(8745,7308),(8746,7309),(8747,7310),(8750,7311),(8752,7312),(8753,7313),(8754,7314),(8757,7315),(8758,7316),(8762,7318),(8763,7319),(8767,7321),(8768,7322),(8771,7323),(8772,7324),(8773,7325),(8776,7326),(8777,7327),(8778,7328),(8779,7329),(8780,7330),(8783,7331),(8784,7332),(8785,7333),(8786,7334),(8789,7335),(8790,7336),(8793,7339),(8794,7340),(8795,7341),(8796,7342),(8797,7343),(8798,7344),(8801,7345),(8803,7346),(8804,7347),(8806,7348),(8807,7350),(8808,7351),(8810,7352),(8811,7353),(8812,7354),(8813,7355),(8814,7356),(8816,7357),(8819,7358),(8821,7359),(8823,7362),(8825,7363),(8826,7364),(8827,7365),(8829,7366),(8830,7367),(8831,7368),(8832,7369),(8833,7370),(8835,7371),(8838,7372),(8840,7373),(8841,7374),(8843,7375),(8848,7376),(8849,7377),(8850,7378),(8851,7379),(8852,7380),(8853,7381),(8854,7382),(8855,7383),(8856,7384),(8857,7385),(8858,7386),(8859,7387),(8860,7388),(8861,7389),(8862,7390),(8863,7391),(8864,7392),(8865,7393),(8866,7394),(8869,7395),(8874,7396),(8875,7398),(8876,7399),(8878,7400),(8879,7401),(8880,7402),(8881,7403),(8882,7404),(8884,7405),(8887,7406),(8889,7407),(8891,7410),(8893,7411),(8894,7412),(8895,7413),(8897,7414),(8898,7415),(8899,7416),(8900,7417),(8901,7418),(8903,7419),(8906,7420),(8908,7421),(8909,7422),(8911,7423),(8916,7424),(8917,7425),(8918,7426),(8919,7427),(8920,7428),(8921,7429),(8922,7430),(8923,7431),(8924,7432),(8925,7433),(8926,7434),(8927,7435),(8928,7436),(8929,7437),(8930,7438),(8931,7439),(8932,7440),(8933,7441),(8934,7442),(8937,7443),(8942,7444),(8943,7446),(8944,7447),(8946,7448),(8947,7449),(8948,7450),(8949,7451),(8950,7452),(8952,7453),(8955,7454),(8957,7455),(8959,7458),(8961,7459),(8962,7460),(8963,7461),(8965,7462),(8966,7463),(8967,7464),(8968,7465),(8969,7466),(8971,7467),(8974,7468),(8976,7469),(8977,7470),(8982,7471),(8983,7472),(8984,7473),(8985,7474),(8986,7475),(8987,7476),(8989,7477),(8990,7478),(8991,7479),(8992,7480),(8995,7481),(8996,7482),(8997,7483),(8998,7484),(8999,7485),(9000,7486),(9002,7487),(9003,7488),(9004,7489),(9005,7490),(9008,7491),(9009,7492),(9012,7494),(9013,7495),(9014,7496),(9015,7497),(9017,7498),(9019,7500),(9020,7501),(9023,7502),(9024,7503),(9025,7504),(9026,7505),(9027,7506),(9030,7507),(9031,7508),(9032,7509),(9033,7510),(9035,7511),(9036,7512),(9037,7513),(9038,7514),(9040,7515),(9041,7516),(9042,7517),(9043,7518),(9044,7519),(9045,7520),(9047,7522),(9050,7524),(9051,7525),(9052,7526),(9053,7527),(9054,7529),(9055,7530),(9057,7531),(9058,7532),(9059,7533),(9060,7534),(9061,7535),(9063,7536),(9066,7537),(9068,7538),(9070,7541),(9072,7542),(9073,7543),(9074,7544),(9075,7545),(9076,7546),(9077,7547),(9078,7548),(9079,7549),(9080,7550),(9081,7551),(9082,7552),(9083,7553),(9085,7554),(9088,7555),(9089,7556),(9090,7557),(9092,7558),(9093,7560),(9094,7561),(9095,7562),(9096,7563),(9097,7564),(9098,7565),(9099,7566),(9100,7567),(9102,7568),(9105,7569),(9109,7570),(9113,7571),(9114,7573),(9115,7574),(9117,7575),(9118,7576),(9119,7577),(9120,7578),(9121,7579),(9122,7580),(9125,7581),(9126,7582),(9127,7583),(9128,7585),(9129,7586),(9130,7588),(9131,7589),(9132,7590),(9133,7591),(9134,7592),(9137,7593),(9138,7594),(9139,7595),(9140,7596),(9141,7597),(9142,7598),(9143,7599),(9144,7600),(9145,7601),(9147,7602),(9149,7603),(9150,7605),(9151,7606),(9152,7607),(9153,7608),(9154,7609),(9155,7610),(9156,7611),(9157,7612),(9158,7613),(9159,7614),(9160,7615),(9162,7616),(9165,7617),(9166,7618),(9167,7619),(9169,7620),(9176,7621),(9177,7623),(9178,7624),(9179,7625),(9180,7626),(9181,7627),(9182,7628),(9183,7629),(9184,7630),(9185,7631),(9186,7632),(9187,7633),(9188,7634),(9190,7635),(9193,7636),(9197,7637),(9201,7638),(9202,7640),(9203,7641),(9205,7642),(9206,7643),(9207,7644),(9208,7645),(9209,7646),(9210,7647),(9213,7648),(9214,7649),(9215,7650),(9216,7653),(9217,7654),(9218,7656),(9219,7657),(9220,7658),(9221,7659),(9222,7660),(9223,7661),(9224,7662),(9225,7663),(9227,7664),(9229,7665),(9230,7667),(9231,7668),(9232,7669),(9233,7670),(9234,7671),(9235,7672),(9236,7673),(9238,7674),(9240,7675),(9241,7677),(9242,7679),(9243,7680),(9244,7681),(9245,7682),(9246,7683),(9250,7684),(9251,7685),(9256,7686),(9258,7687),(9259,7688),(9260,7689),(9261,7690),(9262,7691),(9263,7692),(9266,7693),(9267,7694),(9268,7695),(9269,7696),(9271,7697),(9276,7698),(9278,7700),(9279,7701),(9280,7702),(9281,7703),(9282,7704),(9283,7705),(9284,7706),(9286,7707),(9289,7709),(9290,7710),(9291,7711),(9292,7712),(9293,7713),(9294,7714),(9295,7715),(9296,7716),(9298,7717),(9300,7720),(9302,7722),(9303,7724),(9304,7725),(9305,7726),(9306,7727),(9308,7728),(9311,7729),(9312,7730),(9313,7731),(9315,7732),(9322,7733),(9323,7735),(9324,7736),(9325,7737),(9326,7738),(9327,7739),(9328,7740),(9329,7741),(9330,7742),(9331,7743),(9332,7744),(9333,7745),(9334,7746),(9336,7747),(9339,7748),(9343,7749),(9347,7750),(9348,7752),(9349,7753),(9351,7754),(9352,7755),(9353,7756),(9354,7757),(9355,7758),(9356,7759),(9359,7760),(9360,7761),(9361,7762),(9362,7765),(9363,7766),(9364,7768),(9365,7769),(9366,7770),(9367,7771),(9368,7774),(9369,7775),(9370,7776),(9371,7777),(9372,7778),(9373,7779),(9374,7780),(9375,7781),(9376,7782),(9377,7784),(9379,7785),(9380,7786),(9381,7787),(9384,7788),(9385,7789),(9389,7790),(9390,7791),(9391,7792),(9392,7793),(9393,7794),(9394,7795),(9395,7796),(9396,7797),(9397,7798),(9398,7799),(9399,7800),(9400,7801),(9401,7802),(9402,7803),(9404,7805),(9406,7808),(9407,7809),(9415,7810),(9416,7811),(9417,7812),(9418,7813),(9419,7814),(9420,7815),(9421,7816),(9427,7818),(9429,7819),(9431,7820),(9433,7821),(9438,7822),(9443,7823),(9449,7825),(9450,7826),(9458,7828),(9462,7831),(9463,7832),(9464,7833),(9465,7834),(9466,7835),(9467,7836),(9470,7837),(9471,7838),(9472,7839),(9473,7840),(9474,7841),(9476,7842),(9479,7843),(9480,7844),(9481,7845),(9482,7846),(9483,7847),(9484,7848),(9485,7849),(9489,7850),(9490,7851),(9494,7852),(9498,7853),(9499,7854),(9500,7855),(9504,7856),(9505,7857),(9509,7858),(9513,7859),(9515,7861),(9519,7862),(9520,7863),(9521,7864),(9528,7866),(9529,7867),(9531,7868),(9534,7869),(9535,7870),(9536,7872),(9540,7873),(9541,7875),(9542,7876),(9543,7877),(9544,7878),(9545,7879),(9547,7881),(9548,7883),(9549,7884),(9550,7885),(9551,7886),(9554,7887),(9555,7888),(9563,7889),(9564,7890),(9565,7891),(9569,7893),(9571,7896),(9573,7897),(9578,7898),(9583,7899),(9588,7900),(9596,7901),(9604,7902),(9609,7903),(9614,7904),(9619,7905),(9625,7906),(9629,7907),(9630,7908),(9631,7909),(9632,7910),(9633,7911),(9635,7913),(9636,7917),(9637,7918),(9638,7919),(9642,7920),(9643,7921),(9645,7922),(9646,7923),(9648,7925),(9649,7926),(9650,7927),(9651,7928),(9652,7929),(9653,7931),(9654,7932),(9655,7933),(9657,7934),(9658,7935),(9659,7936),(9660,7937),(9661,7938),(9664,7939),(9670,7940),(9671,7941),(9672,7945),(9673,7946),(9674,7947),(9675,7948),(9676,7949),(9677,7950),(9678,7951),(9679,7952),(9681,7953),(9683,7954),(9684,7956),(9685,7957),(9688,7958),(9689,7960),(9690,7961),(9691,7962),(9692,7963),(9693,7964),(9694,7965),(9695,7966),(9703,7967),(9704,7968),(9705,7969),(9708,7970),(9710,7971),(9711,7972),(9712,7973),(9713,7974),(9714,7975),(9715,7976),(9718,7977),(9719,7978),(9720,7979),(9721,7980),(9723,7981),(9726,7982),(9728,7983),(9731,7985),(9732,7986),(9733,7987),(9734,7988),(9735,7989),(9736,7990),(9737,7991),(9740,7992),(9741,7993),(9743,7995),(9744,7996),(9745,7997),(9746,7998),(9747,7999),(9748,8000),(9749,8001),(9750,8002),(9753,8003),(9755,8006),(9757,8008),(9758,8010),(9759,8011),(9760,8012),(9761,8013),(9763,8014),(9766,8015),(9767,8016),(9768,8017),(9770,8018),(9777,8019),(9778,8021),(9779,8022),(9780,8023),(9781,8024),(9782,8025),(9783,8026),(9784,8027),(9785,8028),(9786,8029),(9787,8030),(9788,8031),(9789,8032),(9791,8033),(9794,8034),(9798,8035),(9802,8036),(9803,8038),(9804,8039),(9806,8040),(9807,8041),(9808,8042),(9809,8043),(9810,8044),(9811,8045),(9814,8046),(9815,8047),(9816,8048),(9817,8053),(9818,8055),(9820,8058),(9822,8059),(9823,8060),(9825,8061),(9826,8062),(9827,8063),(9828,8064),(9829,8065),(9830,8066),(9831,8067),(9832,8068),(9833,8069),(9834,8070),(9835,8071),(9838,8072),(9839,8074),(9840,8075),(9841,8076),(9842,8077),(9843,8078),(9846,8079),(9847,8080),(9848,8082),(9849,8083),(9850,8084),(9851,8085),(9852,8086),(9853,8087),(9855,8088),(9856,8089),(9858,8093),(9860,8094),(9861,8095),(9862,8096),(9863,8097),(9864,8098),(9865,8099),(9866,8100),(9867,8101),(9868,8102),(9869,8103),(9871,8104),(9874,8105),(9875,8106),(9876,8107),(9877,8108),(9881,8109),(9882,8110),(9883,8111),(9887,8112),(9888,8113),(9889,8114),(9890,8116),(9891,8117),(9892,8119),(9893,8120),(9894,8121),(9895,8122),(9896,8123),(9899,8124),(9900,8125),(9901,8126),(9902,8127),(9903,8128),(9904,8129),(9905,8130),(9906,8131),(9908,8132),(9910,8133),(9911,8135),(9912,8136),(9913,8137),(9914,8138),(9915,8139),(9916,8140),(9917,8141),(9918,8142),(9919,8143),(9920,8144),(9922,8145),(9925,8146),(9926,8147),(9927,8148),(9928,8149),(9929,8150),(9933,8151),(9934,8152),(9935,8153),(9939,8154),(9940,8155),(9941,8156),(9942,8159),(9943,8160),(9944,8162),(9945,8163),(9946,8164),(9947,8165),(9948,8168),(9949,8169),(9950,8170),(9953,8172),(9954,8173),(9956,8175),(9957,8176),(9958,8177),(9959,8178),(9960,8179),(9962,8180),(9964,8181),(9965,8183),(9966,8184),(9967,8185),(9968,8186),(9969,8187),(9970,8188),(9971,8189),(9972,8190),(9973,8191),(9974,8192),(9975,8193),(9976,8194),(9977,8195),(9980,8196),(9983,8197),(9984,8199),(9985,8200),(9987,8201),(9988,8202),(9989,8203),(9990,8205),(9993,8206),(9994,8209),(9995,8210),(9997,8211),(9998,8217),(9999,8218),(10000,8219),(10001,8220),(10002,8221),(10003,8222),(10004,8223),(10005,8224),(10006,8225),(10007,8226),(10008,8227),(10009,8228),(10010,8229),(10011,8230),(10012,8231),(10016,8232),(10018,8233),(10019,8234),(10020,8235),(10023,8236),(10027,8237),(10028,8238),(10029,8239),(10034,8240),(10038,8241),(10039,8242),(10040,8243),(10042,8244),(10047,8245),(10049,8246),(10053,8247),(10054,8248),(10055,8249),(10058,8251),(10059,8253),(10060,8254),(10064,8255),(10069,8256),(10073,8257),(10076,8258),(10078,8260),(10083,8261),(10087,8263),(10088,8264),(10089,8266),(10090,8267),(10091,8268),(10092,8269),(10096,8270),(10097,8271),(10098,8272),(10099,8273),(10100,8274),(10103,8275),(10104,8276),(10105,8277),(10106,8278),(10107,8279),(10108,8280),(10111,8281),(10112,8282),(10113,8283),(10114,8284),(10117,8286),(10118,8288),(10119,8289),(10122,8290),(10123,8291),(10124,8292),(10127,8293),(10128,8294),(10131,8295),(10133,8297),(10136,8298),(10137,8300),(10138,8305),(10139,8306),(10140,8307),(10141,8308),(10142,8309),(10143,8310),(10144,8311),(10145,8312),(10146,8313),(10147,8315),(10149,8316),(10152,8317),(10153,8318),(10157,8319),(10158,8320),(10159,8321),(10160,8322),(10161,8323),(10162,8324),(10163,8325),(10164,8326),(10165,8327),(10166,8328),(10167,8329),(10168,8330),(10172,8331),(10174,8332),(10175,8333),(10178,8334),(10181,8336),(10182,8337),(10188,8338),(10189,8339),(10190,8340),(10191,8341),(10192,8342),(10193,8343),(10199,8345),(10201,8346),(10203,8347),(10205,8348),(10210,8349),(10215,8350),(10221,8352),(10222,8353),(10230,8355),(10234,8358),(10235,8359),(10236,8360),(10237,8361),(10238,8362),(10241,8363),(10242,8364),(10243,8365),(10245,8366),(10247,8367),(10252,8368),(10254,8370),(10256,8371),(10261,8372),(10266,8373),(10271,8374),(10279,8375),(10287,8376),(10292,8377),(10297,8378),(10302,8379),(10308,8380),(10312,8381),(10313,8382),(10314,8383),(10318,8384),(10323,8385),(10324,8386),(10330,8387),(10334,8388),(10337,8389),(10341,8390),(10342,8391),(10346,8392),(10352,8393),(10353,8394),(10355,8396),(10356,8400),(10357,8401),(10358,8403),(10359,8404),(10360,8405),(10361,8406),(10362,8407),(10363,8408),(10364,8409),(10365,8410),(10366,8411),(10367,8412),(10368,8413),(10369,8414),(10370,8415),(10371,8416),(10372,8417),(10374,8419),(10376,8423),(10377,8424),(10379,8427),(10380,8428),(10381,8429),(10382,8430),(10383,8431),(10384,8432),(10386,8433),(10388,8434),(10390,8435),(10395,8436),(10400,8437),(10406,8439),(10407,8440),(10415,8442),(10419,8445),(10420,8446),(10421,8447),(10422,8449),(10423,8450),(10427,8451),(10439,8452),(10455,8453),(10468,8454),(10470,8456),(10471,8457),(10475,8458),(10487,8459),(10503,8460),(10516,8461),(10518,8463),(10519,8464),(10531,8465),(10547,8466),(10560,8467),(10562,8469),(10563,8470),(10571,8471),(10572,8472),(10576,8473),(10581,8474),(10582,8475),(10585,8477),(10587,8480),(10588,8481),(10596,8482),(10600,8483),(10602,8485),(10603,8486),(10611,8487),(10623,8488),(10635,8489),(10652,8490),(10654,8492),(10655,8493),(10663,8494),(10675,8495),(10692,8496),(10694,8498),(10695,8499),(10712,8500),(10714,8502),(10715,8503),(10727,8504),(10744,8505),(10747,8508),(10759,8509),(10776,8510),(10778,8512),(10779,8516),(10780,8517),(10781,8518),(10782,8519),(10783,8520),(10784,8521),(10785,8522),(10787,8523),(10789,8524),(10790,8526),(10791,8527),(10794,8528),(10795,8530),(10796,8531),(10797,8532),(10798,8533),(10799,8534),(10800,8535),(10801,8536),(10809,8537),(10810,8538),(10811,8539),(10812,8540),(10814,8541),(10815,8542),(10816,8543),(10817,8544),(10818,8545),(10819,8546),(10822,8547),(10823,8548),(10824,8549),(10825,8550),(10827,8551),(10829,8552),(10831,8553),(10834,8555),(10835,8556),(10836,8557),(10837,8558),(10838,8559),(10839,8560),(10840,8561),(10842,8562),(10843,8563),(10845,8565),(10846,8566),(10847,8567),(10848,8568),(10849,8569),(10850,8570),(10851,8571),(10852,8572),(10854,8573),(10856,8576),(10858,8578),(10859,8580),(10860,8581),(10861,8582),(10863,8583),(10866,8584),(10867,8585),(10868,8586),(10869,8587),(10870,8588),(10874,8589),(10875,8590),(10876,8591),(10880,8592),(10881,8593),(10882,8594),(10883,8599),(10884,8602),(10885,8603),(10886,8604),(10888,8607),(10890,8608),(10891,8609),(10892,8610),(10893,8611),(10894,8612),(10895,8613),(10896,8614),(10897,8615),(10898,8616),(10900,8618),(10901,8619),(10902,8621),(10903,8622),(10904,8623),(10905,8624),(10906,8625),(10907,8626),(10908,8628),(10909,8630),(10910,8631),(10911,8632),(10912,8633),(10913,8634),(10915,8636),(10917,8644),(10918,8645),(10919,8646),(10920,8647),(10921,8648),(10922,8649),(10923,8651),(10925,8652),(10926,8653),(10927,8654),(10929,8657),(10930,8658),(10933,8659),(10936,8660),(10939,8661),(10942,8662),(10944,8665),(10945,8666),(10946,8667),(10947,8668),(10949,8669),(10950,8670),(10952,8671),(10954,8673),(10956,8676),(10957,8677),(10958,8678),(10959,8679),(10961,8680),(10962,8681),(10963,8683),(10965,8686),(10966,8687),(10967,8688),(10968,8689),(10970,8690),(10971,8691),(10972,8693),(10974,8696),(10975,8697),(10976,8698),(10977,8699),(10979,8700),(10980,8701),(10982,8702),(10985,8703),(10986,8705),(10988,8709),(10989,8710),(10990,8711),(10991,8712),(10994,8713),(10995,8714),(10996,8715),(10997,8716),(10998,8717),(10999,8718),(11000,8719),(11001,8720),(11003,8722),(11004,8723),(11005,8724),(11006,8725),(11009,8726),(11010,8727),(11011,8729),(11012,8731),(11013,8732),(11014,8733),(11015,8734),(11016,8735),(11017,8736),(11019,8737),(11022,8738),(11023,8739),(11024,8741),(11027,8742),(11029,8744),(11030,8745),(11033,8746),(11034,8747),(11035,8749),(11040,8750),(11041,8752),(11042,8753),(11043,8754),(11046,8758),(11049,8759),(11050,8760),(11051,8761),(11052,8762),(11053,8763),(11054,8764),(11055,8765),(11060,8766),(11061,8767),(11062,8768),(11063,8769),(11069,8770),(11071,8771),(11072,8772),(11073,8773),(11075,8775),(11077,8776),(11078,8777),(11079,8779),(11080,8780),(11081,8781),(11082,8782),(11083,8783),(11084,8784),(11086,8785),(11087,8786),(11089,8788),(11091,8789),(11092,8790),(11093,8791),(11094,8792),(11095,8794),(11098,8795),(11099,8797),(11103,8800),(11104,8801),(11105,8802),(11106,8803),(11107,8804),(11109,8805),(11111,8806),(11113,8810),(11117,8811),(11118,8812),(11119,8813),(11120,8814),(11121,8815),(11122,8816),(11123,8817),(11124,8818),(11125,8819),(11126,8820),(11127,8821),(11132,8822),(11133,8823),(11134,8824),(11135,8825),(11141,8826),(11143,8827),(11144,8828),(11145,8829),(11147,8831),(11149,8832),(11150,8833),(11151,8835),(11152,8836),(11153,8837),(11154,8838),(11155,8839),(11158,8840),(11159,8842),(11160,8843),(11161,8844),(11162,8845),(11163,8846),(11164,8847),(11165,8848),(11169,8849),(11170,8850),(11171,8851),(11173,8853),(11174,8854),(11175,8855),(11176,8856),(11177,8857),(11178,8858),(11179,8859),(11180,8860),(11181,8861),(11182,8862),(11183,8863),(11184,8864),(11186,8865),(11187,8866),(11188,8867),(11190,8868),(11191,8869),(11192,8870),(11193,8871),(11194,8873),(11195,8874),(11196,8875),(11198,8877),(11199,8878),(11200,8879),(11201,8880),(11202,8881),(11203,8882),(11204,8883),(11205,8884),(11206,8885),(11207,8886),(11208,8887),(11209,8888),(11210,8889),(11211,8890),(11212,8891),(11213,8892),(11214,8893),(11215,8894),(11216,8895),(11217,8896),(11218,8897),(11219,8898),(11220,8899),(11221,8900),(11223,8901),(11225,8902),(11228,8903),(11229,8904),(11230,8905),(11234,8906),(11237,8907),(11238,8908),(11239,8909),(11241,8910),(11243,8911),(11244,8913),(11245,8914),(11246,8915),(11247,8916),(11248,8917),(11249,8918),(11250,8919),(11252,8920),(11255,8921),(11256,8922),(11258,8923),(11259,8924),(11260,8925),(11262,8927),(11263,8929),(11264,8931),(11267,8932),(11268,8933),(11269,8934),(11270,8935),(11274,8936),(11277,8937),(11280,8939),(11282,8943),(11284,8944),(11288,8947),(11289,8948),(11290,8949),(11291,8950),(11292,8951),(11293,8952),(11294,8953),(11295,8954),(11297,8955),(11300,8956),(11301,8957),(11302,8958),(11303,8959),(11304,8960),(11305,8961),(11308,8962),(11309,8965),(11310,8966),(11311,8967),(11312,8968),(11313,8969),(11314,8970),(11315,8972),(11316,8973),(11318,8975),(11319,8978),(11320,8979),(11321,8980),(11325,8981),(11326,8982),(11329,8983),(11330,8984),(11331,8985),(11332,8986),(11336,8988),(11338,8989),(11341,8990),(11342,8993),(11343,8994),(11346,8995),(11347,8997),(11348,8998),(11349,8999),(11350,9000),(11351,9001),(11352,9002),(11353,9003),(11354,9004),(11355,9005),(11357,9006),(11359,9007),(11361,9008),(11364,9009),(11365,9010),(11366,9011),(11367,9012),(11368,9013),(11373,9014),(11376,9015),(11377,9016),(11378,9017),(11380,9018),(11383,9019),(11384,9021),(11385,9022),(11386,9023),(11387,9024),(11388,9025),(11389,9026),(11390,9027),(11392,9028),(11395,9029),(11396,9030),(11398,9031),(11399,9032),(11400,9033),(11402,9035),(11403,9037),(11404,9039),(11406,9040),(11409,9041),(11410,9042),(11411,9043),(11412,9044),(11413,9045),(11414,9046),(11419,9047),(11422,9048),(11426,9050),(11428,9054),(11430,9055),(11432,9056),(11435,9057),(11436,9058),(11437,9060),(11438,9061),(11439,9062),(11440,9063),(11441,9064),(11443,9065),(11446,9066),(11447,9067),(11448,9068),(11452,9069),(11453,9070),(11456,9071),(11458,9072),(11461,9073),(11462,9074),(11464,9076),(11465,9077),(11469,9078),(11472,9079),(11473,9080),(11474,9082),(11475,9083),(11476,9084),(11477,9085),(11478,9086),(11480,9087),(11483,9088),(11484,9089),(11485,9090),(11486,9091),(11487,9092),(11488,9093),(11489,9094),(11490,9095),(11491,9096),(11494,9097),(11495,9098),(11499,9100),(11501,9104),(11502,9105),(11503,9106),(11504,9107),(11506,9110),(11509,9111),(11512,9112),(11513,9113),(11514,9115),(11515,9116),(11518,9117),(11519,9119),(11521,9120),(11525,9123),(11527,9124),(11528,9125),(11529,9126),(11530,9127),(11531,9128),(11532,9129),(11533,9130),(11536,9131),(11537,9132),(11540,9133),(11543,9134),(11544,9135),(11546,9137),(11547,9138),(11548,9139),(11549,9140),(11550,9142),(11551,9143),(11552,9144),(11553,9145),(11555,9148),(11556,9149),(11558,9150),(11560,9151),(11561,9152),(11562,9153),(11563,9154),(11564,9155),(11566,9156),(11568,9157),(11570,9158),(11571,9160),(11573,9163),(11574,9164),(11575,9165),(11576,9166),(11577,9167),(11578,9168),(11580,9169),(11582,9170),(11583,9172),(11584,9174),(11586,9175),(11587,9176),(11588,9177),(11589,9178),(11590,9179),(11592,9180),(11594,9181),(11596,9182),(11598,9183),(11599,9185),(11601,9188),(11602,9189),(11603,9190),(11604,9191),(11605,9192),(11606,9193),(11607,9194),(11608,9195),(11609,9196),(11610,9197),(11612,9198),(11613,9199),(11614,9200),(11615,9202),(11616,9203),(11617,9204),(11618,9206),(11619,9207),(11620,9208),(11621,9209),(11623,9210),(11624,9211),(11625,9212),(11627,9215),(11628,9216),(11629,9217),(11630,9219),(11631,9220),(11632,9222),(11634,9225),(11635,9226),(11636,9227),(11637,9228),(11638,9229),(11639,9230),(11640,9231),(11641,9232),(11647,9233),(11653,9234),(11657,9235),(11658,9236),(11659,9237),(11660,9238),(11661,9239),(11662,9241),(11663,9242),(11664,9243),(11665,9245),(11666,9246),(11667,9247),(11668,9248),(11669,9249),(11670,9251),(11671,9252),(11672,9253),(11673,9254),(11674,9255),(11675,9256),(11676,9257),(11679,9258),(11682,9259),(11683,9261),(11685,9263),(11686,9265),(11689,9267),(11690,9269),(11692,9272),(11693,9273),(11695,9274),(11696,9275),(11697,9276),(11698,9277),(11700,9278),(11702,9279),(11704,9283),(11705,9284),(11706,9285),(11707,9286),(11708,9287),(11709,9288),(11711,9289),(11713,9290),(11714,9292),(11715,9294),(11718,9295),(11719,9296),(11722,9297),(11725,9298),(11726,9300),(11727,9301),(11730,9302),(11731,9304),(11732,9305),(11734,9306),(11737,9307),(11739,9308),(11740,9310),(11742,9311),(11745,9314),(11747,9315),(11748,9316),(11749,9317),(11750,9318),(11751,9319),(11752,9320),(11755,9322),(11756,9323),(11757,9324),(11758,9325),(11759,9326),(11761,9327),(11763,9332),(11765,9333),(11766,9334),(11767,9335),(11770,9336),(11773,9337),(11774,9339),(11775,9340),(11776,9341),(11777,9342),(11778,9343),(11779,9344),(11780,9345),(11781,9346),(11782,9347),(11783,9348),(11784,9349),(11786,9350),(11787,9351),(11788,9352),(11789,9353),(11790,9354),(11791,9355),(11792,9356),(11793,9357),(11794,9358),(11795,9359),(11796,9360),(11797,9361),(11798,9362),(11799,9363),(11800,9364),(11801,9365),(11802,9366),(11803,9367),(11804,9368),(11806,9369),(11807,9370),(11808,9371),(11809,9372),(11811,9374),(11812,9375),(11814,9376),(11815,9377),(11816,9378),(11817,9379),(11818,9382),(11819,9385),(11820,9386),(11821,9387),(11822,9388),(11823,9389),(11824,9390),(11825,9391),(11826,9392),(11827,9393),(11828,9394),(11829,9395),(11831,9396),(11832,9397),(11833,9398),(11835,9399),(11836,9400),(11837,9401),(11838,9402),(11839,9403),(11840,9404),(11841,9405),(11842,9406),(11843,9407),(11844,9410),(11845,9411),(11846,9412),(11847,9413),(11848,9414),(11849,9415),(11850,9418),(11851,9419),(11852,9420),(11853,9421),(11854,9422),(11857,9423),(11858,9424),(11859,9425),(11860,9426),(11861,9427),(11864,9429),(11866,9431),(11868,9432),(11869,9433),(11873,9434),(11876,9435),(11877,9436),(11880,9437),(11885,9438),(11886,9440),(11890,9441),(11894,9442),(11898,9443),(11901,9444),(11902,9445),(11905,9446),(11910,9447),(11911,9449),(11915,9450),(11916,9451),(11917,9452),(11918,9453),(11922,9454),(11923,9455),(11924,9456),(11926,9457),(11927,9458),(11928,9459),(11932,9460),(11933,9461),(11934,9462),(11938,9463),(11942,9464),(11947,9465),(11949,9466),(11950,9468),(11954,9469),(11955,9470),(11956,9471),(11958,9472),(11960,9473),(11961,9474),(11963,9475),(11965,9478),(11966,9479),(11968,9480),(11969,9481),(11970,9482),(11971,9483),(11972,9484),(11973,9485),(11974,9486),(11977,9487),(11979,9489),(11982,9490),(11983,9491),(11984,9492),(11987,9493),(11988,9495),(11990,9496),(11991,9497),(11993,9498),(11994,9499),(11995,9500),(11996,9501),(11997,9502),(11998,9503),(11999,9504),(12000,9505),(12001,9506),(12002,9507),(12003,9508),(12004,9510),(12005,9512),(12006,9513),(12007,9514),(12008,9515),(12009,9516),(12010,9517),(12012,9519),(12013,9522),(12014,9523),(12015,9524),(12016,9525),(12017,9526),(12018,9527),(12019,9528),(12020,9529),(12021,9531),(12022,9534),(12023,9535),(12024,9536),(12026,9538),(12027,9539),(12028,9540),(12029,9541),(12032,9542),(12033,9544),(12034,9547),(12035,9548),(12036,9549),(12037,9550),(12038,9551),(12039,9552),(12041,9553),(12043,9554),(12044,9556),(12045,9558),(12046,9559),(12047,9560),(12048,9561),(12049,9562),(12050,9563),(12054,9564),(12055,9565),(12057,9566),(12058,9567),(12059,9568),(12063,9569),(12064,9570),(12065,9571),(12069,9572),(12070,9573),(12071,9574),(12073,9575),(12074,9577),(12075,9578),(12076,9579),(12077,9580),(12078,9581),(12079,9582),(12080,9583),(12081,9584),(12082,9585),(12083,9586),(12084,9587),(12085,9588),(12086,9589),(12089,9590),(12091,9592),(12092,9593),(12094,9594),(12095,9595),(12096,9596),(12097,9597),(12098,9598),(12099,9599),(12100,9600),(12101,9601),(12102,9602),(12103,9603),(12104,9604),(12105,9605),(12106,9606),(12107,9607),(12110,9608),(12113,9610),(12115,9612),(12116,9613),(12118,9614),(12119,9615),(12120,9616),(12121,9617),(12122,9618),(12123,9619),(12124,9620),(12125,9622),(12126,9623),(12127,9624),(12128,9625),(12129,9626),(12130,9627),(12131,9628),(12133,9630),(12134,9631),(12135,9632),(12136,9633),(12137,9634),(12138,9635),(12141,9636),(12144,9638),(12146,9640),(12147,9641),(12149,9642),(12150,9643),(12151,9644),(12152,9645),(12153,9646),(12154,9647),(12155,9648),(12156,9649),(12157,9651),(12158,9652),(12159,9653),(12160,9654),(12161,9657),(12162,9658),(12163,9659),(12164,9660),(12165,9661),(12166,9662),(12167,9663),(12170,9665),(12171,9666),(12173,9667),(12176,9668),(12177,9669),(12178,9670),(12179,9671),(12180,9672),(12181,9674),(12184,9675),(12185,9676),(12188,9677),(12189,9678),(12192,9680),(12193,9681),(12198,9682),(12203,9684),(12205,9687),(12206,9688),(12207,9689),(12208,9691),(12209,9693),(12210,9694),(12211,9697),(12212,9698),(12213,9699),(12214,9700),(12215,9701),(12216,9702),(12217,9703),(12218,9704),(12219,9705),(12220,9706),(12221,9707),(12222,9708),(12223,9709),(12224,9710),(12225,9711),(12226,9712),(12227,9713),(12231,9714),(12232,9715),(12235,9716),(12236,9717),(12238,9718),(12239,9719),(12240,9720),(12241,9721),(12245,9722),(12246,9723),(12248,9724),(12249,9725),(12250,9726),(12251,9727),(12252,9728),(12253,9729),(12254,9730),(12255,9731),(12256,9732),(12257,9733),(12258,9736),(12259,9737),(12260,9738),(12261,9739),(12262,9742),(12263,9743),(12264,9744),(12265,9745),(12266,9746),(12267,9747),(12268,9748),(12269,9749),(12270,9750),(12271,9751),(12272,9752),(12273,9753),(12276,9754),(12278,9755),(12279,9756),(12280,9757),(12281,9758),(12282,9761),(12283,9762),(12284,9763),(12285,9764),(12286,9765),(12287,9766),(12288,9767),(12289,9768),(12290,9769),(12291,9770),(12292,9771),(12293,9772),(12296,9773),(12297,9774),(12298,9776),(12299,9777),(12300,9778),(12301,9779),(12302,9781),(12303,9782),(12304,9783),(12305,9784),(12306,9786),(12307,9787),(12308,9788),(12309,9789),(12310,9790),(12311,9791),(12312,9792),(12313,9793),(12314,9794),(12317,9795),(12319,9796),(12320,9798),(12321,9799),(12322,9801),(12323,9803),(12324,9804),(12325,9805),(12326,9806),(12327,9807),(12328,9808),(12331,9809),(12332,9810),(12333,9811),(12334,9812),(12335,9814),(12336,9816),(12337,9817),(12338,9819),(12342,9820),(12347,9821),(12349,9822),(12350,9824),(12351,9826),(12352,9827),(12353,9828),(12354,9829),(12355,9830),(12356,9831),(12360,9832),(12361,9833),(12362,9834),(12363,9837),(12364,9838),(12367,9839),(12370,9840),(12373,9842),(12374,9845),(12375,9846),(12376,9847),(12380,9848),(12381,9849),(12382,9850),(12386,9852),(12387,9853),(12389,9854),(12390,9855),(12391,9856),(12392,9857),(12393,9858),(12394,9859),(12395,9860),(12396,9861),(12397,9862),(12398,9863),(12399,9864),(12400,9865),(12401,9866),(12402,9867),(12405,9868),(12407,9870),(12408,9871),(12409,9872),(12410,9875),(12411,9876),(12412,9877),(12413,9879),(12414,9880),(12415,9881),(12416,9882),(12417,9883),(12418,9884),(12423,9885),(12425,9886),(12426,9888),(12427,9889),(12429,9891),(12430,9892),(12434,9893),(12436,9894),(12437,9895),(12438,9896),(12439,9897),(12440,9898),(12441,9899),(12442,9900),(12447,9901),(12450,9902),(12451,9904),(12453,9906),(12454,9907),(12455,9908),(12456,9909),(12457,9910),(12458,9911),(12459,9912),(12464,9913),(12465,9914),(12467,9915),(12468,9916),(12469,9918),(12470,9920),(12472,9924),(12473,9925),(12477,9926),(12479,9927),(12480,9928),(12484,9930),(12485,9931),(12486,9932),(12487,9933),(12489,9934),(12490,9935),(12491,9937),(12492,9940),(12493,9941),(12494,9942),(12495,9943),(12496,9944),(12500,9945),(12501,9946),(12504,9947),(12505,9948),(12508,9949),(12511,9950),(12512,9952),(12513,9953),(12514,9955),(12515,9956),(12517,9957),(12518,9958),(12519,9959),(12520,9960),(12523,9961),(12524,9962),(12528,9964),(12529,9966),(12530,9969),(12531,9970),(12532,9971),(12533,9972),(12534,9973),(12535,9974),(12536,9975),(12537,9976),(12538,9979),(12539,9980),(12540,9981),(12541,9982),(12542,9983),(12543,9984),(12545,9985),(12546,9988),(12547,9989),(12548,9990),(12549,9991),(12550,9992),(12551,9993),(12552,9994),(12557,9996),(12559,9998),(12560,10001),(12561,10002),(12563,10006),(12564,10007),(12565,10008),(12566,10009),(12567,10010),(12568,10011),(12569,10012),(12570,10013),(12572,10014),(12573,10016),(12574,10017),(12575,10018),(12576,10019),(12577,10020),(12579,10022),(12580,10024),(12581,10026),(12582,10028),(12585,10031),(12589,10032),(12590,10033),(12593,10034),(12594,10035),(12595,10036),(12596,10038),(12597,10039),(12598,10040),(12599,10041),(12600,10042),(12602,10043),(12604,10044),(12606,10045),(12607,10047),(12608,10048),(12609,10049),(12610,10050),(12611,10051),(12612,10052),(12613,10053),(12614,10055),(12615,10056),(12617,10058),(12618,10059),(12619,10060),(12620,10061),(12621,10062),(12622,10064),(12623,10065),(12624,10066),(12625,10067),(12630,10068),(12631,10069),(12632,10070),(12633,10071),(12639,10072),(12641,10073),(12642,10074),(12643,10075),(12645,10077),(12647,10078),(12648,10079),(12649,10082),(12650,10083),(12651,10084),(12652,10085),(12653,10086),(12654,10087),(12655,10088),(12656,10089),(12657,10090),(12658,10091),(12659,10092),(12660,10093),(12661,10094),(12662,10095),(12663,10096),(12664,10097),(12665,10098),(12666,10099),(12667,10100),(12668,10102),(12673,10103),(12674,10104),(12675,10105),(12676,10106),(12682,10107),(12685,10108),(12686,10109),(12687,10110),(12688,10111),(12689,10113),(12690,10114),(12691,10115),(12692,10116),(12693,10117),(12694,10118),(12696,10119),(12697,10120),(12699,10122),(12701,10123),(12702,10124),(12703,10125),(12704,10126),(12705,10127),(12706,10128),(12707,10129),(12708,10130),(12709,10131),(12710,10133),(12711,10134),(12712,10135),(12713,10136),(12714,10137),(12715,10139),(12716,10140),(12717,10141),(12718,10142),(12719,10143),(12720,10144),(12721,10146),(12724,10147),(12725,10150),(12726,10153),(12727,10154),(12728,10155),(12729,10156),(12730,10157),(12731,10158),(12732,10159),(12733,10160),(12734,10161),(12739,10162),(12740,10163),(12741,10164),(12742,10165),(12748,10166),(12750,10167),(12751,10168),(12752,10169),(12754,10171),(12756,10172),(12757,10173),(12758,10175),(12759,10176),(12760,10177),(12761,10178),(12762,10179),(12763,10180),(12765,10181),(12766,10182),(12768,10184),(12770,10185),(12771,10186),(12772,10187),(12773,10188),(12774,10189),(12775,10190),(12776,10191),(12777,10192),(12778,10194),(12779,10195),(12780,10196),(12781,10197),(12782,10198),(12783,10199),(12784,10200),(12785,10201),(12786,10202),(12787,10204),(12788,10206),(12791,10207),(12792,10209),(12793,10213),(12794,10214),(12795,10215),(12796,10216),(12797,10217),(12798,10218),(12799,10219),(12800,10220),(12801,10221),(12802,10222),(12803,10223),(12804,10224),(12805,10225),(12806,10226),(12809,10227),(12811,10229),(12812,10231),(12813,10232),(12814,10233),(12815,10234),(12816,10235),(12817,10236),(12819,10237),(12820,10238),(12821,10239),(12826,10240),(12828,10241),(12829,10242),(12830,10243),(12831,10244),(12832,10245),(12833,10246),(12834,10247),(12835,10248),(12836,10249),(12839,10250),(12842,10251),(12847,10253),(12849,10256),(12852,10257),(12853,10258),(12854,10259),(12857,10260),(12858,10261),(12859,10262),(12861,10263),(12862,10265),(12864,10266),(12865,10267),(12866,10268),(12867,10269),(12868,10270),(12869,10271),(12870,10272),(12871,10273),(12872,10274),(12873,10275),(12874,10276),(12875,10277),(12876,10278),(12877,10279),(12878,10280),(12879,10281),(12880,10283),(12881,10284),(12884,10285),(12888,10286),(12890,10287),(12893,10288),(12894,10289),(12895,10290),(12896,10291),(12897,10292),(12898,10293),(12899,10294),(12903,10295),(12904,10296),(12912,10298),(12914,10302),(12917,10303),(12918,10305),(12919,10306),(12920,10309),(12921,10310),(12922,10311),(12923,10312),(12924,10313),(12926,10314),(12928,10315),(12929,10316),(12930,10317),(12931,10318),(12932,10319),(12933,10320),(12934,10321),(12937,10322),(12940,10323),(12941,10324),(12942,10325),(12943,10326),(12946,10327),(12949,10329),(12950,10330),(12951,10331),(12952,10332),(12955,10333),(12956,10335),(12957,10337),(12958,10338),(12959,10339),(12961,10340),(12962,10342),(12963,10343),(12964,10344),(12965,10346),(12966,10347),(12967,10348),(12968,10349),(12973,10350),(12974,10351),(12975,10352),(12977,10353),(12978,10355),(12979,10356),(12980,10357),(12981,10358),(12982,10359),(12983,10360),(12984,10361),(12985,10362),(12986,10363),(12987,10364),(12988,10365),(12989,10366),(12990,10368),(12991,10369),(12992,10370),(12993,10371),(12994,10372),(12995,10373),(12996,10374),(12997,10375),(12998,10377),(12999,10378),(13000,10379),(13001,10380),(13002,10381),(13003,10382),(13004,10383),(13005,10384),(13006,10385),(13007,10386),(13008,10388),(13009,10389),(13010,10390),(13011,10391),(13012,10392),(13013,10393),(13014,10394),(13015,10396),(13016,10397),(13017,10398),(13018,10399),(13019,10400),(13020,10403),(13021,10404),(13022,10405),(13023,10406),(13025,10408),(13029,10410),(13030,10411),(13031,10412),(13032,10413),(13033,10414),(13034,10415),(13035,10416),(13036,10417),(13038,10418),(13039,10419),(13040,10420),(13041,10421),(13042,10422),(13043,10423),(13044,10425),(13046,10426),(13047,10427),(13048,10428),(13049,10429),(13050,10430),(13051,10431),(13054,10432),(13057,10433),(13058,10434),(13059,10435),(13062,10436),(13065,10437),(13066,10439),(13067,10440),(13068,10441),(13069,10442),(13070,10443),(13071,10444),(13072,10445),(13073,10446),(13074,10447),(13075,10448),(13076,10449),(13077,10450),(13078,10451),(13079,10452),(13080,10453),(13081,10454),(13082,10455),(13083,10456),(13084,10457),(13085,10458),(13086,10459),(13087,10460),(13088,10461),(13089,10462),(13091,10464),(13092,10465),(13093,10466),(13094,10467),(13095,10468),(13096,10469),(13097,10470),(13098,10471),(13099,10473),(13100,10475),(13101,10477),(13102,10478),(13103,10479),(13104,10480),(13105,10481),(13106,10482),(13107,10483),(13108,10484),(13112,10485),(13113,10486),(13114,10487),(13118,10488),(13120,10490),(13121,10493),(13122,10494),(13123,10495),(13124,10496),(13125,10497),(13126,10498),(13130,10499),(13131,10500),(13132,10501),(13133,10502),(13134,10503),(13135,10504),(13136,10506),(13137,10507),(13138,10508),(13141,10509),(13144,10511),(13145,10512),(13146,10513),(13147,10514),(13149,10515),(13150,10516),(13153,10517),(13154,10518),(13155,10519),(13156,10520),(13157,10521),(13159,10522),(13160,10523),(13163,10524),(13164,10526),(13165,10527),(13166,10528),(13167,10529),(13168,10530),(13171,10531),(13172,10532),(13173,10534),(13175,10535),(13177,10538),(13178,10539),(13179,10540),(13180,10541),(13181,10542),(13182,10543),(13183,10544),(13188,10545),(13189,10546),(13190,10547),(13196,10548),(13198,10549),(13199,10550),(13200,10551),(13202,10553),(13204,10554),(13205,10555),(13206,10558),(13207,10559),(13208,10560),(13209,10561),(13210,10562),(13211,10563),(13212,10564),(13213,10565),(13216,10566),(13219,10567),(13224,10569),(13225,10571),(13228,10572),(13229,10574),(13230,10575),(13231,10576),(13232,10577),(13233,10578),(13234,10579),(13235,10580),(13239,10581),(13240,10582),(13241,10583),(13243,10585),(13244,10586),(13245,10587),(13246,10588),(13247,10589),(13248,10590),(13249,10591),(13250,10592),(13251,10593),(13252,10594),(13253,10595),(13254,10596),(13256,10597),(13257,10598),(13258,10599),(13260,10600),(13261,10601),(13262,10602),(13263,10603),(13264,10605),(13265,10606),(13266,10607),(13268,10609),(13269,10610),(13270,10611),(13273,10612),(13277,10613),(13279,10614),(13280,10615),(13281,10616),(13282,10617),(13283,10618),(13284,10619),(13285,10620),(13286,10621),(13287,10622),(13288,10623),(13289,10624),(13291,10625),(13294,10626),(13295,10627),(13297,10628),(13298,10629),(13300,10631),(13301,10634),(13302,10635),(13303,10636),(13304,10637),(13306,10638),(13308,10640),(13309,10641),(13310,10642),(13311,10643),(13314,10644),(13315,10647),(13317,10648),(13318,10649),(13319,10650),(13320,10651),(13321,10652),(13322,10653),(13323,10654),(13324,10655),(13325,10656),(13328,10657),(13329,10658),(13330,10659),(13331,10660),(13332,10661),(13333,10662),(13334,10663),(13335,10664),(13336,10665),(13337,10666),(13338,10667),(13339,10668),(13341,10670),(13342,10671),(13343,10672),(13344,10673),(13345,10674),(13346,10675),(13347,10676),(13348,10677),(13349,10678),(13350,10679),(13351,10680),(13352,10681),(13353,10682),(13354,10683),(13355,10684),(13356,10686),(13357,10687),(13360,10688),(13361,10689),(13362,10690),(13363,10691),(13364,10692),(13365,10693),(13366,10694),(13367,10695),(13368,10696),(13369,10697),(13370,10698),(13371,10699),(13372,10700),(13373,10701),(13374,10702),(13375,10703),(13376,10704),(13380,10705),(13381,10706),(13382,10707),(13383,10708),(13387,10709),(13390,10710),(13391,10711),(13392,10712),(13394,10713),(13397,10714),(13398,10716),(13399,10717),(13400,10718),(13401,10719),(13402,10720),(13406,10721),(13409,10722),(13413,10724),(13414,10727),(13415,10728),(13416,10729),(13420,10730),(13421,10731),(13422,10732),(13423,10733),(13424,10734),(13426,10736),(13427,10737),(13428,10739),(13431,10741),(13432,10742),(13433,10743),(13435,10744),(13438,10745),(13439,10746),(13440,10747),(13442,10749),(13443,10750),(13444,10752),(13445,10756),(13448,10757),(13449,10759),(13450,10762),(13451,10763),(13452,10764),(13453,10765),(13456,10766),(13457,10767),(13459,10768),(13463,10774),(13464,10775),(13466,10776),(13468,10777),(13469,10778),(13472,10779),(13473,10781),(13474,10782),(13475,10783),(13479,10784),(13480,10793),(13481,10794),(13482,10795),(13487,10796),(13488,10800),(13489,10802),(13491,10805),(13492,10806),(13494,10807),(13496,10808),(13498,10809),(13500,10810),(13502,10813),(13504,10814),(13505,10815),(13506,10816),(13507,10817),(13508,10818),(13510,10819),(13511,10821),(13512,10822),(13513,10823),(13515,10824),(13517,10825),(13518,10827),(13519,10828),(13521,10829),(13522,10830),(13525,10831),(13526,10833),(13528,10834),(13529,10836),(13530,10837),(13531,10838),(13533,10839),(13534,10840),(13537,10841),(13539,10842),(13541,10843),(13542,10844),(13543,10845),(13545,10846),(13547,10848),(13548,10850),(13549,10851),(13550,10852),(13551,10853),(13553,10854),(13554,10856),(13556,10857),(13557,10858),(13558,10859),(13560,10860),(13562,10862),(13563,10863),(13565,10864),(13567,10865),(13569,10867),(13570,10868),(13571,10869),(13574,10871),(13575,10873),(13577,10877),(13578,10878),(13580,10879),(13581,10880),(13582,10881),(13583,10882),(13584,10883),(13585,10884),(13586,10885),(13587,10886),(13588,10887),(13589,10888),(13590,10889),(13591,10890),(13593,10892),(13595,10895),(13596,10897),(13597,10898),(13598,10899),(13599,10900),(13600,10901),(13601,10902),(13602,10903),(13603,10904),(13604,10905),(13605,10906),(13606,10907),(13607,10908),(13608,10909),(13609,10910),(13610,10911),(13611,10912),(13612,10913),(13613,10914),(13614,10915),(13615,10916),(13616,10917),(13617,10918),(13618,10919),(13619,10920),(13620,10921),(13621,10922),(13622,10923),(13624,10925),(13625,10926),(13626,10927),(13627,10928),(13628,10930),(13629,10931),(13630,10932),(13631,10933),(13632,10934),(13633,10935),(13634,10936),(13635,10937),(13636,10938),(13637,10939),(13638,10940),(13639,10941),(13640,10942),(13641,10943),(13642,10944),(13643,10945),(13644,10946),(13645,10947),(13646,10948),(13647,10949),(13648,10950),(13649,10951),(13650,10952),(13651,10953),(13652,10954),(13653,10955),(13654,10956),(13655,10957),(13656,10958),(13657,10959),(13658,10960),(13659,10961),(13660,10962),(13661,10963),(13662,10964),(13663,10965),(13664,10966),(13665,10967),(13666,10968),(13667,10969),(13668,10970),(13669,10971),(13670,10972),(13671,10973),(13672,10974),(13673,10975),(13674,10976),(13675,10977),(13676,10978),(13677,10979),(13678,10980),(13679,10981),(13680,10982),(13681,10983),(13682,10984),(13683,10985),(13684,10986),(13685,10987),(13686,10988),(13687,10989),(13688,10990),(13689,10991),(13690,10992),(13691,10993),(13692,10994),(13693,10995),(13694,10996),(13695,10997),(13696,10998),(13697,10999),(13698,11000),(13699,11001),(13700,11002),(13701,11003),(13702,11004),(13703,11005),(13704,11006),(13705,11007),(13706,11008),(13707,11009),(13708,11010),(13709,11011),(13710,11012),(13711,11013),(13712,11014),(13713,11015),(13714,11016),(13715,11017),(13716,11018),(13717,11019),(13718,11020),(13719,11021),(13720,11022),(13721,11023),(13722,11024),(13723,11025),(13724,11026),(13725,11027),(13726,11028),(13727,11029),(13728,11030),(13729,11031),(13730,11032),(13731,11033),(13732,11034),(13733,11035),(13734,11036),(13735,11037),(13736,11038),(13737,11039),(13738,11040),(13739,11041),(13740,11042),(13741,11043),(13742,11044),(13743,11045),(13744,11046),(13745,11047),(13746,11048),(13747,11049),(13748,11050),(13749,11051),(13750,11052),(13751,11053),(13752,11054),(13753,11055),(13754,11056),(13755,11057),(13756,11058),(13757,11059),(13758,11060),(13759,11061),(13760,11062),(13761,11063),(13762,11064),(13763,11065),(13764,11066),(13766,11069),(13767,11070),(13768,11071),(13769,11072),(13770,11073),(13771,11074),(13772,11075),(13773,11076),(13774,11077),(13775,11078),(13781,11079),(13782,11080),(13783,11081),(13784,11082),(13785,11083),(13786,11084),(13787,11085),(13788,11086),(13789,11087),(13790,11088),(13791,11089),(13792,11090),(13793,11091),(13794,11092),(13795,11093),(13796,11094),(13797,11095),(13798,11096),(13799,11097),(13800,11098),(13801,11099),(13802,11100),(13803,11101),(13804,11102),(13805,11103),(13806,11104),(13807,11105),(13808,11106),(13809,11107),(13810,11108),(13811,11109),(13812,11110),(13813,11111),(13814,11112),(13815,11113),(13816,11114),(13817,11115),(13818,11116),(13819,11117),(13820,11118),(13821,11119),(13822,11120),(13823,11121),(13824,11122),(13825,11123),(13826,11124),(13827,11125),(13828,11126),(13829,11127),(13830,11128),(13831,11129),(13832,11130),(13833,11131),(13834,11132),(13835,11133),(13836,11134),(13837,11135),(13838,11136),(13839,11137),(13840,11138),(13841,11139),(13842,11140),(13843,11141),(13844,11142),(13845,11143),(13846,11144),(13847,11145),(13848,11146),(13849,11147),(13850,11148),(13851,11149),(13852,11151),(13853,11152),(13854,11153),(13855,11154),(13856,11155),(13857,11156),(13858,11157),(13859,11158),(13860,11159),(13861,11160),(13862,11161),(13863,11162),(13864,11163),(13865,11164),(13866,11165),(13867,11166),(13868,11167),(13869,11168),(13870,11169),(13871,11170),(13872,11171),(13873,11173),(13874,11174),(13875,11175),(13876,11176),(13877,11177),(13878,11178),(13879,11179),(13880,11180),(13881,11181),(13882,11182),(13883,11183),(13884,11184),(13885,11185),(13886,11186),(13887,11187),(13888,11188),(13889,11189),(13890,11190),(13891,11191),(13892,11192),(13893,11193),(13894,11194),(13895,11195),(13896,11196),(13897,11197),(13898,11198),(13899,11199),(13900,11200),(13901,11201),(13902,11202),(13903,11203),(13904,11204),(13905,11205),(13906,11206),(13907,11207),(13908,11208),(13909,11209),(13910,11210),(13911,11211),(13912,11212),(13913,11213),(13914,11214),(13915,11215),(13916,11216),(13917,11217),(13918,11218),(13919,11219),(13920,11220),(13921,11221),(13922,11222),(13923,11223),(13924,11224),(13925,11225),(13926,11226),(13927,11227),(13928,11228),(13929,11229),(13930,11230),(13931,11231),(13932,11232),(13933,11233),(13934,11234),(13935,11235),(13936,11236),(13937,11237),(13938,11238),(13939,11239),(13940,11240),(13941,11241),(13942,11242),(13943,11243),(13944,11244),(13945,11245),(13946,11246),(13947,11247),(13948,11248),(13949,11249),(13950,11250),(13951,11251),(13952,11252),(13953,11253),(13954,11254),(13955,11255),(13956,11256),(13957,11257),(13958,11258),(13959,11259),(13960,11260),(13961,11261),(13962,11262),(13963,11263),(13964,11264),(13965,11265),(13966,11266),(13967,11267),(13968,11268),(13969,11269),(13970,11270),(13971,11272),(13972,11273),(13973,11274),(13974,11275),(13975,11276),(13976,11277),(13977,11278),(13978,11279),(13979,11280),(13980,11281),(13981,11282),(13982,11283),(13983,11285),(13984,11286),(13985,11288),(13986,11289),(13987,11290),(13988,11291),(13989,11292),(13990,11293),(13991,11294),(13992,11295),(13993,11297),(13994,11298),(13995,11299),(13996,11300),(13997,11301),(13998,11303),(13999,11304),(14000,11306),(14001,11307),(14002,11309),(14003,11310),(14004,11311),(14005,11312),(14006,11313),(14007,11314),(14008,11315),(14009,11316),(14010,11317),(14011,11318),(14012,11319),(14013,11320),(14014,11321),(14015,11322),(14016,11323),(14017,11324),(14018,11325),(14019,11327),(14020,11328),(14021,11329),(14022,11330),(14023,11331),(14024,11332),(14025,11333),(14026,11334),(14027,11335),(14028,11336),(14029,11337),(14030,11338),(14031,11339),(14032,11340),(14033,11341),(14034,11342),(14035,11343),(14036,11345),(14037,11346),(14038,11347),(14039,11348),(14040,11349),(14041,11350),(14042,11351),(14043,11352),(14044,11353),(14045,11354),(14046,11356),(14047,11357),(14048,11358),(14049,11359),(14050,11360),(14051,11361),(14052,11362),(14053,11363),(14054,11365),(14055,11366),(14056,11367),(14057,11368),(14058,11369),(14059,11371),(14060,11372),(14061,11373),(14062,11374),(14063,11375),(14064,11376),(14065,11377),(14066,11378),(14067,11379),(14068,11380),(14069,11381),(14070,11382),(14071,11384),(14072,11385),(14073,11386),(14074,11387),(14075,11388),(14076,11389),(14077,11390),(14078,11391),(14079,11392),(14081,11394),(14082,11395),(14083,11396),(14084,11397),(14085,11398),(14086,11399),(14087,11400),(14088,11401),(14089,11402),(14090,11403),(14091,11404),(14092,11405),(14093,11406),(14094,11407),(14095,11408),(14096,11409),(14097,11411),(14098,11413),(14099,11414),(14100,11415),(14101,11416),(14102,11417),(14103,11418),(14104,11419),(14105,11420),(14106,11421),(14107,11422),(14108,11423),(14109,11424),(14110,11425),(14111,11426),(14112,11427),(14113,11428),(14114,11429),(14115,11430),(14116,11431),(14117,11432),(14118,11433),(14119,11434),(14120,11435),(14121,11436),(14122,11437),(14123,11438),(14124,11439),(14125,11440),(14126,11441),(14127,11442),(14128,11443),(14129,11444),(14130,11445),(14131,11447),(14132,11448),(14133,11449),(14134,11450),(14135,11451),(14136,11452),(14137,11453),(14138,11454),(14139,11455),(14140,11456),(14141,11457),(14142,11458),(14143,11459),(14144,11460),(14145,11461),(14146,11462),(14147,11464),(14148,11465),(14149,11466),(14150,11467),(14151,11468),(14152,11470),(14153,11471),(14154,11472),(14155,11473),(14156,11474),(14157,11475),(14158,11476),(14159,11477),(14160,11478),(14161,11480),(14162,11481),(14163,11482),(14164,11483),(14165,11484),(14166,11485),(14167,11486),(14168,11487),(14169,11489),(14170,11490),(14171,11491),(14172,11492),(14173,11493),(14174,11494),(14175,11495),(14176,11496),(14177,11497),(14178,11498),(14179,11499),(14180,11500),(14181,11501),(14182,11502),(14183,11503),(14184,11504),(14185,11505),(14186,11506),(14187,11507),(14188,11508),(14189,11509),(14190,11510),(14191,11511),(14192,11512),(14193,11513),(14194,11514),(14195,11515),(14196,11516),(14197,11517),(14198,11520),(14199,11521),(14200,11522),(14201,11523),(14202,11524),(14203,11525),(14204,11526),(14205,11527),(14206,11528),(14207,11530),(14208,11531),(14209,11532),(14210,11533),(14211,11534),(14212,11535),(14213,11536),(14214,11537),(14215,11539),(14216,11540),(14217,11541),(14218,11542),(14219,11543),(14220,11544),(14221,11545),(14222,11547),(14223,11548),(14224,11549),(14225,11550),(14226,11551),(14227,11552),(14228,11553),(14229,11554),(14230,11555),(14231,11556),(14232,11557),(14233,11558),(14234,11559),(14235,11560),(14236,11561),(14237,11562),(14238,11563),(14239,11564),(14240,11565),(14241,11566),(14242,11568),(14243,11569),(14244,11570),(14245,11571),(14246,11572),(14247,11573),(14248,11574),(14249,11575),(14250,11576),(14251,11577),(14252,11578),(14253,11579),(14254,11580),(14255,11581),(14256,11582),(14257,11583),(14258,11584),(14259,11585),(14260,11586),(14261,11587),(14262,11588),(14263,11589),(14264,11590),(14265,11591),(14266,11592),(14267,11593),(14268,11594),(14269,11595),(14270,11596),(14271,11597),(14272,11598),(14273,11599),(14274,11600),(14275,11601),(14276,11602),(14277,11603),(14278,11606),(14279,11607),(14280,11608),(14281,11609),(14282,11610),(14283,11611),(14284,11612),(14285,11613),(14286,11614),(14287,11616),(14288,11617),(14289,11618),(14290,11619),(14291,11620),(14292,11621),(14293,11622),(14294,11623),(14295,11624),(14296,11627),(14297,11628),(14298,11629),(14300,11631),(14301,11633),(14302,11634),(14303,11635),(14304,11636),(14305,11637),(14306,11638),(14307,11639),(14308,11640),(14309,11641),(14310,11642),(14311,11643),(14312,11644),(14313,11646),(14314,11648),(14315,11649),(14316,11651),(14317,11652),(14318,11654),(14319,11655),(14320,11657),(14321,11658),(14322,11659),(14323,11660),(14324,11662),(14325,11663),(14326,11664),(14327,11665),(14328,11666),(14329,11667),(14330,11668),(14331,11669),(14332,11670),(14333,11672),(14334,11673),(14335,11674),(14336,11675),(14337,11677),(14338,11678),(14339,11679),(14340,11680),(14341,11681),(14342,11683),(14343,11684),(14344,11685),(14345,11686),(14346,11687),(14347,11688),(14348,11689),(14349,11690),(14350,11691),(14351,11693),(14352,11694),(14353,11695),(14354,11696),(14355,11698),(14356,11699),(14357,11700),(14358,11701),(14359,11703),(14360,11704),(14361,11705),(14362,11706),(14363,11708),(14364,11709),(14365,11710),(14366,11711),(14367,11712),(14368,11714),(14369,11715),(14370,11716),(14371,11717),(14372,11718),(14373,11720),(14374,11721),(14375,11723),(14376,11724),(14377,11726),(14378,11727),(14379,11728),(14380,11729),(14381,11730),(14382,11731),(14383,11732),(14384,11733),(14385,11734),(14386,11735),(14387,11736),(14388,11737),(14389,11738),(14390,11739),(14391,11740),(14392,11741),(14393,11743),(14394,11744),(14395,11745),(14396,11746),(14397,11747),(14398,11748),(14399,11749),(14400,11751),(14401,11752),(14402,11753),(14403,11754),(14404,11755),(14405,11756),(14406,11758),(14407,11759),(14408,11760),(14409,11761),(14410,11762),(14412,11764),(14413,11765),(14414,11766),(14415,11768),(14416,11769),(14417,11770),(14418,11772),(14419,11773),(14420,11774),(14421,11777),(14422,11778),(14423,11779),(14424,11780),(14425,11781),(14426,11782),(14427,11783),(14428,11784),(14429,11785),(14430,11786),(14431,11787),(14432,11788),(14433,11789),(14434,11790),(14435,11792),(14436,11793),(14437,11794),(14438,11795),(14439,11796),(14440,11797),(14441,11798),(14442,11799),(14443,11800),(14444,11801),(14445,11802),(14446,11803),(14448,11805),(14449,11806),(14450,11807),(14451,11810),(14452,11811),(14453,11812),(14454,11813),(14455,11814),(14456,11815),(14457,11816),(14458,11817),(14459,11818),(14460,11819),(14461,11820),(14462,11821),(14463,11823),(14464,11824),(14465,11825),(14466,11826),(14467,11827),(14468,11828),(14469,11829),(14470,11830),(14471,11831),(14473,11833),(14474,11834),(14475,11835),(14476,11837),(14477,11838),(14478,11839),(14479,11840),(14480,11841),(14481,11842),(14482,11843),(14483,11845),(14484,11846),(14485,11847),(14486,11849),(14487,11850),(14488,11851),(14489,11853),(14490,11854),(14491,11855),(14492,11857),(14493,11858),(14494,11859),(14495,11860),(14496,11861),(14497,11862),(14498,11863),(14499,11864),(14500,11865),(14501,11866),(14502,11867),(14503,11868),(14504,11869),(14505,11870),(14506,11871),(14507,11872),(14508,11874),(14509,11875),(14510,11876),(14511,11877),(14512,11878),(14513,11879),(14514,11881),(14515,11882),(14516,11883),(14517,11884),(14518,11885),(14519,11886),(14520,11887),(14521,11888),(14522,11889),(14523,11890),(14524,11891),(14525,11892),(14526,11893),(14527,11894),(14528,11895),(14529,11896),(14530,11897),(14531,11898),(14532,11899),(14533,11900),(14534,11901),(14535,11902),(14536,11903),(14537,11904),(14538,11905),(14539,11906),(14540,11907),(14541,11908),(14542,11909),(14543,11910),(14544,11911),(14545,11912),(14546,11913),(14547,11914),(14548,11915),(14549,11916),(14550,11917),(14551,11918),(14552,11919),(14553,11920),(14554,11921),(14555,11922),(14556,11923),(14557,11924),(14558,11925),(14559,11926),(14560,11927),(14561,11928),(14562,11929),(14563,11930),(14564,11931),(14565,11932),(14566,11933),(14567,11934),(14568,11935),(14569,11936),(14570,11937),(14571,11938),(14572,11939),(14573,11940),(14574,11941),(14575,11942),(14576,11943),(14577,11944),(14578,11945),(14579,11946),(14580,11947),(14581,11948),(14582,11949),(14583,11950),(14584,11951),(14585,11952),(14586,11953),(14587,11954),(14588,11956),(14589,11957),(14590,11958),(14591,11959),(14592,11960),(14593,11961),(14594,11963),(14595,11964),(14596,11965),(14597,11966),(14598,11967),(14599,11968),(14600,11969),(14601,11970),(14602,11971),(14603,11972),(14604,11974),(14605,11975),(14606,11976),(14607,11977),(14608,11978),(14609,11980),(14610,11982),(14611,11983),(14612,11984),(14613,11985),(14614,11986),(14615,11987),(14616,11989),(14617,11990),(14618,11991),(14619,11992),(14620,11993),(14621,11994),(14622,11995),(14623,11996),(14624,11997),(14625,11998),(14626,11999),(14627,12000),(14628,12001),(14629,12002),(14630,12003),(14631,12004),(14632,12005),(14633,12006),(14634,12007),(14635,12008),(14636,12009),(14637,12010),(14638,12011),(14639,12012),(14640,12013),(14641,12014),(14642,12015),(14643,12016),(14644,12017),(14645,12018),(14646,12019),(14647,12020),(14648,12021),(14649,12022),(14650,12023),(14651,12024),(14652,12025),(14653,12026),(14654,12027),(14655,12028),(14656,12029),(14657,12030),(14658,12031),(14659,12032),(14660,12033),(14661,12034),(14662,12035),(14663,12036),(14664,12037),(14665,12038),(14666,12039),(14667,12040),(14668,12041),(14669,12042),(14670,12043),(14671,12044),(14672,12045),(14673,12046),(14674,12047),(14675,12048),(14676,12049),(14677,12050),(14678,12051),(14679,12052),(14680,12053),(14681,12054),(14683,12056),(14684,12057),(14686,12064),(14688,12065),(14690,12066),(14691,12067),(14692,12068),(14695,12069),(14696,12070),(14697,12071),(14698,12072),(14699,12073),(14702,12075),(14703,12077),(14705,12080),(14706,12081),(14708,12082),(14710,12083),(14712,12086),(14713,12087),(14714,12088),(14716,12089),(14717,12090),(14718,12091),(14719,12092),(14722,12093),(14723,12094),(14724,12095),(14726,12096),(14728,12097),(14729,12098),(14730,12099),(14731,12100),(14734,12101),(14735,12103),(14737,12106),(14738,12108),(14740,12111),(14741,12112),(14742,12113),(14743,12114),(14744,12115),(14747,12116),(14748,12117),(14750,12121),(14752,12122),(14753,12123),(14756,12124),(14757,12125),(14758,12126),(14759,12127),(14762,12129),(14764,12131),(14765,12133),(14766,12134),(14767,12135),(14768,12136),(14769,12137),(14770,12138),(14771,12139),(14772,12140),(14773,12141),(14774,12142),(14775,12144),(14776,12147),(14780,12150),(14781,12151),(14782,12152),(14783,12153),(14784,12154),(14785,12155),(14786,12156),(14787,12157),(14788,12158),(14789,12159),(14790,12160),(14791,12161),(14792,12162),(14793,12163),(14794,12164),(14795,12165),(14796,12166),(14797,12167),(14798,12168),(14799,12169),(14800,12170),(14801,12171),(14802,12172),(14803,12173),(14804,12174),(14805,12175),(14806,12176),(14807,12177),(14808,12178),(14809,12179),(14810,12180),(14811,12181),(14812,12182),(14813,12183),(14814,12184),(14815,12185),(14816,12186),(14817,12187),(14818,12188),(14819,12189),(14820,12190),(14821,12191),(14822,12192),(14823,12193),(14824,12194),(14825,12195),(14826,12196),(14827,12197),(14828,12198),(14829,12199),(14830,12200),(14831,12201),(14832,12202),(14833,12204),(14834,12205),(14835,12206),(14836,12207),(14837,12208),(14841,12209),(14843,12210),(14845,12211),(14847,12213),(14848,12214),(14849,12215),(14851,12217),(14854,12218),(14855,12220),(14856,12221),(14862,12222),(14863,12223),(14864,12224),(14865,12225),(14866,12226),(14867,12227),(14868,12228),(14869,12229),(14870,12230),(14871,12231),(14872,12232),(14873,12233),(14874,12234),(14875,12236),(14876,12237),(14878,12238),(14879,12239),(14880,12240),(14881,12241),(14882,12242),(14883,12243),(14884,12244),(14885,12245),(14886,12246),(14887,12247),(14888,12248),(14889,12249),(14890,12250),(14891,12251),(14892,12252),(14893,12253),(14894,12255),(14896,12256),(14898,12257),(14900,12258),(14902,12259),(14904,12260),(14906,12261),(14908,12262),(14910,12263),(14912,12264),(14914,12265),(14916,12266),(14918,12267),(14920,12268),(14922,12269),(14924,12270),(14926,12271),(14928,12272),(14930,12273),(14932,12274),(14934,12275),(14936,12276),(14938,12277),(14940,12278),(14942,12279),(14944,12280),(14946,12281),(14948,12282),(14950,12283),(14951,12284),(14952,12286),(14953,12287),(14954,12288),(14956,12289),(14957,12291),(14959,12292),(14961,12293),(14963,12294),(14965,12295),(14967,12296),(14969,12297),(14970,12298),(14971,12300),(14973,12301),(14975,12302),(14977,12303),(14978,12304),(14979,12306),(14981,12309),(14983,12310),(14984,12311),(14985,12312),(14986,12313),(14987,12314),(14988,12315),(14989,12316),(14990,12317),(14991,12318),(14992,12319),(14993,12320),(14994,12321),(14995,12322),(14996,12324),(14997,12325),(14998,12326),(14999,12327),(15000,12328),(15001,12329),(15002,12330),(15003,12331),(15004,12332),(15006,12333),(15007,12334),(15008,12335),(15009,12336),(15010,12337),(15011,12338),(15012,12339),(15013,12340),(15014,12341),(15015,12342),(15017,12343),(15019,12344),(15021,12345),(15022,12346),(15024,12347),(15027,12348),(15029,12350),(15030,12351),(15032,12352),(15035,12353),(15037,12355),(15038,12356),(15040,12357),(15041,12358),(15044,12359),(15046,12362),(15047,12364),(15048,12365),(15049,12368),(15050,12369),(15051,12370),(15052,12371),(15053,12372),(15054,12373),(15055,12374),(15056,12375),(15057,12376),(15058,12377),(15059,12378),(15060,12379),(15061,12380),(15062,12381),(15063,12382),(15064,12383),(15065,12384),(15066,12385),(15067,12386),(15068,12387),(15069,12388),(15070,12389),(15071,12390),(15072,12391),(15073,12392),(15074,12393),(15075,12394),(15076,12395),(15077,12396),(15078,12397),(15079,12398),(15080,12399),(15082,12400),(15083,12401),(15084,12402),(15085,12403),(15086,12404),(15087,12405),(15088,12406),(15089,12407),(15095,12408),(15097,12409),(15098,12410),(15099,12411),(15100,12412),(15101,12413),(15102,12414),(15104,12415),(15108,12416),(15111,12417),(15115,12418),(15116,12419),(15120,12420),(15121,12422),(15122,12423),(15123,12424),(15125,12425),(15127,12426),(15130,12427),(15131,12428),(15132,12431),(15133,12432),(15134,12433),(15135,12434),(15136,12435),(15137,12436),(15138,12437),(15139,12438),(15140,12439),(15141,12440),(15142,12441),(15143,12442),(15145,12443),(15146,12444),(15147,12445),(15148,12446),(15149,12447),(15150,12448),(15151,12449),(15152,12450),(15153,12451),(15154,12452),(15155,12453),(15156,12454),(15157,12455),(15158,12456),(15159,12457),(15160,12458),(15161,12459),(15162,12460),(15163,12461),(15164,12462),(15165,12463),(15166,12464),(15167,12465),(15168,12466),(15170,12467),(15171,12468),(15173,12469),(15174,12470),(15175,12471),(15176,12472),(15177,12473),(15178,12474),(15179,12475),(15180,12476),(15181,12477),(15182,12478),(15183,12479),(15184,12480),(15185,12481),(15188,12482),(15189,12483),(15191,12484),(15192,12485),(15193,12486),(15194,12487),(15195,12488),(15196,12489),(15197,12490),(15198,12491),(15199,12492),(15200,12493),(15201,12494),(15202,12495),(15203,12496),(15204,12497),(15205,12498),(15206,12499),(15207,12500),(15208,12501),(15209,12502),(15210,12503),(15211,12504),(15212,12505),(15213,12506),(15214,12507),(15215,12508),(15216,12509),(15217,12510),(15218,12511),(15219,12512),(15220,12513),(15221,12514),(15222,12515),(15223,12516),(15224,12517),(15225,12518),(15226,12519),(15227,12520),(15228,12521),(15229,12522),(15230,12523),(15231,12524),(15232,12525),(15233,12526),(15234,12527),(15235,12528),(15236,12529),(15237,12530),(15238,12531),(15239,12532),(15240,12533),(15241,12534),(15242,12535),(15243,12536),(15244,12537),(15245,12538),(15246,12539),(15247,12540),(15248,12541),(15249,12542),(15250,12543),(15251,12544),(15252,12545),(15253,12546),(15254,12547),(15255,12548),(15256,12549),(15257,12550),(15258,12551),(15259,12552),(15260,12553),(15261,12554),(15262,12555),(15263,12556),(15264,12557),(15265,12558),(15266,12559),(15267,12560),(15268,12561),(15269,12562),(15270,12563),(15271,12564),(15272,12565),(15273,12566),(15274,12567),(15275,12568),(15276,12569),(15277,12570),(15278,12571),(15279,12572),(15280,12573),(15281,12574),(15282,12575),(15283,12576),(15284,12577),(15285,12578),(15286,12579),(15287,12580),(15288,12581),(15289,12582),(15290,12583),(15291,12584),(15292,12585),(15293,12588),(15294,12589),(15295,12590),(15296,12591),(15297,12592),(15298,12593),(15299,12594),(15300,12596),(15301,12597),(15302,12598),(15303,12599),(15304,12600),(15305,12601),(15306,12602),(15307,12603),(15308,12604),(15311,12605),(15312,12606),(15313,12607),(15314,12608),(15315,12609),(15316,12610),(15317,12612),(15318,12613),(15319,12614),(15320,12616),(15321,12617),(15322,12618),(15323,12620),(15324,12621),(15325,12622),(15326,12623),(15327,12624),(15330,12625),(15331,12626),(15332,12627),(15333,12628),(15334,12629),(15335,12630),(15336,12631),(15337,12632),(15338,12633),(15339,12634),(15340,12635),(15341,12636),(15342,12637),(15343,12638),(15344,12639),(15345,12640),(15346,12641),(15347,12642),(15348,12643),(15349,12644),(15350,12645),(15351,12646),(15352,12647),(15353,12648),(15354,12649),(15355,12650),(15356,12652),(15357,12653),(15358,12654),(15359,12656),(15360,12657),(15361,12658),(15362,12660),(15363,12661),(15364,12662),(15365,12663),(15366,12664),(15367,12665),(15368,12666),(15369,12668),(15370,12669),(15371,12670),(15372,12672),(15373,12673),(15374,12674),(15375,12676),(15376,12677),(15377,12678),(15378,12679),(15379,12680),(15380,12681),(15381,12682),(15382,12684),(15383,12685),(15384,12686),(15385,12688),(15386,12689),(15387,12690),(15388,12692),(15390,12694),(15391,12695),(15392,12697),(15393,12698),(15394,12699),(15395,12700),(15396,12701),(15397,12702),(15398,12703),(15399,12704),(15400,12705),(15401,12706),(15402,12707),(15403,12709),(15404,12710),(15405,12711),(15406,12713),(15407,12714),(15408,12715),(15409,12716),(15410,12718),(15411,12719),(15413,12720),(15414,12721),(15415,12722),(15416,12723),(15417,12724),(15419,12725),(15420,12726),(15422,12728),(15423,12729),(15424,12730),(15425,12731),(15426,12732),(15427,12733),(15429,12734),(15431,12735),(15432,12736),(15433,12737),(15434,12739),(15435,12740),(15436,12741),(15437,12742),(15438,12744),(15439,12745),(15440,12746),(15441,12747),(15442,12748),(15443,12749),(15444,12750),(15445,12751),(15447,12754),(15448,12755),(15449,12757),(15450,12758),(15452,12761),(15453,12762),(15455,12765),(15456,12767),(15457,12770),(15458,12771),(15459,12772),(15460,12773),(15461,12774),(15462,12776),(15463,12780),(15464,12781),(15465,12782),(15466,12783),(15468,12784),(15469,12785),(15470,12786),(15471,12787),(15473,12788),(15474,12789),(15475,12790),(15476,12791),(15478,12792),(15482,12794),(15485,12795),(15488,12796),(15490,12801),(15491,12802),(15492,12803),(15493,12804),(15494,12805),(15495,12806),(15496,12808),(15497,12809),(15498,12810),(15500,12811),(15503,12812),(15504,12814),(15506,12816),(15507,12817),(15508,12818),(15510,12819),(15513,12820),(15514,12823),(15515,12824),(15516,12825),(15517,12826),(15518,12829),(15519,12830),(15520,12831),(15521,12832),(15522,12833),(15523,12834),(15524,12835),(15525,12836),(15526,12837),(15527,12838),(15528,12839),(15529,12840),(15530,12841),(15531,12842),(15532,12843),(15533,12844),(15539,12846),(15540,12847),(15541,12848),(15543,12850),(15544,12851),(15545,12852),(15546,12853),(15547,12854),(15548,12856),(15550,12857),(15551,12858),(15552,12859),(15553,12860),(15554,12862),(15555,12863),(15556,12865),(15557,12866),(15558,12867),(15559,12870),(15560,12871),(15561,12872),(15562,12873),(15563,12874),(15564,12875),(15565,12876),(15566,12877),(15567,12879),(15568,12882),(15569,12883),(15570,12884),(15571,12885),(15572,12886),(15575,12887),(15576,12889),(15577,12890),(15578,12891),(15579,12892),(15580,12896),(15581,12897),(15582,12898),(15583,12899),(15584,12900),(15585,12901),(15587,12903),(15588,12904),(15589,12906),(15590,12907),(15591,12908),(15592,12909),(15593,12910),(15594,12911),(15595,12912),(15596,12913),(15597,12914),(15598,12915),(15600,12916),(15603,12917),(15604,12919),(15605,12921),(15606,12922),(15607,12923),(15608,12924),(15610,12925),(15613,12926),(15614,12928),(15615,12930),(15616,12931),(15618,12933),(15619,12934),(15620,12935),(15622,12936),(15624,12938),(15625,12939),(15628,12940),(15629,12942),(15630,12943),(15633,12944),(15634,12945),(15637,12946),(15638,12947),(15640,12951),(15641,12952),(15642,12953),(15643,12954),(15644,12955),(15646,12956),(15647,12957),(15648,12959),(15649,12962),(15650,12963),(15651,12964),(15652,12965),(15653,12966),(15654,12967),(15655,12968),(15657,12969),(15660,12970),(15661,12972),(15662,12974),(15663,12975),(15664,12976),(15665,12977),(15667,12978),(15670,12979),(15671,12981),(15672,12983),(15673,12986),(15674,12987),(15675,12988),(15677,12989),(15678,12993),(15681,12994),(15688,12995),(15692,12996),(15701,12997),(15706,12998),(15710,12999),(15718,13000),(15729,13001),(15742,13002),(15744,13003),(15752,13004),(15755,13005),(15761,13006),(15765,13007),(15766,13008),(15771,13009),(15775,13010),(15781,13011),(15786,13012),(15790,13013),(15804,13014),(15806,13015),(15811,13016),(15813,13017),(15817,13018),(15824,13019),(15829,13020),(15835,13021),(15837,13022)]
if __name__ == '__main__':
    _run_main(main, 2)
