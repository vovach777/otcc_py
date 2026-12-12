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

__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_SP','_BRK','_FB','_BM','_FS','_FE','_STRS','_fbin','_fadd','_fdel','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']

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
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_HEAP_USED','_MEM_RES','_MEM_SINCE','_MEM_AV','_MEM_AV0','_mem_avail','_asan_mem_chk','_STK_SZ','_STK_USED','_BLK','_STRS','_BKIND','_BINFO','_LIVE','_mem_err','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_sfree','_slot','_str','_malloc','_calloc','_realloc','_free','_check_leaks','_pchk2','_plt','_ple','_pgt','_pge','_pdiff_t','_bchk','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    elif has_heap:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_SP','_BRK','_FB','_BM','_FS','_FE','_STRS','_fbin','_fadd','_fdel','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_alloc','_galloc','_salloc','_slot','_str','_malloc','_calloc','_realloc','_free','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")
    else:
        _printf("\n")
        _printf("__all__ = ['_bisect','_os','_struct','_sys','_len','_int','_str_t','_bytes','_bytearray','_isinstance','_hasattr','_getattr','_id','_list','_sum','_min','_chr','_ord','_format','_open','_reversed','_frozenset','_enumerate','_RuntimeError','_KeyboardInterrupt','_IndexError','_OverflowError','_OSError','_TypeError','_ZeroDivisionError','_ValueError','_BrokenPipeError','_RecursionError','_Exception','_I32','_U32','_FMTSZ','_S_b','_pb','_ub','_S_h','_ph','_uh','_S_H','_pH','_uH','_S_i','_pi','_ui','_S_I','_pI','_uI','_S_q','_pq','_uq','_S_Q','_pQ','_uQ','stdout','stderr','_OUT','_ARGC','_ARGV','_ASAN','_HEAP_MAX','_STK_SZ','_STK_END','_MEM_MAX','_MEM_RES','_MEM_NO','_MEM_AV0','_mem_avail','_M','_Z256','_SP','_BRK','_STRS','_grow','_rb','_wb','_rB','_wB','_rh','_wh','_rH','_wH','_ri','_wi','_rI','_wI','_rq','_wq','_rQ','_wQ','_galloc','_salloc','_slot','_str','_i8','_u32','_i32','_chk32','_shl32','_shr32','_chks','_shls','_shrs','_shlu','_shru','_cdiv','_cmod','_wu','_ws','_minc','_minc_u','_minc_s','_minc_t','_mpre','_mpre_u','_mpre_s','_mpre_t','_memcpy','_memmove','_memset','_getchar','_atoi','___fopen_r','___fgetc','___fclose','___out_to','___run_bg','___run_go','_putchar','_linebuf_on','_flush_out','_cstr','_fmt_c','_printf','_fprintf','_exit','_link','_run_main']\n\n")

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

_LMAP = [(308,429),(309,430),(310,431),(311,432),(312,434),(313,435),(315,436),(316,437),(318,440),(319,441),(320,442),(321,443),(322,445),(323,446),(325,447),(326,448),(328,451),(330,452),(331,453),(332,454),(333,456),(335,459),(337,460),(338,461),(339,462),(340,464),(342,467),(344,468),(345,469),(346,470),(347,472),(349,476),(350,477),(352,478),(353,479),(354,480),(356,481),(358,482),(359,484),(361,487),(362,488),(364,491),(365,492),(367,493),(369,494),(371,495),(373,496),(375,497),(377,498),(379,499),(381,500),(383,501),(385,502),(387,503),(389,504),(391,505),(393,506),(395,507),(397,508),(399,509),(401,512),(402,513),(403,514),(404,515),(406,516),(408,517),(410,518),(411,520),(412,521),(414,522),(416,523),(417,525),(418,526),(420,527),(422,528),(424,529),(426,530),(427,532),(428,533),(430,534),(432,535),(434,536),(435,538),(436,539),(438,540),(440,541),(442,542),(444,543),(446,544),(447,546),(451,547),(455,548),(456,549),(458,550),(460,551),(461,553),(465,554),(469,555),(473,556),(477,557),(481,558),(485,559),(487,562),(489,563),(490,564),(491,565),(492,566),(493,567),(494,568),(495,570),(496,572),(497,573),(498,574),(499,575),(500,576),(501,577),(502,578),(503,580),(504,581),(505,582),(506,583),(507,584),(508,585),(509,586),(510,587),(512,590),(514,591),(515,592),(516,593),(517,594),(518,595),(519,597),(520,598),(521,599),(522,600),(524,601),(525,603),(526,604),(527,605),(528,606),(529,607),(530,608),(531,609),(532,611),(533,612),(534,613),(535,614),(536,615),(537,616),(538,617),(539,618),(541,621),(543,622),(544,623),(545,624),(546,626),(547,627),(549,630),(550,631),(552,634),(554,635),(555,636),(556,637),(559,638),(560,639),(562,643),(564,644),(565,645),(566,646),(569,647),(570,648),(572,652),(573,653),(574,654),(575,655),(576,656),(581,657),(586,658),(587,660),(588,662),(590,663),(592,666),(593,667),(594,668),(597,671),(598,672),(599,673),(601,674),(603,675),(606,678),(607,679),(608,680),(610,681),(612,682),(614,683),(616,684),(619,687),(621,688),(622,689),(623,690),(624,691),(625,693),(626,694),(628,696),(630,700),(631,701),(632,702),(633,703),(634,704),(636,708),(637,709),(638,710),(639,711),(642,712),(643,714),(645,715),(647,718),(648,719),(649,720),(650,721),(651,722),(653,726),(654,727),(655,728),(656,729),(657,730),(659,734),(660,735),(661,738),(663,739),(665,740),(667,741),(669,742),(671,743),(673,744),(675,745),(677,746),(679,747),(681,748),(683,749),(685,750),(687,751),(689,752),(691,753),(693,754),(695,755),(697,756),(699,757),(701,758),(703,765),(704,766),(705,767),(706,768),(708,769),(709,771),(711,774),(713,775),(714,776),(717,778),(718,779),(720,783),(722,784),(723,785),(724,786),(725,787),(726,788),(727,790),(728,791),(729,792),(731,796),(732,797),(733,798),(734,799),(735,800),(737,804),(738,805),(739,806),(741,809),(743,810),(744,811),(745,812),(746,813),(748,815),(750,819),(752,820),(753,821),(754,822),(756,825),(757,826),(758,827),(759,828),(761,829),(762,831),(764,834),(766,835),(768,836),(769,837),(770,838),(771,839),(772,840),(773,842),(774,843),(776,847),(778,848),(780,849),(781,850),(782,851),(783,852),(784,853),(785,855),(786,856),(788,860),(789,861),(791,862),(793,863),(795,864),(799,865),(801,866),(803,867),(805,868),(807,869),(809,870),(811,871),(813,872),(815,873),(817,874),(819,875),(821,876),(823,877),(825,878),(827,879),(829,880),(831,881),(833,882),(835,883),(837,884),(839,885),(841,886),(843,887),(845,888),(847,889),(849,890),(852,891),(854,894),(856,895),(858,896),(859,897),(860,898),(861,899),(862,900),(863,901),(864,903),(865,904),(866,905),(867,906),(868,907),(870,910),(872,911),(873,912),(874,913),(876,914),(877,916),(878,917),(879,918),(880,919),(881,921),(882,922),(883,923),(884,924),(885,925),(887,928),(888,929),(889,930),(890,931),(891,932),(892,933),(893,934),(894,936),(896,939),(897,940),(898,941),(899,942),(900,943),(901,944),(902,945),(903,946),(905,947),(906,949),(907,950),(908,951),(909,952),(910,953),(911,956),(912,957),(913,959),(914,960),(915,961),(916,962),(917,964),(918,965),(919,967),(920,968),(921,969),(922,970),(923,971),(924,974),(926,977),(927,978),(928,979),(929,980),(930,981),(931,982),(932,984),(934,985),(935,986),(936,988),(937,989),(938,990),(939,991),(940,992),(941,995),(943,996),(945,999),(946,1000),(947,1001),(948,1002),(949,1003),(950,1004),(952,1008),(953,1009),(954,1010),(955,1011),(956,1012),(958,1014),(960,1018),(961,1019),(962,1020),(963,1021),(964,1022),(966,1023),(967,1025),(969,1028),(970,1029),(971,1030),(972,1031),(973,1032),(974,1033),(977,1034),(980,1035),(983,1036),(986,1037),(989,1038),(990,1039),(991,1040),(992,1041),(994,1042),(995,1043),(997,1045),(998,1047),(999,1049),(1001,1052),(1002,1053),(1003,1054),(1004,1055),(1006,1059),(1007,1060),(1009,1061),(1011,1062),(1013,1063),(1015,1066),(1016,1067),(1018,1068),(1020,1071),(1021,1072),(1023,1073),(1025,1074),(1027,1075),(1029,1078),(1030,1079),(1032,1080),(1034,1081),(1036,1084),(1037,1085),(1039,1088),(1041,1089),(1042,1090),(1043,1091),(1045,1092),(1047,1093),(1049,1094),(1051,1095),(1053,1096),(1055,1097),(1057,1098),(1058,1099),(1059,1100),(1060,1101),(1061,1102),(1062,1103),(1063,1104),(1064,1106),(1065,1108),(1066,1109),(1067,1110),(1068,1111),(1069,1112),(1070,1114),(1071,1116),(1073,1120),(1074,1121),(1075,1122),(1076,1123),(1078,1124),(1079,1126),(1081,1129),(1082,1130),(1083,1131),(1085,1132),(1087,1135),(1089,1136),(1090,1137),(1091,1138),(1092,1139),(1093,1140),(1094,1141),(1095,1143),(1096,1144),(1097,1145),(1098,1146),(1099,1147),(1100,1148),(1101,1149),(1102,1151),(1103,1152),(1104,1153),(1105,1154),(1106,1155),(1107,1156),(1108,1157),(1109,1158),(1111,1161),(1112,1162),(1113,1163),(1114,1164),(1117,1165),(1118,1166),(1119,1167),(1120,1168),(1123,1169),(1124,1170),(1126,1173),(1127,1174),(1128,1175),(1131,1178),(1133,1179),(1136,1182),(1138,1183),(1140,1184),(1141,1185),(1142,1186),(1144,1190),(1146,1191),(1147,1192),(1148,1193),(1149,1194),(1150,1196),(1151,1197),(1153,1200),(1155,1201),(1157,1202),(1158,1203),(1159,1204),(1160,1205),(1161,1206),(1163,1210),(1165,1211),(1166,1212),(1167,1213),(1168,1214),(1169,1215),(1170,1217),(1171,1218),(1172,1219),(1173,1220),(1174,1222),(1175,1223),(1176,1224),(1177,1225),(1178,1227),(1179,1228),(1180,1229),(1181,1230),(1183,1231),(1184,1233),(1185,1234),(1187,1236),(1188,1237),(1189,1238),(1190,1240),(1191,1242),(1193,1246),(1194,1247),(1196,1248),(1197,1249),(1199,1250),(1201,1251),(1203,1256),(1205,1257),(1206,1258),(1208,1259),(1209,1260),(1210,1261),(1211,1263),(1212,1264),(1213,1265),(1214,1266),(1215,1267),(1217,1268),(1218,1269),(1219,1270),(1220,1271),(1221,1273),(1222,1274),(1223,1276),(1224,1277),(1225,1278),(1226,1279),(1227,1280),(1228,1282),(1229,1283),(1230,1284),(1231,1285),(1232,1286),(1233,1287),(1234,1289),(1236,1291),(1237,1292),(1238,1294),(1239,1295),(1240,1296),(1241,1298),(1242,1299),(1244,1300),(1245,1301),(1246,1303),(1247,1304),(1248,1305),(1249,1306),(1250,1307),(1251,1308),(1252,1309),(1253,1310),(1254,1311),(1255,1312),(1256,1314),(1257,1315),(1258,1316),(1259,1317),(1260,1319),(1262,1320),(1263,1321),(1264,1322),(1265,1323),(1266,1324),(1267,1325),(1268,1327),(1269,1328),(1270,1329),(1271,1331),(1274,1333),(1275,1334),(1276,1335),(1277,1336),(1278,1339),(1279,1340),(1280,1341),(1281,1342),(1284,1343),(1285,1344),(1286,1346),(1287,1347),(1288,1348),(1289,1350),(1290,1351),(1291,1352),(1292,1354),(1293,1355),(1294,1357),(1295,1358),(1296,1359),(1297,1360),(1298,1361),(1299,1362),(1300,1363),(1301,1364),(1302,1365),(1303,1366),(1304,1367),(1305,1369),(1306,1370),(1307,1371),(1308,1373),(1309,1374),(1310,1375),(1311,1376),(1312,1377),(1313,1378),(1314,1379),(1315,1380),(1316,1382),(1317,1384),(1318,1385),(1319,1387),(1320,1388),(1321,1389),(1322,1391),(1323,1392),(1325,1395),(1327,1396),(1328,1397),(1330,1398),(1331,1399),(1332,1400),(1333,1402),(1334,1403),(1335,1404),(1336,1405),(1337,1406),(1339,1407),(1340,1409),(1343,1410),(1346,1411),(1351,1412),(1353,1415),(1355,1416),(1356,1417),(1357,1418),(1358,1419),(1359,1420),(1361,1421),(1362,1422),(1363,1423),(1364,1424),(1365,1425),(1366,1426),(1368,1427),(1369,1428),(1370,1429),(1373,1430),(1375,1432),(1376,1433),(1377,1434),(1378,1435),(1379,1437),(1380,1438),(1381,1439),(1382,1440),(1383,1441),(1385,1443),(1386,1446),(1388,1448),(1389,1451),(1390,1452),(1392,1455),(1394,1456),(1395,1457),(1396,1458),(1397,1459),(1398,1460),(1400,1461),(1401,1462),(1402,1463),(1403,1464),(1404,1465),(1405,1466),(1407,1467),(1408,1468),(1409,1469),(1411,1471),(1412,1473),(1414,1475),(1415,1478),(1416,1479),(1418,1482),(1420,1483),(1421,1484),(1422,1485),(1423,1486),(1424,1487),(1426,1488),(1427,1489),(1428,1490),(1429,1491),(1430,1492),(1431,1493),(1433,1494),(1436,1495),(1437,1496),(1438,1497),(1439,1498),(1440,1499),(1442,1500),(1445,1501),(1447,1503),(1448,1506),(1449,1507),(1451,1510),(1453,1511),(1454,1512),(1455,1513),(1456,1514),(1457,1515),(1459,1516),(1460,1517),(1461,1518),(1462,1519),(1465,1520),(1468,1521),(1471,1522),(1475,1523),(1476,1524),(1477,1525),(1478,1526),(1479,1527),(1481,1528),(1483,1529),(1486,1530),(1488,1532),(1490,1533),(1492,1534),(1495,1535),(1496,1537),(1497,1539),(1498,1540),(1500,1543),(1502,1544),(1503,1545),(1504,1546),(1505,1547),(1506,1548),(1508,1549),(1509,1550),(1510,1551),(1511,1552),(1512,1553),(1513,1554),(1514,1555),(1515,1556),(1516,1557),(1517,1558),(1518,1559),(1519,1560),(1521,1562),(1522,1565),(1523,1566),(1525,1569),(1527,1570),(1528,1571),(1529,1572),(1530,1573),(1531,1574),(1533,1575),(1534,1576),(1535,1577),(1536,1578),(1537,1579),(1538,1580),(1539,1581),(1541,1583),(1542,1586),(1543,1587),(1545,1590),(1547,1591),(1548,1592),(1549,1593),(1550,1594),(1551,1595),(1553,1596),(1554,1597),(1555,1598),(1556,1599),(1557,1600),(1559,1602),(1560,1605),(1561,1606),(1563,1609),(1565,1610),(1566,1611),(1567,1612),(1568,1613),(1569,1614),(1571,1615),(1572,1616),(1573,1617),(1574,1618),(1575,1619),(1576,1620),(1577,1621),(1579,1623),(1580,1626),(1581,1627),(1583,1630),(1585,1631),(1586,1632),(1587,1633),(1588,1634),(1589,1635),(1591,1636),(1592,1637),(1593,1638),(1594,1639),(1595,1640),(1596,1641),(1598,1642),(1599,1643),(1600,1644),(1601,1645),(1603,1647),(1604,1650),(1605,1651),(1607,1654),(1609,1655),(1610,1656),(1611,1657),(1612,1658),(1613,1659),(1615,1660),(1616,1661),(1617,1662),(1618,1663),(1619,1664),(1620,1665),(1622,1666),(1623,1667),(1624,1668),(1625,1669),(1627,1671),(1628,1674),(1629,1675),(1631,1678),(1633,1679),(1634,1680),(1635,1681),(1637,1682),(1638,1683),(1639,1684),(1640,1685),(1641,1686),(1643,1687),(1644,1688),(1645,1689),(1646,1690),(1648,1691),(1649,1692),(1650,1693),(1651,1694),(1652,1696),(1653,1697),(1655,1698),(1656,1699),(1657,1700),(1658,1701),(1659,1702),(1660,1704),(1661,1705),(1663,1708),(1665,1709),(1666,1710),(1667,1711),(1668,1713),(1670,1716),(1672,1717),(1673,1718),(1674,1719),(1675,1720),(1676,1721),(1677,1722),(1678,1723),(1679,1724),(1680,1725),(1681,1726),(1682,1727),(1683,1728),(1684,1729),(1685,1730),(1686,1731),(1687,1732),(1688,1733),(1689,1736),(1690,1738),(1691,1739),(1692,1740),(1693,1741),(1694,1742),(1695,1743),(1697,1744),(1698,1745),(1699,1747),(1700,1748),(1701,1749),(1702,1750),(1703,1751),(1706,1752),(1707,1753),(1708,1754),(1710,1755),(1711,1756),(1712,1758),(1713,1759),(1714,1760),(1715,1761),(1716,1762),(1717,1763),(1719,1764),(1720,1765),(1721,1768),(1722,1769),(1723,1770),(1725,1771),(1726,1772),(1727,1774),(1728,1776),(1729,1777),(1730,1778),(1731,1779),(1732,1780),(1734,1781),(1735,1782),(1736,1783),(1738,1785),(1739,1786),(1742,1788),(1743,1790),(1744,1791),(1746,1795),(1748,1796),(1749,1797),(1750,1798),(1751,1799),(1752,1800),(1753,1801),(1754,1802),(1755,1803),(1756,1804),(1757,1805),(1760,1807),(1761,1808),(1764,1810),(1765,1811),(1766,1812),(1767,1813),(1769,1814),(1770,1816),(1771,1817),(1772,1818),(1775,1819),(1777,1821),(1778,1822),(1779,1824),(1780,1826),(1781,1827),(1782,1828),(1785,1829),(1787,1830),(1788,1831),(1789,1832),(1792,1833),(1793,1834),(1794,1835),(1797,1836),(1798,1837),(1799,1838),(1800,1841),(1801,1843),(1804,1844),(1805,1845),(1806,1847),(1807,1848),(1808,1849),(1809,1850),(1810,1851),(1811,1853),(1815,1854),(1819,1855),(1820,1856),(1821,1857),(1822,1858),(1823,1859),(1824,1860),(1825,1861),(1826,1862),(1827,1863),(1828,1864),(1829,1868),(1833,1869),(1834,1870),(1835,1871),(1836,1872),(1838,1877),(1839,1878),(1840,1879),(1841,1880),(1843,1881),(1844,1883),(1846,1886),(1847,1887),(1848,1888),(1849,1889),(1852,1890),(1853,1891),(1855,1894),(1857,1895),(1859,1896),(1860,1897),(1862,1898),(1864,1899),(1866,1900),(1868,1901),(1870,1902),(1872,1903),(1874,1904),(1876,1905),(1878,1906),(1880,1907),(1882,1908),(1884,1909),(1885,1910),(1886,1911),(1887,1912),(1888,1914),(1889,1915),(1890,1916),(1891,1917),(1892,1918),(1893,1919),(1894,1920),(1895,1921),(1896,1922),(1897,1923),(1898,1924),(1899,1925),(1900,1927),(1901,1928),(1902,1929),(1903,1930),(1904,1931),(1905,1932),(1906,1933),(1907,1934),(1908,1935),(1909,1936),(1910,1937),(1911,1938),(1912,1940),(1913,1941),(1914,1942),(1915,1943),(1916,1944),(1917,1945),(1918,1946),(1919,1947),(1920,1948),(1921,1949),(1922,1950),(1923,1951),(1924,1953),(1925,1954),(1926,1955),(1927,1956),(1928,1957),(1929,1958),(1930,1959),(1932,1962),(1933,1963),(1934,1964),(1938,1965),(1939,1966),(1942,1967),(1943,1968),(1944,1969),(1945,1970),(1946,1971),(1949,1972),(1950,1973),(1951,1974),(1952,1975),(1953,1976),(1955,1979),(1957,1980),(1958,1981),(1960,1982),(1961,1983),(1962,1984),(1963,1985),(1964,1986),(1965,1987),(1966,1988),(1967,1989),(1968,1990),(1969,1991),(1970,1992),(1971,1993),(1972,1994),(1973,1995),(1974,1996),(1975,1997),(1976,1998),(1977,1999),(1978,2000),(1979,2001),(1981,2005),(1983,2006),(1984,2007),(1985,2008),(1986,2009),(1987,2010),(1988,2011),(1989,2012),(1990,2013),(1991,2014),(1992,2015),(1993,2016),(1994,2017),(1995,2019),(1996,2020),(1997,2021),(1998,2022),(1999,2023),(2000,2024),(2001,2025),(2002,2026),(2003,2027),(2004,2028),(2005,2029),(2006,2031),(2007,2032),(2008,2033),(2009,2034),(2010,2035),(2011,2036),(2013,2037),(2014,2038),(2015,2039),(2016,2040),(2017,2041),(2018,2043),(2019,2044),(2020,2045),(2021,2046),(2022,2047),(2023,2048),(2024,2049),(2025,2050),(2026,2051),(2027,2052),(2030,2054),(2031,2057),(2032,2058),(2033,2059),(2034,2060),(2035,2061),(2036,2063),(2037,2064),(2039,2065),(2040,2066),(2041,2067),(2042,2068),(2043,2069),(2044,2070),(2045,2071),(2047,2073),(2048,2074),(2049,2075),(2050,2076),(2051,2077),(2052,2078),(2053,2079),(2055,2081),(2056,2082),(2057,2083),(2058,2084),(2059,2085),(2060,2086),(2061,2087),(2062,2088),(2065,2090),(2066,2091),(2069,2093),(2070,2094),(2071,2095),(2072,2096),(2074,2097),(2075,2099),(2079,2100),(2081,2101),(2082,2103),(2083,2104),(2084,2105),(2086,2106),(2087,2107),(2088,2108),(2089,2109),(2090,2110),(2091,2111),(2092,2112),(2093,2115),(2094,2117),(2095,2118),(2096,2120),(2098,2121),(2099,2122),(2100,2123),(2102,2127),(2103,2128),(2104,2129),(2105,2130),(2106,2131),(2107,2133),(2108,2134),(2109,2135),(2110,2136),(2111,2137),(2112,2138),(2113,2139),(2114,2140),(2115,2141),(2116,2142),(2117,2143),(2118,2145),(2119,2146),(2120,2147),(2122,2148),(2123,2151),(2124,2152),(2125,2153),(2126,2154),(2128,2155),(2129,2157),(2130,2158),(2131,2159),(2132,2160),(2133,2161),(2134,2163),(2135,2165),(2136,2166),(2137,2167),(2138,2168),(2139,2169),(2140,2171),(2141,2174),(2142,2175),(2143,2176),(2144,2177),(2145,2178),(2146,2179),(2148,2180),(2149,2182),(2150,2183),(2151,2184),(2152,2185),(2155,2186),(2156,2187),(2158,2188),(2159,2189),(2160,2191),(2161,2192),(2162,2194),(2163,2195),(2164,2196),(2165,2197),(2166,2198),(2168,2199),(2170,2200),(2171,2201),(2173,2202),(2174,2203),(2175,2204),(2176,2206),(2177,2207),(2178,2208),(2179,2209),(2180,2210),(2181,2211),(2182,2212),(2183,2213),(2184,2215),(2185,2216),(2186,2217),(2187,2218),(2188,2219),(2189,2220),(2191,2221),(2192,2222),(2193,2223),(2194,2225),(2195,2226),(2196,2228),(2197,2229),(2201,2230),(2204,2231),(2206,2232),(2208,2233),(2212,2234),(2214,2235),(2215,2236),(2216,2237),(2217,2238),(2221,2239),(2224,2240),(2226,2241),(2228,2242),(2229,2243),(2230,2244),(2231,2245),(2232,2246),(2233,2247),(2234,2248),(2235,2249),(2236,2251),(2237,2252),(2239,2253),(2240,2254),(2241,2255),(2242,2256),(2243,2257),(2244,2259),(2245,2263),(2247,2266),(2248,2267),(2250,2268),(2252,2269),(2254,2270),(2256,2271),(2258,2274),(2259,2275),(2261,2276),(2263,2277),(2265,2278),(2267,2279),(2269,2282),(2271,2283),(2272,2284),(2277,2285),(2278,2287),(2279,2288),(2280,2289),(2281,2290),(2282,2291),(2283,2292),(2284,2293),(2285,2294),(2286,2296),(2287,2297),(2290,2298),(2291,2299),(2292,2300),(2293,2301),(2295,2303),(2296,2304),(2297,2305),(2298,2306),(2300,2310),(2302,2311),(2303,2312),(2304,2313),(2305,2314),(2306,2315),(2307,2316),(2309,2319),(2311,2320),(2312,2321),(2315,2322),(2321,2325),(2322,2326),(2324,2327),(2326,2330),(2327,2331),(2329,2332),(2331,2335),(2332,2336),(2334,2337),(2336,2340),(2337,2341),(2338,2342),(2339,2343),(2341,2345),(2343,2349),(2344,2350),(2346,2353),(2348,2354),(2349,2355),(2350,2356),(2351,2357),(2352,2358),(2354,2360),(2355,2362),(2356,2364),(2357,2365),(2358,2366),(2359,2367),(2360,2368),(2361,2369),(2362,2370),(2363,2371),(2364,2372),(2365,2373),(2366,2374),(2367,2376),(2369,2378),(2370,2380),(2371,2382),(2372,2383),(2373,2384),(2374,2385),(2375,2386),(2377,2387),(2379,2388),(2380,2390),(2381,2391),(2382,2392),(2383,2393),(2384,2394),(2385,2395),(2386,2396),(2387,2397),(2388,2398),(2389,2400),(2390,2401),(2391,2403),(2392,2404),(2393,2405),(2394,2407),(2395,2408),(2396,2409),(2397,2411),(2398,2412),(2400,2413),(2401,2415),(2402,2416),(2403,2417),(2404,2418),(2406,2419),(2407,2421),(2409,2422),(2410,2424),(2411,2427),(2412,2430),(2413,2431),(2414,2432),(2415,2433),(2416,2434),(2417,2435),(2418,2436),(2419,2437),(2420,2438),(2422,2439),(2424,2441),(2425,2442),(2426,2443),(2427,2444),(2428,2446),(2429,2447),(2430,2448),(2431,2449),(2432,2450),(2433,2451),(2434,2454),(2435,2455),(2436,2456),(2437,2457),(2438,2458),(2439,2459),(2440,2461),(2441,2462),(2442,2463),(2443,2466),(2444,2467),(2445,2468),(2446,2469),(2447,2470),(2450,2471),(2452,2473),(2453,2474),(2454,2475),(2455,2476),(2456,2477),(2457,2479),(2458,2480),(2459,2481),(2460,2482),(2461,2483),(2462,2484),(2463,2485),(2464,2486),(2467,2487),(2468,2488),(2469,2490),(2470,2491),(2471,2492),(2472,2493),(2473,2494),(2474,2495),(2475,2496),(2478,2497),(2479,2498),(2481,2501),(2482,2502),(2483,2503),(2485,2504),(2486,2505),(2489,2506),(2490,2507),(2491,2510),(2492,2511),(2493,2512),(2494,2513),(2495,2514),(2496,2515),(2497,2516),(2500,2517),(2503,2518),(2504,2519),(2507,2520),(2508,2522),(2509,2523),(2510,2524),(2511,2525),(2512,2527),(2513,2528),(2514,2529),(2515,2530),(2516,2531),(2517,2532),(2519,2534),(2520,2535),(2523,2536),(2527,2537),(2530,2538),(2532,2540),(2534,2542),(2535,2544),(2536,2545),(2537,2549),(2538,2550),(2539,2551),(2540,2552),(2541,2553),(2542,2554),(2544,2556),(2545,2557),(2546,2559),(2548,2560),(2550,2561),(2551,2562),(2552,2563),(2553,2564),(2554,2565),(2555,2569),(2556,2570),(2557,2571),(2558,2572),(2559,2573),(2560,2574),(2561,2575),(2562,2576),(2563,2577),(2564,2578),(2566,2579),(2567,2581),(2568,2582),(2569,2583),(2571,2584),(2572,2586),(2573,2587),(2575,2589),(2576,2590),(2578,2591),(2579,2593),(2580,2595),(2582,2596),(2583,2597),(2584,2598),(2585,2599),(2587,2600),(2589,2601),(2590,2603),(2591,2604),(2592,2605),(2593,2606),(2594,2607),(2595,2608),(2596,2609),(2597,2610),(2598,2612),(2599,2613),(2601,2614),(2602,2616),(2603,2617),(2604,2618),(2605,2619),(2607,2620),(2608,2622),(2610,2623),(2611,2625),(2612,2627),(2613,2628),(2614,2629),(2615,2631),(2616,2632),(2617,2633),(2618,2634),(2619,2635),(2620,2636),(2621,2637),(2623,2638),(2624,2639),(2625,2640),(2626,2642),(2627,2643),(2628,2644),(2629,2645),(2630,2646),(2631,2647),(2632,2648),(2633,2649),(2634,2650),(2635,2651),(2636,2652),(2638,2653),(2641,2655),(2642,2657),(2643,2659),(2644,2660),(2645,2661),(2646,2662),(2647,2663),(2648,2664),(2649,2665),(2650,2666),(2651,2667),(2652,2668),(2653,2669),(2654,2670),(2655,2671),(2657,2672),(2658,2673),(2659,2675),(2660,2677),(2661,2679),(2662,2680),(2663,2684),(2664,2685),(2665,2686),(2666,2687),(2667,2688),(2668,2689),(2670,2690),(2673,2691),(2674,2692),(2675,2693),(2676,2695),(2677,2696),(2678,2697),(2679,2698),(2680,2699),(2681,2700),(2682,2701),(2683,2702),(2684,2703),(2685,2704),(2688,2705),(2691,2707),(2693,2708),(2694,2709),(2695,2710),(2696,2713),(2699,2714),(2700,2715),(2701,2716),(2702,2719),(2703,2720),(2704,2721),(2705,2722),(2706,2723),(2707,2724),(2708,2725),(2709,2726),(2710,2728),(2711,2729),(2712,2730),(2713,2731),(2714,2732),(2715,2733),(2716,2734),(2717,2735),(2718,2736),(2719,2737),(2720,2738),(2721,2741),(2722,2742),(2723,2743),(2724,2747),(2725,2748),(2727,2749),(2731,2750),(2735,2751),(2739,2752),(2743,2753),(2747,2754),(2751,2755),(2752,2756),(2754,2757),(2758,2758),(2762,2759),(2766,2760),(2770,2761),(2774,2762),(2778,2763),(2782,2764),(2786,2765),(2790,2766),(2794,2767),(2798,2768),(2802,2769),(2806,2770),(2810,2772),(2811,2773),(2812,2774),(2814,2778),(2815,2779),(2816,2780),(2817,2781),(2818,2782),(2819,2783),(2820,2784),(2821,2785),(2822,2786),(2823,2788),(2825,2794),(2826,2795),(2827,2796),(2828,2797),(2830,2798),(2831,2800),(2833,2803),(2835,2804),(2836,2805),(2837,2806),(2838,2807),(2839,2808),(2840,2809),(2841,2810),(2842,2812),(2843,2813),(2844,2814),(2845,2815),(2846,2816),(2847,2817),(2849,2820),(2851,2821),(2852,2822),(2853,2823),(2854,2824),(2855,2825),(2856,2827),(2857,2828),(2858,2829),(2859,2830),(2860,2831),(2862,2834),(2863,2835),(2865,2836),(2867,2839),(2868,2840),(2869,2841),(2870,2842),(2871,2843),(2872,2844),(2873,2846),(2875,2849),(2876,2850),(2878,2851),(2880,2852),(2882,2855),(2883,2856),(2884,2857),(2886,2859),(2887,2860),(2888,2861),(2890,2865),(2891,2866),(2892,2867),(2897,2868),(2899,2870),(2904,2871),(2905,2872),(2906,2873),(2908,2877),(2910,2878),(2911,2879),(2912,2880),(2913,2882),(2915,2885),(2916,2886),(2918,2887),(2920,2888),(2922,2889),(2924,2890),(2926,2893),(2927,2894),(2929,2895),(2931,2896),(2933,2899),(2934,2900),(2936,2903),(2937,2904),(2939,2907),(2940,2908),(2942,2909),(2944,2910),(2946,2913),(2947,2914),(2949,2915),(2951,2916),(2953,2917),(2955,2918),(2957,2919),(2959,2920),(2961,2923),(2962,2924),(2964,2925),(2966,2926),(2967,2927),(2969,2928),(2971,2929),(2973,2930),(2975,2931),(2977,2934),(2978,2935),(2980,2938),(2981,2939),(2983,2942),(2984,2943),(2986,2946),(2987,2947),(2989,2950),(2990,2951),(2992,2954),(2993,2955),(2994,2956),(2995,2957),(2996,2958),(2997,2960),(2999,2963),(3000,2964),(3002,2965),(3003,2966),(3005,2967),(3007,2968),(3009,2969),(3011,2970),(3013,2971),(3015,2972),(3017,2973),(3018,2974),(3019,2975),(3020,2976),(3022,2977),(3024,2978),(3026,2979),(3027,2981),(3029,2984),(3030,2985),(3031,2986),(3032,2987),(3033,2989),(3034,2990),(3035,2991),(3037,2994),(3038,2995),(3039,2996),(3040,2997),(3041,2999),(3046,3000),(3047,3001),(3048,3002),(3050,3005),(3051,3006),(3052,3007),(3056,3008),(3057,3009),(3059,3012),(3060,3013),(3061,3014),(3065,3015),(3066,3016),(3068,3017),(3069,3018),(3071,3021),(3073,3022),(3074,3023),(3075,3024),(3077,3025),(3078,3027),(3079,3028),(3080,3029),(3081,3031),(3082,3032),(3083,3033),(3085,3036),(3087,3037),(3088,3038),(3089,3039),(3092,3040),(3093,3041),(3094,3042),(3096,3043),(3098,3046),(3099,3047),(3100,3048),(3101,3049),(3102,3051),(3103,3052),(3104,3053),(3108,3055),(3113,3059),(3114,3060),(3116,3063),(3117,3064),(3119,3068),(3120,3069),(3122,3070),(3124,3071),(3126,3075),(3127,3076),(3129,3077),(3131,3078),(3132,3079),(3133,3080),(3135,3081),(3136,3082),(3137,3083),(3138,3084),(3139,3085),(3140,3086),(3141,3087),(3143,3088),(3145,3089),(3146,3091),(3147,3092),(3148,3093),(3149,3094),(3150,3095),(3151,3096),(3152,3097),(3154,3098),(3156,3100),(3158,3103),(3159,3104),(3161,3105),(3163,3106),(3164,3107),(3165,3108),(3166,3109),(3167,3110),(3168,3111),(3170,3112),(3171,3114),(3173,3115),(3175,3116),(3177,3120),(3178,3121),(3180,3124),(3181,3125),(3183,3126),(3185,3129),(3186,3130),(3188,3131),(3189,3132),(3191,3133),(3193,3136),(3194,3137),(3195,3138),(3196,3139),(3198,3140),(3200,3141),(3201,3143),(3203,3144),(3205,3147),(3206,3148),(3208,3149),(3209,3150),(3210,3151),(3212,3152),(3214,3153),(3215,3155),(3217,3156),(3218,3157),(3220,3160),(3221,3161),(3223,3162),(3225,3163),(3227,3166),(3228,3167),(3230,3168),(3232,3169),(3234,3172),(3235,3173),(3237,3174),(3239,3175),(3241,3178),(3242,3179),(3244,3180),(3246,3183),(3247,3184),(3248,3185),(3250,3186),(3252,3187),(3254,3190),(3256,3191),(3257,3192),(3258,3193),(3259,3194),(3261,3196),(3262,3197),(3263,3198),(3265,3202),(3266,3203),(3267,3204),(3268,3205),(3269,3206),(3270,3207),(3271,3208),(3272,3209),(3273,3211),(3275,3215),(3276,3216),(3277,3217),(3278,3218),(3279,3219),(3280,3220),(3281,3221),(3282,3222),(3283,3224),(3285,3228),(3286,3229),(3291,3230),(3294,3231),(3296,3232),(3297,3233),(3298,3234),(3300,3236),(3301,3237),(3302,3238),(3304,3242),(3305,3243),(3308,3244),(3311,3245),(3312,3246),(3313,3247),(3314,3248),(3316,3250),(3317,3251),(3318,3252),(3320,3256),(3321,3257),(3326,3258),(3329,3259),(3331,3260),(3332,3261),(3333,3262),(3335,3264),(3336,3265),(3337,3266),(3339,3270),(3340,3271),(3343,3272),(3346,3273),(3347,3274),(3348,3275),(3349,3276),(3351,3278),(3352,3279),(3353,3280),(3355,3285),(3357,3286),(3358,3287),(3359,3288),(3360,3289),(3364,3290),(3365,3291),(3366,3292),(3372,3293),(3374,3295),(3375,3296),(3376,3297),(3377,3298),(3379,3301),(3380,3302),(3384,3303),(3385,3304),(3386,3305),(3389,3306),(3390,3307),(3391,3308),(3396,3309),(3400,3310),(3402,3312),(3403,3313),(3404,3314),(3405,3315),(3406,3316),(3407,3317),(3408,3318),(3409,3319),(3410,3320),(3412,3325),(3413,3326),(3414,3327),(3415,3328),(3416,3329),(3419,3330),(3420,3331),(3426,3333),(3431,3334),(3432,3335),(3435,3338),(3436,3339),(3439,3340),(3440,3341),(3443,3342),(3444,3343),(3452,3345),(3453,3346),(3458,3347),(3459,3348),(3461,3349),(3463,3350),(3466,3356),(3468,3357),(3469,3358),(3470,3359),(3471,3361),(3472,3362),(3473,3363),(3474,3364),(3476,3367),(3478,3368),(3480,3369),(3481,3370),(3482,3371),(3483,3372),(3485,3373),(3487,3374),(3489,3378),(3491,3379),(3492,3380),(3493,3381),(3494,3383),(3495,3384),(3498,3385),(3501,3386),(3502,3387),(3504,3388),(3505,3389),(3508,3390),(3509,3391),(3511,3392),(3514,3393),(3515,3394),(3516,3396),(3517,3397),(3519,3398),(3522,3399),(3523,3400),(3524,3402),(3525,3403),(3526,3404),(3529,3405),(3530,3406),(3532,3407),(3535,3408),(3536,3409),(3537,3411),(3538,3412),(3543,3413),(3546,3414),(3547,3415),(3548,3416),(3553,3418),(3554,3420),(3555,3421),(3556,3422),(3557,3424),(3558,3425),(3560,3426),(3561,3427),(3562,3428),(3563,3429),(3564,3430),(3565,3432),(3566,3433),(3567,3434),(3568,3435),(3573,3436),(3574,3438),(3575,3439),(3576,3440),(3577,3441),(3578,3442),(3579,3444),(3580,3445),(3582,3448),(3583,3449),(3584,3450),(3587,3451),(3588,3452),(3589,3454),(3590,3455),(3591,3456),(3592,3457),(3593,3459),(3594,3460),(3596,3461),(3597,3462),(3598,3463),(3599,3465),(3600,3466),(3601,3467),(3606,3468),(3607,3470),(3608,3471),(3610,3473),(3612,3478),(3614,3479),(3615,3480),(3616,3481),(3617,3482),(3618,3483),(3619,3484),(3620,3485),(3621,3486),(3622,3488),(3623,3489),(3624,3490),(3625,3491),(3628,3492),(3629,3493),(3634,3494),(3639,3495),(3642,3496),(3644,3497),(3646,3498),(3647,3499),(3650,3500),(3653,3501),(3655,3502),(3660,3503),(3661,3504),(3662,3506),(3663,3507),(3665,3508),(3666,3509),(3667,3510),(3668,3511),(3672,3512),(3674,3513),(3675,3514),(3680,3515),(3685,3516),(3688,3517),(3690,3518),(3691,3519),(3692,3520),(3693,3521),(3696,3522),(3698,3523),(3701,3524),(3706,3525),(3707,3526),(3708,3528),(3709,3529),(3710,3530),(3711,3531),(3712,3532),(3715,3533),(3716,3534),(3718,3535),(3723,3536),(3728,3537),(3731,3538),(3736,3539),(3740,3540),(3741,3541),(3744,3542),(3745,3543),(3747,3544),(3752,3545),(3757,3546),(3760,3547),(3765,3548),(3769,3549),(3770,3550),(3773,3551),(3774,3552),(3776,3553),(3781,3554),(3786,3555),(3789,3556),(3794,3557),(3797,3558),(3802,3560),(3805,3561),(3806,3562),(3811,3563),(3816,3564),(3819,3565),(3824,3566),(3825,3568),(3826,3569),(3827,3570),(3829,3571),(3830,3572),(3831,3573),(3832,3574),(3833,3575),(3834,3576),(3836,3577),(3837,3578),(3838,3579),(3840,3584),(3842,3585),(3843,3586),(3844,3587),(3845,3588),(3846,3589),(3847,3590),(3848,3591),(3849,3592),(3850,3593),(3851,3594),(3852,3595),(3853,3596),(3854,3598),(3855,3599),(3856,3600),(3857,3601),(3858,3602),(3861,3603),(3862,3605),(3863,3606),(3869,3607),(3870,3609),(3871,3610),(3872,3611),(3873,3612),(3874,3613),(3877,3614),(3878,3615),(3879,3616),(3880,3617),(3881,3618),(3882,3619),(3888,3621),(3897,3622),(3899,3623),(3900,3624),(3903,3625),(3906,3626),(3908,3627),(3913,3628),(3914,3629),(3915,3632),(3916,3633),(3918,3634),(3919,3635),(3920,3636),(3921,3637),(3922,3639),(3923,3640),(3925,3641),(3927,3642),(3928,3643),(3929,3644),(3930,3645),(3942,3646),(3954,3647),(3966,3648),(3967,3649),(3968,3650),(3976,3652),(3984,3655),(3985,3656),(3986,3657),(3987,3658),(3988,3659),(3994,3661),(4003,3662),(4005,3663),(4006,3664),(4009,3665),(4011,3666),(4014,3667),(4019,3668),(4020,3669),(4021,3672),(4022,3673),(4023,3674),(4024,3675),(4025,3676),(4029,3677),(4030,3678),(4033,3679),(4037,3680),(4040,3682),(4044,3684),(4045,3685),(4046,3686),(4050,3687),(4051,3688),(4054,3689),(4058,3690),(4061,3692),(4065,3694),(4066,3695),(4067,3696),(4071,3697),(4072,3698),(4075,3699),(4079,3700),(4082,3702),(4086,3704),(4087,3705),(4093,3706),(4099,3707),(4105,3708),(4106,3709),(4107,3710),(4113,3711),(4114,3712),(4115,3713),(4116,3714),(4125,3715),(4126,3716),(4127,3717),(4131,3718),(4132,3719),(4136,3720),(4140,3721),(4143,3723),(4147,3725),(4148,3726),(4149,3727),(4158,3728),(4159,3729),(4160,3730),(4164,3731),(4165,3732),(4169,3733),(4173,3734),(4176,3736),(4180,3738),(4181,3739),(4185,3740),(4186,3741),(4191,3743),(4195,3745),(4196,3747),(4197,3748),(4198,3749),(4200,3750),(4201,3751),(4203,3754),(4204,3755),(4205,3756),(4206,3757),(4207,3758),(4208,3761),(4209,3762),(4210,3763),(4216,3765),(4225,3766),(4226,3767),(4227,3769),(4228,3770),(4229,3771),(4231,3772),(4232,3773),(4233,3774),(4234,3775),(4235,3776),(4236,3777),(4238,3778),(4239,3779),(4240,3780),(4242,3783),(4244,3784),(4245,3785),(4246,3786),(4247,3787),(4248,3788),(4249,3789),(4250,3790),(4251,3791),(4252,3792),(4253,3793),(4254,3794),(4255,3795),(4256,3796),(4257,3797),(4258,3798),(4259,3799),(4260,3800),(4261,3801),(4262,3802),(4263,3803),(4264,3804),(4265,3806),(4268,3807),(4270,3808),(4272,3809),(4274,3810),(4277,3811),(4280,3812),(4283,3813),(4288,3814),(4292,3815),(4295,3816),(4296,3817),(4297,3818),(4298,3819),(4299,3820),(4300,3821),(4301,3822),(4302,3823),(4303,3825),(4304,3827),(4306,3828),(4307,3829),(4308,3830),(4309,3831),(4310,3833),(4311,3834),(4312,3835),(4313,3836),(4314,3837),(4315,3838),(4316,3839),(4317,3840),(4318,3841),(4319,3842),(4320,3843),(4321,3844),(4322,3845),(4323,3846),(4324,3847),(4325,3848),(4326,3850),(4327,3852),(4329,3853),(4331,3854),(4333,3855),(4335,3856),(4337,3857),(4339,3860),(4340,3861),(4345,3864),(4346,3865),(4351,3866),(4356,3867),(4357,3868),(4358,3869),(4362,3870),(4366,3871),(4372,3872),(4376,3875),(4377,3876),(4380,3877),(4383,3878),(4384,3879),(4385,3880),(4387,3881),(4389,3882),(4392,3883),(4394,3887),(4395,3888),(4396,3889),(4397,3890),(4399,3891),(4400,3893),(4402,3896),(4403,3897),(4404,3898),(4405,3899),(4407,3900),(4408,3902),(4410,3905),(4411,3906),(4412,3907),(4413,3908),(4415,3909),(4416,3911),(4418,3914),(4420,3915),(4422,3916),(4423,3917),(4424,3918),(4425,3920),(4427,3923),(4431,3924),(4432,3925),(4433,3926),(4434,3927),(4435,3928),(4436,3929),(4437,3930),(4438,3931),(4441,3932),(4444,3933),(4445,3934),(4446,3935),(4447,3936),(4448,3937),(4449,3938),(4450,3940),(4451,3941),(4455,3944),(4459,3945),(4460,3946),(4461,3947),(4462,3948),(4463,3949),(4464,3950),(4465,3951),(4466,3952),(4469,3953),(4472,3954),(4473,3955),(4474,3956),(4475,3957),(4476,3958),(4477,3959),(4478,3961),(4479,3962),(4483,3965),(4485,3966),(4486,3967),(4487,3968),(4488,3970),(4490,3973),(4491,3974),(4492,3975),(4496,3978),(4499,3979),(4502,3980),(4505,3981),(4507,3982),(4510,3983),(4516,3986),(4517,3987),(4518,3988),(4522,3991),(4523,3992),(4524,3993),(4528,3996),(4529,3997),(4532,3998),(4535,3999),(4536,4000),(4537,4001),(4539,4002),(4541,4003),(4544,4004),(4546,4007),(4548,4008),(4549,4009),(4550,4010),(4551,4011),(4553,4012),(4555,4013),(4557,4014),(4559,4015),(4561,4017),(4562,4018),(4563,4019),(4564,4020),(4565,4021),(4566,4022),(4567,4023),(4568,4024),(4569,4025),(4570,4026),(4571,4027),(4572,4028),(4573,4029),(4574,4030),(4575,4031),(4576,4033),(4577,4034),(4578,4035),(4579,4036),(4580,4037),(4581,4038),(4582,4039),(4583,4040),(4584,4041),(4585,4042),(4586,4043),(4587,4044),(4588,4045),(4590,4047),(4591,4048),(4592,4049),(4593,4051),(4594,4052),(4597,4055),(4598,4056),(4600,4059),(4601,4060),(4602,4061),(4603,4062),(4605,4063),(4606,4065),(4608,4068),(4609,4069),(4610,4070),(4611,4071),(4613,4072),(4614,4074),(4616,4077),(4618,4078),(4619,4079),(4620,4080),(4621,4081),(4622,4082),(4623,4083),(4624,4084),(4626,4085),(4627,4087),(4628,4088),(4629,4089),(4631,4090),(4633,4091),(4634,4093),(4635,4094),(4636,4095),(4637,4096),(4638,4097),(4641,4098),(4642,4100),(4644,4101),(4645,4102),(4646,4104),(4647,4105),(4648,4106),(4649,4107),(4650,4108),(4651,4109),(4653,4110),(4654,4111),(4655,4112),(4656,4113),(4657,4114),(4658,4115),(4659,4116),(4660,4117),(4661,4118),(4662,4119),(4663,4121),(4664,4122),(4665,4123),(4667,4124),(4668,4125),(4669,4126),(4670,4127),(4671,4128),(4672,4129),(4673,4130),(4674,4132),(4676,4135),(4677,4137),(4678,4138),(4679,4139),(4680,4142),(4684,4143),(4685,4144),(4686,4145),(4687,4147),(4689,4148),(4691,4152),(4692,4153),(4693,4154),(4694,4155),(4696,4157),(4697,4158),(4699,4159),(4701,4162),(4702,4163),(4703,4164),(4704,4165),(4705,4166),(4707,4168),(4708,4169),(4710,4170),(4711,4171),(4713,4172),(4715,4175),(4716,4176),(4717,4177),(4719,4178),(4720,4179),(4722,4180),(4724,4183),(4726,4184),(4727,4185),(4728,4186),(4729,4187),(4730,4188),(4731,4189),(4732,4190),(4733,4191),(4734,4192),(4735,4193),(4736,4194),(4737,4195),(4738,4197),(4739,4198),(4740,4199),(4741,4200),(4742,4201),(4743,4202),(4744,4204),(4745,4205),(4746,4206),(4747,4207),(4748,4208),(4749,4209),(4750,4210),(4752,4213),(4753,4214),(4754,4215),(4755,4216),(4756,4218),(4757,4219),(4759,4220),(4760,4221),(4761,4222),(4763,4224),(4764,4226),(4766,4229),(4768,4230),(4769,4231),(4770,4232),(4771,4233),(4772,4234),(4775,4235),(4776,4236),(4777,4237),(4778,4238),(4779,4239),(4780,4240),(4781,4241),(4782,4242),(4783,4243),(4784,4244),(4785,4245),(4786,4246),(4787,4247),(4788,4248),(4789,4249),(4790,4250),(4791,4251),(4792,4252),(4793,4253),(4794,4255),(4795,4256),(4796,4257),(4797,4258),(4798,4259),(4799,4261),(4800,4262),(4802,4263),(4803,4264),(4804,4265),(4805,4267),(4806,4268),(4808,4269),(4809,4270),(4810,4271),(4811,4273),(4812,4274),(4814,4275),(4815,4276),(4816,4277),(4817,4279),(4818,4280),(4819,4281),(4820,4282),(4821,4284),(4822,4285),(4823,4286),(4824,4288),(4825,4289),(4826,4290),(4827,4292),(4828,4293),(4830,4294),(4833,4295),(4834,4296),(4835,4297),(4836,4298),(4838,4299),(4839,4300),(4841,4301),(4843,4302),(4844,4305),(4845,4307),(4846,4308),(4847,4309),(4848,4310),(4849,4311),(4850,4312),(4851,4313),(4852,4314),(4853,4315),(4854,4317),(4855,4318),(4856,4321),(4857,4322),(4858,4323),(4859,4325),(4860,4326),(4861,4327),(4862,4329),(4863,4330),(4864,4331),(4865,4332),(4866,4333),(4867,4334),(4868,4335),(4869,4336),(4870,4338),(4871,4339),(4872,4340),(4873,4341),(4874,4342),(4875,4344),(4877,4347),(4878,4348),(4879,4349),(4880,4350),(4881,4351),(4882,4352),(4885,4353),(4886,4355),(4887,4356),(4888,4357),(4889,4358),(4890,4359),(4892,4361),(4894,4365),(4895,4366),(4896,4367),(4897,4369),(4898,4370),(4899,4372),(4901,4375),(4902,4376),(4903,4377),(4904,4378),(4906,4379),(4907,4381),(4909,4385),(4910,4386),(4911,4387),(4914,4388),(4916,4389),(4917,4390),(4918,4391),(4920,4392),(4922,4394),(4924,4395),(4926,4399),(4927,4400),(4929,4401),(4930,4402),(4931,4403),(4932,4406),(4934,4409),(4935,4410),(4936,4411),(4937,4412),(4939,4413),(4940,4415),(4942,4421),(4944,4422),(4945,4423),(4946,4424),(4947,4425),(4948,4426),(4949,4427),(4950,4428),(4951,4429),(4952,4430),(4953,4431),(4954,4432),(4955,4433),(4956,4434),(4957,4435),(4958,4436),(4959,4438),(4960,4439),(4961,4440),(4962,4441),(4963,4442),(4964,4443),(4965,4444),(4966,4445),(4967,4446),(4968,4447),(4969,4448),(4970,4449),(4971,4450),(4972,4451),(4973,4452),(4974,4453),(4975,4454),(4976,4456),(4977,4457),(4978,4458),(4979,4459),(4980,4460),(4981,4462),(4982,4463),(4983,4464),(4984,4465),(4985,4466),(4986,4468),(4987,4469),(4988,4470),(4989,4471),(4990,4472),(4991,4473),(4992,4474),(4993,4475),(4994,4476),(4995,4477),(4997,4478),(4999,4480),(5000,4481),(5002,4483),(5003,4484),(5004,4485),(5005,4486),(5007,4487),(5008,4488),(5010,4489),(5012,4490),(5013,4493),(5014,4495),(5015,4496),(5016,4497),(5017,4498),(5018,4499),(5019,4500),(5021,4501),(5022,4503),(5023,4504),(5024,4505),(5025,4506),(5030,4508),(5031,4511),(5032,4512),(5033,4513),(5034,4514),(5036,4515),(5037,4516),(5038,4517),(5039,4518),(5040,4519),(5041,4520),(5042,4521),(5043,4522),(5044,4523),(5045,4524),(5046,4525),(5047,4526),(5048,4527),(5049,4529),(5050,4530),(5051,4531),(5053,4532),(5055,4533),(5061,4534),(5062,4535),(5065,4537),(5068,4540),(5070,4542),(5072,4543),(5073,4544),(5075,4545),(5077,4546),(5079,4547),(5082,4548),(5085,4549),(5087,4553),(5088,4554),(5089,4555),(5090,4556),(5091,4557),(5092,4558),(5093,4559),(5094,4560),(5095,4561),(5096,4562),(5097,4563),(5098,4564),(5099,4565),(5100,4566),(5101,4568),(5102,4569),(5103,4570),(5105,4571),(5107,4572),(5113,4573),(5114,4574),(5116,4576),(5117,4578),(5118,4579),(5121,4580),(5122,4581),(5123,4582),(5124,4583),(5125,4585),(5126,4586),(5127,4587),(5128,4588),(5129,4590),(5130,4591),(5131,4592),(5132,4593),(5133,4594),(5134,4595),(5135,4596),(5136,4597),(5137,4598),(5138,4599),(5142,4600),(5143,4601),(5144,4602),(5146,4604),(5148,4605),(5150,4609),(5151,4610),(5152,4611),(5153,4613),(5154,4614),(5155,4617),(5156,4618),(5157,4619),(5158,4620),(5159,4621),(5160,4622),(5161,4624),(5162,4626),(5163,4627),(5164,4628),(5165,4629),(5166,4631),(5167,4633),(5168,4635),(5169,4636),(5172,4637),(5176,4638),(5183,4641),(5184,4642),(5185,4643),(5186,4644),(5187,4645),(5189,4646),(5190,4648),(5192,4651),(5194,4652),(5195,4653),(5196,4654),(5197,4655),(5198,4656),(5199,4657),(5200,4658),(5201,4659),(5202,4660),(5203,4661),(5204,4662),(5205,4663),(5206,4664),(5208,4666),(5209,4667),(5210,4668),(5211,4669),(5212,4671),(5213,4672),(5214,4674),(5215,4676),(5216,4677),(5217,4678),(5218,4679),(5219,4680),(5220,4681),(5221,4682),(5222,4683),(5223,4684),(5224,4685),(5225,4686),(5226,4687),(5227,4688),(5228,4689),(5229,4690),(5230,4691),(5231,4692),(5232,4693),(5233,4694),(5234,4695),(5235,4696),(5236,4697),(5237,4698),(5238,4699),(5239,4700),(5240,4701),(5241,4702),(5242,4703),(5243,4704),(5244,4705),(5249,4708),(5250,4709),(5253,4710),(5254,4711),(5255,4712),(5256,4713),(5257,4714),(5258,4715),(5259,4716),(5260,4717),(5261,4718),(5262,4719),(5263,4720),(5264,4721),(5265,4722),(5266,4723),(5267,4724),(5268,4725),(5269,4726),(5270,4727),(5271,4728),(5272,4729),(5273,4730),(5275,4733),(5276,4734),(5278,4735),(5280,4736),(5282,4737),(5284,4738),(5286,4739),(5288,4740),(5290,4741),(5291,4742),(5293,4743),(5295,4746),(5296,4747),(5297,4748),(5299,4749),(5301,4752),(5302,4753),(5303,4754),(5304,4755),(5305,4756),(5307,4758),(5308,4759),(5310,4760),(5311,4761),(5313,4762),(5315,4765),(5316,4766),(5317,4767),(5318,4768),(5319,4769),(5321,4771),(5322,4772),(5324,4773),(5326,4776),(5327,4777),(5328,4778),(5329,4779),(5330,4780),(5332,4782),(5333,4783),(5335,4784),(5337,4787),(5338,4788),(5339,4789),(5340,4790),(5341,4791),(5343,4793),(5344,4794),(5346,4795),(5348,4798),(5349,4799),(5350,4800),(5351,4801),(5353,4802),(5355,4803),(5357,4804),(5358,4806),(5359,4807),(5361,4808),(5363,4809),(5365,4810),(5366,4812),(5367,4813),(5369,4814),(5371,4815),(5372,4817),(5373,4818),(5375,4819),(5377,4820),(5379,4821),(5381,4822),(5382,4824),(5383,4825),(5385,4826),(5386,4828),(5387,4829),(5389,4830),(5391,4831),(5392,4833),(5393,4834),(5395,4835),(5396,4837),(5397,4838),(5399,4839),(5401,4840),(5403,4841),(5404,4843),(5405,4844),(5407,4845),(5409,4846),(5410,4848),(5412,4851),(5413,4852),(5415,4853),(5417,4854),(5419,4855),(5421,4856),(5423,4857),(5425,4858),(5427,4859),(5429,4860),(5431,4861),(5433,4862),(5435,4863),(5437,4864),(5439,4865),(5441,4866),(5443,4867),(5445,4868),(5447,4869),(5449,4870),(5451,4871),(5453,4872),(5455,4873),(5457,4880),(5459,4881),(5460,4882),(5461,4883),(5462,4884),(5463,4885),(5464,4886),(5465,4887),(5466,4888),(5468,4890),(5469,4892),(5470,4893),(5471,4894),(5474,4895),(5475,4896),(5476,4897),(5477,4898),(5478,4899),(5480,4900),(5483,4901),(5485,4902),(5486,4903),(5487,4905),(5488,4906),(5489,4907),(5492,4908),(5493,4909),(5494,4910),(5495,4911),(5497,4912),(5498,4913),(5499,4914),(5500,4915),(5501,4916),(5502,4917),(5503,4918),(5506,4919),(5510,4920),(5511,4921),(5512,4922),(5513,4923),(5514,4924),(5515,4925),(5516,4926),(5518,4927),(5519,4928),(5520,4929),(5523,4930),(5525,4931),(5527,4932),(5528,4933),(5531,4934),(5533,4935),(5535,4937),(5536,4938),(5537,4939),(5538,4940),(5539,4941),(5540,4942),(5541,4943),(5542,4944),(5543,4945),(5544,4946),(5545,4947),(5546,4948),(5553,4949),(5554,4951),(5555,4952),(5556,4953),(5557,4954),(5558,4956),(5559,4957),(5560,4958),(5561,4959),(5562,4960),(5563,4961),(5564,4962),(5565,4963),(5566,4964),(5569,4965),(5570,4966),(5571,4967),(5576,4968),(5581,4970),(5582,4971),(5585,4972),(5586,4973),(5587,4974),(5592,4975),(5595,4976),(5596,4979),(5597,4980),(5599,4981),(5600,4982),(5601,4983),(5602,4984),(5603,4985),(5604,4986),(5605,4987),(5607,4988),(5610,4989),(5611,4990),(5612,4992),(5613,4993),(5614,4994),(5615,4995),(5616,4996),(5617,4997),(5618,4998),(5619,4999),(5620,5000),(5621,5001),(5624,5002),(5625,5003),(5626,5004),(5627,5005),(5628,5006),(5629,5007),(5630,5008),(5631,5009),(5632,5010),(5633,5011),(5634,5012),(5635,5013),(5636,5014),(5637,5015),(5638,5016),(5639,5017),(5640,5018),(5641,5019),(5646,5020),(5649,5021),(5650,5022),(5651,5024),(5652,5025),(5654,5026),(5655,5027),(5658,5028),(5661,5029),(5662,5030),(5663,5031),(5664,5032),(5665,5033),(5666,5035),(5667,5036),(5668,5037),(5669,5038),(5670,5039),(5671,5040),(5672,5041),(5673,5042),(5674,5043),(5675,5044),(5676,5045),(5677,5046),(5678,5047),(5679,5048),(5680,5051),(5681,5052),(5682,5054),(5683,5055),(5684,5056),(5686,5057),(5687,5058),(5689,5059),(5692,5060),(5694,5061),(5695,5062),(5696,5063),(5697,5064),(5698,5065),(5699,5066),(5700,5067),(5701,5068),(5702,5069),(5703,5070),(5704,5071),(5706,5072),(5707,5073),(5708,5074),(5711,5075),(5713,5076),(5715,5077),(5716,5078),(5719,5079),(5721,5080),(5723,5082),(5724,5083),(5725,5084),(5726,5085),(5727,5086),(5728,5087),(5729,5088),(5730,5089),(5731,5090),(5732,5091),(5733,5092),(5734,5093),(5743,5094),(5744,5096),(5745,5097),(5746,5098),(5747,5099),(5748,5101),(5749,5102),(5750,5103),(5751,5104),(5752,5105),(5753,5106),(5754,5107),(5755,5108),(5756,5109),(5761,5110),(5762,5111),(5763,5112),(5768,5113),(5773,5115),(5774,5116),(5777,5117),(5778,5118),(5779,5119),(5784,5120),(5787,5121),(5788,5124),(5789,5125),(5791,5126),(5792,5127),(5794,5128),(5797,5129),(5799,5130),(5800,5131),(5801,5132),(5802,5133),(5803,5134),(5804,5136),(5805,5137),(5806,5138),(5807,5141),(5808,5142),(5809,5143),(5811,5144),(5813,5145),(5815,5146),(5817,5147),(5818,5148),(5819,5149),(5820,5150),(5821,5151),(5822,5152),(5825,5153),(5826,5154),(5827,5155),(5830,5157),(5833,5158),(5836,5161),(5837,5162),(5838,5163),(5840,5164),(5843,5165),(5844,5166),(5845,5167),(5846,5168),(5847,5169),(5848,5170),(5851,5172),(5852,5173),(5855,5174),(5858,5175),(5859,5176),(5860,5178),(5863,5179),(5865,5180),(5867,5181),(5869,5182),(5870,5183),(5871,5184),(5872,5185),(5873,5189),(5874,5190),(5875,5191),(5876,5192),(5877,5193),(5878,5194),(5879,5195),(5880,5196),(5881,5197),(5882,5198),(5883,5199),(5884,5200),(5885,5201),(5886,5202),(5887,5203),(5888,5204),(5889,5205),(5890,5206),(5891,5208),(5892,5209),(5893,5210),(5894,5211),(5895,5212),(5896,5213),(5897,5214),(5898,5215),(5899,5216),(5900,5217),(5901,5218),(5902,5219),(5903,5220),(5904,5221),(5906,5222),(5908,5223),(5911,5224),(5913,5225),(5914,5226),(5915,5227),(5918,5228),(5919,5231),(5920,5232),(5921,5233),(5922,5234),(5923,5236),(5924,5237),(5925,5238),(5926,5239),(5927,5240),(5928,5241),(5929,5242),(5930,5243),(5931,5244),(5932,5245),(5933,5246),(5934,5247),(5935,5248),(5936,5249),(5937,5250),(5940,5251),(5941,5254),(5942,5255),(5943,5256),(5944,5257),(5945,5258),(5946,5259),(5947,5260),(5948,5262),(5949,5263),(5950,5264),(5951,5265),(5952,5266),(5953,5268),(5954,5269),(5955,5270),(5956,5272),(5957,5273),(5958,5274),(5959,5275),(5960,5276),(5961,5278),(5963,5280),(5964,5281),(5965,5282),(5966,5283),(5967,5284),(5968,5285),(5969,5286),(5970,5287),(5971,5288),(5972,5289),(5973,5290),(5974,5291),(5975,5292),(5977,5293),(5981,5294),(5984,5295),(5985,5296),(5986,5297),(5987,5298),(5988,5299),(5989,5302),(5990,5303),(5991,5304),(5992,5305),(5993,5306),(5994,5307),(5995,5308),(5996,5309),(5997,5310),(5998,5311),(5999,5312),(6000,5313),(6001,5314),(6002,5315),(6003,5316),(6004,5317),(6005,5318),(6006,5319),(6007,5320),(6008,5321),(6010,5322),(6011,5324),(6012,5325),(6013,5326),(6014,5327),(6015,5328),(6016,5329),(6017,5330),(6018,5331),(6019,5332),(6020,5334),(6021,5335),(6022,5336),(6023,5337),(6024,5338),(6025,5339),(6027,5340),(6029,5341),(6030,5343),(6031,5344),(6033,5345),(6035,5346),(6037,5348),(6038,5349),(6039,5350),(6040,5351),(6041,5352),(6042,5353),(6043,5354),(6044,5355),(6045,5356),(6046,5357),(6047,5358),(6048,5359),(6049,5360),(6050,5361),(6051,5362),(6052,5363),(6053,5365),(6054,5366),(6055,5367),(6056,5368),(6057,5369),(6058,5370),(6059,5371),(6060,5372),(6061,5373),(6062,5374),(6063,5375),(6064,5376),(6065,5377),(6066,5378),(6071,5379),(6072,5380),(6073,5381),(6074,5382),(6075,5383),(6076,5384),(6078,5386),(6079,5387),(6080,5388),(6081,5389),(6082,5390),(6083,5391),(6084,5392),(6085,5393),(6086,5394),(6087,5395),(6088,5396),(6089,5398),(6090,5399),(6091,5400),(6092,5401),(6093,5402),(6094,5403),(6095,5404),(6098,5405),(6099,5406),(6103,5408),(6106,5410),(6107,5411),(6108,5415),(6111,5416),(6114,5417),(6115,5418),(6116,5419),(6117,5420),(6118,5421),(6119,5422),(6120,5423),(6121,5424),(6122,5425),(6123,5426),(6124,5427),(6125,5428),(6126,5429),(6127,5430),(6130,5431),(6131,5432),(6132,5433),(6133,5434),(6134,5435),(6137,5436),(6140,5438),(6141,5439),(6142,5440),(6143,5441),(6144,5442),(6145,5443),(6146,5444),(6147,5445),(6148,5446),(6153,5447),(6154,5450),(6155,5451),(6156,5452),(6157,5453),(6158,5454),(6159,5455),(6160,5456),(6161,5457),(6166,5458),(6167,5460),(6168,5461),(6169,5462),(6170,5463),(6171,5465),(6173,5466),(6174,5467),(6175,5468),(6177,5469),(6178,5470),(6179,5471),(6180,5472),(6181,5473),(6183,5474),(6185,5475),(6186,5476),(6187,5477),(6188,5478),(6189,5479),(6190,5482),(6191,5483),(6192,5484),(6193,5485),(6194,5486),(6195,5487),(6196,5488),(6197,5489),(6200,5490),(6202,5491),(6204,5493),(6206,5494),(6207,5495),(6208,5496),(6209,5497),(6210,5498),(6211,5499),(6212,5500),(6213,5501),(6216,5503),(6217,5505),(6218,5506),(6219,5507),(6220,5508),(6223,5509),(6224,5510),(6226,5511),(6229,5513),(6230,5515),(6231,5517),(6232,5518),(6235,5519),(6236,5521),(6237,5523),(6238,5524),(6239,5525),(6240,5526),(6242,5527),(6243,5528),(6244,5529),(6245,5530),(6247,5531),(6248,5532),(6249,5533),(6252,5534),(6253,5535),(6255,5537),(6258,5539),(6259,5540),(6260,5541),(6261,5542),(6262,5546),(6263,5547),(6264,5548),(6265,5549),(6266,5550),(6267,5551),(6268,5552),(6269,5553),(6270,5554),(6271,5555),(6272,5556),(6273,5557),(6274,5558),(6275,5559),(6277,5560),(6278,5561),(6279,5562),(6280,5563),(6281,5564),(6284,5565),(6285,5566),(6288,5567),(6289,5568),(6292,5569),(6296,5570),(6300,5572),(6301,5573),(6302,5574),(6303,5575),(6304,5576),(6309,5577),(6311,5578),(6312,5579),(6314,5580),(6315,5581),(6318,5582),(6319,5583),(6320,5584),(6321,5585),(6322,5586),(6323,5587),(6328,5588),(6330,5589),(6331,5590),(6333,5591),(6336,5592),(6337,5593),(6340,5594),(6341,5595),(6342,5596),(6344,5597),(6345,5598),(6346,5599),(6348,5600),(6349,5601),(6350,5602),(6352,5603),(6355,5604),(6356,5605),(6358,5606),(6359,5607),(6362,5608),(6363,5609),(6365,5610),(6366,5611),(6368,5612),(6369,5613),(6370,5614),(6374,5615),(6375,5616),(6376,5617),(6379,5618),(6380,5619),(6384,5620),(6386,5621),(6389,5622),(6391,5624),(6393,5625),(6394,5626),(6395,5627),(6396,5628),(6399,5629),(6400,5630),(6403,5631),(6404,5633),(6405,5634),(6406,5635),(6410,5637),(6411,5638),(6412,5639),(6413,5640),(6414,5641),(6415,5642),(6417,5643),(6418,5644),(6419,5645),(6422,5646),(6424,5647),(6426,5648),(6427,5649),(6430,5650),(6432,5651),(6434,5653),(6435,5654),(6436,5655),(6437,5656),(6438,5657),(6439,5658),(6440,5659),(6441,5660),(6442,5661),(6443,5662),(6444,5663),(6445,5664),(6450,5665),(6451,5667),(6452,5668),(6453,5669),(6454,5670),(6455,5672),(6456,5673),(6457,5674),(6458,5675),(6459,5676),(6460,5677),(6461,5678),(6462,5679),(6463,5680),(6464,5681),(6465,5682),(6466,5683),(6471,5684),(6476,5686),(6477,5687),(6480,5688),(6481,5689),(6482,5690),(6487,5691),(6490,5692),(6491,5695),(6492,5696),(6494,5697),(6495,5698),(6496,5699),(6497,5700),(6498,5701),(6499,5702),(6501,5703),(6504,5704),(6505,5705),(6506,5709),(6507,5710),(6508,5711),(6509,5712),(6510,5713),(6511,5714),(6512,5715),(6513,5716),(6514,5717),(6515,5718),(6516,5719),(6517,5720),(6518,5721),(6519,5722),(6520,5723),(6521,5724),(6522,5725),(6523,5726),(6527,5727),(6528,5728),(6529,5730),(6530,5733),(6531,5734),(6532,5735),(6533,5736),(6534,5737),(6541,5739),(6542,5741),(6543,5742),(6544,5744),(6545,5745),(6546,5746),(6547,5747),(6548,5748),(6549,5749),(6550,5750),(6551,5751),(6553,5752),(6554,5753),(6555,5754),(6556,5755),(6557,5756),(6558,5757),(6559,5758),(6560,5759),(6561,5760),(6563,5761),(6565,5762),(6566,5763),(6568,5765),(6569,5766),(6570,5767),(6571,5768),(6572,5769),(6573,5770),(6575,5771),(6576,5772),(6577,5773),(6578,5776),(6579,5777),(6580,5778),(6581,5779),(6582,5781),(6583,5782),(6584,5783),(6585,5784),(6586,5785),(6587,5786),(6588,5787),(6589,5788),(6591,5789),(6592,5790),(6593,5791),(6594,5792),(6596,5793),(6598,5795),(6599,5796),(6600,5797),(6602,5800),(6603,5801),(6604,5802),(6606,5803),(6607,5804),(6608,5805),(6609,5806),(6610,5807),(6611,5808),(6613,5809),(6616,5810),(6617,5811),(6618,5813),(6619,5814),(6620,5815),(6622,5816),(6623,5817),(6624,5818),(6625,5819),(6626,5820),(6627,5821),(6629,5822),(6632,5823),(6633,5824),(6634,5826),(6635,5827),(6637,5828),(6638,5829),(6639,5830),(6640,5831),(6641,5832),(6642,5833),(6644,5834),(6645,5835),(6646,5836),(6647,5840),(6648,5841),(6649,5842),(6650,5843),(6651,5844),(6652,5845),(6653,5846),(6654,5847),(6655,5848),(6657,5849),(6658,5850),(6659,5851),(6660,5852),(6661,5853),(6662,5854),(6663,5855),(6666,5856),(6668,5857),(6669,5858),(6670,5859),(6671,5860),(6672,5861),(6673,5863),(6674,5865),(6675,5870),(6676,5871),(6677,5872),(6678,5873),(6679,5874),(6680,5875),(6681,5876),(6682,5877),(6686,5878),(6687,5879),(6689,5881),(6690,5883),(6691,5884),(6692,5885),(6693,5886),(6694,5887),(6695,5888),(6697,5889),(6698,5890),(6700,5891),(6703,5892),(6704,5893),(6705,5894),(6706,5895),(6708,5896),(6709,5897),(6710,5898),(6713,5899),(6714,5900),(6716,5902),(6719,5904),(6720,5905),(6721,5906),(6722,5909),(6723,5910),(6724,5911),(6725,5912),(6726,5913),(6727,5914),(6729,5917),(6733,5918),(6734,5919),(6735,5920),(6736,5921),(6737,5922),(6738,5923),(6741,5924),(6745,5925),(6746,5926),(6747,5927),(6748,5928),(6750,5929),(6751,5930),(6756,5931),(6757,5932),(6758,5933),(6764,5934),(6765,5936),(6766,5937),(6767,5938),(6768,5939),(6770,5940),(6771,5942),(6772,5943),(6774,5944),(6776,5945),(6779,5946),(6781,5948),(6784,5949),(6791,5950),(6792,5951),(6793,5952),(6794,5953),(6795,5954),(6796,5955),(6798,5958),(6799,5959),(6800,5960),(6801,5961),(6802,5962),(6803,5963),(6804,5965),(6805,5966),(6806,5967),(6807,5968),(6808,5969),(6810,5970),(6811,5971),(6813,5972),(6816,5973),(6818,5974),(6819,5975),(6820,5976),(6821,5977),(6822,5978),(6823,5980),(6824,5981),(6825,5982),(6826,5983),(6827,5984),(6828,5985),(6829,5986),(6830,5987),(6831,5988),(6836,5989),(6837,5990),(6838,5991),(6844,5992),(6845,5993),(6847,5994),(6848,5995),(6849,5996),(6850,5997),(6852,5998),(6853,5999),(6855,6001),(6857,6003),(6858,6004),(6859,6005),(6860,6006),(6861,6007),(6862,6008),(6863,6009),(6865,6010),(6868,6011),(6869,6012),(6870,6013),(6871,6014),(6872,6015),(6873,6016),(6875,6017),(6876,6018),(6879,6019),(6882,6020),(6883,6021),(6884,6022),(6885,6023),(6886,6024),(6887,6026),(6888,6027),(6889,6028),(6892,6029),(6894,6031),(6895,6032),(6896,6033),(6897,6034),(6899,6035),(6900,6036),(6901,6037),(6903,6038),(6906,6039),(6907,6040),(6908,6041),(6909,6042),(6910,6043),(6911,6045),(6912,6046),(6913,6047),(6915,6048),(6916,6049),(6917,6050),(6918,6051),(6919,6052),(6924,6053),(6925,6056),(6926,6057),(6927,6058),(6929,6059),(6931,6061),(6932,6062),(6933,6063),(6934,6064),(6936,6066),(6937,6068),(6938,6069),(6939,6070),(6941,6071),(6942,6072),(6943,6073),(6945,6074),(6946,6075),(6950,6077),(6951,6079),(6952,6080),(6953,6081),(6954,6082),(6955,6083),(6957,6085),(6958,6086),(6964,6087),(6967,6088),(6970,6089),(6971,6090),(6972,6093),(6973,6094),(6975,6096),(6976,6097),(6977,6098),(6978,6101),(6979,6102),(6980,6103),(6981,6104),(6982,6105),(6983,6106),(6984,6107),(6985,6108),(6987,6109),(6988,6110),(6989,6111),(6990,6112),(6991,6113),(6992,6114),(6993,6115),(7000,6117),(7001,6119),(7002,6120),(7003,6121),(7004,6122),(7005,6123),(7006,6124),(7007,6125),(7008,6126),(7009,6127),(7010,6128),(7011,6129),(7012,6130),(7013,6131),(7014,6132),(7016,6133),(7017,6134),(7019,6136),(7020,6137),(7021,6138),(7022,6139),(7023,6140),(7024,6141),(7025,6142),(7026,6143),(7028,6144),(7029,6145),(7032,6148),(7033,6149),(7034,6150),(7035,6151),(7036,6152),(7038,6153),(7039,6154),(7042,6155),(7043,6159),(7044,6160),(7045,6161),(7046,6162),(7050,6163),(7053,6164),(7054,6165),(7055,6166),(7056,6167),(7057,6168),(7058,6170),(7059,6171),(7060,6172),(7061,6173),(7062,6174),(7063,6175),(7064,6176),(7065,6177),(7066,6178),(7067,6179),(7068,6180),(7069,6181),(7070,6182),(7071,6183),(7072,6184),(7073,6185),(7074,6189),(7075,6190),(7076,6191),(7077,6192),(7078,6193),(7079,6194),(7080,6195),(7081,6196),(7082,6197),(7083,6198),(7084,6199),(7088,6200),(7091,6202),(7092,6203),(7094,6205),(7098,6206),(7101,6207),(7102,6208),(7103,6209),(7104,6210),(7105,6211),(7106,6213),(7107,6214),(7108,6215),(7109,6216),(7110,6217),(7114,6218),(7117,6219),(7118,6221),(7119,6222),(7120,6223),(7121,6225),(7122,6226),(7123,6227),(7124,6228),(7125,6229),(7126,6230),(7127,6231),(7128,6232),(7130,6233),(7133,6234),(7134,6235),(7135,6236),(7136,6238),(7138,6239),(7139,6240),(7141,6241),(7144,6242),(7145,6243),(7152,6244),(7159,6245),(7160,6246),(7162,6247),(7167,6248),(7171,6250),(7172,6251),(7173,6252),(7174,6253),(7176,6254),(7181,6255),(7184,6257),(7185,6258),(7186,6259),(7188,6260),(7189,6261),(7190,6262),(7191,6263),(7192,6264),(7193,6265),(7194,6266),(7195,6268),(7196,6269),(7197,6270),(7198,6271),(7199,6272),(7200,6273),(7201,6275),(7202,6276),(7203,6277),(7204,6278),(7205,6279),(7206,6280),(7207,6281),(7208,6282),(7209,6283),(7210,6284),(7211,6285),(7212,6286),(7213,6287),(7215,6288),(7216,6289),(7217,6290),(7218,6291),(7219,6292),(7220,6293),(7223,6294),(7225,6295),(7226,6296),(7227,6298),(7228,6299),(7229,6300),(7230,6301),(7231,6302),(7232,6303),(7233,6304),(7234,6305),(7235,6306),(7236,6307),(7237,6308),(7238,6309),(7239,6310),(7240,6311),(7242,6312),(7243,6313),(7244,6314),(7245,6315),(7246,6316),(7247,6317),(7248,6318),(7251,6319),(7252,6320),(7253,6322),(7254,6323),(7255,6324),(7256,6325),(7257,6326),(7258,6327),(7259,6328),(7260,6329),(7261,6330),(7262,6331),(7263,6332),(7264,6333),(7265,6334),(7266,6335),(7267,6336),(7268,6337),(7269,6338),(7270,6339),(7271,6340),(7273,6341),(7276,6342),(7277,6343),(7278,6345),(7279,6346),(7280,6347),(7281,6348),(7282,6349),(7283,6350),(7284,6351),(7286,6352),(7287,6353),(7288,6354),(7289,6355),(7290,6356),(7291,6357),(7293,6358),(7296,6359),(7297,6360),(7298,6362),(7299,6363),(7300,6364),(7302,6365),(7303,6366),(7304,6367),(7305,6368),(7306,6369),(7307,6370),(7309,6371),(7310,6372),(7311,6373),(7312,6375),(7313,6376),(7314,6377),(7315,6379),(7316,6380),(7317,6381),(7318,6382),(7319,6383),(7320,6385),(7321,6386),(7322,6387),(7323,6388),(7324,6389),(7325,6390),(7326,6391),(7327,6392),(7328,6395),(7329,6396),(7330,6397),(7331,6398),(7332,6399),(7333,6400),(7334,6401),(7335,6402),(7336,6403),(7337,6404),(7340,6405),(7341,6408),(7344,6410),(7345,6411),(7346,6412),(7347,6414),(7348,6415),(7349,6416),(7350,6417),(7351,6418),(7352,6419),(7353,6420),(7354,6421),(7355,6422),(7362,6424),(7363,6426),(7364,6427),(7365,6428),(7366,6429),(7367,6430),(7368,6431),(7369,6432),(7370,6433),(7371,6434),(7372,6435),(7373,6436),(7374,6437),(7375,6438),(7376,6439),(7378,6440),(7379,6441),(7380,6442),(7381,6444),(7382,6445),(7383,6446),(7384,6447),(7385,6448),(7386,6449),(7387,6450),(7388,6451),(7390,6452),(7391,6453),(7393,6454),(7394,6456),(7395,6459),(7396,6460),(7397,6461),(7398,6462),(7399,6463),(7400,6464),(7401,6465),(7402,6466),(7403,6467),(7406,6468),(7407,6469),(7408,6470),(7409,6471),(7410,6472),(7411,6473),(7412,6474),(7413,6475),(7416,6476),(7417,6477),(7418,6478),(7419,6479),(7420,6480),(7421,6481),(7422,6482),(7423,6483),(7425,6484),(7428,6485),(7429,6486),(7431,6487),(7432,6488),(7433,6489),(7434,6490),(7435,6491),(7436,6492),(7439,6493),(7440,6494),(7443,6495),(7444,6496),(7445,6497),(7447,6498),(7448,6499),(7449,6500),(7450,6501),(7451,6502),(7452,6503),(7456,6504),(7457,6505),(7458,6506),(7461,6507),(7462,6508),(7466,6509),(7469,6511),(7470,6512),(7471,6513),(7472,6514),(7473,6515),(7476,6516),(7477,6517),(7478,6519),(7479,6520),(7480,6521),(7482,6522),(7483,6523),(7484,6524),(7485,6525),(7486,6526),(7487,6527),(7489,6528),(7495,6529),(7496,6530),(7497,6532),(7501,6536),(7503,6537),(7504,6538),(7506,6539),(7507,6540),(7508,6541),(7509,6542),(7510,6544),(7511,6546),(7512,6547),(7513,6548),(7514,6549),(7515,6551),(7516,6552),(7518,6555),(7520,6556),(7521,6557),(7522,6558),(7524,6559),(7525,6560),(7526,6561),(7527,6562),(7528,6563),(7530,6564),(7533,6565),(7535,6566),(7536,6567),(7538,6568),(7539,6569),(7540,6570),(7541,6571),(7542,6572),(7543,6573),(7544,6574),(7546,6575),(7549,6576),(7551,6577),(7552,6578),(7553,6579),(7555,6580),(7557,6581),(7558,6582),(7559,6583),(7560,6584),(7562,6585),(7565,6586),(7568,6588),(7571,6589),(7573,6592),(7574,6593),(7575,6594),(7580,6595),(7582,6597),(7584,6598),(7589,6599),(7590,6602),(7591,6603),(7595,6604),(7603,6605),(7604,6606),(7605,6608),(7606,6609),(7607,6612),(7608,6613),(7610,6614),(7611,6615),(7615,6616),(7621,6618),(7622,6619),(7626,6620),(7633,6623),(7634,6624),(7638,6625),(7644,6627),(7645,6628),(7649,6629),(7655,6634),(7658,6635),(7659,6636),(7660,6637),(7662,6638),(7664,6639),(7671,6640),(7678,6641),(7680,6643),(7681,6644),(7682,6645),(7685,6646),(7686,6647),(7690,6650),(7691,6651),(7692,6652),(7693,6653),(7694,6654),(7695,6655),(7698,6659),(7699,6660),(7701,6661),(7702,6662),(7703,6663),(7706,6664),(7707,6665),(7708,6666),(7711,6668),(7714,6670),(7715,6671),(7719,6672),(7720,6673),(7723,6674),(7727,6675),(7730,6677),(7733,6678),(7734,6680),(7735,6681),(7736,6682),(7740,6683),(7741,6685),(7742,6686),(7745,6687),(7746,6688),(7748,6689),(7751,6690),(7752,6691),(7753,6692),(7754,6693),(7758,6694),(7759,6696),(7761,6698),(7762,6699),(7765,6700),(7766,6701),(7768,6702),(7771,6703),(7772,6704),(7773,6705),(7774,6707),(7775,6708),(7776,6709),(7777,6710),(7778,6711),(7779,6712),(7782,6713),(7784,6714),(7785,6715),(7787,6716),(7788,6718),(7789,6719),(7791,6720),(7792,6721),(7793,6722),(7794,6723),(7795,6724),(7797,6725),(7800,6726),(7802,6727),(7804,6730),(7806,6731),(7807,6732),(7808,6733),(7810,6734),(7811,6735),(7812,6736),(7813,6737),(7814,6738),(7816,6739),(7819,6740),(7821,6741),(7822,6742),(7823,6743),(7824,6744),(7825,6745),(7826,6746),(7828,6747),(7829,6748),(7830,6749),(7831,6750),(7834,6751),(7836,6752),(7837,6753),(7841,6754),(7842,6755),(7843,6756),(7844,6757),(7845,6758),(7846,6759),(7849,6760),(7851,6762),(7852,6763),(7853,6765),(7854,6766),(7855,6767),(7856,6768),(7857,6769),(7858,6771),(7859,6772),(7860,6773),(7861,6774),(7862,6775),(7864,6776),(7869,6777),(7870,6778),(7874,6779),(7875,6780),(7876,6781),(7877,6782),(7878,6783),(7879,6784),(7880,6785),(7881,6786),(7882,6787),(7883,6788),(7884,6789),(7886,6791),(7888,6793),(7889,6794),(7890,6795),(7891,6796),(7892,6797),(7894,6798),(7899,6799),(7900,6800),(7901,6801),(7902,6802),(7903,6803),(7904,6804),(7905,6805),(7913,6806),(7914,6807),(7915,6808),(7918,6809),(7920,6811),(7921,6812),(7924,6813),(7928,6814),(7929,6816),(7930,6817),(7931,6818),(7934,6819),(7935,6820),(7936,6821),(7937,6822),(7939,6823),(7945,6825),(7946,6826),(7947,6827),(7949,6828),(7951,6829),(7952,6830),(7953,6831),(7955,6832),(7960,6833),(7963,6835),(7968,6836),(7969,6838),(7970,6839),(7976,6840),(7984,6841),(7985,6842),(7986,6844),(7987,6845),(7988,6846),(7990,6847),(7991,6848),(7995,6849),(8001,6851),(8002,6852),(8006,6853),(8012,6855),(8015,6856),(8016,6857),(8017,6858),(8020,6859),(8021,6860),(8024,6863),(8025,6864),(8027,6865),(8028,6866),(8033,6867),(8034,6868),(8035,6869),(8038,6871),(8041,6873),(8042,6874),(8046,6875),(8047,6876),(8052,6877),(8056,6878),(8059,6880),(8064,6881),(8065,6883),(8066,6884),(8067,6885),(8070,6886),(8071,6887),(8072,6888),(8075,6889),(8077,6890),(8078,6891),(8080,6892),(8081,6895),(8082,6896),(8084,6897),(8085,6898),(8086,6899),(8087,6900),(8088,6901),(8090,6902),(8093,6903),(8095,6904),(8097,6907),(8099,6908),(8100,6909),(8101,6910),(8103,6911),(8104,6912),(8105,6913),(8106,6914),(8107,6915),(8109,6916),(8112,6917),(8114,6918),(8115,6919),(8117,6920),(8118,6921),(8119,6922),(8120,6924),(8121,6925),(8122,6926),(8124,6927),(8125,6928),(8126,6929),(8127,6931),(8128,6932),(8129,6933),(8133,6934),(8139,6936),(8142,6937),(8143,6938),(8144,6939),(8145,6940),(8149,6943),(8152,6946),(8153,6947),(8155,6948),(8156,6949),(8157,6950),(8158,6951),(8161,6952),(8162,6953),(8169,6955),(8172,6956),(8173,6957),(8182,6960),(8185,6961),(8186,6962),(8194,6964),(8195,6965),(8200,6967),(8201,6968),(8204,6969),(8205,6970),(8206,6971),(8207,6972),(8208,6973),(8212,6974),(8215,6975),(8216,6976),(8219,6979),(8220,6980),(8221,6981),(8222,6982),(8223,6983),(8224,6984),(8227,6985),(8229,6986),(8230,6987),(8232,6988),(8233,6990),(8234,6991),(8236,6992),(8237,6993),(8238,6994),(8239,6995),(8240,6996),(8242,6997),(8245,6998),(8247,6999),(8249,7002),(8251,7003),(8252,7004),(8253,7005),(8255,7006),(8256,7007),(8257,7008),(8258,7009),(8259,7010),(8261,7011),(8264,7012),(8266,7013),(8267,7014),(8269,7015),(8270,7016),(8271,7017),(8272,7018),(8273,7019),(8274,7020),(8275,7021),(8276,7022),(8277,7024),(8282,7025),(8286,7026),(8287,7027),(8288,7028),(8290,7029),(8292,7030),(8295,7031),(8296,7032),(8301,7033),(8302,7034),(8307,7035),(8315,7036),(8316,7038),(8317,7039),(8318,7040),(8320,7041),(8322,7042),(8323,7043),(8324,7044),(8325,7045),(8327,7046),(8329,7047),(8332,7048),(8333,7049),(8334,7050),(8335,7051),(8337,7052),(8338,7053),(8343,7054),(8351,7055),(8352,7057),(8353,7058),(8354,7059),(8355,7060),(8356,7061),(8357,7062),(8358,7063),(8359,7064),(8360,7067),(8361,7068),(8362,7069),(8363,7070),(8364,7071),(8366,7073),(8367,7075),(8369,7076),(8371,7077),(8374,7078),(8375,7079),(8376,7080),(8377,7081),(8378,7082),(8380,7084),(8381,7086),(8382,7087),(8383,7088),(8384,7089),(8385,7090),(8386,7091),(8387,7092),(8390,7093),(8395,7095),(8396,7096),(8398,7097),(8399,7098),(8400,7099),(8401,7100),(8402,7101),(8404,7102),(8407,7103),(8409,7104),(8412,7105),(8414,7108),(8416,7109),(8417,7110),(8418,7111),(8420,7112),(8421,7113),(8422,7114),(8423,7115),(8424,7116),(8426,7117),(8429,7118),(8431,7119),(8432,7120),(8434,7121),(8435,7122),(8436,7123),(8437,7124),(8438,7125),(8439,7126),(8440,7127),(8441,7128),(8446,7129),(8450,7130),(8451,7131),(8452,7132),(8454,7133),(8456,7134),(8457,7135),(8458,7136),(8459,7137),(8462,7138),(8463,7139),(8464,7140),(8465,7141),(8467,7142),(8468,7143),(8473,7144),(8481,7145),(8482,7147),(8483,7148),(8484,7149),(8485,7150),(8486,7151),(8487,7152),(8488,7153),(8489,7154),(8490,7157),(8491,7158),(8492,7159),(8493,7160),(8494,7161),(8496,7163),(8497,7165),(8500,7166),(8501,7167),(8502,7168),(8503,7169),(8504,7170),(8506,7172),(8507,7174),(8508,7175),(8509,7176),(8510,7177),(8511,7178),(8512,7179),(8513,7180),(8516,7181),(8521,7183),(8522,7184),(8524,7185),(8525,7186),(8526,7187),(8527,7188),(8528,7189),(8530,7190),(8533,7191),(8535,7192),(8538,7193),(8540,7196),(8542,7197),(8543,7198),(8544,7199),(8546,7200),(8547,7201),(8548,7202),(8549,7203),(8550,7204),(8552,7205),(8555,7206),(8557,7207),(8558,7208),(8560,7209),(8561,7210),(8562,7211),(8563,7212),(8564,7213),(8565,7214),(8567,7215),(8570,7216),(8572,7217),(8573,7218),(8574,7220),(8575,7221),(8576,7222),(8579,7223),(8580,7224),(8584,7226),(8585,7227),(8589,7229),(8590,7230),(8593,7231),(8594,7232),(8595,7233),(8598,7234),(8599,7235),(8600,7236),(8603,7237),(8605,7238),(8606,7239),(8611,7240),(8612,7241),(8618,7243),(8619,7244),(8620,7245),(8621,7246),(8622,7247),(8625,7248),(8626,7249),(8629,7250),(8630,7251),(8633,7252),(8634,7253),(8637,7257),(8638,7258),(8639,7259),(8640,7260),(8641,7261),(8642,7262),(8645,7263),(8647,7264),(8648,7265),(8650,7266),(8651,7268),(8652,7269),(8654,7270),(8655,7271),(8656,7272),(8657,7273),(8658,7274),(8660,7275),(8663,7276),(8665,7277),(8667,7280),(8669,7281),(8670,7282),(8671,7283),(8673,7284),(8674,7285),(8675,7286),(8676,7287),(8677,7288),(8679,7289),(8682,7290),(8684,7291),(8685,7292),(8687,7293),(8688,7294),(8689,7295),(8690,7296),(8691,7297),(8692,7298),(8695,7299),(8697,7300),(8698,7301),(8699,7302),(8702,7303),(8703,7304),(8707,7306),(8708,7307),(8712,7309),(8713,7310),(8716,7311),(8717,7312),(8718,7313),(8721,7314),(8722,7315),(8723,7316),(8724,7317),(8725,7318),(8728,7319),(8729,7320),(8730,7321),(8731,7322),(8734,7323),(8735,7324),(8738,7327),(8739,7328),(8740,7329),(8741,7330),(8742,7331),(8743,7332),(8746,7333),(8748,7334),(8749,7335),(8751,7336),(8752,7338),(8753,7339),(8755,7340),(8756,7341),(8757,7342),(8758,7343),(8759,7344),(8761,7345),(8764,7346),(8766,7347),(8768,7350),(8770,7351),(8771,7352),(8772,7353),(8774,7354),(8775,7355),(8776,7356),(8777,7357),(8778,7358),(8780,7359),(8783,7360),(8785,7361),(8786,7362),(8788,7363),(8789,7364),(8790,7365),(8791,7366),(8792,7367),(8793,7368),(8796,7369),(8798,7370),(8799,7371),(8800,7372),(8803,7373),(8804,7374),(8808,7376),(8809,7377),(8813,7379),(8814,7380),(8817,7381),(8818,7382),(8819,7383),(8822,7384),(8823,7385),(8824,7386),(8825,7387),(8826,7388),(8829,7389),(8830,7390),(8831,7391),(8832,7392),(8835,7393),(8836,7394),(8839,7397),(8840,7398),(8841,7399),(8842,7400),(8843,7401),(8844,7402),(8847,7403),(8849,7404),(8850,7405),(8852,7406),(8853,7408),(8854,7409),(8856,7410),(8857,7411),(8858,7412),(8859,7413),(8860,7414),(8862,7415),(8865,7416),(8867,7417),(8869,7420),(8871,7421),(8872,7422),(8873,7423),(8875,7424),(8876,7425),(8877,7426),(8878,7427),(8879,7428),(8881,7429),(8884,7430),(8886,7431),(8887,7432),(8889,7433),(8894,7434),(8895,7435),(8896,7436),(8897,7437),(8898,7438),(8899,7439),(8900,7440),(8901,7441),(8902,7442),(8903,7443),(8904,7444),(8905,7445),(8906,7446),(8907,7447),(8908,7448),(8909,7449),(8910,7450),(8911,7451),(8912,7452),(8915,7453),(8920,7454),(8921,7456),(8922,7457),(8924,7458),(8925,7459),(8926,7460),(8927,7461),(8928,7462),(8930,7463),(8933,7464),(8935,7465),(8937,7468),(8939,7469),(8940,7470),(8941,7471),(8943,7472),(8944,7473),(8945,7474),(8946,7475),(8947,7476),(8949,7477),(8952,7478),(8954,7479),(8955,7480),(8957,7481),(8962,7482),(8963,7483),(8964,7484),(8965,7485),(8966,7486),(8967,7487),(8968,7488),(8969,7489),(8970,7490),(8971,7491),(8972,7492),(8973,7493),(8974,7494),(8975,7495),(8976,7496),(8977,7497),(8978,7498),(8979,7499),(8980,7500),(8983,7501),(8988,7502),(8989,7504),(8990,7505),(8992,7506),(8993,7507),(8994,7508),(8995,7509),(8996,7510),(8998,7511),(9001,7512),(9003,7513),(9005,7516),(9007,7517),(9008,7518),(9009,7519),(9011,7520),(9012,7521),(9013,7522),(9014,7523),(9015,7524),(9017,7525),(9020,7526),(9022,7527),(9023,7528),(9028,7529),(9029,7530),(9030,7531),(9031,7532),(9032,7533),(9033,7534),(9035,7535),(9036,7536),(9037,7537),(9038,7538),(9041,7539),(9042,7540),(9043,7541),(9044,7542),(9045,7543),(9046,7544),(9048,7545),(9049,7546),(9050,7547),(9051,7548),(9054,7549),(9055,7550),(9058,7552),(9059,7553),(9060,7554),(9061,7555),(9063,7556),(9065,7558),(9066,7559),(9069,7560),(9070,7561),(9071,7562),(9072,7563),(9073,7564),(9076,7565),(9077,7566),(9078,7567),(9079,7568),(9081,7569),(9082,7570),(9083,7571),(9084,7572),(9086,7573),(9087,7574),(9088,7575),(9089,7576),(9090,7577),(9091,7578),(9093,7580),(9096,7582),(9097,7583),(9098,7584),(9099,7585),(9100,7587),(9101,7588),(9103,7589),(9104,7590),(9105,7591),(9106,7592),(9107,7593),(9109,7594),(9112,7595),(9114,7596),(9116,7599),(9118,7600),(9119,7601),(9120,7602),(9121,7603),(9122,7604),(9123,7605),(9124,7606),(9125,7607),(9126,7608),(9127,7609),(9128,7610),(9129,7611),(9131,7612),(9134,7613),(9135,7614),(9136,7615),(9138,7616),(9139,7618),(9140,7619),(9141,7620),(9142,7621),(9143,7622),(9144,7623),(9145,7624),(9146,7625),(9148,7626),(9151,7627),(9155,7628),(9159,7629),(9160,7631),(9161,7632),(9163,7633),(9164,7634),(9165,7635),(9166,7636),(9167,7637),(9168,7638),(9171,7639),(9172,7640),(9173,7641),(9174,7643),(9175,7644),(9176,7646),(9177,7647),(9178,7648),(9179,7649),(9180,7650),(9183,7651),(9184,7652),(9185,7653),(9186,7654),(9187,7655),(9188,7656),(9189,7657),(9190,7658),(9191,7659),(9193,7660),(9195,7661),(9196,7663),(9197,7664),(9198,7665),(9199,7666),(9200,7667),(9201,7668),(9202,7669),(9203,7670),(9204,7671),(9205,7672),(9206,7673),(9208,7674),(9211,7675),(9212,7676),(9213,7677),(9215,7678),(9222,7679),(9223,7681),(9224,7682),(9225,7683),(9226,7684),(9227,7685),(9228,7686),(9229,7687),(9230,7688),(9231,7689),(9232,7690),(9233,7691),(9234,7692),(9236,7693),(9239,7694),(9243,7695),(9247,7696),(9248,7698),(9249,7699),(9251,7700),(9252,7701),(9253,7702),(9254,7703),(9255,7704),(9256,7705),(9259,7706),(9260,7707),(9261,7708),(9262,7711),(9263,7712),(9264,7714),(9265,7715),(9266,7716),(9267,7717),(9268,7718),(9269,7719),(9270,7720),(9271,7721),(9273,7722),(9275,7723),(9276,7725),(9277,7726),(9278,7727),(9279,7728),(9280,7729),(9281,7730),(9282,7731),(9284,7732),(9286,7733),(9287,7735),(9288,7737),(9289,7738),(9290,7739),(9291,7740),(9292,7741),(9296,7742),(9297,7743),(9302,7744),(9304,7745),(9305,7746),(9306,7747),(9307,7748),(9308,7749),(9309,7750),(9312,7751),(9313,7752),(9314,7753),(9315,7754),(9317,7755),(9322,7756),(9324,7758),(9325,7759),(9326,7760),(9327,7761),(9328,7762),(9329,7763),(9330,7764),(9332,7765),(9335,7767),(9336,7768),(9337,7769),(9338,7770),(9339,7771),(9340,7772),(9341,7773),(9342,7774),(9344,7775),(9346,7778),(9348,7780),(9349,7782),(9350,7783),(9351,7784),(9352,7785),(9354,7786),(9357,7787),(9358,7788),(9359,7789),(9361,7790),(9368,7791),(9369,7793),(9370,7794),(9371,7795),(9372,7796),(9373,7797),(9374,7798),(9375,7799),(9376,7800),(9377,7801),(9378,7802),(9379,7803),(9380,7804),(9382,7805),(9385,7806),(9389,7807),(9393,7808),(9394,7810),(9395,7811),(9397,7812),(9398,7813),(9399,7814),(9400,7815),(9401,7816),(9402,7817),(9405,7818),(9406,7819),(9407,7820),(9408,7823),(9409,7824),(9410,7826),(9411,7827),(9412,7828),(9413,7829),(9414,7832),(9415,7833),(9416,7834),(9417,7835),(9418,7836),(9419,7837),(9420,7838),(9421,7839),(9422,7840),(9423,7842),(9425,7843),(9426,7844),(9427,7845),(9430,7846),(9431,7847),(9435,7848),(9436,7849),(9437,7850),(9438,7851),(9439,7852),(9440,7853),(9441,7854),(9442,7855),(9443,7856),(9444,7857),(9445,7858),(9446,7859),(9447,7860),(9448,7861),(9450,7863),(9452,7866),(9453,7867),(9461,7868),(9462,7869),(9463,7870),(9464,7871),(9465,7872),(9467,7873),(9469,7874),(9471,7875),(9472,7876),(9484,7877),(9496,7878),(9509,7880),(9510,7881),(9518,7883),(9526,7886),(9527,7887),(9528,7888),(9529,7889),(9530,7890),(9531,7891),(9534,7892),(9535,7893),(9536,7894),(9537,7895),(9538,7896),(9540,7897),(9543,7898),(9544,7899),(9545,7900),(9546,7901),(9547,7902),(9548,7903),(9549,7904),(9553,7905),(9554,7906),(9558,7907),(9562,7908),(9563,7909),(9564,7910),(9568,7911),(9569,7912),(9573,7913),(9577,7914),(9579,7916),(9583,7917),(9584,7918),(9585,7919),(9592,7921),(9593,7922),(9595,7923),(9598,7924),(9599,7925),(9600,7927),(9604,7928),(9605,7930),(9606,7931),(9607,7932),(9608,7933),(9609,7934),(9611,7936),(9612,7938),(9613,7939),(9614,7940),(9615,7941),(9618,7942),(9619,7943),(9627,7944),(9628,7945),(9629,7946),(9633,7948),(9635,7951),(9637,7952),(9642,7953),(9647,7954),(9652,7955),(9660,7956),(9668,7957),(9673,7958),(9678,7959),(9683,7960),(9689,7961),(9693,7962),(9694,7963),(9695,7964),(9696,7965),(9697,7966),(9699,7968),(9700,7972),(9701,7973),(9702,7974),(9706,7975),(9707,7976),(9709,7977),(9710,7978),(9712,7980),(9713,7981),(9714,7982),(9715,7983),(9716,7984),(9717,7986),(9718,7987),(9719,7988),(9721,7989),(9722,7990),(9723,7991),(9724,7992),(9725,7993),(9728,7994),(9734,7995),(9735,7996),(9736,8000),(9737,8001),(9738,8002),(9739,8003),(9740,8004),(9741,8005),(9742,8006),(9743,8007),(9745,8008),(9747,8009),(9748,8011),(9749,8012),(9752,8013),(9753,8015),(9754,8016),(9755,8017),(9756,8018),(9757,8019),(9758,8020),(9759,8021),(9767,8022),(9768,8023),(9769,8024),(9772,8025),(9774,8026),(9775,8027),(9776,8028),(9777,8029),(9778,8030),(9779,8031),(9782,8032),(9783,8033),(9784,8034),(9785,8035),(9787,8036),(9790,8037),(9792,8038),(9795,8040),(9796,8041),(9797,8042),(9798,8043),(9799,8044),(9800,8045),(9801,8046),(9804,8047),(9805,8048),(9807,8050),(9808,8051),(9809,8052),(9810,8053),(9811,8054),(9812,8055),(9813,8056),(9814,8057),(9817,8058),(9819,8061),(9821,8063),(9822,8065),(9823,8066),(9824,8067),(9825,8068),(9827,8069),(9830,8070),(9831,8071),(9832,8072),(9834,8073),(9841,8074),(9842,8076),(9843,8077),(9844,8078),(9845,8079),(9846,8080),(9847,8081),(9848,8082),(9849,8083),(9850,8084),(9851,8085),(9852,8086),(9853,8087),(9855,8088),(9858,8089),(9862,8090),(9866,8091),(9867,8093),(9868,8094),(9870,8095),(9871,8096),(9872,8097),(9873,8098),(9874,8099),(9875,8100),(9878,8101),(9879,8102),(9880,8103),(9881,8108),(9882,8110),(9884,8113),(9886,8114),(9887,8115),(9889,8116),(9890,8117),(9891,8118),(9892,8119),(9893,8120),(9894,8121),(9895,8122),(9896,8123),(9897,8124),(9898,8125),(9899,8126),(9902,8127),(9903,8129),(9904,8130),(9905,8131),(9906,8132),(9907,8133),(9910,8134),(9911,8135),(9912,8137),(9913,8138),(9914,8139),(9915,8140),(9916,8141),(9917,8142),(9919,8143),(9920,8144),(9922,8148),(9924,8149),(9925,8150),(9926,8151),(9927,8152),(9928,8153),(9929,8154),(9930,8155),(9931,8156),(9932,8157),(9933,8158),(9935,8159),(9938,8160),(9939,8161),(9940,8162),(9941,8163),(9945,8164),(9946,8165),(9947,8166),(9951,8167),(9952,8168),(9953,8169),(9954,8171),(9955,8172),(9956,8174),(9957,8175),(9958,8176),(9959,8177),(9960,8178),(9963,8179),(9964,8180),(9965,8181),(9966,8182),(9967,8183),(9968,8184),(9969,8185),(9970,8186),(9972,8187),(9974,8188),(9975,8190),(9976,8191),(9977,8192),(9978,8193),(9979,8194),(9980,8195),(9981,8196),(9982,8197),(9983,8198),(9984,8199),(9986,8200),(9989,8201),(9990,8202),(9991,8203),(9992,8204),(9993,8205),(9997,8206),(9998,8207),(9999,8208),(10003,8209),(10004,8210),(10005,8211),(10006,8214),(10007,8215),(10008,8217),(10009,8218),(10010,8219),(10011,8220),(10012,8223),(10013,8224),(10014,8225),(10017,8227),(10018,8228),(10020,8230),(10021,8231),(10022,8232),(10023,8233),(10024,8234),(10026,8235),(10028,8236),(10029,8238),(10030,8239),(10031,8240),(10032,8241),(10033,8242),(10034,8243),(10035,8244),(10036,8245),(10037,8246),(10038,8247),(10039,8248),(10040,8249),(10041,8250),(10044,8251),(10047,8252),(10048,8254),(10049,8255),(10051,8256),(10052,8257),(10053,8258),(10054,8260),(10057,8261),(10058,8264),(10059,8265),(10061,8266),(10062,8272),(10063,8273),(10064,8274),(10065,8275),(10066,8276),(10067,8277),(10068,8278),(10069,8279),(10070,8280),(10071,8281),(10072,8282),(10073,8283),(10074,8284),(10075,8285),(10076,8286),(10080,8287),(10082,8288),(10083,8289),(10084,8290),(10087,8291),(10091,8292),(10092,8293),(10093,8294),(10098,8295),(10102,8296),(10103,8297),(10104,8298),(10109,8299),(10113,8300),(10114,8301),(10118,8302),(10123,8303),(10127,8304),(10130,8305),(10132,8307),(10137,8308),(10141,8310),(10142,8311),(10143,8313),(10144,8314),(10145,8315),(10146,8316),(10150,8317),(10151,8318),(10152,8319),(10153,8320),(10154,8321),(10157,8322),(10158,8323),(10159,8324),(10160,8325),(10161,8326),(10163,8327),(10164,8328),(10167,8329),(10168,8330),(10170,8331),(10171,8332),(10174,8333),(10175,8334),(10176,8335),(10179,8336),(10180,8337),(10183,8338),(10185,8340),(10188,8341),(10189,8343),(10190,8348),(10191,8349),(10192,8350),(10193,8351),(10194,8352),(10195,8353),(10196,8354),(10197,8355),(10198,8356),(10199,8358),(10201,8359),(10204,8360),(10205,8361),(10209,8362),(10210,8363),(10211,8364),(10212,8365),(10213,8366),(10214,8367),(10215,8368),(10216,8369),(10217,8370),(10218,8371),(10219,8372),(10220,8373),(10224,8374),(10226,8375),(10227,8376),(10230,8377),(10233,8379),(10234,8380),(10240,8381),(10241,8382),(10242,8383),(10243,8384),(10245,8385),(10247,8386),(10249,8387),(10250,8388),(10262,8389),(10274,8390),(10287,8392),(10288,8393),(10296,8395),(10304,8398),(10305,8399),(10306,8400),(10307,8401),(10308,8402),(10311,8403),(10312,8404),(10313,8405),(10315,8406),(10317,8407),(10322,8408),(10324,8410),(10326,8411),(10331,8412),(10336,8413),(10341,8414),(10349,8415),(10357,8416),(10362,8417),(10367,8418),(10372,8419),(10378,8420),(10382,8421),(10383,8422),(10384,8423),(10388,8424),(10393,8425),(10394,8426),(10400,8427),(10404,8428),(10407,8429),(10411,8430),(10412,8431),(10416,8432),(10422,8433),(10423,8434),(10425,8436),(10426,8440),(10427,8441),(10428,8443),(10429,8444),(10430,8445),(10431,8446),(10432,8447),(10433,8448),(10434,8449),(10435,8450),(10436,8451),(10437,8452),(10438,8453),(10439,8454),(10440,8455),(10441,8456),(10442,8457),(10444,8459),(10446,8463),(10447,8464),(10449,8467),(10450,8468),(10451,8469),(10452,8470),(10453,8471),(10454,8472),(10456,8473),(10458,8474),(10460,8475),(10461,8476),(10473,8477),(10485,8478),(10498,8480),(10499,8481),(10507,8483),(10515,8486),(10516,8487),(10517,8488),(10518,8490),(10519,8491),(10523,8492),(10535,8493),(10551,8494),(10564,8495),(10566,8497),(10567,8498),(10571,8499),(10583,8500),(10599,8501),(10612,8502),(10614,8504),(10615,8505),(10627,8506),(10643,8507),(10656,8508),(10658,8510),(10659,8511),(10667,8512),(10668,8513),(10672,8514),(10677,8515),(10678,8516),(10681,8518),(10683,8521),(10684,8522),(10692,8523),(10696,8524),(10698,8526),(10699,8527),(10707,8528),(10719,8529),(10731,8530),(10748,8531),(10750,8533),(10751,8534),(10759,8535),(10771,8536),(10788,8537),(10790,8539),(10791,8540),(10808,8541),(10810,8543),(10811,8544),(10823,8545),(10840,8546),(10843,8549),(10855,8550),(10872,8551),(10874,8553),(10875,8557),(10876,8558),(10877,8559),(10878,8560),(10879,8561),(10880,8562),(10881,8563),(10883,8564),(10885,8565),(10886,8567),(10887,8568),(10890,8569),(10891,8571),(10892,8572),(10893,8573),(10894,8574),(10895,8575),(10896,8576),(10897,8577),(10905,8578),(10906,8579),(10907,8580),(10908,8581),(10910,8582),(10911,8583),(10912,8584),(10913,8585),(10914,8586),(10915,8587),(10918,8588),(10919,8589),(10920,8590),(10921,8591),(10923,8592),(10925,8593),(10927,8594),(10930,8596),(10931,8597),(10932,8598),(10933,8599),(10934,8600),(10935,8601),(10936,8602),(10938,8603),(10939,8604),(10941,8606),(10942,8607),(10943,8608),(10944,8609),(10945,8610),(10946,8611),(10947,8612),(10948,8613),(10950,8614),(10952,8617),(10954,8619),(10955,8621),(10956,8622),(10957,8623),(10959,8624),(10962,8625),(10963,8626),(10964,8627),(10965,8628),(10966,8629),(10970,8630),(10971,8631),(10972,8632),(10976,8633),(10977,8634),(10978,8635),(10979,8640),(10980,8643),(10981,8644),(10982,8645),(10984,8648),(10986,8649),(10987,8650),(10988,8651),(10989,8652),(10990,8653),(10991,8654),(10992,8655),(10993,8656),(10994,8657),(10996,8659),(10997,8660),(10998,8662),(10999,8663),(11000,8664),(11001,8665),(11002,8666),(11003,8667),(11004,8669),(11005,8671),(11006,8672),(11007,8673),(11008,8674),(11009,8675),(11011,8677),(11013,8685),(11014,8686),(11015,8687),(11016,8688),(11017,8689),(11018,8690),(11019,8692),(11021,8693),(11022,8694),(11023,8695),(11025,8698),(11026,8699),(11029,8700),(11032,8701),(11035,8702),(11038,8703),(11040,8706),(11041,8707),(11042,8708),(11043,8709),(11045,8710),(11046,8711),(11048,8712),(11050,8714),(11052,8717),(11053,8718),(11054,8719),(11055,8720),(11057,8721),(11058,8722),(11059,8724),(11061,8727),(11062,8728),(11063,8729),(11064,8730),(11066,8731),(11067,8732),(11068,8734),(11070,8737),(11071,8738),(11072,8739),(11073,8740),(11075,8741),(11076,8742),(11078,8743),(11081,8744),(11082,8746),(11084,8750),(11085,8751),(11086,8752),(11087,8753),(11090,8754),(11091,8755),(11092,8756),(11093,8757),(11094,8758),(11095,8759),(11096,8760),(11097,8761),(11099,8763),(11100,8764),(11101,8765),(11102,8766),(11105,8767),(11106,8768),(11107,8770),(11108,8772),(11109,8773),(11110,8774),(11111,8775),(11112,8776),(11113,8777),(11115,8778),(11118,8779),(11119,8780),(11120,8782),(11123,8783),(11125,8785),(11126,8786),(11129,8787),(11130,8788),(11131,8790),(11136,8791),(11137,8793),(11138,8794),(11139,8795),(11142,8799),(11145,8800),(11146,8801),(11147,8802),(11148,8803),(11149,8804),(11150,8805),(11151,8806),(11156,8807),(11157,8808),(11158,8809),(11159,8810),(11165,8811),(11167,8812),(11168,8813),(11169,8814),(11171,8816),(11173,8817),(11174,8818),(11175,8820),(11176,8821),(11177,8822),(11178,8823),(11179,8824),(11180,8825),(11182,8826),(11183,8827),(11185,8829),(11187,8830),(11188,8831),(11189,8832),(11190,8833),(11191,8835),(11194,8836),(11195,8838),(11199,8841),(11200,8842),(11201,8843),(11202,8844),(11203,8845),(11205,8846),(11207,8847),(11209,8851),(11213,8852),(11214,8853),(11215,8854),(11216,8855),(11217,8856),(11218,8857),(11219,8858),(11220,8859),(11221,8860),(11222,8861),(11223,8862),(11228,8863),(11229,8864),(11230,8865),(11231,8866),(11237,8867),(11239,8868),(11240,8869),(11241,8870),(11243,8872),(11245,8873),(11246,8874),(11247,8876),(11248,8877),(11249,8878),(11250,8879),(11251,8880),(11254,8881),(11255,8883),(11256,8884),(11257,8885),(11258,8886),(11259,8887),(11260,8888),(11261,8889),(11265,8890),(11266,8891),(11267,8892),(11269,8894),(11270,8895),(11271,8896),(11272,8897),(11273,8898),(11274,8899),(11275,8900),(11276,8901),(11277,8902),(11278,8903),(11279,8904),(11280,8905),(11282,8906),(11283,8907),(11284,8908),(11286,8909),(11287,8910),(11288,8911),(11289,8912),(11290,8914),(11291,8915),(11292,8916),(11294,8918),(11295,8919),(11296,8920),(11297,8921),(11298,8922),(11299,8923),(11300,8924),(11301,8925),(11302,8926),(11303,8927),(11304,8928),(11305,8929),(11306,8930),(11307,8931),(11308,8932),(11309,8933),(11310,8934),(11311,8935),(11312,8936),(11313,8937),(11314,8938),(11315,8939),(11316,8940),(11317,8941),(11319,8942),(11321,8943),(11324,8944),(11325,8945),(11326,8946),(11330,8947),(11333,8948),(11334,8949),(11335,8950),(11337,8951),(11339,8952),(11340,8954),(11341,8955),(11342,8956),(11343,8957),(11344,8958),(11345,8959),(11346,8960),(11348,8961),(11351,8962),(11352,8963),(11354,8964),(11355,8965),(11356,8966),(11358,8968),(11359,8970),(11360,8972),(11363,8973),(11364,8974),(11365,8975),(11366,8976),(11370,8977),(11373,8978),(11376,8980),(11378,8984),(11380,8985),(11384,8988),(11385,8989),(11386,8990),(11387,8991),(11388,8992),(11389,8993),(11390,8994),(11391,8995),(11393,8996),(11396,8997),(11397,8998),(11398,8999),(11399,9000),(11400,9001),(11401,9002),(11404,9003),(11405,9006),(11406,9007),(11407,9008),(11408,9009),(11409,9010),(11410,9011),(11411,9013),(11412,9014),(11414,9016),(11415,9019),(11416,9020),(11417,9021),(11421,9022),(11422,9023),(11425,9024),(11426,9025),(11427,9026),(11428,9027),(11432,9029),(11434,9030),(11437,9031),(11438,9034),(11439,9035),(11442,9036),(11443,9038),(11444,9039),(11445,9040),(11446,9041),(11447,9042),(11448,9043),(11449,9044),(11450,9045),(11451,9046),(11453,9047),(11455,9048),(11457,9049),(11460,9050),(11461,9051),(11462,9052),(11463,9053),(11464,9054),(11469,9055),(11472,9056),(11473,9057),(11474,9058),(11476,9059),(11479,9060),(11480,9062),(11481,9063),(11482,9064),(11483,9065),(11484,9066),(11485,9067),(11486,9068),(11488,9069),(11491,9070),(11492,9071),(11494,9072),(11495,9073),(11496,9074),(11498,9076),(11499,9078),(11500,9080),(11502,9081),(11505,9082),(11506,9083),(11507,9084),(11508,9085),(11509,9086),(11510,9087),(11515,9088),(11518,9089),(11522,9091),(11524,9095),(11526,9096),(11528,9097),(11531,9098),(11532,9099),(11533,9101),(11534,9102),(11535,9103),(11536,9104),(11537,9105),(11539,9106),(11542,9107),(11543,9108),(11544,9109),(11548,9110),(11549,9111),(11552,9112),(11554,9113),(11557,9114),(11558,9115),(11560,9117),(11561,9118),(11565,9119),(11568,9120),(11569,9121),(11570,9123),(11571,9124),(11572,9125),(11573,9126),(11574,9127),(11576,9128),(11579,9129),(11580,9130),(11581,9131),(11582,9132),(11583,9133),(11584,9134),(11585,9135),(11586,9136),(11587,9137),(11590,9138),(11591,9139),(11595,9141),(11597,9145),(11598,9146),(11599,9147),(11600,9148),(11602,9151),(11605,9152),(11608,9153),(11609,9154),(11610,9156),(11611,9157),(11614,9158),(11615,9160),(11617,9161),(11621,9164),(11623,9165),(11624,9166),(11625,9167),(11626,9168),(11627,9169),(11628,9170),(11629,9171),(11632,9172),(11633,9173),(11636,9174),(11639,9175),(11640,9176),(11642,9178),(11643,9179),(11644,9180),(11645,9181),(11646,9183),(11647,9184),(11648,9185),(11649,9186),(11651,9189),(11652,9190),(11654,9191),(11656,9192),(11657,9193),(11658,9194),(11659,9195),(11660,9196),(11662,9197),(11664,9198),(11666,9199),(11667,9201),(11669,9204),(11670,9205),(11671,9206),(11672,9207),(11673,9208),(11674,9209),(11676,9210),(11678,9211),(11679,9213),(11680,9215),(11682,9216),(11683,9217),(11684,9218),(11685,9219),(11686,9220),(11688,9221),(11690,9222),(11692,9223),(11694,9224),(11695,9226),(11697,9229),(11698,9230),(11699,9231),(11700,9232),(11701,9233),(11702,9234),(11703,9235),(11704,9236),(11705,9237),(11706,9238),(11708,9239),(11709,9240),(11710,9241),(11711,9243),(11712,9244),(11713,9245),(11714,9247),(11715,9248),(11716,9249),(11717,9250),(11719,9251),(11720,9252),(11721,9253),(11723,9256),(11724,9257),(11725,9258),(11726,9260),(11727,9261),(11728,9263),(11730,9266),(11731,9267),(11732,9268),(11733,9269),(11734,9270),(11735,9271),(11736,9272),(11737,9273),(11743,9274),(11749,9275),(11753,9276),(11754,9277),(11755,9278),(11756,9279),(11757,9280),(11758,9282),(11759,9283),(11760,9284),(11761,9286),(11762,9287),(11763,9288),(11764,9289),(11765,9290),(11766,9292),(11767,9293),(11768,9294),(11769,9295),(11770,9296),(11771,9297),(11772,9298),(11775,9299),(11778,9300),(11779,9302),(11781,9304),(11782,9306),(11785,9308),(11786,9310),(11788,9313),(11789,9314),(11791,9315),(11792,9316),(11793,9317),(11794,9318),(11796,9319),(11798,9320),(11800,9324),(11801,9325),(11802,9326),(11803,9327),(11804,9328),(11805,9329),(11807,9330),(11809,9331),(11810,9333),(11811,9335),(11814,9336),(11815,9337),(11818,9338),(11821,9339),(11822,9341),(11823,9342),(11826,9343),(11827,9345),(11828,9346),(11830,9347),(11833,9348),(11835,9349),(11836,9351),(11838,9352),(11841,9355),(11843,9356),(11844,9357),(11845,9358),(11846,9359),(11847,9360),(11848,9361),(11851,9363),(11852,9364),(11853,9365),(11854,9366),(11855,9367),(11857,9368),(11859,9373),(11861,9374),(11862,9375),(11863,9376),(11866,9377),(11869,9378),(11870,9380),(11871,9381),(11872,9382),(11873,9383),(11874,9384),(11875,9385),(11876,9386),(11877,9387),(11878,9388),(11879,9389),(11880,9390),(11882,9391),(11883,9392),(11884,9393),(11885,9394),(11886,9395),(11887,9396),(11888,9397),(11889,9398),(11890,9399),(11891,9400),(11892,9401),(11893,9402),(11894,9403),(11895,9404),(11896,9405),(11897,9406),(11898,9407),(11899,9408),(11900,9409),(11902,9410),(11903,9411),(11904,9412),(11905,9413),(11907,9415),(11908,9416),(11910,9417),(11911,9418),(11912,9419),(11913,9420),(11914,9423),(11915,9426),(11916,9427),(11917,9428),(11918,9429),(11919,9430),(11920,9431),(11921,9432),(11922,9433),(11923,9434),(11924,9435),(11925,9436),(11927,9437),(11928,9438),(11929,9439),(11931,9440),(11932,9441),(11933,9442),(11934,9443),(11935,9444),(11936,9445),(11937,9446),(11938,9447),(11939,9448),(11940,9451),(11941,9452),(11942,9453),(11943,9454),(11944,9455),(11945,9456),(11946,9459),(11947,9460),(11948,9461),(11949,9462),(11950,9463),(11953,9464),(11954,9465),(11955,9466),(11956,9467),(11957,9468),(11960,9470),(11962,9472),(11964,9473),(11965,9474),(11969,9475),(11972,9476),(11973,9477),(11976,9478),(11981,9479),(11982,9481),(11986,9482),(11990,9483),(11994,9484),(11997,9485),(11998,9486),(12001,9487),(12006,9488),(12007,9490),(12011,9491),(12012,9492),(12013,9493),(12014,9494),(12018,9495),(12019,9496),(12020,9497),(12022,9498),(12023,9499),(12024,9500),(12028,9501),(12029,9502),(12030,9503),(12034,9504),(12038,9505),(12043,9506),(12045,9507),(12046,9509),(12050,9510),(12051,9511),(12052,9512),(12054,9513),(12056,9514),(12057,9515),(12059,9516),(12061,9519),(12062,9520),(12064,9521),(12065,9522),(12066,9523),(12067,9524),(12068,9525),(12069,9526),(12070,9527),(12073,9528),(12075,9530),(12078,9531),(12079,9532),(12080,9533),(12083,9534),(12084,9536),(12086,9537),(12087,9538),(12089,9539),(12090,9540),(12091,9541),(12092,9542),(12093,9543),(12094,9544),(12095,9545),(12096,9546),(12097,9547),(12098,9548),(12099,9549),(12100,9551),(12101,9553),(12102,9554),(12103,9555),(12104,9556),(12105,9557),(12106,9558),(12108,9560),(12109,9563),(12110,9564),(12111,9565),(12112,9566),(12113,9567),(12114,9568),(12115,9569),(12116,9570),(12117,9572),(12118,9575),(12119,9576),(12120,9577),(12122,9579),(12123,9580),(12124,9581),(12125,9582),(12128,9583),(12129,9585),(12130,9588),(12131,9589),(12132,9590),(12133,9591),(12134,9592),(12135,9593),(12137,9594),(12139,9595),(12140,9597),(12141,9599),(12142,9600),(12143,9601),(12144,9602),(12145,9603),(12146,9604),(12150,9605),(12151,9606),(12153,9607),(12154,9608),(12155,9609),(12159,9610),(12160,9611),(12161,9612),(12165,9613),(12166,9614),(12167,9615),(12169,9616),(12170,9618),(12171,9619),(12172,9620),(12173,9621),(12174,9622),(12175,9623),(12176,9624),(12177,9625),(12178,9626),(12179,9627),(12180,9628),(12181,9629),(12182,9630),(12185,9631),(12187,9633),(12188,9634),(12190,9635),(12191,9636),(12192,9637),(12193,9638),(12194,9639),(12195,9640),(12196,9641),(12197,9642),(12198,9643),(12199,9644),(12200,9645),(12201,9646),(12202,9647),(12203,9648),(12206,9649),(12209,9651),(12211,9653),(12212,9654),(12214,9655),(12215,9656),(12216,9657),(12217,9658),(12218,9659),(12219,9660),(12220,9661),(12221,9663),(12222,9664),(12223,9665),(12224,9666),(12225,9667),(12226,9668),(12227,9669),(12229,9671),(12230,9672),(12231,9673),(12232,9674),(12233,9675),(12234,9676),(12237,9677),(12240,9679),(12242,9681),(12243,9682),(12245,9683),(12246,9684),(12247,9685),(12248,9686),(12249,9687),(12250,9688),(12251,9689),(12252,9690),(12253,9692),(12254,9693),(12255,9694),(12256,9695),(12257,9698),(12258,9699),(12259,9700),(12260,9701),(12261,9702),(12262,9703),(12263,9704),(12266,9706),(12267,9707),(12269,9708),(12272,9709),(12273,9710),(12274,9711),(12275,9712),(12276,9713),(12277,9715),(12280,9716),(12281,9717),(12284,9718),(12285,9719),(12288,9721),(12289,9722),(12294,9723),(12299,9725),(12301,9728),(12302,9729),(12303,9730),(12304,9732),(12305,9734),(12306,9735),(12307,9738),(12308,9739),(12309,9740),(12310,9741),(12311,9742),(12312,9743),(12313,9744),(12314,9745),(12315,9746),(12316,9747),(12317,9748),(12318,9749),(12319,9750),(12320,9751),(12321,9752),(12322,9753),(12323,9754),(12327,9755),(12328,9756),(12331,9757),(12332,9758),(12334,9759),(12335,9760),(12336,9761),(12337,9762),(12341,9763),(12342,9764),(12344,9765),(12345,9766),(12346,9767),(12347,9768),(12348,9769),(12349,9770),(12350,9771),(12351,9772),(12352,9773),(12353,9774),(12354,9777),(12355,9778),(12356,9779),(12357,9780),(12358,9783),(12359,9784),(12360,9785),(12361,9786),(12362,9787),(12363,9788),(12364,9789),(12365,9790),(12366,9791),(12367,9792),(12368,9793),(12369,9794),(12372,9795),(12374,9796),(12375,9797),(12376,9798),(12377,9799),(12378,9802),(12379,9803),(12380,9804),(12381,9805),(12382,9806),(12383,9807),(12384,9808),(12385,9809),(12386,9810),(12387,9811),(12388,9812),(12389,9813),(12392,9814),(12393,9815),(12394,9817),(12395,9818),(12396,9819),(12397,9820),(12398,9822),(12399,9823),(12400,9824),(12401,9825),(12402,9827),(12403,9828),(12404,9829),(12405,9830),(12406,9831),(12407,9832),(12408,9833),(12409,9834),(12410,9835),(12413,9836),(12415,9837),(12416,9839),(12417,9840),(12418,9842),(12419,9844),(12420,9845),(12421,9846),(12422,9847),(12423,9848),(12424,9849),(12427,9850),(12428,9851),(12429,9852),(12430,9853),(12431,9855),(12432,9857),(12433,9858),(12434,9860),(12438,9861),(12443,9862),(12445,9863),(12446,9865),(12447,9867),(12448,9868),(12449,9869),(12450,9870),(12451,9871),(12452,9872),(12456,9873),(12457,9874),(12458,9875),(12459,9878),(12460,9879),(12463,9880),(12466,9881),(12469,9883),(12470,9886),(12471,9887),(12472,9888),(12476,9889),(12477,9890),(12478,9891),(12482,9893),(12483,9894),(12485,9895),(12486,9896),(12487,9897),(12488,9898),(12489,9899),(12490,9900),(12491,9901),(12492,9902),(12493,9903),(12494,9904),(12495,9905),(12496,9906),(12497,9907),(12498,9908),(12501,9909),(12503,9911),(12504,9912),(12505,9913),(12506,9916),(12507,9917),(12508,9918),(12509,9920),(12510,9921),(12511,9922),(12512,9923),(12513,9924),(12514,9925),(12519,9926),(12521,9927),(12522,9929),(12523,9930),(12525,9932),(12526,9933),(12530,9934),(12532,9935),(12533,9936),(12534,9937),(12535,9938),(12536,9939),(12537,9940),(12538,9941),(12543,9942),(12546,9943),(12547,9945),(12549,9947),(12550,9948),(12551,9949),(12552,9950),(12553,9951),(12554,9952),(12555,9953),(12560,9954),(12561,9955),(12563,9956),(12564,9957),(12565,9959),(12566,9961),(12568,9965),(12569,9966),(12573,9967),(12575,9968),(12576,9969),(12580,9971),(12581,9972),(12582,9973),(12583,9974),(12585,9975),(12586,9976),(12587,9978),(12588,9981),(12589,9982),(12590,9983),(12591,9984),(12592,9985),(12596,9986),(12597,9987),(12600,9988),(12601,9989),(12604,9990),(12607,9991),(12608,9993),(12609,9994),(12610,9996),(12611,9997),(12613,9998),(12614,9999),(12615,10000),(12616,10001),(12619,10002),(12620,10003),(12624,10005),(12625,10007),(12626,10010),(12627,10011),(12628,10012),(12629,10013),(12630,10014),(12631,10015),(12632,10016),(12633,10017),(12634,10020),(12635,10021),(12636,10022),(12637,10023),(12638,10024),(12639,10025),(12641,10026),(12642,10029),(12643,10030),(12644,10031),(12645,10032),(12646,10033),(12647,10034),(12648,10035),(12653,10037),(12655,10039),(12656,10042),(12657,10043),(12659,10047),(12660,10048),(12661,10049),(12662,10050),(12663,10051),(12664,10052),(12665,10053),(12666,10054),(12668,10055),(12669,10057),(12670,10058),(12671,10059),(12672,10060),(12673,10061),(12675,10063),(12676,10065),(12677,10067),(12678,10069),(12681,10072),(12685,10073),(12686,10074),(12689,10075),(12690,10076),(12691,10077),(12692,10079),(12693,10080),(12694,10081),(12695,10082),(12696,10083),(12698,10084),(12700,10085),(12702,10086),(12703,10088),(12704,10089),(12705,10090),(12706,10091),(12707,10092),(12708,10093),(12709,10094),(12710,10096),(12711,10097),(12713,10099),(12714,10100),(12715,10101),(12716,10102),(12717,10103),(12718,10105),(12719,10106),(12720,10107),(12721,10108),(12726,10109),(12727,10110),(12728,10111),(12729,10112),(12735,10113),(12737,10114),(12738,10115),(12739,10116),(12741,10118),(12743,10119),(12744,10120),(12745,10123),(12746,10124),(12747,10125),(12748,10126),(12749,10127),(12750,10128),(12751,10129),(12752,10130),(12753,10131),(12754,10132),(12755,10133),(12756,10134),(12757,10135),(12758,10136),(12759,10137),(12760,10138),(12761,10139),(12762,10140),(12763,10141),(12764,10143),(12769,10144),(12770,10145),(12771,10146),(12772,10147),(12778,10148),(12781,10149),(12782,10150),(12783,10151),(12784,10152),(12785,10154),(12786,10155),(12787,10156),(12788,10157),(12789,10158),(12790,10159),(12792,10160),(12793,10161),(12795,10163),(12797,10164),(12798,10165),(12799,10166),(12800,10167),(12801,10168),(12802,10169),(12803,10170),(12804,10171),(12805,10172),(12806,10174),(12807,10175),(12808,10176),(12809,10177),(12810,10178),(12811,10180),(12812,10181),(12813,10182),(12814,10183),(12815,10184),(12816,10185),(12817,10187),(12820,10188),(12821,10191),(12822,10194),(12823,10195),(12824,10196),(12825,10197),(12826,10198),(12827,10199),(12828,10200),(12829,10201),(12830,10202),(12835,10203),(12836,10204),(12837,10205),(12838,10206),(12844,10207),(12846,10208),(12847,10209),(12848,10210),(12850,10212),(12852,10213),(12853,10214),(12854,10216),(12855,10217),(12856,10218),(12857,10219),(12858,10220),(12859,10221),(12861,10222),(12862,10223),(12864,10225),(12866,10226),(12867,10227),(12868,10228),(12869,10229),(12870,10230),(12871,10231),(12872,10232),(12873,10233),(12874,10235),(12875,10236),(12876,10237),(12877,10238),(12878,10239),(12879,10240),(12880,10241),(12881,10242),(12882,10243),(12883,10245),(12884,10247),(12887,10248),(12888,10250),(12889,10254),(12890,10255),(12891,10256),(12892,10257),(12893,10258),(12894,10259),(12895,10260),(12896,10261),(12897,10262),(12898,10263),(12899,10264),(12900,10265),(12901,10266),(12902,10267),(12905,10268),(12907,10270),(12908,10272),(12909,10273),(12910,10274),(12911,10275),(12912,10276),(12913,10277),(12915,10278),(12916,10279),(12917,10280),(12922,10281),(12924,10282),(12925,10283),(12926,10284),(12927,10285),(12928,10286),(12929,10287),(12930,10288),(12931,10289),(12932,10290),(12935,10291),(12938,10292),(12943,10294),(12945,10297),(12948,10298),(12949,10299),(12950,10300),(12953,10301),(12954,10302),(12955,10303),(12957,10304),(12958,10306),(12960,10307),(12961,10308),(12962,10309),(12963,10310),(12964,10311),(12965,10312),(12966,10313),(12967,10314),(12968,10315),(12969,10316),(12970,10317),(12971,10318),(12972,10319),(12973,10320),(12974,10321),(12975,10322),(12976,10324),(12977,10325),(12980,10326),(12984,10327),(12986,10328),(12989,10329),(12990,10330),(12991,10331),(12992,10332),(12993,10333),(12994,10334),(12995,10335),(12999,10336),(13000,10337),(13008,10339),(13010,10343),(13013,10344),(13014,10346),(13015,10347),(13016,10350),(13017,10351),(13018,10352),(13019,10353),(13020,10354),(13022,10355),(13024,10356),(13025,10357),(13026,10358),(13027,10359),(13028,10360),(13029,10361),(13030,10362),(13033,10363),(13036,10364),(13037,10365),(13038,10366),(13039,10367),(13042,10368),(13045,10370),(13046,10371),(13047,10372),(13048,10373),(13051,10374),(13052,10376),(13053,10378),(13054,10379),(13055,10380),(13057,10381),(13058,10383),(13059,10384),(13060,10385),(13061,10387),(13062,10388),(13063,10389),(13064,10390),(13069,10391),(13070,10392),(13071,10393),(13073,10394),(13074,10396),(13075,10397),(13076,10398),(13077,10399),(13078,10400),(13079,10401),(13080,10402),(13081,10403),(13082,10404),(13083,10405),(13084,10406),(13085,10407),(13086,10409),(13087,10410),(13088,10411),(13089,10412),(13090,10413),(13091,10414),(13092,10415),(13093,10416),(13094,10418),(13095,10419),(13096,10420),(13097,10421),(13098,10422),(13099,10423),(13100,10424),(13101,10425),(13102,10426),(13103,10427),(13104,10429),(13105,10430),(13106,10431),(13107,10432),(13108,10433),(13109,10434),(13110,10435),(13111,10437),(13112,10438),(13113,10439),(13114,10440),(13115,10441),(13116,10444),(13117,10445),(13118,10446),(13119,10447),(13121,10449),(13125,10451),(13126,10452),(13127,10453),(13128,10454),(13129,10455),(13130,10456),(13131,10457),(13132,10458),(13134,10459),(13135,10460),(13136,10461),(13137,10462),(13138,10463),(13139,10464),(13140,10466),(13142,10467),(13143,10468),(13144,10469),(13145,10470),(13146,10471),(13147,10472),(13150,10473),(13153,10474),(13154,10475),(13155,10476),(13158,10477),(13161,10478),(13162,10480),(13163,10481),(13164,10482),(13165,10483),(13166,10484),(13167,10485),(13168,10486),(13169,10487),(13170,10488),(13171,10489),(13172,10490),(13173,10491),(13174,10492),(13175,10493),(13176,10494),(13177,10495),(13178,10496),(13179,10497),(13180,10498),(13181,10499),(13182,10500),(13183,10501),(13184,10502),(13185,10503),(13187,10505),(13188,10506),(13189,10507),(13190,10508),(13191,10509),(13192,10510),(13193,10511),(13194,10512),(13195,10514),(13196,10516),(13197,10518),(13198,10519),(13199,10520),(13200,10521),(13201,10522),(13202,10523),(13203,10524),(13204,10525),(13208,10526),(13209,10527),(13210,10528),(13214,10529),(13216,10531),(13217,10534),(13218,10535),(13219,10536),(13220,10537),(13221,10538),(13222,10539),(13226,10540),(13227,10541),(13228,10542),(13229,10543),(13230,10544),(13231,10545),(13232,10547),(13233,10548),(13234,10549),(13237,10550),(13240,10552),(13241,10553),(13242,10554),(13243,10555),(13245,10556),(13246,10557),(13249,10558),(13250,10559),(13251,10560),(13252,10561),(13253,10562),(13255,10563),(13256,10564),(13259,10565),(13260,10567),(13261,10568),(13262,10569),(13263,10570),(13264,10571),(13267,10572),(13268,10573),(13269,10575),(13271,10576),(13273,10579),(13274,10580),(13275,10581),(13276,10582),(13277,10583),(13278,10584),(13279,10585),(13284,10586),(13285,10587),(13286,10588),(13292,10589),(13294,10590),(13295,10591),(13296,10592),(13298,10594),(13300,10595),(13301,10596),(13302,10599),(13303,10600),(13304,10601),(13305,10602),(13306,10603),(13307,10604),(13308,10605),(13309,10606),(13312,10607),(13315,10608),(13320,10610),(13321,10612),(13324,10613),(13325,10615),(13326,10616),(13327,10617),(13328,10618),(13329,10619),(13330,10620),(13331,10621),(13335,10622),(13336,10623),(13337,10624),(13339,10626),(13340,10627),(13341,10628),(13342,10629),(13343,10630),(13344,10631),(13345,10632),(13346,10633),(13347,10634),(13348,10635),(13349,10636),(13350,10637),(13352,10638),(13353,10639),(13354,10640),(13356,10641),(13357,10642),(13358,10643),(13359,10644),(13360,10646),(13361,10647),(13362,10648),(13364,10650),(13365,10651),(13366,10652),(13369,10653),(13373,10654),(13375,10655),(13376,10656),(13377,10657),(13378,10658),(13379,10659),(13380,10660),(13381,10661),(13382,10662),(13383,10663),(13384,10664),(13385,10665),(13387,10666),(13390,10667),(13391,10668),(13393,10669),(13394,10670),(13396,10672),(13397,10675),(13398,10676),(13399,10677),(13400,10678),(13402,10679),(13404,10681),(13405,10682),(13406,10683),(13407,10684),(13410,10685),(13411,10688),(13413,10689),(13414,10690),(13415,10691),(13416,10692),(13417,10693),(13418,10694),(13419,10695),(13420,10696),(13421,10697),(13424,10698),(13425,10699),(13426,10700),(13427,10701),(13428,10702),(13429,10703),(13430,10704),(13431,10705),(13432,10706),(13433,10707),(13434,10708),(13435,10709),(13437,10711),(13438,10712),(13439,10713),(13440,10714),(13441,10715),(13442,10716),(13443,10717),(13444,10718),(13445,10719),(13446,10720),(13447,10721),(13448,10722),(13449,10723),(13450,10724),(13451,10725),(13452,10727),(13453,10728),(13456,10729),(13457,10730),(13458,10731),(13459,10732),(13460,10733),(13461,10734),(13462,10735),(13463,10736),(13464,10737),(13465,10738),(13466,10739),(13467,10740),(13468,10741),(13469,10742),(13470,10743),(13471,10744),(13472,10745),(13476,10746),(13477,10747),(13478,10748),(13479,10749),(13483,10750),(13486,10751),(13487,10752),(13488,10753),(13490,10754),(13493,10755),(13494,10757),(13495,10758),(13496,10759),(13497,10760),(13498,10761),(13502,10762),(13505,10763),(13509,10765),(13510,10768),(13511,10769),(13512,10770),(13516,10771),(13517,10772),(13518,10773),(13519,10774),(13520,10775),(13522,10777),(13523,10778),(13524,10780),(13527,10782),(13528,10783),(13529,10784),(13531,10785),(13534,10786),(13535,10787),(13536,10788),(13538,10790),(13539,10791),(13540,10793),(13541,10797),(13544,10798),(13545,10800),(13546,10803),(13547,10804),(13548,10805),(13549,10806),(13552,10807),(13553,10808),(13555,10809),(13559,10815),(13560,10816),(13562,10817),(13564,10818),(13565,10819),(13568,10820),(13569,10822),(13570,10823),(13571,10824),(13575,10825),(13576,10834),(13577,10835),(13578,10836),(13583,10837),(13584,10841),(13585,10843),(13587,10846),(13588,10847),(13590,10848),(13592,10849),(13594,10850),(13596,10851),(13598,10854),(13600,10855),(13601,10856),(13602,10857),(13603,10858),(13604,10859),(13606,10860),(13607,10862),(13608,10863),(13609,10864),(13611,10865),(13613,10866),(13614,10868),(13615,10869),(13617,10870),(13618,10871),(13621,10872),(13622,10874),(13624,10875),(13625,10877),(13626,10878),(13627,10879),(13629,10880),(13630,10881),(13633,10882),(13635,10883),(13637,10884),(13638,10885),(13639,10886),(13641,10887),(13643,10889),(13644,10891),(13645,10892),(13646,10893),(13647,10894),(13649,10895),(13650,10897),(13652,10898),(13653,10899),(13654,10900),(13656,10901),(13658,10903),(13659,10904),(13661,10905),(13663,10906),(13665,10908),(13666,10909),(13667,10910),(13670,10912),(13671,10914),(13673,10918),(13674,10919),(13676,10920),(13677,10921),(13678,10922),(13679,10923),(13680,10924),(13681,10925),(13682,10926),(13683,10927),(13684,10928),(13685,10929),(13686,10930),(13687,10931),(13688,10932),(13689,10933),(13690,10934),(13691,10935),(13692,10936),(13693,10937),(13695,10939),(13696,10941),(13697,10942),(13698,10943),(13699,10944),(13700,10945),(13701,10946),(13702,10947),(13703,10948),(13704,10949),(13705,10950),(13706,10951),(13707,10952),(13708,10953),(13709,10954),(13710,10955),(13711,10956),(13712,10957),(13713,10958),(13714,10959),(13715,10960),(13716,10961),(13717,10962),(13718,10963),(13719,10964),(13720,10965),(13721,10966),(13722,10967),(13724,10969),(13725,10970),(13726,10971),(13727,10972),(13728,10973),(13729,10974),(13730,10976),(13731,10977),(13732,10978),(13733,10979),(13734,10980),(13735,10981),(13736,10982),(13737,10983),(13738,10984),(13739,10985),(13740,10986),(13741,10987),(13742,10988),(13743,10989),(13744,10990),(13745,10991),(13746,10992),(13747,10993),(13748,10994),(13749,10995),(13750,10996),(13751,10997),(13752,10998),(13753,10999),(13754,11000),(13755,11001),(13756,11002),(13757,11003),(13758,11004),(13759,11005),(13760,11006),(13761,11007),(13762,11008),(13763,11009),(13764,11010),(13765,11011),(13766,11012),(13767,11013),(13768,11014),(13769,11015),(13770,11016),(13771,11017),(13772,11018),(13773,11019),(13774,11020),(13775,11021),(13776,11022),(13777,11023),(13778,11024),(13779,11025),(13780,11026),(13781,11027),(13782,11028),(13783,11029),(13784,11030),(13785,11031),(13786,11032),(13787,11033),(13788,11034),(13789,11035),(13790,11036),(13791,11037),(13792,11038),(13793,11039),(13794,11040),(13795,11041),(13796,11042),(13797,11043),(13798,11044),(13799,11045),(13800,11046),(13801,11047),(13802,11048),(13803,11049),(13804,11050),(13805,11051),(13806,11052),(13807,11053),(13808,11054),(13809,11055),(13810,11056),(13811,11057),(13812,11058),(13813,11059),(13814,11060),(13815,11061),(13816,11062),(13817,11063),(13818,11064),(13819,11065),(13820,11066),(13821,11067),(13822,11068),(13823,11069),(13824,11070),(13825,11071),(13826,11072),(13827,11073),(13828,11074),(13829,11075),(13830,11076),(13831,11077),(13832,11078),(13833,11079),(13834,11080),(13835,11081),(13836,11082),(13837,11083),(13838,11084),(13839,11085),(13840,11086),(13841,11087),(13842,11088),(13843,11089),(13844,11090),(13845,11091),(13846,11092),(13847,11093),(13848,11094),(13849,11095),(13850,11096),(13851,11097),(13852,11098),(13853,11099),(13854,11100),(13855,11101),(13856,11102),(13857,11103),(13858,11104),(13859,11105),(13860,11106),(13861,11107),(13862,11108),(13863,11109),(13864,11110),(13865,11111),(13866,11112),(13868,11115),(13869,11116),(13870,11117),(13871,11118),(13872,11119),(13873,11120),(13874,11121),(13875,11122),(13876,11123),(13877,11124),(13883,11125),(13884,11126),(13885,11127),(13886,11128),(13887,11129),(13888,11130),(13889,11131),(13890,11132),(13891,11133),(13892,11134),(13893,11135),(13894,11136),(13895,11137),(13896,11138),(13897,11139),(13898,11140),(13899,11141),(13900,11142),(13901,11143),(13902,11144),(13903,11145),(13904,11146),(13905,11147),(13906,11148),(13907,11149),(13908,11150),(13909,11151),(13910,11152),(13911,11153),(13912,11154),(13913,11155),(13914,11156),(13915,11157),(13916,11158),(13917,11159),(13918,11160),(13919,11161),(13920,11162),(13921,11163),(13922,11164),(13923,11165),(13924,11166),(13925,11167),(13926,11168),(13927,11169),(13928,11170),(13929,11171),(13930,11172),(13931,11173),(13932,11174),(13933,11175),(13934,11176),(13935,11177),(13936,11178),(13937,11179),(13938,11180),(13939,11181),(13940,11182),(13941,11183),(13942,11184),(13943,11185),(13944,11186),(13945,11187),(13946,11188),(13947,11189),(13948,11190),(13949,11191),(13950,11192),(13951,11193),(13952,11194),(13953,11195),(13954,11197),(13955,11198),(13956,11199),(13957,11200),(13958,11201),(13959,11202),(13960,11203),(13961,11204),(13962,11205),(13963,11206),(13964,11207),(13965,11208),(13966,11209),(13967,11210),(13968,11211),(13969,11212),(13970,11213),(13971,11214),(13972,11215),(13973,11216),(13974,11217),(13975,11219),(13976,11220),(13977,11221),(13978,11222),(13979,11223),(13980,11224),(13981,11225),(13982,11226),(13983,11227),(13984,11228),(13985,11229),(13986,11230),(13987,11231),(13988,11232),(13989,11233),(13990,11234),(13991,11235),(13992,11236),(13993,11237),(13994,11238),(13995,11239),(13996,11240),(13997,11241),(13998,11242),(13999,11243),(14000,11244),(14001,11245),(14002,11246),(14003,11247),(14004,11248),(14005,11249),(14006,11250),(14007,11251),(14008,11252),(14009,11253),(14010,11254),(14011,11255),(14012,11256),(14013,11257),(14014,11258),(14015,11259),(14016,11260),(14017,11261),(14018,11262),(14019,11263),(14020,11264),(14021,11265),(14022,11266),(14023,11267),(14024,11268),(14025,11269),(14026,11270),(14027,11271),(14028,11272),(14029,11273),(14030,11274),(14031,11275),(14032,11276),(14033,11277),(14034,11278),(14035,11279),(14036,11280),(14037,11281),(14038,11282),(14039,11283),(14040,11284),(14041,11285),(14042,11286),(14043,11287),(14044,11288),(14045,11289),(14046,11290),(14047,11291),(14048,11292),(14049,11293),(14050,11294),(14051,11295),(14052,11296),(14053,11297),(14054,11298),(14055,11299),(14056,11300),(14057,11301),(14058,11302),(14059,11303),(14060,11304),(14061,11305),(14062,11306),(14063,11307),(14064,11308),(14065,11309),(14066,11310),(14067,11311),(14068,11312),(14069,11313),(14070,11314),(14071,11315),(14072,11316),(14073,11318),(14074,11319),(14075,11320),(14076,11321),(14077,11322),(14078,11323),(14079,11324),(14080,11325),(14081,11326),(14082,11327),(14083,11328),(14084,11329),(14085,11331),(14086,11332),(14087,11334),(14088,11335),(14089,11336),(14090,11337),(14091,11338),(14092,11339),(14093,11340),(14094,11341),(14095,11343),(14096,11344),(14097,11345),(14098,11346),(14099,11347),(14100,11349),(14101,11350),(14102,11352),(14103,11353),(14104,11355),(14105,11356),(14106,11357),(14107,11358),(14108,11359),(14109,11360),(14110,11361),(14111,11362),(14112,11363),(14113,11364),(14114,11365),(14115,11366),(14116,11367),(14117,11368),(14118,11369),(14119,11370),(14120,11371),(14121,11373),(14122,11374),(14123,11375),(14124,11376),(14125,11377),(14126,11378),(14127,11379),(14128,11380),(14129,11381),(14130,11382),(14131,11383),(14132,11384),(14133,11385),(14134,11386),(14135,11387),(14136,11388),(14137,11389),(14138,11391),(14139,11392),(14140,11393),(14141,11394),(14142,11395),(14143,11396),(14144,11397),(14145,11398),(14146,11399),(14147,11400),(14148,11402),(14149,11403),(14150,11404),(14151,11405),(14152,11406),(14153,11407),(14154,11408),(14155,11409),(14156,11411),(14157,11412),(14158,11413),(14159,11414),(14160,11415),(14161,11417),(14162,11418),(14163,11419),(14164,11420),(14165,11421),(14166,11422),(14167,11423),(14168,11424),(14169,11425),(14170,11426),(14171,11427),(14172,11428),(14173,11430),(14174,11431),(14175,11432),(14176,11433),(14177,11434),(14178,11435),(14179,11436),(14180,11437),(14181,11438),(14183,11440),(14184,11441),(14185,11442),(14186,11443),(14187,11444),(14188,11445),(14189,11446),(14190,11447),(14191,11448),(14192,11449),(14193,11450),(14194,11451),(14195,11452),(14196,11453),(14197,11454),(14198,11455),(14199,11457),(14200,11459),(14201,11460),(14202,11461),(14203,11462),(14204,11463),(14205,11464),(14206,11465),(14207,11466),(14208,11467),(14209,11468),(14210,11469),(14211,11470),(14212,11471),(14213,11472),(14214,11473),(14215,11474),(14216,11475),(14217,11476),(14218,11477),(14219,11478),(14220,11479),(14221,11480),(14222,11481),(14223,11482),(14224,11483),(14225,11484),(14226,11485),(14227,11486),(14228,11487),(14229,11488),(14230,11489),(14231,11490),(14232,11491),(14233,11493),(14234,11494),(14235,11495),(14236,11496),(14237,11497),(14238,11498),(14239,11499),(14240,11500),(14241,11501),(14242,11502),(14243,11503),(14244,11504),(14245,11505),(14246,11506),(14247,11507),(14248,11508),(14249,11510),(14250,11511),(14251,11512),(14252,11513),(14253,11514),(14254,11516),(14255,11517),(14256,11518),(14257,11519),(14258,11520),(14259,11521),(14260,11522),(14261,11523),(14262,11524),(14263,11526),(14264,11527),(14265,11528),(14266,11529),(14267,11530),(14268,11531),(14269,11532),(14270,11533),(14271,11535),(14272,11536),(14273,11537),(14274,11538),(14275,11539),(14276,11540),(14277,11541),(14278,11542),(14279,11543),(14280,11544),(14281,11545),(14282,11546),(14283,11547),(14284,11548),(14285,11549),(14286,11550),(14287,11551),(14288,11552),(14289,11553),(14290,11554),(14291,11555),(14292,11556),(14293,11557),(14294,11558),(14295,11559),(14296,11560),(14297,11561),(14298,11562),(14299,11563),(14300,11566),(14301,11567),(14302,11568),(14303,11569),(14304,11570),(14305,11571),(14306,11572),(14307,11573),(14308,11574),(14309,11576),(14310,11577),(14311,11578),(14312,11579),(14313,11580),(14314,11581),(14315,11582),(14316,11583),(14317,11585),(14318,11586),(14319,11587),(14320,11588),(14321,11589),(14322,11590),(14323,11591),(14324,11593),(14325,11594),(14326,11595),(14327,11596),(14328,11597),(14329,11598),(14330,11599),(14331,11600),(14332,11601),(14333,11602),(14334,11603),(14335,11604),(14336,11605),(14337,11606),(14338,11607),(14339,11608),(14340,11609),(14341,11610),(14342,11611),(14343,11612),(14344,11614),(14345,11615),(14346,11616),(14347,11617),(14348,11618),(14349,11619),(14350,11620),(14351,11621),(14352,11622),(14353,11623),(14354,11624),(14355,11625),(14356,11626),(14357,11627),(14358,11628),(14359,11629),(14360,11630),(14361,11631),(14362,11632),(14363,11633),(14364,11634),(14365,11635),(14366,11636),(14367,11637),(14368,11638),(14369,11639),(14370,11640),(14371,11641),(14372,11642),(14373,11643),(14374,11644),(14375,11645),(14376,11646),(14377,11647),(14378,11648),(14379,11649),(14380,11652),(14381,11653),(14382,11654),(14383,11655),(14384,11656),(14385,11657),(14386,11658),(14387,11659),(14388,11660),(14389,11662),(14390,11663),(14391,11664),(14392,11665),(14393,11666),(14394,11667),(14395,11668),(14396,11669),(14397,11670),(14398,11673),(14399,11674),(14400,11675),(14402,11677),(14403,11679),(14404,11680),(14405,11681),(14406,11682),(14407,11683),(14408,11684),(14409,11685),(14410,11686),(14411,11687),(14412,11688),(14413,11689),(14414,11690),(14415,11692),(14416,11694),(14417,11695),(14418,11697),(14419,11698),(14420,11700),(14421,11701),(14422,11703),(14423,11704),(14424,11705),(14425,11706),(14426,11708),(14427,11709),(14428,11710),(14429,11711),(14430,11712),(14431,11713),(14432,11714),(14433,11715),(14434,11716),(14435,11718),(14436,11719),(14437,11720),(14438,11721),(14439,11723),(14440,11724),(14441,11725),(14442,11726),(14443,11727),(14444,11729),(14445,11730),(14446,11731),(14447,11732),(14448,11733),(14449,11734),(14450,11735),(14451,11736),(14452,11737),(14453,11739),(14454,11740),(14455,11741),(14456,11742),(14457,11744),(14458,11745),(14459,11746),(14460,11747),(14461,11749),(14462,11750),(14463,11751),(14464,11752),(14465,11754),(14466,11755),(14467,11756),(14468,11757),(14469,11758),(14470,11760),(14471,11761),(14472,11762),(14473,11763),(14474,11764),(14475,11766),(14476,11767),(14477,11769),(14478,11770),(14479,11772),(14480,11773),(14481,11774),(14482,11775),(14483,11776),(14484,11777),(14485,11778),(14486,11779),(14487,11780),(14488,11781),(14489,11782),(14490,11783),(14491,11784),(14492,11785),(14493,11786),(14494,11787),(14495,11789),(14496,11790),(14497,11791),(14498,11792),(14499,11793),(14500,11794),(14501,11795),(14502,11797),(14503,11798),(14504,11799),(14505,11800),(14506,11801),(14507,11802),(14508,11804),(14509,11805),(14510,11806),(14511,11807),(14512,11808),(14514,11810),(14515,11811),(14516,11812),(14517,11814),(14518,11815),(14519,11816),(14520,11818),(14521,11819),(14522,11820),(14523,11823),(14524,11824),(14525,11825),(14526,11826),(14527,11827),(14528,11828),(14529,11829),(14530,11830),(14531,11831),(14532,11832),(14533,11833),(14534,11834),(14535,11835),(14536,11836),(14537,11838),(14538,11839),(14539,11840),(14540,11841),(14541,11842),(14542,11843),(14543,11844),(14544,11845),(14545,11846),(14546,11847),(14547,11848),(14548,11849),(14550,11851),(14551,11852),(14552,11853),(14553,11856),(14554,11857),(14555,11858),(14556,11859),(14557,11860),(14558,11861),(14559,11862),(14560,11863),(14561,11864),(14562,11865),(14563,11866),(14564,11867),(14565,11869),(14566,11870),(14567,11871),(14568,11872),(14569,11873),(14570,11874),(14571,11875),(14572,11876),(14573,11877),(14575,11879),(14576,11880),(14577,11881),(14578,11883),(14579,11884),(14580,11885),(14581,11886),(14582,11887),(14583,11888),(14584,11889),(14585,11891),(14586,11892),(14587,11893),(14588,11895),(14589,11896),(14590,11897),(14591,11898),(14592,11899),(14593,11900),(14594,11901),(14595,11902),(14596,11903),(14597,11904),(14598,11905),(14599,11906),(14600,11907),(14601,11908),(14602,11909),(14604,11911),(14605,11912),(14606,11913),(14607,11915),(14608,11916),(14609,11917),(14610,11918),(14611,11919),(14612,11920),(14613,11921),(14614,11922),(14615,11923),(14616,11924),(14617,11925),(14618,11926),(14619,11927),(14620,11928),(14621,11929),(14622,11930),(14623,11931),(14624,11932),(14625,11933),(14626,11934),(14627,11935),(14628,11936),(14629,11937),(14630,11938),(14631,11939),(14632,11940),(14633,11941),(14634,11942),(14635,11943),(14636,11944),(14637,11945),(14638,11946),(14639,11947),(14640,11948),(14641,11949),(14642,11950),(14643,11951),(14644,11952),(14645,11953),(14646,11955),(14647,11956),(14648,11957),(14649,11959),(14650,11960),(14651,11961),(14652,11962),(14653,11963),(14654,11964),(14655,11965),(14656,11966),(14657,11967),(14658,11968),(14659,11969),(14660,11970),(14661,11971),(14662,11972),(14663,11973),(14664,11974),(14665,11976),(14666,11977),(14667,11978),(14668,11979),(14669,11980),(14670,11981),(14671,11983),(14672,11984),(14673,11985),(14674,11986),(14675,11987),(14676,11988),(14677,11989),(14678,11990),(14679,11991),(14680,11992),(14681,11993),(14682,11994),(14683,11995),(14684,11996),(14685,11997),(14686,11998),(14687,11999),(14688,12000),(14689,12001),(14690,12002),(14691,12003),(14692,12004),(14693,12005),(14694,12006),(14695,12007),(14696,12008),(14697,12009),(14698,12010),(14699,12011),(14700,12012),(14701,12013),(14702,12014),(14703,12015),(14704,12016),(14705,12017),(14706,12018),(14707,12019),(14708,12020),(14709,12021),(14710,12022),(14711,12023),(14712,12024),(14713,12025),(14714,12026),(14715,12027),(14716,12028),(14717,12029),(14718,12030),(14719,12031),(14720,12032),(14721,12033),(14722,12034),(14723,12035),(14724,12036),(14725,12037),(14726,12038),(14727,12039),(14728,12040),(14729,12041),(14730,12042),(14731,12043),(14732,12044),(14733,12045),(14734,12046),(14735,12047),(14736,12048),(14737,12049),(14738,12050),(14739,12051),(14740,12052),(14741,12053),(14742,12054),(14743,12055),(14744,12056),(14745,12058),(14746,12059),(14747,12060),(14748,12061),(14749,12062),(14750,12063),(14751,12065),(14752,12066),(14753,12067),(14754,12068),(14755,12069),(14756,12070),(14757,12071),(14758,12072),(14759,12073),(14760,12074),(14761,12076),(14762,12077),(14763,12078),(14764,12079),(14765,12080),(14766,12082),(14767,12084),(14768,12085),(14769,12086),(14770,12087),(14771,12088),(14772,12089),(14773,12091),(14774,12092),(14775,12093),(14776,12094),(14777,12095),(14778,12096),(14779,12097),(14780,12098),(14781,12099),(14782,12100),(14783,12101),(14784,12102),(14785,12103),(14786,12104),(14787,12105),(14788,12106),(14789,12107),(14790,12108),(14791,12109),(14792,12110),(14793,12111),(14794,12112),(14795,12113),(14796,12114),(14797,12115),(14798,12116),(14799,12117),(14800,12118),(14801,12119),(14802,12120),(14803,12121),(14804,12122),(14805,12123),(14806,12124),(14807,12125),(14808,12126),(14809,12127),(14810,12128),(14811,12129),(14812,12130),(14813,12131),(14814,12132),(14815,12133),(14816,12134),(14817,12135),(14818,12136),(14819,12137),(14820,12138),(14821,12139),(14822,12140),(14823,12141),(14824,12142),(14825,12143),(14826,12144),(14827,12145),(14828,12146),(14829,12147),(14830,12148),(14831,12149),(14832,12150),(14833,12151),(14834,12152),(14835,12153),(14836,12154),(14837,12155),(14838,12156),(14840,12158),(14841,12159),(14843,12166),(14845,12167),(14847,12168),(14848,12169),(14849,12170),(14852,12171),(14853,12172),(14854,12173),(14855,12174),(14856,12175),(14859,12177),(14860,12179),(14862,12182),(14863,12183),(14865,12184),(14867,12185),(14869,12188),(14870,12189),(14871,12190),(14873,12191),(14874,12192),(14875,12193),(14876,12194),(14879,12195),(14880,12196),(14881,12197),(14883,12198),(14885,12199),(14886,12200),(14887,12201),(14888,12202),(14891,12203),(14892,12205),(14894,12208),(14895,12210),(14897,12213),(14898,12214),(14899,12215),(14900,12216),(14901,12217),(14904,12218),(14905,12219),(14907,12223),(14909,12224),(14910,12225),(14913,12226),(14914,12227),(14915,12228),(14916,12229),(14919,12231),(14921,12233),(14922,12235),(14923,12236),(14924,12237),(14925,12238),(14926,12239),(14927,12240),(14928,12241),(14929,12242),(14930,12243),(14931,12244),(14932,12246),(14933,12249),(14937,12252),(14938,12253),(14939,12254),(14940,12255),(14941,12256),(14942,12257),(14943,12258),(14944,12259),(14945,12260),(14946,12261),(14947,12262),(14948,12263),(14949,12264),(14950,12265),(14951,12266),(14952,12267),(14953,12268),(14954,12269),(14955,12270),(14956,12271),(14957,12272),(14958,12273),(14959,12274),(14960,12275),(14961,12276),(14962,12277),(14963,12278),(14964,12279),(14965,12280),(14966,12281),(14967,12282),(14968,12283),(14969,12284),(14970,12285),(14971,12286),(14972,12287),(14973,12288),(14974,12289),(14975,12290),(14976,12291),(14977,12292),(14978,12293),(14979,12294),(14980,12295),(14981,12296),(14982,12297),(14983,12298),(14984,12299),(14985,12300),(14986,12301),(14987,12302),(14988,12303),(14989,12304),(14990,12306),(14991,12307),(14992,12308),(14993,12309),(14994,12310),(14998,12311),(15000,12312),(15002,12313),(15004,12315),(15005,12316),(15006,12317),(15008,12319),(15011,12320),(15012,12322),(15013,12323),(15019,12324),(15020,12325),(15021,12326),(15022,12327),(15023,12328),(15024,12329),(15025,12330),(15026,12331),(15027,12332),(15028,12333),(15029,12334),(15030,12335),(15031,12336),(15032,12338),(15033,12339),(15035,12340),(15036,12341),(15037,12342),(15038,12343),(15039,12344),(15040,12345),(15041,12346),(15042,12347),(15043,12348),(15044,12349),(15045,12350),(15046,12351),(15047,12352),(15048,12353),(15049,12354),(15050,12355),(15051,12357),(15053,12358),(15055,12359),(15057,12360),(15059,12361),(15061,12362),(15063,12363),(15065,12364),(15067,12365),(15069,12366),(15071,12367),(15073,12368),(15075,12369),(15077,12370),(15079,12371),(15081,12372),(15083,12373),(15085,12374),(15087,12375),(15089,12376),(15091,12377),(15093,12378),(15095,12379),(15097,12380),(15099,12381),(15101,12382),(15103,12383),(15105,12384),(15107,12385),(15108,12386),(15109,12388),(15110,12389),(15111,12390),(15113,12391),(15114,12393),(15116,12394),(15118,12395),(15120,12396),(15122,12397),(15124,12398),(15126,12399),(15127,12400),(15128,12402),(15130,12403),(15132,12404),(15134,12405),(15135,12406),(15136,12408),(15138,12411),(15139,12412),(15140,12413),(15141,12414),(15142,12415),(15143,12416),(15144,12417),(15145,12418),(15146,12419),(15147,12420),(15148,12421),(15149,12422),(15150,12423),(15151,12424),(15152,12425),(15153,12426),(15154,12427),(15155,12428),(15156,12429),(15157,12430),(15158,12431),(15159,12432),(15160,12433),(15161,12434),(15162,12435),(15163,12436),(15164,12437),(15165,12438),(15166,12439),(15167,12440),(15168,12441),(15169,12442),(15170,12443),(15171,12444),(15172,12445),(15173,12446),(15174,12447),(15175,12448),(15176,12449),(15177,12450),(15178,12451),(15179,12452),(15180,12453),(15182,12456),(15184,12457),(15185,12458),(15186,12459),(15187,12460),(15188,12461),(15189,12462),(15190,12463),(15191,12464),(15192,12465),(15193,12466),(15194,12467),(15195,12468),(15196,12469),(15197,12471),(15198,12472),(15199,12473),(15200,12474),(15201,12475),(15202,12476),(15203,12477),(15204,12478),(15205,12479),(15207,12480),(15208,12481),(15209,12482),(15210,12483),(15211,12484),(15212,12485),(15213,12486),(15214,12487),(15215,12488),(15216,12489),(15218,12490),(15220,12491),(15222,12492),(15223,12493),(15225,12494),(15228,12495),(15230,12497),(15231,12498),(15233,12499),(15236,12500),(15238,12502),(15239,12503),(15241,12504),(15242,12505),(15245,12506),(15247,12509),(15248,12511),(15249,12512),(15250,12515),(15251,12516),(15252,12517),(15253,12518),(15254,12519),(15255,12520),(15256,12521),(15257,12522),(15258,12523),(15259,12524),(15260,12525),(15261,12526),(15262,12527),(15263,12528),(15264,12529),(15265,12530),(15266,12531),(15267,12532),(15268,12533),(15269,12534),(15270,12535),(15271,12536),(15272,12537),(15273,12538),(15274,12539),(15275,12540),(15276,12541),(15277,12542),(15278,12543),(15279,12544),(15280,12545),(15281,12546),(15283,12547),(15284,12548),(15285,12549),(15286,12550),(15287,12551),(15288,12552),(15289,12553),(15290,12554),(15296,12555),(15298,12556),(15299,12557),(15300,12558),(15301,12559),(15302,12560),(15303,12561),(15305,12562),(15309,12563),(15312,12564),(15316,12565),(15317,12566),(15321,12567),(15322,12569),(15323,12570),(15324,12571),(15326,12572),(15328,12573),(15331,12574),(15332,12575),(15333,12578),(15334,12579),(15335,12580),(15336,12581),(15337,12582),(15338,12583),(15339,12584),(15340,12585),(15341,12586),(15342,12587),(15343,12588),(15344,12589),(15346,12590),(15347,12591),(15348,12592),(15349,12593),(15350,12594),(15351,12595),(15352,12596),(15353,12597),(15354,12598),(15355,12599),(15356,12600),(15357,12601),(15358,12602),(15359,12603),(15360,12604),(15361,12605),(15362,12606),(15363,12607),(15364,12608),(15365,12609),(15366,12610),(15367,12611),(15368,12612),(15369,12613),(15371,12614),(15372,12615),(15374,12616),(15375,12617),(15376,12618),(15377,12619),(15378,12620),(15379,12621),(15380,12622),(15381,12623),(15382,12624),(15383,12625),(15384,12626),(15385,12627),(15386,12628),(15389,12629),(15390,12630),(15392,12631),(15393,12632),(15394,12633),(15395,12634),(15396,12635),(15397,12636),(15398,12637),(15399,12638),(15400,12639),(15401,12640),(15402,12641),(15403,12642),(15404,12643),(15405,12644),(15406,12645),(15407,12646),(15408,12647),(15409,12648),(15410,12649),(15411,12650),(15412,12651),(15413,12652),(15414,12653),(15415,12654),(15416,12655),(15417,12656),(15418,12657),(15419,12658),(15420,12659),(15421,12660),(15422,12661),(15423,12662),(15424,12663),(15425,12664),(15426,12665),(15427,12666),(15428,12667),(15429,12668),(15430,12669),(15431,12670),(15432,12671),(15433,12672),(15434,12673),(15435,12674),(15436,12675),(15437,12676),(15438,12677),(15439,12678),(15440,12679),(15441,12680),(15442,12681),(15443,12682),(15444,12683),(15445,12684),(15446,12685),(15447,12686),(15448,12687),(15449,12688),(15450,12689),(15451,12690),(15452,12691),(15453,12692),(15454,12693),(15455,12694),(15456,12695),(15457,12696),(15458,12697),(15459,12698),(15460,12699),(15461,12700),(15462,12701),(15463,12702),(15464,12703),(15465,12704),(15466,12705),(15467,12706),(15468,12707),(15469,12708),(15470,12709),(15471,12710),(15472,12711),(15473,12712),(15474,12713),(15475,12714),(15476,12715),(15477,12716),(15478,12717),(15479,12718),(15480,12719),(15481,12720),(15482,12721),(15483,12722),(15484,12723),(15485,12724),(15486,12725),(15487,12726),(15488,12727),(15489,12728),(15490,12729),(15491,12730),(15492,12731),(15493,12732),(15494,12735),(15495,12736),(15496,12737),(15497,12738),(15498,12739),(15499,12740),(15500,12741),(15501,12743),(15502,12744),(15503,12745),(15504,12746),(15505,12747),(15506,12748),(15507,12749),(15508,12750),(15509,12751),(15510,12752),(15511,12753),(15512,12754),(15513,12755),(15514,12757),(15515,12758),(15516,12759),(15517,12760),(15518,12761),(15519,12762),(15520,12763),(15521,12764),(15522,12765),(15523,12766),(15524,12767),(15525,12768),(15528,12769),(15529,12770),(15530,12771),(15531,12772),(15532,12773),(15533,12774),(15534,12776),(15535,12777),(15536,12778),(15537,12780),(15538,12781),(15539,12782),(15540,12784),(15541,12785),(15542,12786),(15543,12787),(15544,12788),(15547,12789),(15548,12790),(15549,12791),(15551,12793),(15552,12794),(15553,12795),(15554,12796),(15555,12797),(15556,12798),(15557,12799),(15558,12800),(15559,12801),(15560,12802),(15561,12803),(15562,12804),(15563,12805),(15564,12806),(15565,12807),(15566,12808),(15567,12809),(15568,12810),(15569,12811),(15570,12812),(15571,12813),(15573,12815),(15574,12816),(15575,12818),(15576,12819),(15577,12820),(15578,12821),(15579,12822),(15580,12823),(15581,12825),(15582,12826),(15583,12827),(15584,12829),(15585,12830),(15586,12831),(15587,12833),(15588,12834),(15589,12835),(15590,12836),(15591,12837),(15592,12838),(15593,12839),(15594,12841),(15595,12842),(15596,12843),(15597,12845),(15598,12846),(15599,12847),(15600,12849),(15601,12850),(15602,12851),(15603,12852),(15604,12853),(15605,12854),(15606,12855),(15607,12857),(15608,12858),(15609,12859),(15610,12861),(15611,12862),(15612,12863),(15613,12865),(15615,12867),(15616,12868),(15617,12870),(15618,12872),(15619,12873),(15620,12874),(15621,12875),(15622,12877),(15623,12878),(15624,12879),(15625,12880),(15626,12881),(15627,12882),(15628,12883),(15629,12884),(15630,12885),(15631,12886),(15632,12887),(15633,12888),(15634,12889),(15635,12890),(15636,12891),(15637,12892),(15638,12894),(15639,12895),(15640,12896),(15642,12898),(15643,12899),(15644,12901),(15646,12903),(15648,12905),(15649,12906),(15650,12907),(15651,12908),(15652,12909),(15653,12910),(15654,12911),(15655,12912),(15657,12914),(15658,12915),(15659,12916),(15661,12918),(15662,12919),(15663,12921),(15664,12922),(15665,12923),(15666,12924),(15667,12925),(15668,12926),(15669,12927),(15670,12929),(15671,12930),(15672,12931),(15673,12933),(15674,12934),(15675,12935),(15676,12936),(15677,12938),(15678,12939),(15680,12940),(15681,12941),(15682,12942),(15683,12943),(15684,12944),(15686,12945),(15687,12946),(15689,12948),(15690,12949),(15691,12950),(15692,12951),(15693,12952),(15694,12953),(15696,12954),(15698,12955),(15699,12956),(15700,12957),(15701,12959),(15702,12960),(15703,12961),(15704,12962),(15705,12964),(15706,12965),(15707,12966),(15708,12967),(15709,12968),(15710,12969),(15711,12970),(15712,12971),(15714,12974),(15715,12975),(15716,12977),(15717,12978),(15719,12981),(15720,12982),(15722,12985),(15723,12986),(15724,12987),(15725,12988),(15726,12990),(15727,12992),(15728,12995),(15729,12996),(15730,12997),(15731,12998),(15732,12999),(15733,13001),(15734,13002),(15735,13003),(15736,13004),(15737,13005),(15738,13006),(15739,13007),(15740,13008),(15742,13009),(15743,13011),(15744,13012),(15745,13013),(15746,13014),(15748,13015),(15749,13017),(15750,13018),(15751,13019),(15753,13020),(15754,13024),(15755,13025),(15756,13026),(15757,13027),(15759,13028),(15760,13029),(15761,13030),(15762,13031),(15764,13032),(15765,13033),(15766,13034),(15767,13035),(15769,13036),(15773,13038),(15776,13039),(15779,13040),(15781,13045),(15782,13046),(15783,13047),(15784,13048),(15785,13049),(15786,13050),(15787,13052),(15788,13053),(15789,13054),(15791,13055),(15794,13056),(15795,13058),(15797,13060),(15798,13061),(15799,13062),(15801,13063),(15804,13064),(15805,13067),(15806,13068),(15807,13069),(15808,13070),(15809,13073),(15810,13074),(15811,13075),(15812,13076),(15813,13078),(15814,13079),(15815,13080),(15816,13081),(15817,13085),(15818,13086),(15819,13087),(15820,13088),(15821,13089),(15822,13090),(15823,13091),(15824,13092),(15825,13093),(15826,13094),(15827,13095),(15828,13096),(15829,13097),(15830,13098),(15831,13099),(15832,13100),(15838,13102),(15839,13103),(15840,13104),(15842,13106),(15843,13107),(15844,13108),(15845,13109),(15846,13110),(15847,13112),(15849,13113),(15850,13114),(15851,13115),(15852,13116),(15853,13118),(15854,13119),(15855,13121),(15856,13122),(15857,13123),(15858,13126),(15859,13127),(15860,13128),(15861,13129),(15862,13130),(15863,13131),(15864,13132),(15865,13133),(15866,13135),(15867,13138),(15868,13139),(15869,13140),(15870,13141),(15871,13142),(15874,13143),(15875,13145),(15876,13146),(15877,13147),(15878,13148),(15879,13152),(15880,13153),(15881,13154),(15882,13155),(15883,13156),(15884,13157),(15886,13159),(15887,13160),(15888,13162),(15889,13163),(15890,13164),(15891,13165),(15892,13166),(15893,13167),(15894,13168),(15895,13169),(15896,13170),(15897,13171),(15899,13172),(15902,13173),(15903,13175),(15904,13177),(15905,13178),(15906,13179),(15907,13180),(15909,13181),(15912,13182),(15913,13184),(15914,13186),(15915,13187),(15917,13189),(15918,13190),(15919,13191),(15921,13192),(15923,13194),(15924,13195),(15927,13196),(15928,13198),(15929,13199),(15932,13200),(15933,13201),(15936,13202),(15937,13203),(15939,13207),(15940,13208),(15941,13209),(15942,13210),(15943,13211),(15945,13212),(15946,13213),(15947,13215),(15948,13218),(15949,13219),(15950,13220),(15951,13221),(15952,13222),(15953,13223),(15954,13224),(15956,13225),(15959,13226),(15960,13228),(15961,13230),(15962,13231),(15963,13232),(15964,13233),(15966,13234),(15969,13235),(15970,13237),(15971,13239),(15972,13242),(15973,13243),(15974,13244),(15976,13245),(15977,13249),(15980,13250),(15987,13251),(15991,13252),(16000,13253),(16005,13254),(16009,13255),(16017,13256),(16028,13257),(16041,13258),(16043,13259),(16051,13260),(16054,13261),(16060,13262),(16064,13263),(16065,13264),(16070,13265),(16074,13266),(16080,13267),(16085,13268),(16089,13269),(16103,13270),(16105,13271),(16110,13272),(16112,13273),(16116,13274),(16123,13275),(16128,13276),(16134,13277),(16135,13278),(16136,13280),(16138,13281)]
if __name__ == '__main__':
    _run_main(main, 2)
