"""Thin LibPy-backed otcc_rt adapter (unified ProcessRuntime ABI).

Binds otcc_py's generated Python code directly onto `libpy.get_runtime()`:
- `_M` is `_lrt.mem.buf` (shared FlatMemory across otcc_py, pcc, cpyast)
- `_rel_views` / `_build_views` are registered via `_lrt.mem.add_grow_hooks()`
- `_malloc` / `_calloc` / `_realloc` / `_free` / `_galloc` use `_lrt.heap`
- `_salloc` uses a stack slice allocated from `_lrt.alloc_static()`
- `_printf` / `_fprintf` / `_putchar` / `_exit` use `_lrt.stdio`
"""

from __future__ import annotations

import math as _math
import os as _os
import struct as _struct
import sys as _sys

import libpy as _libpy

_len, _int, _float_t, _str_t = len, int, float, str
_bytes, _bytearray, _memoryview, _any, _tuple = bytes, bytearray, memoryview, any, tuple
_isinstance, _hasattr, _getattr, _id, _list, _sum, _min = isinstance, hasattr, getattr, id, list, sum, min
_chr, _ord, _format, _open, _reversed, _frozenset, _enumerate = chr, ord, format, open, reversed, frozenset, enumerate
_BaseException, _SystemExit, _KeyboardInterrupt = BaseException, SystemExit, KeyboardInterrupt
_IndexError, _OverflowError, _RuntimeError, _OSError, _TypeError = IndexError, OverflowError, RuntimeError, OSError, TypeError
_ZeroDivisionError, _ValueError, _BrokenPipeError, _RecursionError, _Exception = ZeroDivisionError, ValueError, BrokenPipeError, RecursionError, Exception

_sys.setrecursionlimit(32768)

_ASAN = 0
stdout = 1
stderr = 2

_I32 = "i"
_U32 = "I"
_FMTSZ = {"b": 1, "B": 1, "h": 2, "H": 2, "i": 4, "I": 4, "q": 8, "Q": 8}

_S_b = _struct.Struct("<b"); _pb = _S_b.pack_into; _ub = _S_b.unpack_from
_S_h = _struct.Struct("<h"); _ph = _S_h.pack_into; _uh = _S_h.unpack_from
_S_H = _struct.Struct("<H"); _pH = _S_H.pack_into; _uH = _S_H.unpack_from
_S_i = _struct.Struct("<i"); _pi = _S_i.pack_into; _ui = _S_i.unpack_from
_S_I = _struct.Struct("<I"); _pI = _S_I.pack_into; _uI = _S_I.unpack_from
_S_q = _struct.Struct("<q"); _pq = _S_q.pack_into; _uq = _S_q.unpack_from
_S_Q = _struct.Struct("<Q"); _pQ = _S_Q.pack_into; _uQ = _S_Q.unpack_from
_S_f = _struct.Struct("<f"); _pf = _S_f.pack_into; _uf = _S_f.unpack_from
_S_d = _struct.Struct("<d"); _pd = _S_d.pack_into; _ud = _S_d.unpack_from

# Bind to the single process-wide LibPy runtime
_lrt = _libpy.get_runtime()
_M = _lrt.mem.buf

_VBASE = [None]; _VSL = []; _VCS = []
_Vb = []; _VB = []; _Vh = []; _VH = []; _Vi = []; _VI = []; _Vq = []; _VQ = []; _Vf = []; _Vd = []


def _rel_views():
    for mv in _VCS:
        mv.release()
    _VCS.clear()
    for mv in _VSL:
        mv.release()
    _VSL.clear()
    if _VBASE[0] is not None:
        _VBASE[0].release()
        _VBASE[0] = None


def _build_views():
    base = _memoryview(_M)
    n = _len(_M)
    _VBASE[0] = base
    for lst, f, sz in (
        (_Vb, "b", 1), (_VB, "B", 1), (_Vh, "h", 2), (_VH, "H", 2),
        (_Vi, "i", 4), (_VI, "I", 4), (_Vq, "q", 8), (_VQ, "Q", 8),
        (_Vf, "f", 4), (_Vd, "d", 8),
    ):
        lst.clear()
        if n % sz:
            sl = base[:(n // sz) * sz]
            _VSL.append(sl)
            cv = sl.cast(f)
        else:
            cv = base.cast(f)
        _VCS.append(cv)
        lst.append(cv)


_build_views()
_lrt.mem.add_grow_hooks(_rel_views, _build_views)


def _grow(need):
    return 1 if _lrt.mem.reserve(need) else 0


# Direct typed memory ops on shared _M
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


# Unified heap & stack over _lrt.heap
_STK_SZ = 1 << 20
_STK_BASE = _lrt.alloc_static(_STK_SZ)
_STK_END = _STK_BASE + _STK_SZ
_SP = [_STK_BASE]
_STRS: dict[bytes, int] = {}


def _alloc(n):
    return _lrt.heap.malloc(n)


def _galloc(n):
    return _lrt.alloc_static((n + 15) & ~15 if n > 0 else 16)


def _salloc(n, _x=None):
    p = _SP[0]
    a = (n + 15) & ~15 if n > 0 else 16
    if p + a > _STK_END:
        raise _RuntimeError("otcc_libpy_rt: stack overflow")
    _SP[0] = p + a
    return p


def _malloc(n, _ln=0): return _lrt.heap.malloc(n)
def _calloc(n, sz, _ln=0): return _lrt.heap.calloc(n, sz)
def _free(p, _ln=0): _lrt.heap.free(p)
def _realloc(p, n, _ln=0): return _lrt.heap.realloc(p, n)


def _str(b):
    if isinstance(b, str):
        b = b.encode("latin1")
    p = _STRS.get(b)
    if p is None:
        p = _lrt.alloc_static(_len(b) + 1)
        _M[p : p + _len(b)] = b
        _M[p + _len(b)] = 0
        _STRS[b] = p
    return p


def _slot(fmt, v=0, _s=None):
    sz = _FMTSZ[fmt]
    p = _galloc(sz)
    _struct.pack_into("<" + fmt, _M, p, v)
    return p


# C integer / bit-width helpers
def _i8(v):
    v &= 255
    return v - 256 if v >= 128 else v


def _u32(v): return v & 4294967295


def _i32(v):
    v &= 4294967295
    return v - 4294967296 if v >= 2147483648 else v


def _cdiv(a, b):
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def _cmod(a, b):
    return a - _cdiv(a, b) * b


def _wu(v, m): return v & m


def _ws(v, m, sb):
    v &= m
    return v - (sb << 1) if v >= sb else v


def _minc(r, w, a, d): o = r(a); w(a, o + d); return o
def _minc_u(r, w, a, d, m): o = r(a); w(a, (o + d) & m); return o
def _minc_s(r, w, a, d, m, s): o = r(a); w(a, _ws(o + d, m, s)); return o
def _mpre(r, w, a, d): v = r(a) + d; w(a, v); return v
def _mpre_u(r, w, a, d, m): v = (r(a) + d) & m; w(a, v); return v
def _mpre_s(r, w, a, d, m, s): v = _ws(r(a) + d, m, s); w(a, v); return v


def _memcpy(dst, src, n):
    if n > 0:
        _M[dst : dst + n] = _M[src : src + n]
    return dst


def _memmove(dst, src, n):
    if n > 0:
        _M[dst : dst + n] = _bytes(_M[src : src + n])
    return dst


def _memset(dst, c, n):
    if n > 0:
        _M[dst : dst + n] = _bytes([c & 255]) * n
    return dst


# Unified stdio / process exit via _lrt.stdio
def _flush_out():
    _lrt.stdio.flush_out()


def _putchar(c):
    return _lrt.stdio.putchar(c)


def _puts(p):
    return _lrt.stdio.puts(p)


def _printf(fmt, *args):
    return _lrt.stdio.printf(fmt, *args)


def _fprintf(stream, fmt, *args):
    return _lrt.stdio.fprintf(stream, fmt, *args)


def _sprintf(dst, fmt, *args):
    return _lrt.stdio.sprintf(dst, fmt, *args)


def _snprintf(dst, n, fmt, *args):
    return _lrt.stdio.snprintf(dst, n, fmt, *args)


def _exit(code):
    _lrt.stdio.flush_out()
    raise _SystemExit(code)


def _init_argv():
    argv = _sys.argv
    argc = _len(argv)
    ptrs = [_str(a.encode("utf-8", "surrogateescape")) for a in argv]
    arr = _galloc((argc + 1) * 8)
    for idx, p in _enumerate(ptrs):
        _pQ(_M, arr + idx * 8, p)
    _pQ(_M, arr + argc * 8, 0)
    return argc, arr


def _link(mod, name, cfile, cline):
    ex = _getattr(mod, "_EXPORTS", None)
    if ex is not None and name not in ex:
        raise _RuntimeError(f"{cfile}:{cline}: undefined reference to '{name}'")
    return _getattr(mod, name)


def _run_main(fn, nparams):
    try:
        if nparams == 0:
            rc = fn()
        else:
            argc, argv = _init_argv()
            rc = fn(argc, argv)
        _lrt.stdio.flush_out()
        if rc:
            raise _SystemExit(rc)
    except _SystemExit:
        _lrt.stdio.flush_out()
        raise


__all__ = [k for k in list(globals()) if not (k.startswith("__") and k.endswith("__"))]
