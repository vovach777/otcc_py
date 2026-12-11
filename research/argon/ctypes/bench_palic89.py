"""Benchmark palic89_typed encode/decode across memory models in a single process.

Compares otcc_py v9.1 (c36a79d) baseline against:
  1. v91_struct      : bytearray + struct.pack_into / unpack_from (baseline)
  2. mmap_mv         : mmap (64 MiB) + memoryview.cast (function wrappers _ri/_wi/_rB/_wB)
  3. mmap_mv_inline  : mmap (64 MiB) + memoryview.cast with _rB/_rb inlined as _M[p]/_MVb[p]
  4. mmap_ctypes_arr : mmap (64 MiB) + ctypes.Array.from_buffer (C-side wrap on write)
  5. ctypes_ptr      : mmap (64 MiB) + ctypes.POINTER(c_int32/c_ubyte)

Single-threaded, no subprocesses (compiles palic89_typed.c in-process via otcc_py).
"""

from __future__ import annotations

import gc
import io
import os
import re
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
PALIC_C = ROOT / "examples" / "palic89" / "palic89_typed.c"
SAMPLE_PPM = ROOT / "tests" / "data" / "clic_caroline_1000x333.ppm"


def _rss_kib() -> int:
    try:
        for line in open("/proc/self/status"):
            if line.startswith("VmRSS:"):
                return int(line.split()[1])
    except OSError:
        pass
    return 0


def _compile_palic_v91() -> str:
    src = (ROOT / "otcc_py.py").read_text(encoding="utf-8")
    code = compile(src, str(ROOT / "otcc_py.py"), "exec")
    raw = io.BytesIO()
    buf = io.TextIOWrapper(raw, encoding="utf-8", write_through=True)
    old_stdout = sys.stdout
    old_argv = sys.argv
    try:
        sys.stdout = buf
        sys.argv = ["otcc_py.py", str(PALIC_C)]
        try:
            exec(code, {"__name__": "__main__"})
        except SystemExit as e:
            if e.code not in (None, 0):
                raise RuntimeError(f"otcc_py compile failed: {e.code}")
    finally:
        buf.flush()
        sys.stdout = old_stdout
        sys.argv = old_argv
    return raw.getvalue().decode("utf-8")


def _make_variant(base_src: str, mode: str) -> str:
    if mode == "v91_struct":
        return base_src

    if mode in ("mmap_mv", "mmap_mv_inline"):
        patch = """
import mmap as _mmap
_MM = _mmap.mmap(-1, 64 * 1048576)
_M = memoryview(_MM)
_MVb = _M.cast('b')
_MVh = _M.cast('h')
_MVH = _M.cast('H')
_MVi = _M.cast('i')
_MVI = _M.cast('I')
_MVq = _M.cast('q')
_MVQ = _M.cast('Q')
def _grow(need): return 1 if need <= 64 * 1048576 else 0
def _rb(p): return _MVb[p]
def _wb(p, v): _M[p] = v & 255; return v
def _rB(p): return _M[p]
def _wB(p, v): _M[p] = v & 255; return v
def _rh(p): return _MVh[p >> 1] if not (p & 1) else _uh(_M, p)[0]
def _wh(p, v):
    if not (p & 1): _MVH[p >> 1] = v & 65535
    else: _ph(_M, p, v)
    return v
def _rH(p): return _MVH[p >> 1] if not (p & 1) else _uH(_M, p)[0]
def _wH(p, v):
    if not (p & 1): _MVH[p >> 1] = v & 65535
    else: _pH(_M, p, v)
    return v
def _ri(p): return _MVi[p >> 2] if not (p & 3) else _ui(_M, p)[0]
def _wi(p, v):
    if not (p & 3): _MVI[p >> 2] = v & 4294967295
    else: _pi(_M, p, v)
    return v
def _rI(p): return _MVI[p >> 2] if not (p & 3) else _uI(_M, p)[0]
def _wI(p, v):
    if not (p & 3): _MVI[p >> 2] = v & 4294967295
    else: _pI(_M, p, v)
    return v
def _rq(p): return _MVq[p >> 3] if not (p & 7) else _uq(_M, p)[0]
def _wq(p, v):
    if not (p & 7): _MVQ[p >> 3] = v & 18446744073709551615
    else: _pq(_M, p, v)
    return v
def _rQ(p): return _MVQ[p >> 3] if not (p & 7) else _uQ(_M, p)[0]
def _wQ(p, v):
    if not (p & 7): _MVQ[p >> 3] = v & 18446744073709551615
    else: _pQ(_M, p, v)
    return v
"""
    elif mode == "mmap_ctypes_arr":
        patch = """
import ctypes as _ct, mmap as _mmap
_MM = _mmap.mmap(-1, 64 * 1048576)
_M = memoryview(_MM)
_Cb = (_ct.c_byte * (64 * 1048576)).from_buffer(_MM)
_CB = (_ct.c_ubyte * (64 * 1048576)).from_buffer(_MM)
_Ch = (_ct.c_int16 * (32 * 1048576)).from_buffer(_MM)
_CH = (_ct.c_uint16 * (32 * 1048576)).from_buffer(_MM)
_Ci = (_ct.c_int32 * (16 * 1048576)).from_buffer(_MM)
_CI = (_ct.c_uint32 * (16 * 1048576)).from_buffer(_MM)
_Cq = (_ct.c_int64 * (8 * 1048576)).from_buffer(_MM)
_CQ = (_ct.c_uint64 * (8 * 1048576)).from_buffer(_MM)
def _grow(need): return 1 if need <= 64 * 1048576 else 0
def _rb(p): return _Cb[p]
def _wb(p, v): _CB[p] = v; return v
def _rB(p): return _CB[p]
def _wB(p, v): _CB[p] = v; return v
def _rh(p): return _Ch[p >> 1] if not (p & 1) else _uh(_M, p)[0]
def _wh(p, v):
    if not (p & 1): _Ch[p >> 1] = v
    else: _ph(_M, p, v)
    return v
def _rH(p): return _CH[p >> 1] if not (p & 1) else _uH(_M, p)[0]
def _wH(p, v):
    if not (p & 1): _CH[p >> 1] = v
    else: _pH(_M, p, v)
    return v
def _ri(p): return _Ci[p >> 2] if not (p & 3) else _ui(_M, p)[0]
def _wi(p, v):
    if not (p & 3): _Ci[p >> 2] = v
    else: _pi(_M, p, v)
    return v
def _rI(p): return _CI[p >> 2] if not (p & 3) else _uI(_M, p)[0]
def _wI(p, v):
    if not (p & 3): _CI[p >> 2] = v
    else: _pI(_M, p, v)
    return v
def _rq(p): return _Cq[p >> 3] if not (p & 7) else _uq(_M, p)[0]
def _wq(p, v):
    if not (p & 7): _Cq[p >> 3] = v
    else: _pq(_M, p, v)
    return v
def _rQ(p): return _CQ[p >> 3] if not (p & 7) else _uQ(_M, p)[0]
def _wQ(p, v):
    if not (p & 7): _CQ[p >> 3] = v
    else: _pQ(_M, p, v)
    return v
"""
    elif mode == "ctypes_ptr":
        patch = """
import ctypes as _ct, mmap as _mmap
_MM = _mmap.mmap(-1, 64 * 1048576)
_M = memoryview(_MM)
_BASE = _ct.addressof(_ct.c_ubyte.from_buffer(_MM))
_Pb = _ct.cast(_BASE, _ct.POINTER(_ct.c_byte))
_PB = _ct.cast(_BASE, _ct.POINTER(_ct.c_ubyte))
_Ph = _ct.cast(_BASE, _ct.POINTER(_ct.c_int16))
_PH = _ct.cast(_BASE, _ct.POINTER(_ct.c_uint16))
_Pi = _ct.cast(_BASE, _ct.POINTER(_ct.c_int32))
_PI = _ct.cast(_BASE, _ct.POINTER(_ct.c_uint32))
_Pq = _ct.cast(_BASE, _ct.POINTER(_ct.c_int64))
_PQ = _ct.cast(_BASE, _ct.POINTER(_ct.c_uint64))
def _grow(need): return 1 if need <= 64 * 1048576 else 0
def _rb(p): return _Pb[p]
def _wb(p, v): _PB[p] = v; return v
def _rB(p): return _PB[p]
def _wB(p, v): _PB[p] = v; return v
def _rh(p): return _Ph[p >> 1] if not (p & 1) else _uh(_M, p)[0]
def _wh(p, v):
    if not (p & 1): _Ph[p >> 1] = v
    else: _ph(_M, p, v)
    return v
def _rH(p): return _PH[p >> 1] if not (p & 1) else _uH(_M, p)[0]
def _wH(p, v):
    if not (p & 1): _PH[p >> 1] = v
    else: _pH(_M, p, v)
    return v
def _ri(p): return _Pi[p >> 2] if not (p & 3) else _ui(_M, p)[0]
def _wi(p, v):
    if not (p & 3): _Pi[p >> 2] = v
    else: _pi(_M, p, v)
    return v
def _rI(p): return _PI[p >> 2] if not (p & 3) else _uI(_M, p)[0]
def _wI(p, v):
    if not (p & 3): _PI[p >> 2] = v
    else: _pI(_M, p, v)
    return v
def _rq(p): return _Pq[p >> 3] if not (p & 7) else _uq(_M, p)[0]
def _wq(p, v):
    if not (p & 7): _Pq[p >> 3] = v
    else: _pq(_M, p, v)
    return v
def _rQ(p): return _PQ[p >> 3] if not (p & 7) else _uQ(_M, p)[0]
def _wQ(p, v):
    if not (p & 7): _PQ[p >> 3] = v
    else: _pQ(_M, p, v)
    return v
"""
    else:
        raise ValueError(mode)

    anchor = "def _fbin(sz):"
    assert anchor in base_src
    out = base_src.replace(anchor, patch + "\n" + anchor, 1)

    if mode == "mmap_mv_inline":
        # Inline simple 1-byte and aligned 4-byte reads inside user functions (after runtime)
        idx = out.index("def bw_init(")
        head, body = out[:idx], out[idx:]
        # Replace simple single-arg calls _rB(simple) and _ri(simple) where no nested parens
        body = re.sub(r"\b_rB\(([^()]+)\)", r"_M[\1]", body)
        body = re.sub(r"\b_rb\(([^()]+)\)", r"_MVb[\1]", body)
        body = re.sub(r"\b_ri\(([^()]+)\)", r"_MVi[(\1)>>2]", body)
        body = re.sub(r"\b_rI\(([^()]+)\)", r"_MVI[(\1)>>2]", body)
        out = head + body

    return out


def _run_inproc(code_obj, inp: bytes) -> tuple[float, int, bytes]:
    ns: dict = {"__name__": "__main__"}
    old_argv, old_stdin, old_stdout = sys.argv, sys.stdin, sys.stdout
    raw_out = io.BytesIO()
    sys.argv = ["palic"]
    sys.stdin = io.TextIOWrapper(io.BytesIO(inp), encoding="latin1")
    sys.stdout = io.TextIOWrapper(raw_out, encoding="latin1", write_through=True)
    gc.collect()
    rss0 = _rss_kib()
    t0 = time.perf_counter()
    try:
        try:
            exec(code_obj, ns)
        except SystemExit as e:
            if e.code not in (None, 0):
                raise RuntimeError(f"non-zero exit: {e.code}")
    finally:
        dt = time.perf_counter() - t0
        rss1 = _rss_kib()
        sys.stdout.flush()
        out_bytes = raw_out.getvalue()
        sys.argv, sys.stdin, sys.stdout = old_argv, old_stdin, old_stdout
        mm = ns.get("_MM")
        if mm is not None:
            for k in list(ns.keys()):
                if k.startswith(("_MV", "_C", "_P", "_M")) and k != "_MM":
                    ns[k] = None
            try:
                mm.close()
            except BufferError:
                pass
        ns.clear()
        gc.collect()
    return dt, max(0, rss1 - rss0), out_bytes


def main() -> None:
    base_src = _compile_palic_v91()
    orig_ppm = SAMPLE_PPM.read_bytes()
    modes = ["v91_struct", "mmap_mv", "mmap_mv_inline", "mmap_ctypes_arr", "ctypes_ptr"]

    print(f"Benchmark: palic89_typed on {SAMPLE_PPM.name} ({len(orig_ppm)} bytes), single-process\n")
    print(f"{'Model':<18} | {'Encode (s)':>10} | {'Decode (s)':>10} | {'Total (s)':>10} | {'dRSS KiB':>9} | {'Match':>5}")
    print("-" * 76)

    for mode in modes:
        src = _make_variant(base_src, mode)
        code_obj = compile(src, f"<palic_{mode}>", "exec")
        t_enc, rss_enc, enc_bytes = _run_inproc(code_obj, orig_ppm)
        t_dec, rss_dec, dec_bytes = _run_inproc(code_obj, enc_bytes)
        ok = dec_bytes == orig_ppm
        assert ok, f"roundtrip mismatch in {mode}: len {len(dec_bytes)} vs {len(orig_ppm)}"
        print(
            f"{mode:<18} | {t_enc:10.3f} | {t_dec:10.3f} | {t_enc + t_dec:10.3f} | "
            f"{max(rss_enc, rss_dec):9d} | {str(ok):>5}",
            flush=True,
        )


if __name__ == "__main__":
    main()
