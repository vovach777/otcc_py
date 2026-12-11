"""Microbenchmark of pointer/memory access paths on ctypes vs memoryview vs struct.

Runs single-threaded, no subprocesses, best of 5 runs for 200,000 i32 ops.
Also measures RSS/VmSize footprint of 64 MiB reservations (mmap vs bytearray vs libc).
"""

from __future__ import annotations

import ctypes
import gc
import mmap
import os
import platform
import struct
import sys
import time

N = 200_000
REPS = 5


def _proc_mem_kib() -> tuple[int, int]:
    """Return (VmRSS_KiB, VmSize_KiB) from /proc/self/status."""
    rss = vsize = 0
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    rss = int(line.split()[1])
                elif line.startswith("VmSize:"):
                    vsize = int(line.split()[1])
    except OSError:
        pass
    return rss, vsize


def _best_ms(fn, reps: int = REPS) -> float:
    best = float("inf")
    for _ in range(reps):
        t0 = time.perf_counter()
        fn()
        dt = (time.perf_counter() - t0) * 1000.0
        if dt < best:
            best = dt
    return best


class Point(ctypes.Structure):
    _fields_ = [("x", ctypes.c_int), ("y", ctypes.c_int)]


def main() -> None:
    print(f"Python {platform.python_version()} on {platform.machine()} ({sys.platform})")
    libc = ctypes.CDLL(None)
    libc.malloc.argtypes = [ctypes.c_size_t]
    libc.malloc.restype = ctypes.c_void_p
    libc.free.argtypes = [ctypes.c_void_p]
    libc.free.restype = None

    nbytes = N * 4
    ba = bytearray(nbytes)
    mv_i = memoryview(ba).cast("i")
    mv_u = memoryview(ba).cast("I")
    mm = mmap.mmap(-1, nbytes)
    mm_mv_i = memoryview(mm).cast("i")
    mm_base = ctypes.addressof(ctypes.c_ubyte.from_buffer(mm))

    addr = libc.malloc(nbytes)
    assert addr, "libc.malloc failed"
    c_ptr = ctypes.cast(addr, ctypes.POINTER(ctypes.c_int))
    c_arr_addr = (ctypes.c_int * N).from_address(addr)
    c_arr_mm = (ctypes.c_int * N).from_buffer(mm)
    c_mv_i = memoryview((ctypes.c_ubyte * nbytes).from_address(addr)).cast("B").cast("i")

    # Pre-build address list for (p - BASE) >> 2 benchmark (real machine addrs)
    addrs = [mm_base + i * 4 for i in range(N)]
    offs = [i * 4 for i in range(N)]
    pack_i = struct.Struct("<i").pack_into
    unpack_i = struct.Struct("<i").unpack_from

    results: list[tuple[str, float, float]] = []

    # 1. struct.pack_into / unpack_from (otcc_py v9.1 baseline)
    def w_struct():
        for i in range(N):
            pack_i(ba, i << 2, i)

    def r_struct():
        s = 0
        for i in range(N):
            s += unpack_i(ba, i << 2)[0]
        return s

    results.append(("struct pack_into/unpack_from (v9.1)", _best_ms(w_struct), _best_ms(r_struct)))

    # 2. memoryview.cast('i') on bytearray (direct index)
    def w_mvi():
        for i in range(N):
            mv_i[i] = i

    def r_mvi():
        s = 0
        for i in range(N):
            s += mv_i[i]
        return s

    results.append(("memoryview.cast('i')[i] (bytearray)", _best_ms(w_mvi), _best_ms(r_mvi)))

    # 3. memoryview.cast('I') with & 0xFFFFFFFF wrap on write + signed fix on read
    def w_mvu_wrap():
        for i in range(N):
            mv_u[i] = i & 0xFFFFFFFF

    def r_mvi_mm():
        s = 0
        for i in range(N):
            s += mm_mv_i[i]
        return s

    results.append(("memoryview.cast('I')[i]=v&0xFFFFFFFF / cast('i') rd", _best_ms(w_mvu_wrap), _best_ms(r_mvi_mm)))

    # 4. memoryview on mmap with byte offset (off >> 2)
    def w_mm_off():
        for o in offs:
            mm_mv_i[o >> 2] = o

    def r_mm_off():
        s = 0
        for o in offs:
            s += mm_mv_i[o >> 2]
        return s

    results.append(("mmap memoryview.cast('i')[off >> 2]", _best_ms(w_mm_off), _best_ms(r_mm_off)))

    # 5. memoryview on mmap with REAL machine address ((p - BASE) >> 2)
    def w_mm_addr():
        base = mm_base
        for p in addrs:
            mm_mv_i[(p - base) >> 2] = p & 0x7FFFFFFF

    def r_mm_addr():
        base = mm_base
        s = 0
        for p in addrs:
            s += mm_mv_i[(p - base) >> 2]
        return s

    results.append(("mmap memoryview.cast('i')[(p - BASE) >> 2]", _best_ms(w_mm_addr), _best_ms(r_mm_addr)))

    # 6. memoryview over ctypes libc.malloc: memoryview((c_ubyte*N).from_address(a)).cast('i')
    def w_cmv():
        for i in range(N):
            c_mv_i[i] = i

    def r_cmv():
        s = 0
        for i in range(N):
            s += c_mv_i[i]
        return s

    results.append(("memoryview((c_ubyte*N).from_address(malloc)).cast('i')", _best_ms(w_cmv), _best_ms(r_cmv)))

    # 7. ctypes POINTER(c_int)[i] on libc.malloc
    def w_ptr():
        for i in range(N):
            c_ptr[i] = i

    def r_ptr():
        s = 0
        for i in range(N):
            s += c_ptr[i]
        return s

    results.append(("ctypes.POINTER(c_int)[i] (malloc)", _best_ms(w_ptr), _best_ms(r_ptr)))

    # 8. (c_int * N).from_address(malloc)[i]
    def w_carr_addr():
        for i in range(N):
            c_arr_addr[i] = i

    def r_carr_addr():
        s = 0
        for i in range(N):
            s += c_arr_addr[i]
        return s

    results.append(("(c_int * N).from_address(malloc)[i]", _best_ms(w_carr_addr), _best_ms(r_carr_addr)))

    # 9. (c_int * N).from_buffer(mmap)[i]
    def w_carr_mm():
        for i in range(N):
            c_arr_mm[i] = i

    def r_carr_mm():
        s = 0
        for i in range(N):
            s += c_arr_mm[i]
        return s

    results.append(("(c_int * N).from_buffer(mmap)[i]", _best_ms(w_carr_mm), _best_ms(r_carr_mm)))

    # 10. ctypes.Structure field access (cached struct instance vs from_address per op)
    pt = Point.from_buffer(mm, 0)

    def w_struct_cached():
        for i in range(N):
            pt.x = i

    def r_struct_cached():
        s = 0
        for i in range(N):
            s += pt.x
        return s

    results.append(("ctypes.Structure.x (cached instance)", _best_ms(w_struct_cached), _best_ms(r_struct_cached)))

    pt_addr = mm_base

    def w_struct_fromaddr():
        fa = Point.from_address
        for i in range(N):
            fa(pt_addr).x = i

    def r_struct_fromaddr():
        fa = Point.from_address
        s = 0
        for i in range(N):
            s += fa(pt_addr).x
        return s

    results.append(("ctypes.Structure.from_address(p).x (per-op)", _best_ms(w_struct_fromaddr), _best_ms(r_struct_fromaddr)))

    # 11. Cheap range check + memoryview (fast-mode segfault guard)
    lim = nbytes

    def w_checked_mm():
        for o in offs:
            if o <= 0 or o >= lim:
                if o < 0 or o >= lim:
                    raise IndexError("oob")
            mm_mv_i[o >> 2] = o

    def r_checked_mm():
        s = 0
        for o in offs:
            if o < 0 or o >= lim:
                raise IndexError("oob")
            s += mm_mv_i[o >> 2]
        return s

    results.append(("mmap memoryview + bounds check (0<=o<lim)", _best_ms(w_checked_mm), _best_ms(r_checked_mm)))

    print(f"\n{'Method (200,000 i32 ops, best of 5)':<56} | {'Write ms':>8} | {'Read ms':>8}")
    print("-" * 78)
    for name, w, r in results:
        print(f"{name:<56} | {w:8.2f} | {r:8.2f}")

    # Verify wrap & type punning semantics
    c_ptr[0] = (1 << 31) + 5
    pb = ctypes.cast(addr, ctypes.POINTER(ctypes.c_ubyte))
    print(f"\nctypes wrap check: store 2**31+5 -> c_int={c_ptr[0]}, bytes={[pb[i] for i in range(4)]}")
    mv_u[0] = ((1 << 31) + 5) & 0xFFFFFFFF
    print(f"mv_u wrap + mv_i read: mv_i[0]={mv_i[0]}, bytes={list(ba[:4])}")

    # Release views/objects before freeing
    del pt, c_arr_mm, c_mv_i, c_arr_addr, c_ptr, mm_mv_i, mv_i, mv_u
    mm.close()
    libc.free(addr)
    gc.collect()

    # Memory reservation RSS test (64 MiB untouched vs touched 1 MiB)
    print("\n=== 64 MiB Reservation Footprint (RSS / VmSize delta in KiB) ===")
    size_64m = 64 * 1024 * 1024

    for label, alloc_fn in [
        ("mmap.mmap(-1, 64 MiB) untouched", lambda: mmap.mmap(-1, size_64m)),
        ("bytearray(64 MiB) untouched", lambda: bytearray(size_64m)),
        ("(c_ubyte * 64 MiB)() untouched", lambda: (ctypes.c_ubyte * size_64m)()),
    ]:
        gc.collect()
        r0, v0 = _proc_mem_kib()
        obj = alloc_fn()
        r1, v1 = _proc_mem_kib()
        # Touch first 1 MiB
        if isinstance(obj, mmap.mmap):
            mv = memoryview(obj)
            mv[: 1024 * 1024] = b"\x01" * (1024 * 1024)
            mv.release()
            r2, v2 = _proc_mem_kib()
            obj.close()
        elif isinstance(obj, bytearray):
            obj[: 1024 * 1024] = b"\x01" * (1024 * 1024)
            r2, v2 = _proc_mem_kib()
        else:
            ctypes.memset(ctypes.addressof(obj), 1, 1024 * 1024)
            r2, v2 = _proc_mem_kib()
        del obj
        gc.collect()
        print(
            f"{label:<36} | alloc: dRSS={r1-r0:+6d} KiB, dVm={v1-v0:+6d} KiB | "
            f"+1MiB write: dRSS={r2-r0:+6d} KiB"
        )


if __name__ == "__main__":
    main()
