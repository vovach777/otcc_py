"""Safety, diagnostics, and portability probes for ctypes vs mmap+memoryview.

Default mode is strictly single-process (no child processes), safe for restricted
sandboxes. Pass --run-crash-probe on a normal Linux host to also observe real
SIGSEGV + faulthandler.enable() output in an isolated child process.
"""

from __future__ import annotations

import ctypes
import mmap
import sys
import time


class DemoStruct(ctypes.Structure):
    _fields_ = [("a", ctypes.c_char), ("b", ctypes.c_int32), ("c", ctypes.c_double)]


class FloatBits(ctypes.Union):
    _fields_ = [("f", ctypes.c_float), ("u", ctypes.c_uint32)]


def probe_bounds() -> None:
    print("=== 1. Bounds & Safety (single-process) ===")
    mm = mmap.mmap(-1, 4096)
    mv_i = memoryview(mm).cast("i")
    arr_i = (ctypes.c_int32 * 1024).from_buffer(mm)

    for name, fn in [
        ("memoryview.cast('i') OOB", lambda: mv_i[1024]),
        ("ctypes.Array.from_buffer OOB", lambda: arr_i[1024]),
    ]:
        try:
            fn()
            print(f"  {name}: NO ERROR (unexpected)")
        except IndexError as e:
            print(f"  {name}: caught IndexError ({e}) -> process alive")

    # Negative index gotcha in Python memoryview vs ctypes.Array!
    mv_i[1023] = 0x12345678
    print(f"  memoryview[-1] gotcha (wraps to end!): 0x{mv_i[-1]:08x}")
    try:
        _ = arr_i[-1]
        print(f"  ctypes.Array[-1] gotcha (wraps to end!): 0x{arr_i[-1]:08x}")
    except IndexError as e:
        print(f"  ctypes.Array[-1]: {e}")

    # NULL deref (offset 0) in mmap+memoryview without guard check
    print(f"  memoryview[0] without guard (silent read of offset 0): {mv_i[0]}")

    del arr_i
    mv_i.release()
    mm.close()


def probe_layout_and_bulk() -> None:
    print("\n=== 2. ctypes Structure/Union ABI & Bulk Ops ===")
    print(
        f"  DemoStruct {{char a; int32 b; double c;}}: sizeof={ctypes.sizeof(DemoStruct)}, "
        f"offsets=({DemoStruct.a.offset}, {DemoStruct.b.offset}, {DemoStruct.c.offset})"
    )
    u = FloatBits()
    u.f = 1.0
    print(f"  FloatBits union punning: 1.0f -> 0x{u.u:08x}")

    # libc.malloc availability check
    try:
        libc = ctypes.CDLL(None)
        has_malloc = hasattr(libc, "malloc") and hasattr(libc, "free")
        print(f"  CDLL(None) libc.malloc/free available: {has_malloc}")
    except OSError as e:
        print(f"  CDLL(None) unavailable: {e}")

    # 1 MiB memcpy: memoryview slice vs ctypes.memmove
    n = 1024 * 1024
    mm = mmap.mmap(-1, 2 * n)
    mv = memoryview(mm)
    base = ctypes.addressof(ctypes.c_ubyte.from_buffer(mm))
    reps = 500

    t0 = time.perf_counter()
    for _ in range(reps):
        mv[n : 2 * n] = mv[0:n]
    t_mv = (time.perf_counter() - t0) * 1000.0

    t0 = time.perf_counter()
    for _ in range(reps):
        ctypes.memmove(base + n, base, n)
    t_ct = (time.perf_counter() - t0) * 1000.0

    print(f"  1 MiB copy x{reps}: memoryview slice = {t_mv:.1f} ms | ctypes.memmove = {t_ct:.1f} ms")
    mv.release()
    mm.close()


def probe_sigsegv_child() -> None:
    import subprocess

    print("\n=== 3. SIGSEGV + faulthandler.enable() (child process probe) ===")
    code = (
        "import ctypes, faulthandler\n"
        "faulthandler.enable()\n"
        "print('before_crash', flush=True)\n"
        "x = ctypes.c_int.from_address(0).value\n"
    )
    proc = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True)
    print(f"  returncode: {proc.returncode} (signal {-proc.returncode if proc.returncode < 0 else 0})")
    print(f"  stdout: {proc.stdout.strip()!r}")
    stderr_lines = proc.stderr.strip().splitlines()
    print(f"  stderr ({len(stderr_lines)} lines):")
    for line in stderr_lines[:6]:
        print(f"    {line}")


def main() -> None:
    probe_bounds()
    probe_layout_and_bulk()
    if "--run-crash-probe" in sys.argv:
        probe_sigsegv_child()


if __name__ == "__main__":
    main()
