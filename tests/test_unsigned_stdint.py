#!/usr/bin/env python3
"""Tests for v8.26: unsigned scalars, <stdint.h>, <inttypes.h>, printf length
modifiers (hh/h/l/ll/j), INTn_C/UINTn_C, and pointer-to-integer cast error."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")


def compile_and_run(src_bytes, flags=None):
    cmd = [sys.executable, OTCC] + (flags or [])
    r = subprocess.run(cmd, input=src_bytes, capture_output=True)
    assert r.returncode == 0, f"compile failed ({flags}): {r.stderr.decode('utf-8', 'replace')}"
    compile(r.stdout.decode("utf-8"), "<otcc_gen>", "exec")
    rr = subprocess.run([sys.executable, "-c", r.stdout], input=b"", capture_output=True)
    return r.stdout, rr


def test_reference_probes():
    modes = [[], ["--compact"], ["--no-inline"], ["--trap"]]
    for name in ("unsigned_probe.c", "stdint_probe.c", "assign_expr.c", "char_compound_expr.c"):
        p = os.path.join(ROOT, "tests", name)
        src = open(p, "rb").read()
        exp = open(p[:-2] + ".expected", "rb").read()
        for flags in modes:
            _, rr = compile_and_run(src, flags)
            assert rr.returncode == 0, f"{name} {flags}: rc={rr.returncode} err={rr.stderr.decode('utf-8', 'replace')}"
            assert rr.stdout == exp, f"{name} {flags}: got {rr.stdout!r} exp {exp!r}"


def test_fast_types_bounds_and_c_macros():
    src = (
        b'#include <stdio.h>\n'
        b'#include <stdint.h>\n'
        b'#include <inttypes.h>\n'
        b'int main(void) {\n'
        b'    int_fast8_t f8 = INT_FAST8_MAX;\n'
        b'    int_fast16_t f16 = INT_FAST16_MIN;\n'
        b'    uint_fast16_t uf16 = UINT_FAST16_MAX;\n'
        b'    int_fast32_t f32 = INT_FAST32_MAX;\n'
        b'    uint_fast32_t uf32 = UINT_FAST32_MAX;\n'
        b'    uint64_t c64 = UINT64_C(0x123456789abcdef0);\n'
        b'    int64_t s64 = INT64_C(-1234567890123);\n'
        b'    uf16 += 1;\n'
        b'    uf32 += 1;\n'
        b'    printf("%" PRIdFAST8 " %" PRIdFAST16 " %" PRIuFAST16 " %" PRIdFAST32 " %" PRIuFAST32 "\\n",\n'
        b'           f8, f16, uf16, f32, uf32);\n'
        b'    printf("%" PRIx64 " %" PRId64 " %d\\n", c64, s64, __OTCC_PY_VERSION__);\n'
        b'    return 0;\n'
        b'}\n'
    )
    exp = b"1073741823 -1073741824 0 1152921504606846975 0\n123456789abcdef0 -1234567890123 907\n"
    for flags in ([], ["--compact"], ["--no-inline"], ["--trap"]):
        _, rr = compile_and_run(src, flags)
        assert rr.returncode == 0, f"fast_bounds {flags}: {rr.stderr.decode('utf-8', 'replace')}"
        assert rr.stdout == exp, f"fast_bounds {flags}: got {rr.stdout!r} exp {exp!r}"

    # --trap catches signed overflow on int_fast16_t (31-bit: 2^30 - 1 + 1)
    ovf_src = (
        b'#include <stdint.h>\n'
        b'int main(void) { int_fast16_t x = INT_FAST16_MAX; x = x + (int_fast16_t)1; return (int)x; }\n'
    )
    _, rr = compile_and_run(ovf_src, ["--trap"])
    assert rr.returncode != 0 and b"signed integer overflow" in rr.stderr, rr.stderr


def test_printf_length_modifiers():
    src = (
        b'#include <stdio.h>\n'
        b'#include <stdint.h>\n'
        b'#include <inttypes.h>\n'
        b'int main(void) {\n'
        b'    int x = 0x12345680;\n'
        b'    int64_t s64 = -1;\n'
        b'    uint64_t u64 = ((uint64_t)1 << 40) + 7;\n'
        b'    printf("%hhd %hhu %hhx %hhX %hho\\n", x, x, x, x, x);\n'
        b'    printf("%hd %hu %hx %hX %ho\\n", x, x, x, x, x);\n'
        b'    printf("%ld %lu %lx %lX %lo\\n", x, x, x, x, x);\n'
        b'    printf("%lld %llu %llx %llX %llo\\n", s64, u64, u64, u64, u64);\n'
        b'    printf("%jd %ju %jx %lc\\n", s64, u64, u64, 65);\n'
        b'    return 0;\n'
        b'}\n'
    )
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "pf.c")
        bpath = os.path.join(td, "pf")
        open(cpath, "wb").write(src)
        subprocess.run(["gcc", "-std=gnu99", "-O2", "-w", cpath, "-o", bpath], check=True)
        g = subprocess.run([bpath], input=b"", capture_output=True, check=True)
        for flags in ([], ["--compact"], ["--no-inline"]):
            _, rr = compile_and_run(src, flags)
            assert rr.returncode == 0, f"printf {flags}: {rr.stderr.decode('utf-8', 'replace')}"
            assert rr.stdout == g.stdout, f"printf {flags}: got {rr.stdout!r} exp {g.stdout!r}"

    # Also test printf length modifiers with float runtime active
    fsrc = (
        b'#include <stdio.h>\n'
        b'#include <stdint.h>\n'
        b'#include <inttypes.h>\n'
        b'int main(void) {\n'
        b'    double d = 1.5;\n'
        b'    uint64_t u = UINT64_MAX;\n'
        b'    printf("%.1f %" PRIu64 " %hhd\\n", d, u, 255);\n'
        b'    return 0;\n'
        b'}\n'
    )
    _, rr = compile_and_run(fsrc)
    assert rr.returncode == 0 and rr.stdout == b"1.5 18446744073709551615 -1\n", rr.stdout
    _, rls = compile_and_run(b'int main(void){ printf("%ls %lc\\n", "ok", 66); return 0; }\n')
    assert rls.returncode == 0 and rls.stdout == b"ok B\n", rls.stdout


def test_header_isolation_and_ptr_cast_error():
    # Without #include <stdint.h>, user can define own uint8_t
    own_src = (
        b'#include <stdio.h>\n'
        b'typedef int uint8_t;\n'
        b'int main(void) { uint8_t x = 1000; printf("%d %d\\n", x, (int)sizeof(uint8_t)); return 0; }\n'
    )
    _, rr = compile_and_run(own_src)
    assert rr.returncode == 0 and rr.stdout == b"1000 4\n", rr.stdout

    # intptr_t / uintptr_t must NOT be defined
    iptr_src = b'#include <stdint.h>\nint main(void) { intptr_t x = 0; return (int)x; }\n'
    r = subprocess.run([sys.executable, OTCC], input=iptr_src, capture_output=True)
    assert r.returncode != 0, "intptr_t should not be defined"

    # (long)p and (int)p must fail at compile time with file:line
    for cast_t in (b"long", b"int"):
        csrc = b'int main(void) { int a[2]; int *p = a; return (' + cast_t + b')p; }\n'
        r = subprocess.run([sys.executable, OTCC, "--src", "pcast.c"], input=csrc, capture_output=True)
        assert r.returncode != 0, f"({cast_t.decode()})p should fail at compile time"
        err = r.stderr.decode("utf-8", "replace")
        assert "pcast.c:1: error: cannot cast pointer" in err, err

    # (void)p must still work
    vsrc = b'int main(void) { int a[2]; int *p = a; (void)p; return 0; }\n'
    _, rr = compile_and_run(vsrc)
    assert rr.returncode == 0




def test_assign_expr_compile_and_narrowing():
    src = (
        b'#include <stdio.h>\n'
        b'int main(void) {\n'
        b'    char v = 100; unsigned char u = 200;\n'
        b'    char *pv = &v;\n'
        b'    float f = 1.0f; double d = 2.0;\n'
        b'    int h[4];\n'
        b'    h[0] = (*pv *= 3);\n'
        b'    h[1] = (v <<= 1);\n'
        b'    h[2] = (u /= -1);\n'
        b'    h[3] = (v |= 0x80);\n'
        b'    if ((f += 1.5f) > 2.0f && (d = f + 1.0) > 3.0) {\n'
        b'        printf("%d %d %d %d %.1f %.1f\n", h[0], h[1], h[2], h[3], f, d);\n'
        b'    }\n'
        b'    return 0;\n'
        b'}\n'
    )
    for flags in ([], ["--compact"], ["--no-inline"]):
        _, rr = compile_and_run(src, flags)
        assert rr.returncode == 0, f"assign_extra {flags}: {rr.stderr.decode('utf-8', 'replace')}"
        assert rr.stdout == b"44 88 56 -40 2.5 3.5\n", f"assign_extra {flags}: {rr.stdout!r}"

if __name__ == "__main__":
    test_reference_probes()
    test_fast_types_bounds_and_c_macros()
    test_printf_length_modifiers()
    test_header_isolation_and_ptr_cast_error()
    test_assign_expr_compile_and_narrowing()
    print("test_unsigned_stdint: ALL OK")
