#!/usr/bin/env python3
"""Tests for v8.25: A1 string concat + line splice, A2 postfix ++/-- indexing,
B float/double + math.h + printf %f/%e/%g/%a + --float-eval=double."""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")
PROBES = [
    "research/claude/c89_probe/minor/strcat.c",
    "research/claude/c89_probe/minor/postidx.c",
    "research/claude/c89_probe/float/of_arith.c",
    "research/claude/c89_probe/float/of_memory.c",
    "research/claude/c89_probe/float/of_math.c",
    "research/claude/c89_probe/float/sloane_2frames.c",
]


def compile_and_run(src_bytes, flags=None, prefix=b""):
    cmd = [sys.executable, OTCC] + (flags or [])
    r = subprocess.run(cmd, input=src_bytes, capture_output=True)
    assert r.returncode == 0, f"compile failed ({flags}): {r.stderr.decode('utf-8', 'replace')}"
    rr = subprocess.run([sys.executable, "-c", prefix + r.stdout], input=b"", capture_output=True)
    return r.stdout, rr


def test_probes():
    modes = [[], ["--compact"], ["--no-inline"]]
    for rel in PROBES:
        p = os.path.join(ROOT, rel)
        exp = open(p[:-2] + ".expected", "rb").read()
        src = open(p, "rb").read()
        for flags in modes:
            _, rr = compile_and_run(src, flags)
            assert rr.returncode == 0, f"{rel} {flags} rc={rr.returncode} err={rr.stderr.decode('utf-8', 'replace')}"
            assert rr.stdout == exp, f"{rel} {flags} mismatch: got {rr.stdout[:120]!r} exp {exp[:120]!r}"


def test_a1_a2_edge_cases():
    src = (
        b'#include <stdio.h>\n'
        b'char g[] = "hi" /* comment */ "there";\n'
        b'int main() {\n'
        b'    static char s[] = "a" "bc";\n'
        b'    char l[] = "xy\\\nzw";\n'
        b'    char cr[] = "12\\\r\n34";\n'
        b'    int a[4] = {10, 20, 30, 40};\n'
        b'    int i = 1, *p = a;\n'
        b'    int v1 = i++[a];\n'
        b'    int v2 = i--[a];\n'
        b'    int v3 = (p++)[2];\n'
        b'    int v4 = *p;\n'
        b'    printf("%s %d %s %d %s %s %d %d %d %d %d\\n",\n'
        b'           g, (int)sizeof(g), s, (int)sizeof(s), l, cr,\n'
        b'           v1, v2, v3, v4, i);\n'
        b'    return 0;\n'
        b'}\n'
    )
    _, rr = compile_and_run(src)
    assert rr.returncode == 0, rr.stderr.decode("utf-8", "replace")
    assert rr.stdout == b"hithere 8 abc 4 xyzw 1234 20 30 30 20 1\n", rr.stdout


def test_float_eval_double_and_numpy_policy():
    blocker = b"import sys; sys.modules['numpy'] = None\n"

    # 1. Integer-only program must not import numpy or math
    int_src = b'int main(){ printf("%d\\n", 42); return 0; }\n'
    py_int, rr = compile_and_run(int_src, prefix=blocker)
    assert b"import numpy" not in py_int and b"import math" not in py_int
    assert rr.returncode == 0 and rr.stdout == b"42\n"

    # 2. Double-only program must not import numpy
    dbl_src = b'int main(){ double x = 1.5; printf("%.2f %.1f\\n", x * 2.0, sqrt(9.0)); return 0; }\n'
    py_dbl, rr = compile_and_run(dbl_src, prefix=blocker)
    assert b"import numpy" not in py_dbl
    assert rr.returncode == 0 and rr.stdout == b"3.00 3.0\n"

    # 3. Float program with --float-eval=double must not import numpy
    sloane = open(os.path.join(ROOT, "research/claude/c89_probe/float/sloane_2frames.c"), "rb").read()
    py_fe, rr = compile_and_run(sloane, flags=["--float-eval=double"], prefix=blocker)
    assert b"import numpy" not in py_fe
    assert rr.returncode == 0 and len(rr.stdout) == 3691

    # 4. Float programs work without numpy (struct backend) with zero numpy import
    for rel in (
        "research/claude/c89_probe/float/of_arith.c",
        "research/claude/c89_probe/float/of_memory.c",
        "research/claude/c89_probe/float/of_math.c",
        "research/claude/c89_probe/float/sloane_2frames.c",
    ):
        p = os.path.join(ROOT, rel)
        exp = open(p[:-2] + ".expected", "rb").read()
        src = open(p, "rb").read()
        py_code, rr = compile_and_run(src, prefix=blocker)
        assert b"import numpy" not in py_code, f"unexpected numpy import in {rel}"
        assert rr.returncode == 0, f"{rel} failed without numpy: {rr.stderr.decode('utf-8', 'replace')}"
        assert rr.stdout == exp, f"{rel} mismatch without numpy" 


def test_float_printf_and_uac():
    src = (
        b'#include <stdio.h>\n'
        b'int main() {\n'
        b'    float f = 0.1f;\n'
        b'    double d = 0.1;\n'
        b'    int eq = (f == d);\n'
        b'    int gt = ((f + 0.1) == (double)f + 0.1);\n'
        b'    printf("%d %d %a %A %#g %+08.2f %*.*f\\n",\n'
        b'           eq, gt, 1.0, 1.5, 1.0, 3.5, 7, 2, 1.25);\n'
        b'    puts("hello puts");\n'
        b'    return 0;\n'
        b'}\n'
    )
    _, rr = compile_and_run(src)
    assert rr.returncode == 0, rr.stderr.decode("utf-8", "replace")
    assert rr.stdout == b"0 1 0x1p+0 0X1.8P+0 1.00000 +0003.50    1.25\nhello puts\n", rr.stdout




def test_ieee_edge_cases_vs_gcc():
    import tempfile
    c_src = (
        b'#include <stdio.h>\n'
        b'int main(void) {\n'
        b'    float zf = 0.0f, nzf = -0.0f, pf = 1.0f, nf = -1.0f;\n'
        b'    double zd = 0.0, nzd = -0.0, pd = 1.0, nd = -1.0;\n'
        b'    float f1 = pf / zf, f2 = zf / zf, f3 = nf / zf, f4 = pf / nzf;\n'
        b'    double d1 = pd / zd, d2 = zd / zd, d3 = nd / zd, d4 = pd / nzd;\n'
        b'    float ov1 = 3e38f * 10.0f, ov2 = -3e38f * 10.0f;\n'
        b'    float big = 16777216.0f;\n'
        b'    float big1 = big + 1.0f;\n'
        b'    float big2 = big; ++big2;\n'
        b'    float big3 = big; float *bp = &big3; float rpre = ++(*bp);\n'
        b'    float m01 = 0.1f * 3.0f;\n'
        b'    float cd = 1.0f; cd /= zf;\n'
        b'    double cdd = -1.0; cdd /= zd;\n'
        b'    printf("fdiv: %.1f %d %.1f %.1f\\n", f1, f2 != f2, f3, f4);\n'
        b'    printf("ddiv: %.1f %d %.1f %.1f\\n", d1, d2 != d2, d3, d4);\n'
        b'    printf("ov: %.1f %.1f\\n", ov1, ov2);\n'
        b'    printf("prec: %.1f %.1f %.1f %.1f %.9f\\n", big1, big2, big3, rpre, m01);\n'
        b'    printf("cdiv: %.1f %.1f\\n", cd, cdd);\n'
        b'    return 0;\n'
        b'}\n'
    )
    with tempfile.TemporaryDirectory() as td:
        c_path = os.path.join(td, "edge.c")
        exe = os.path.join(td, "edge")
        open(c_path, "wb").write(c_src)
        subprocess.run(["gcc", "-O2", c_path, "-o", exe], check=True)
        gcc_out = subprocess.run([exe], capture_output=True, check=True).stdout
    blocker = b"import sys; sys.modules['numpy'] = None\n"
    for flags in ([], ["--compact"], ["--no-asan"]):
        _, rr = compile_and_run(c_src, flags=flags, prefix=blocker)
        assert rr.returncode == 0, f"edge {flags} rc={rr.returncode}: {rr.stderr.decode()}"
        assert rr.stdout == gcc_out, f"edge {flags} mismatch: got {rr.stdout!r} exp {gcc_out!r}"


if __name__ == "__main__":
    test_probes()
    test_a1_a2_edge_cases()
    test_float_eval_double_and_numpy_policy()
    test_float_printf_and_uac()
    test_ieee_edge_cases_vs_gcc()
    print("test_float: ALL OK")
