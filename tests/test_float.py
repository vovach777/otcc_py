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

    # 4. Float program without numpy gives clear RuntimeError mentioning --float-eval=double
    arith = open(os.path.join(ROOT, "research/claude/c89_probe/float/of_arith.c"), "rb").read()
    py_ar, rr = compile_and_run(arith, prefix=blocker)
    assert b"_F0 = _f32(" in py_ar, "expected hoisted float32 literal constant _F0"
    assert rr.returncode != 0
    err = rr.stderr.decode("utf-8", "replace")
    assert "numpy" in err.lower() and "--float-eval=double" in err, err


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


if __name__ == "__main__":
    test_probes()
    test_a1_a2_edge_cases()
    test_float_eval_double_and_numpy_policy()
    test_float_printf_and_uac()
    print("test_float: ALL OK")
