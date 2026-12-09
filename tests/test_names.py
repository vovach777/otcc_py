#!/usr/bin/env python3
"""Tests for v8.15: disjoint user vs compiler/runtime namespaces (no silent name collisions)."""
import os
import subprocess
import sys
import tempfile

ROOT = os.getcwd()
STAGE1 = os.path.join(ROOT, "otcc_py.py")
SRC_C = os.path.join(ROOT, "otcc_py.c")


def compile_and_run_both(c_src, td, name, stage0_san=None):
    results = {}
    for mode, extra in [("default", []), ("no-inline", ["--no-inline"])]:
        cp = subprocess.run(
            [sys.executable, STAGE1, "--src", name] + extra,
            input=c_src.encode("utf-8"),
            capture_output=True,
        )
        assert cp.returncode == 0, f"{name} ({mode}): compile failed:\n{cp.stderr.decode()}"
        assert cp.stderr == b"", f"{name} ({mode}): unexpected stderr:\n{cp.stderr.decode()}"
        if stage0_san is not None:
            cs = subprocess.run(
                [stage0_san, "--src", name] + extra,
                input=c_src.encode("utf-8"),
                capture_output=True,
            )
            assert cs.returncode == 0, f"{name} ({mode}): stage0_san failed:\n{cs.stderr.decode()}"
            assert cs.stdout == cp.stdout, f"{name} ({mode}): stage0_san != otcc_py.py"
        py_path = os.path.join(td, f"{name}.{mode}.py")
        with open(py_path, "wb") as f:
            f.write(cp.stdout)
        r = subprocess.run([sys.executable, py_path], input=b"", capture_output=True)
        assert r.returncode == 0, f"{name} ({mode}): runtime failed:\n{r.stderr.decode()}"
        assert r.stderr == b"", f"{name} ({mode}): runtime stderr:\n{r.stderr.decode()}"
        results[mode] = r.stdout.decode("utf-8")

    assert results["default"] == results["no-inline"], (
        f"{name}: default != --no-inline:\ndef={results['default']!r}\nni ={results['no-inline']!r}"
    )
    return results["default"]


def compile_and_run_gcc(c_src, td, name):
    c_path = os.path.join(td, name)
    bin_path = os.path.join(td, name + ".bin")
    with open(c_path, "w") as f:
        f.write("#include <stdio.h>\n#include <stdlib.h>\n" + c_src)
    r = subprocess.run(["gcc", "-O2", "-w", c_path, "-o", bin_path],
                       input="", capture_output=True, text=True)
    assert r.returncode == 0, f"{name}: gcc failed:\n{r.stderr}"
    run = subprocess.run([bin_path], input=b"", capture_output=True)
    assert run.returncode == 0, f"{name}: gcc bin failed:\n{run.stderr.decode()}"
    return run.stdout.decode("utf-8")


def main():
    with tempfile.TemporaryDirectory() as td:
        stage0_san = os.path.join(td, "stage0_san")
        r_san = subprocess.run(
            ["gcc", "-O1", "-g", "-fsanitize=address,undefined",
             "-fno-sanitize-recover=all", SRC_C, "-o", stage0_san],
            input="", capture_output=True, text=True,
        )
        if r_san.returncode != 0:
            stage0_san = None

        # Bug 1: renamed local must not collide with global/local/param x__1, x__2, _L1_x
        c_bug1 = r"""
int x__1 = 77;
int _L1_x = 100;

int t1() {
    int x = 1;
    { int x = 2; { int x = 3; } }
    return x + x__1 + _L1_x;
}

int t2(int x__1) {
    int x = 10;
    { int x = 20; { int x = 30; } }
    return x + x__1;
}

int main() {
    int x__2 = 55;
    int x = 5;
    { int x = 6; { int x = 7; } }
    printf("%d %d %d\n", t1(), t2(4), x + x__2);
    return 0;
}
"""
        out = compile_and_run_both(c_bug1, td, "bug1_names.c", stage0_san)
        assert out == compile_and_run_gcc(c_bug1, td, "bug1_names_g.c") == "178 14 60\n", out
        print("   Bug 1 (x__1, x__2, _L1_x global/param/local vs renamed blocks) == gcc ok")

        # Bug 2: compiler temps (_i0, _i1, _ia0) and runtime names (_neg, _rd, _printf, _stk, _OUT)
        c_bug2 = r"""
int idx(int k) { return k; }
static inline int sq(int v) { return v * v; }
static inline int pair_sum(int a, int b) { return a * 10 + b; }
void bump(int *p) { *p = *p + 1; }

int _helper(int _i0) {
    return _i0 + 1;
}

int main() {
    int _i0 = 7;
    int _i1 = 8;
    int _ia0 = 9;
    int _neg = 11;
    int _rd = 12;
    int _printf = 13;
    int _stk = 14;
    int _OUT = 15;
    int range = 16;
    int globals = 17;
    int in = 18;
    int v_in = 19;

    int b[4];
    b[0] = 1; b[1] = 2; b[2] = 3; b[3] = 4;
    int r = b[idx(1) + 1];
    int q = sq(idx(2) + 1) + pair_sum(idx(3), idx(4));
    int acc = 0;
    for (int i = 0; i < 4; i++) acc = acc + b[i];
    bump(&_i0);
    int h = _helper(20);
    {
        int _i0 = 99;
        r = r + (_i0 - 99);
    }
    printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
        r, _i0, _i1, _ia0, _neg, _rd, _printf, _stk, _OUT,
        range, globals, in, v_in, q + acc, h);
    return 0;
}
"""
        out = compile_and_run_both(c_bug2, td, "bug2_names.c", stage0_san)
        ref = compile_and_run_gcc(c_bug2, td, "bug2_names_g.c")
        assert out == ref, f"bug2_names mismatch:\npy ={out!r}\ngcc={ref!r}"
        print("   Bug 2 (_i0, _i1, _ia0, _neg, _rd, _printf, _stk, _OUT, range, globals, in/v_in, _helper) == gcc ok")

        # Diagnostics still report original C names
        c_diag = "int main() {\n    int _i0 = 1; _i0 = _i0++ + 1;\n    return _i0;\n}\n"
        cp_d = subprocess.run([sys.executable, STAGE1, "--Werror", "--src", "diag_names.c"],
                              input=c_diag, capture_output=True, text=True)
        assert cp_d.returncode != 0 and "unsequenced modification and access to '_i0'" in cp_d.stderr, cp_d.stderr
        print("   diagnostics preserve original C identifier names ok")

    print("ALL NAMESPACE COLLISION TESTS PASSED!")


if __name__ == "__main__":
    main()
