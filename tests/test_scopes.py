#!/usr/bin/env python3
"""Tests for v8.14: block-scoped lexical renaming and inline call/global hygiene."""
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

        # Bug 1: block local shadowing global must not leak after block
        c_bug1 = r"""
int g = 5;
int main() {
    int r;
    { int g = 1000; r = g; }
    r = g + 1;
    printf("%d\n", r);
    return 0;
}
"""
        out = compile_and_run_both(c_bug1, td, "bug1.c", stage0_san)
        assert out == compile_and_run_gcc(c_bug1, td, "bug1_g.c") == "6\n", out
        print("   Bug 1 (block local shadowing global) == gcc ok")

        # Bug 2: nested local shadowing, sibling blocks, parameter shadowing, 3 levels, for-scope
        c_bug2 = r"""
int f(int x) {
    { int x = 2; x = x + 1; }
    return x;
}

int main() {
    int r = 0;
    { int x = 1; r = r + x; }
    { int x; x = 5; r = r + x; }
    { int y = 2; { int y = 3; r = r + y; } r = r + y; }
    int z = 10;
    {
        int z = 20;
        {
            int z = 30;
            r = r + z;
        }
        r = r + z;
    }
    r = r + z;
    int i = 100;
    int s = 0;
    for (int i = 0; i < 4; i++) {
        s = s + i;
    }
    printf("%d %d %d %d\n", r, f(10), i, s);
    return 0;
}
"""
        out = compile_and_run_both(c_bug2, td, "bug2.c", stage0_san)
        assert out == compile_and_run_gcc(c_bug2, td, "bug2_g.c") == "71 10 100 6\n", out
        print("   Bug 2 (nested/sibling/param/3-level/for shadowing) == gcc ok")

        # Bug 3: inline reading global after block shadowing, top-level shadowing, param shadowing, 2-level nested inline
        c_bug3 = r"""
int g = 5;
static inline int useg(int a) { return a + g; }
static inline int nest(int a) { return useg(a) + 300; }

int with_param(int g) {
    return useg(1) + nest(0) + g;
}

int main() {
    int r1;
    { int g = 1000; r1 = g; }
    int r2 = useg(1);
    int r3 = nest(0);
    int r4 = 0;
    {
        int g = 1000;
        r4 = nest(0) + g;
    }
    int r5 = with_param(50);
    printf("%d %d %d %d %d\n", r1, r2, r3, r4, r5);
    return 0;
}
"""
        out = compile_and_run_both(c_bug3, td, "bug3.c", stage0_san)
        assert out == compile_and_run_gcc(c_bug3, td, "bug3_g.c") == "1000 6 305 1305 361\n", out
        print("   Bug 3 (inline reading global with block/nested/param shadowing) == gcc ok")

        # Bug 4: inline calling function whose name is shadowed by caller local, block local, or parameter
        c_bug4 = r"""
int idx(int k) { return k + 1; }
static inline int callf(int a) { return idx(a); }
static inline int callf2(int a) { return callf(a) * 2; }

int h1() {
    int idx = 50;
    return callf(1) + idx;
}

int h2(int idx) {
    return callf(1) + callf2(2) + idx;
}

int h3() {
    int r = 0;
    { int idx = 77; r = callf(1) + idx; }
    return r + callf(3);
}

int main() {
    printf("%d %d %d\n", h1(), h2(50), h3());
    return 0;
}
"""
        out = compile_and_run_both(c_bug4, td, "bug4.c", stage0_san)
        assert out == compile_and_run_gcc(c_bug4, td, "bug4_g.c") == "52 58 83\n", out
        print("   Bug 4 (inline calling function shadowed by local/param/block) == gcc ok")

        # Extra: escaped locals (&x) and local arrays in shadowed blocks + original C name in diagnostics
        c_stk = r"""
void inc(int *p) { *p = *p + 1; }
int main() {
    int x = 10;
    inc(&x);
    int a[2]; a[0] = 1; a[1] = 2;
    int s = 0;
    {
        int x = 20;
        inc(&x);
        int a[2]; a[0] = 100; a[1] = 200;
        s = x + a[0] + a[1];
    }
    printf("%d %d %d\n", x, a[0] + a[1], s);
    return 0;
}
"""
        out = compile_and_run_both(c_stk, td, "t_stk.c", stage0_san)
        assert out == compile_and_run_gcc(c_stk, td, "t_stk_g.c") == "11 3 321\n", out

        # Diagnostics show original C name, not renamed Python name
        c_diag = "int g = 5;\nint main() {\n    { int g = 1; g = g++ + 1; }\n    return 0;\n}\n"
        cp_d = subprocess.run([sys.executable, STAGE1, "--Werror", "--src", "diag_scope.c"],
                              input=c_diag, capture_output=True, text=True)
        assert cp_d.returncode != 0 and "unsequenced modification and access to 'g'" in cp_d.stderr, cp_d.stderr
        print("   shadowed _stk/escaped locals + original C name in diagnostics ok")

    print("ALL SCOPE & HYGIENE TESTS PASSED!")


if __name__ == "__main__":
    main()
