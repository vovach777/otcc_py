#!/usr/bin/env python3
"""Verify v7 diagnostics & dialect rules (tests/diag/*)."""
import os, subprocess, sys, tempfile

ROOT = os.getcwd()
STAGE1 = os.path.join(ROOT, "stage1.py")
DIAG = os.path.join(ROOT, "tests", "diag")

GCC_MATCH_TESTS = [
    "addr_of_local.c",
    "casts.c",
    "local_array.c",
    "sizeof_expr.c",
    "unsigned_mem_wrap.c",
    "u32_arith.c",
]

COMPILE_ERR_TESTS = [
    ("unsigned_locals.c", ["unsigned_locals.c:3: error: unsigned scalar 'a'"]),
    ("mixed_compare.c", [
        "mixed_compare.c:3: error: unsigned scalar 'b'",
        "mixed_compare.c:5: error: mixed signed/unsigned comparison",
    ]),
]

RUNTIME_ERR_TESTS = [
    ("stack_uar.c", "stack_uar.c:10: in main(): runtime error: use-after-free"),
    ("unsigned_mem_trap.c", "unsigned_mem_trap.c:5: in main(): runtime error: value out of range for typed memory"),
]

with tempfile.TemporaryDirectory() as td:
    for name in GCC_MATCH_TESTS:
        cpath = os.path.join(DIAG, name)
        binpath = os.path.join(td, name + ".bin")
        pypath = os.path.join(td, name + ".py")
        subprocess.run(["gcc", "-O2", "-w", cpath, "-o", binpath], check=True)
        g = subprocess.run([binpath], capture_output=True, text=True, check=True)
        cp = subprocess.run([sys.executable, STAGE1, "--src", name],
                            input=open(cpath).read(), capture_output=True, text=True)
        assert cp.returncode == 0, f"{name} compile failed: {cp.stderr}"
        assert cp.stderr == "", f"{name} unexpected compiler stderr: {cp.stderr}"
        open(pypath, "w").write(cp.stdout)
        r = subprocess.run([sys.executable, pypath], capture_output=True, text=True)
        assert r.returncode == 0, f"{name} runtime failed: {r.stderr}"
        assert r.stderr == "", f"{name} unexpected runtime stderr: {r.stderr}"
        assert r.stdout == g.stdout, f"{name} mismatch:\ngcc={g.stdout!r}\npy ={r.stdout!r}"
        print(f"   {name} == gcc ok")

    for name, needles in COMPILE_ERR_TESTS:
        cpath = os.path.join(DIAG, name)
        cp = subprocess.run([sys.executable, STAGE1, "--src", name],
                            input=open(cpath).read(), capture_output=True, text=True)
        assert cp.returncode != 0, f"{name}: expected compile error, got rc=0"
        for needle in needles:
            assert needle in cp.stderr, f"{name}: missing {needle!r} in stderr:\n{cp.stderr}"
        print(f"   {name} compile error ok")

    for name, needle in RUNTIME_ERR_TESTS:
        cpath = os.path.join(DIAG, name)
        pypath = os.path.join(td, name + ".py")
        cp = subprocess.run([sys.executable, STAGE1, "--src", name],
                            input=open(cpath).read(), capture_output=True, text=True)
        assert cp.returncode == 0, f"{name} compile failed: {cp.stderr}"
        open(pypath, "w").write(cp.stdout)
        r = subprocess.run([sys.executable, pypath], capture_output=True, text=True)
        assert r.returncode != 0, f"{name}: expected runtime error, got rc=0"
        assert needle in r.stderr, f"{name}: missing {needle!r} in stderr:\n{r.stderr}"
        print(f"   {name} runtime error ok")

    # Extra dialect checks: long long compile error + division by zero C runtime error
    cp_ll = subprocess.run([sys.executable, STAGE1, "--src", "ll.c"],
                           input="int main() {\nlong long x;\nreturn 0;\n}\n",
                           capture_output=True, text=True)
    assert cp_ll.returncode != 0 and "ll.c:2: error: long long is not supported" in cp_ll.stderr, cp_ll.stderr

    cp_div = subprocess.run([sys.executable, STAGE1, "--src", "div0.c"],
                            input="int f(int a, int b) {\nreturn a / b;\n}\nint main() {\nreturn f(10, 0);\n}\n",
                            capture_output=True, text=True)
    assert cp_div.returncode == 0, cp_div.stderr
    div_py = os.path.join(td, "div0.py")
    open(div_py, "w").write(cp_div.stdout)
    r_div = subprocess.run([sys.executable, div_py], capture_output=True, text=True)
    assert r_div.returncode != 0 and "div0.c:2: in f(): runtime error: integer division by zero" in r_div.stderr, r_div.stderr
    print("   long long + div0 diagnostics ok")
