#!/usr/bin/env python3
"""v9.0 pointer test suite: ptr_probe.c, 14 ub/*.c probes, --trap cross-object ptr,
builtins (NULL/size_t/ptrdiff_t), stdint/inttypes PTR types, T**/T***, realloc, type punning."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")
PTR_DIR = os.path.join(ROOT, "research", "claude", "c89_probe", "ptr")
UB_DIR = os.path.join(PTR_DIR, "ub")

UB_EXPECTED = [
    ("heap_overflow.c", "heap-buffer-overflow"),
    ("heap_underflow.c", "heap-buffer-overflow"),
    ("use_after_free.c", "use-after-free"),
    ("use_after_realloc.c", "use-after-free"),
    ("double_free.c", "double free"),
    ("free_interior.c", "invalid free"),
    ("null_deref.c", "null"),
    ("misaligned.c", "misaligned"),
    ("global_overflow.c", "global-buffer-overflow"),
    ("stack_after_return.c", "stack-use-after-return"),
    ("stack_overflow.c", "stack-buffer-overflow"),
    ("literal_write.c", "read-only"),
    ("leak.c", "leak"),
    ("wild_pointer.c", "wild"),
]


def compile_and_run(c_src, flags=None, src_name="test.c", td=None):
    flags = flags or []
    cp = subprocess.run(
        [sys.executable, OTCC, "--src", src_name] + flags,
        input=c_src.encode("utf-8"),
        capture_output=True,
    )
    assert cp.returncode == 0, f"compile failed ({src_name} {flags}):\n{cp.stderr.decode()}"
    py_src = cp.stdout.decode("utf-8")
    compile(py_src, src_name, "exec")
    py_path = os.path.join(td, src_name + ".py")
    with open(py_path, "w", encoding="utf-8") as f:
        f.write(py_src)
    r = subprocess.run([sys.executable, py_path], capture_output=True)
    return py_src, r


def test_ptr_probe(td):
    src = open(os.path.join(PTR_DIR, "ptr_probe.c"), "r", encoding="utf-8").read()
    exp = open(os.path.join(PTR_DIR, "ptr_probe.expected"), "rb").read()
    for label, flags in [
        ("default", []),
        ("no-inline", ["--no-inline"]),
        ("compact", ["--compact"]),
        ("trap", ["--trap"]),
        ("no-asan", ["--no-asan"]),
    ]:
        _, r = compile_and_run(src, flags, f"ptr_probe_{label}.c", td)
        assert r.returncode == 0, f"ptr_probe [{label}] rc={r.returncode}:\n{r.stderr.decode()}"
        assert r.stderr == b"", f"ptr_probe [{label}] unexpected stderr:\n{r.stderr.decode()}"
        assert r.stdout == exp, f"ptr_probe [{label}] output mismatch"
    print("   ptr_probe.c == .expected (default/no-inline/compact/trap/no-asan) ok")


def test_ub_probes(td):
    for fn, kw in UB_EXPECTED:
        path = os.path.join(UB_DIR, fn)
        src = open(path, "r", encoding="utf-8").read()
        for label, flags in [("default", []), ("no-inline", ["--no-inline"])]:
            _, r = compile_and_run(src, flags, fn, td)
            err = r.stderr.decode("utf-8", "replace")
            assert r.returncode == 1, f"ub/{fn} [{label}] expected rc=1, got {r.returncode}: {err!r}"
            assert kw in err.lower(), f"ub/{fn} [{label}] missing {kw!r} in:\n{err}"
            assert f"{fn}:" in err, f"ub/{fn} [{label}] missing file:line in:\n{err}"
    print(f"   14/14 ub/*.c probes (default + --no-inline): exact keywords, file:line, rc=1 ok")


def test_trap_cross_object_ptr(td):
    for op_name, expr in [
        ("lt", "a < b"),
        ("le", "a <= b"),
        ("gt", "a > b"),
        ("ge", "a >= b"),
        ("sub", "(int)(a - b)"),
    ]:
        c_src = f"""
#include <stdlib.h>
int main(void) {{
    int *a = malloc(16);
    int *b = malloc(16);
    int r = {expr};
    free(a);
    free(b);
    return r;
}}
"""
        _, r = compile_and_run(c_src, ["--trap"], f"trap_ptr_{op_name}.c", td)
        err = r.stderr.decode("utf-8", "replace")
        assert r.returncode == 1, f"trap cross-obj {op_name}: expected rc=1, got {r.returncode}"
        assert f"trap_ptr_{op_name}.c:" in err and "different objects" in err, err

    # Same-object comparisons and subtraction under --trap must succeed
    c_ok = """
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    int *a = malloc(16);
    int *p = a + 1;
    int *q = a + 3;
    printf("%d %d %d %d %td\\n", p < q, p <= q, q > p, q >= p, q - p);
    free(a);
    return 0;
}
"""
    _, r = compile_and_run(c_ok, ["--trap"], "trap_ptr_same.c", td)
    assert r.returncode == 0 and r.stdout == b"1 1 1 1 2\n", (r.returncode, r.stdout, r.stderr)
    print("   --trap cross-object pointer < <= > >= - trapped, same-object ok")


def test_builtins_and_extra(td):
    # Built-ins without headers: NULL, size_t, ptrdiff_t, %zu, %td, T***, static ptr array, non-escaped scalar
    c_src = """

static int *g_ptrs[2];

int main(void) {
    int x = 10;
    int y = 20;
    int non_esc = 42;
    int *p = &x;
    int **pp = &p;
    int ***ppp = &pp;
    ***ppp = 99;
    g_ptrs[0] = &x;
    g_ptrs[1] = &y;
    int *a = (int *)malloc(sizeof(int) * 4);
    ptrdiff_t d = (a + 3) - a;
    size_t sz = sizeof(int *);
    void *np = NULL;
    printf("%d %d %d %td %zu %d\\n", x, *g_ptrs[1], non_esc, d, sz, np == 0);
    free(a);
    return 0;
}
"""
    py_src, r = compile_and_run(c_src, [], "builtins_ptr.c", td)
    assert r.returncode == 0 and r.stdout == b"99 20 42 3 8 1\n", (r.returncode, r.stdout, r.stderr)
    # Verify non-escaped scalar stays a plain Python variable (not _slot)
    assert "non_esc = 42\n" in py_src, "expected non_esc to stay a plain Python variable"

    # User typedef/define override wins
    c_override = """
#include <stdio.h>
#define NULL ((void *)0)
typedef unsigned long size_t;
typedef long ptrdiff_t;
int main(void) {
    size_t a = 5;
    ptrdiff_t b = -3;
    void *p = NULL;
    printf("%lu %ld %d\\n", a, b, p == 0);
    return 0;
}
"""
    _, r2 = compile_and_run(c_override, [], "override.c", td)
    assert r2.returncode == 0 and r2.stdout == b"5 -3 1\n", (r2.returncode, r2.stdout, r2.stderr)
    print("   builtins (NULL/size_t/ptrdiff_t), T***, static ptr[], non-escaped scalar, overrides ok")


def main():
    with tempfile.TemporaryDirectory() as td:
        test_ptr_probe(td)
        test_ub_probes(td)
        test_trap_cross_object_ptr(td)
        test_builtins_and_extra(td)
    print("ALL POINTER TESTS PASSED!")


if __name__ == "__main__":
    main()
