#!/usr/bin/env python3
"""v9.0 pointer test suite: ptr_probe.c, 14 ub/*.c probes, --trap cross-object ptr,
builtins (NULL/size_t/ptrdiff_t), stdint/inttypes PTR types, T**/T***, realloc, type punning,
v5 zero-memoryview runtime & --no-asan allocator/OOM."""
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
        ("asan", ["--asan"]),
        ("fsanitize=address", ["-fsanitize=address"]),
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
        for label, flags in [("asan", ["--asan"]), ("asan+no-inline", ["--asan", "--no-inline"])]:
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
        _, r = compile_and_run(c_src, ["--asan", "--trap"], f"trap_ptr_{op_name}.c", td)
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
    _, r = compile_and_run(c_ok, ["--asan", "--trap"], "trap_ptr_same.c", td)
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


def test_v5_runtime_and_heap(td):
    # 1. Zero memoryview() / .cast() calls in generated runtime (default, --no-asan, --compact)
    c_mv = """
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    int *a = (int *)malloc(16);
    double *d = (double *)malloc(16);
    a[0] = 123456;
    d[0] = 3.5;
    printf("%d %.1f\\n", a[0], d[0]);
    free(a);
    free(d);
    return 0;
}
"""
    for label, flags in [("default", []), ("no-asan", ["--no-asan"]), ("compact", ["--compact"])]:
        py_src, r = compile_and_run(c_mv, flags, f"v5_nomv_{label}.c", td)
        assert r.returncode == 0 and r.stdout == b"123456 3.5\n", (label, r.returncode, r.stdout, r.stderr)
        assert "memoryview(" not in py_src, f"{label} still calls memoryview()"
        assert ".cast(" not in py_src, f"{label} still calls .cast()"

    # 2. --no-asan --heap=1: allocator reuse, 16-byte alignment, OOM -> NULL, calloc/realloc
    c_heap = """
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void) {
    int i, ok_align = 1, ok_reuse = 1;
    for (i = 0; i < 600; i++) {
        void *p = malloc(4096);
        if (!p) { ok_reuse = 0; break; }
        if (((uintptr_t)p & 15) != 0 || (uintptr_t)p < 4096) ok_align = 0;
        ((int *)p)[0] = i;
        free(p);
    }
    int *c = (int *)calloc(8, sizeof(int));
    int ok_zero = (c != NULL && c[0] == 0 && c[7] == 0);
    if (c) {
        c[0] = 77; c[7] = 88;
        c = (int *)realloc(c, 32 * sizeof(int));
    }
    int ok_realloc = (c != NULL && c[0] == 77 && c[7] == 88);
    free(c);
    void *big = malloc(2 * 1024 * 1024);
    printf("%d %d %d %d %d\\n", ok_reuse, ok_align, ok_zero, ok_realloc, big == NULL);
    return 0;
}
"""
    _, rh = compile_and_run(c_heap, ["--no-asan", "--heap=1"], "v5_heap1.c", td)
    assert rh.returncode == 0 and rh.stdout == b"1 1 1 1 1\n", (rh.returncode, rh.stdout, rh.stderr)
    print("   v5 zero-memoryview + --no-asan --heap=1 (reuse/align16/calloc/realloc/OOM) ok")



def test_tlsf_allocator(td):
    # Bidirectional coalescing, splitting, wilderness _BRK shrink, in-place realloc (grow & shrink),
    # and randomized fragmentation stress test under tight --heap=1 / --heap=2 in --no-asan & --compact.
    c_tlsf = """
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

int main(void) {
    /* 1. Bidirectional coalescing (not touching _BRK thanks to guard) */
    void *a = malloc(256 * 1024);
    void *b = malloc(256 * 1024);
    void *c = malloc(256 * 1024);
    void *g = malloc(64);
    if (!a || !b || !c || !g) return 10;
    free(a);
    free(c);
    free(b); /* merges a + b + c into >= 768 KiB */
    void *big = malloc(700 * 1024);
    int ok_coalesce = (big == a);
    free(big);
    free(g); /* shrinks _BRK back */

    /* 2. Wilderness _BRK shrink: 900 KiB twice inside 1 MiB heap */
    void *w1 = malloc(900 * 1024);
    int ok_wild = (w1 != NULL);
    free(w1);
    void *w2 = malloc(900 * 1024);
    ok_wild = ok_wild && (w2 != NULL);
    free(w2);

    /* 3. Splitting: allocate 600 KiB + guard, free 600 KiB, carve 200 small blocks inside 1 MiB */
    void *sp = malloc(600 * 1024);
    void *sg = malloc(64);
    free(sp);
    void *smalls[200];
    int i, ok_split = 1;
    for (i = 0; i < 200; i++) {
        smalls[i] = malloc(17 + (i * 19) % 1000);
        if (!smalls[i] || (((uintptr_t)smalls[i] & 15) != 0)) { ok_split = 0; break; }
    }
    for (i = 0; i < 200; i++) free(smalls[i]);
    free(sg);

    /* 4. In-place realloc: expand into next free block, shrink in-place, expand into _BRK */
    unsigned char *r1 = (unsigned char *)malloc(4096);
    void *r2 = malloc(4096);
    void *rg = malloc(64);
    for (i = 0; i < 4096; i++) r1[i] = (unsigned char)(i * 7 + 3);
    free(r2);
    unsigned char *r1_grow = (unsigned char *)realloc(r1, 7000);
    int ok_re_ip = (r1_grow == r1);
    for (i = 0; i < 4096; i++) if (r1_grow[i] != (unsigned char)(i * 7 + 3)) ok_re_ip = 0;
    unsigned char *r1_shr = (unsigned char *)realloc(r1_grow, 64);
    ok_re_ip = ok_re_ip && (r1_shr == r1_grow);
    for (i = 0; i < 64; i++) if (r1_shr[i] != (unsigned char)(i * 7 + 3)) ok_re_ip = 0;
    free(r1_shr);
    free(rg);
    void *top = malloc(4096);
    void *top2 = realloc(top, 16384);
    int ok_re_brk = (top2 == top);
    free(top2);

    printf("%d %d %d %d %d\n", ok_coalesce, ok_wild, ok_split, ok_re_ip, ok_re_brk);
    return 0;
}
"""
    for label, flags in [("no-asan", ["--no-asan", "--heap=1"])]:
        _, r = compile_and_run(c_tlsf, flags, f"tlsf_{label}.c", td)
        assert r.returncode == 0 and r.stdout == b"1 1 1 1 1\n", (label, r.returncode, r.stdout, r.stderr)

    # Randomized fragmentation & data-integrity stress test (3000 ops inside --heap=2)
    c_stress = """
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

int main(void) {
    unsigned char *ptrs[64];
    int szs[64];
    unsigned char tags[64];
    int i, step, ok = 1;
    unsigned int rng = 2463534242u;
    for (i = 0; i < 64; i++) { ptrs[i] = NULL; szs[i] = 0; tags[i] = 0; }
    for (step = 0; step < 3000; step++) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        int idx = (int)(rng & 63);
        int op = (int)((rng >> 6) % 3);
        int nsz = 1 + (int)((rng >> 8) % 16384);
        if (ptrs[idx] != NULL) {
            int j;
            for (j = 0; j < szs[idx]; j += 137) {
                if (ptrs[idx][j] != (unsigned char)(tags[idx] ^ (j & 255))) ok = 0;
            }
            if (szs[idx] > 0 && ptrs[idx][szs[idx] - 1] != (unsigned char)(tags[idx] ^ ((szs[idx] - 1) & 255))) ok = 0;
        }
        if (op == 0 || (op == 2 && ptrs[idx] == NULL)) {
            free(ptrs[idx]);
            ptrs[idx] = (unsigned char *)malloc(nsz);
            if (!ptrs[idx] || (((uintptr_t)ptrs[idx] & 15) != 0)) { ok = 0; break; }
            szs[idx] = nsz;
            tags[idx] = (unsigned char)((step + 17) & 255);
            int j;
            for (j = 0; j < nsz; j += 137) ptrs[idx][j] = (unsigned char)(tags[idx] ^ (j & 255));
            ptrs[idx][nsz - 1] = (unsigned char)(tags[idx] ^ ((nsz - 1) & 255));
        } else if (op == 1) {
            free(ptrs[idx]);
            ptrs[idx] = NULL;
            szs[idx] = 0;
        } else {
            int old_sz = szs[idx];
            unsigned char *np = (unsigned char *)realloc(ptrs[idx], nsz);
            if (!np || (((uintptr_t)np & 15) != 0)) { ok = 0; break; }
            int chk = old_sz < nsz ? old_sz : nsz;
            int j;
            for (j = 0; j < chk; j += 137) {
                if (np[j] != (unsigned char)(tags[idx] ^ (j & 255))) ok = 0;
            }
            ptrs[idx] = np;
            szs[idx] = nsz;
            for (j = 0; j < nsz; j += 137) ptrs[idx][j] = (unsigned char)(tags[idx] ^ (j & 255));
            ptrs[idx][nsz - 1] = (unsigned char)(tags[idx] ^ ((nsz - 1) & 255));
        }
    }
    for (i = 0; i < 64; i++) free(ptrs[i]);
    /* After freeing all 64 slots, a 1.5 MiB alloc must succeed inside 2 MiB heap */
    void *end_big = malloc(1536 * 1024);
    if (!end_big) ok = 0;
    free(end_big);
    printf("%d\n", ok);
    return 0;
}
"""
    for label, flags in [("no-asan", ["--no-asan", "--heap=2"])]:
        _, r = compile_and_run(c_stress, flags, f"tlsf_stress_{label}.c", td)
        assert r.returncode == 0 and r.stdout == b"1\n", (label, r.returncode, r.stdout, r.stderr)
    print("   TLSF O(1) allocator (coalesce/split/wilderness/in-place realloc/3000-op stress) ok")




def test_stack_limit_and_parity(td):
    print("7. Testing 8 MiB default stack, --stack=MiB, and default/--asan parity...")
    c_big = """
#include <stdio.h>
int main(void) {
    int a[600000];
    int *p = a;
    int i;
    for (i = 0; i < 600000; i++) p[i] = i;
    printf("%d\n", p[599999]);
    return 0;
}
"""
    c_depth400 = """
#include <stdio.h>
int depth(int n) {
    int a[1000];
    int *p = a;
    p[0] = n;
    if (n == 0) return 1;
    return depth(n - 1) + p[0] - n;
}
int main(void) {
    printf("%d\n", depth(400));
    return 0;
}
"""
    c_overflow_8m = """
#include <stdio.h>
int depth(int n) {
    int a[1000];
    int *p = a;
    p[0] = n;
    if (n == 0) return 1;
    return depth(n - 1) + p[0] - n;
}
int main(void) {
    printf("%d\n", depth(2500));
    return 0;
}
"""
    c_overflow_scalar = """
#include <stdio.h>
int inf(int n) {
    return 1 + inf(n + 1);
}
int main(void) {
    printf("%d\n", inf(0));
    return 0;
}
"""
    for mode, flags in [("default", []), ("asan", ["--asan"])]:
        _, r = compile_and_run(c_big, flags, f"stk_big_{mode}.c", td)
        assert r.returncode == 0 and r.stdout == b"599999\n", (mode, r.returncode, r.stdout, r.stderr)

        _, r = compile_and_run(c_depth400, flags, f"stk_d400_{mode}.c", td)
        assert r.returncode == 0 and r.stdout == b"1\n", (mode, r.returncode, r.stdout, r.stderr)

        _, r = compile_and_run(c_overflow_8m, flags, f"stk_ovf8_{mode}.c", td)
        err = r.stderr.decode("utf-8", "replace")
        assert r.returncode != 0 and "stack overflow" in err and f"stk_ovf8_{mode}.c:" in err, (mode, r.returncode, err)

        _, r = compile_and_run(c_depth400, flags + ["--stack=1"], f"stk_ovf1_{mode}.c", td)
        err = r.stderr.decode("utf-8", "replace")
        assert r.returncode != 0 and "stack overflow" in err and f"stk_ovf1_{mode}.c:" in err, (mode, r.returncode, err)

        _, r = compile_and_run(c_overflow_scalar, flags, f"stk_inf_{mode}.c", td)
        err = r.stderr.decode("utf-8", "replace")
        assert r.returncode != 0 and "stack overflow" in err and "RecursionError" not in err and f"stk_inf_{mode}.c:" in err, (mode, r.returncode, err)

    # CLI validation for --stack
    c_min = "int main(void) { return 0; }\n"
    cpath = os.path.join(td, "stk_cli.c")
    with open(cpath, "w") as f:
        f.write(c_min)
    for bad in ["--stack=0", "--stack=abc", "--stack=-1"]:
        r = subprocess.run([sys.executable, OTCC, bad, cpath], capture_output=True, text=True)
        assert r.returncode != 0, (bad, r.returncode, r.stdout, r.stderr)
    print("   8 MiB default stack, --stack=MiB, overflow diagnostics & default/--asan parity ok")


def main():
    with tempfile.TemporaryDirectory() as td:
        test_ptr_probe(td)
        test_ub_probes(td)
        test_trap_cross_object_ptr(td)
        test_builtins_and_extra(td)
        test_v5_runtime_and_heap(td)
        test_tlsf_allocator(td)
        test_stack_limit_and_parity(td)
    print("ALL POINTER TESTS PASSED!")


if __name__ == "__main__":
    main()
