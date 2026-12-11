#!/usr/bin/env python3
"""v8.22 tests: B1 (&global_scalar via _slot), B2 (ptr ++/--/+=/=- via _padd & _pdiff),
and B3 (typedef lexical scoping & shadowing by params/locals)."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")
OTCC_C = os.path.join(ROOT, "otcc_py.c")


def run_cmd(cmd, stdin_data=b""):
    return subprocess.run(cmd, input=stdin_data, stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def compile_and_run_py(src, flags=(), expect_run_err=False):
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "t.c")
        ppath = os.path.join(td, "t.py")
        with open(cpath, "w") as f:
            f.write(src)
        r = run_cmd([sys.executable, OTCC, *flags, cpath])
        if r.returncode != 0:
            raise AssertionError(f"otcc_py failed ({flags}):\n{r.stderr.decode()}")
        with open(ppath, "wb") as f:
            f.write(r.stdout)
        rr = run_cmd([sys.executable, ppath])
        if expect_run_err:
            assert rr.returncode != 0, f"expected runtime error, got rc=0 stdout={rr.stdout!r}"
            return r.stdout.decode(), rr.stderr.decode()
        if rr.returncode != 0:
            raise AssertionError(f"python run failed ({flags}):\n{rr.stderr.decode()}")
        return r.stdout.decode(), rr.stdout.decode()


def compile_and_run_gcc(src):
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "t.c")
        epath = os.path.join(td, "t.bin")
        with open(cpath, "w") as f:
            f.write(src)
        r = run_cmd(["gcc", "-std=c99", "-w", "-O1", cpath, "-o", epath])
        if r.returncode != 0:
            raise AssertionError(f"gcc failed:\n{r.stderr.decode()}")
        rr = run_cmd([epath])
        if rr.returncode != 0:
            raise AssertionError(f"gcc run failed (rc={rr.returncode}):\n{rr.stderr.decode()}")
        return rr.stdout.decode()


def check_vs_gcc(name, src, modes=((), ("--no-inline",), ("--compact",), ("--trap",))):
    expected = compile_and_run_gcc(src)
    for m in modes:
        _, got = compile_and_run_py(src, flags=m)
        if got != expected:
            raise AssertionError(f"{name} mismatch ({m}):\nexpected:\n{expected!r}\ngot:\n{got!r}")


def test_b1_global_addr():
    src = """
#include <stdio.h>
int g1, g2 = 7, *gp, ga[3] = {4, 5, 6};
int g3 = 10;
int *gp3 = &g3;
char gc = 120;
char gs[] = "abc", *gq = "xyz";

static inline int read_g2(void) { return g2; }

void bump_g2(int *p) { *p = *p + 2; }

int main(void) {
    int x = 1, *p = &x, a[2], y;
    a[0] = 3; a[1] = 4; y = x + a[1];
    gp = &g2;
    *gp = 9;
    bump_g2(&g2);
    g2++;
    ++g2;
    g2 += 3;
    *gp3 = *gp3 + 5;
    char *pc = &gc;
    *pc = (char)130;
    printf("%d %d %d %d %d %d %d %d %d %s %s %d\\n",
           y, *p, *gp, g2, read_g2(), g3, *gp3, (int)gc, ga[2], gs, gq, (int)sizeof(gs));
    return 0;
}
"""
    check_vs_gcc("b1_global_addr", src)

    # extern scalar address-of must fail at compile time, not silently emit broken Python
    with tempfile.TemporaryDirectory() as td:
        hpath = os.path.join(td, "m.h")
        cpath = os.path.join(td, "u.c")
        with open(hpath, "w") as f:
            f.write("extern int ext_v;\n")
        with open(cpath, "w") as f:
            f.write('#include "m.h"\nint main(void) { int *p = &ext_v; return *p; }\n')
        r = run_cmd([sys.executable, OTCC, "--use-rt", "-I", td, cpath])
        assert r.returncode != 0 and "address of global scalar" in r.stderr.decode(), r.stderr.decode()
    print("   B1 (&global_scalar via _slot, multi-decl, inline, char wrap, extern diag) ok")


def test_b2_ptr_inc_compound():
    src = """
#include <stdio.h>
#include <stdlib.h>

int *gp_arr;

int main(void) {
    int *a = malloc(6 * sizeof(int));
    int i;
    for (i = 0; i < 6; i++) a[i] = (i + 1) * 10;

    /* cs2.c repro */
    int *p = a;
    p++;
    int d1 = (int)(p - a);
    int d0 = (int)(a - a);
    int dn = (int)(a - p);

    /* standalone += / -= / -- */
    p += 3;
    int v4 = *p;
    p -= 2;
    int v2 = *p;
    p--;
    int v1 = *p;

    /* expression postfix & prefix ++ / -- and compound += / -= */
    int *q = a;
    int e0 = *q++;
    int e1 = *++q;
    int e2 = *(q += 2);
    int e3 = *--q;
    int e4 = *q--;
    int e5 = *(q -= 2);

    /* global pointer */
    gp_arr = a;
    gp_arr++;
    gp_arr += 2;
    int gv = *gp_arr;

    /* char* malloc + free(p++) */
    char *s = malloc(4);
    s[0] = 'A'; s[1] = 'B'; s[2] = 'C'; s[3] = 0;
    char *sp = s;
    char c0 = *sp++;
    char c1 = *sp++;
    int sd = (int)(sp - s);
    char *f0 = s;
    free(f0++);
    free(a);

    printf("%d %d %d %d %d %d | %d %d %d %d %d %d | %d | %c %c %d\\n",
           d1, d0, dn, v4, v2, v1, e0, e1, e2, e3, e4, e5, gv, c0, c1, sd);
    return 0;
}
"""
    check_vs_gcc("b2_ptr_inc_compound", src)

    # ASan negative OOB still catches p--; *p;
    oob_src = """
#include <stdlib.h>
int main(void) {
    int *a = malloc(4 * sizeof(int));
    int *p = a;
    p--;
    int x = *p;
    free(a);
    return x;
}
"""
    _, err = compile_and_run_py(oob_src, flags=("--asan",), expect_run_err=True)
    assert "negative out-of-bounds" in err, f"expected ASan negative OOB, got:\n{err}"
    print("   B2 (ptr ++/--/+=/=- via _padd, _pdiff, free(p++), ASan negative OOB) ok")


def test_b3_typedef_shadow():
    src = """
#include <stdio.h>
typedef int T;
typedef char *S;

int f1(int T) { return T * 2; }
T f2(T T) { return T + 3; }

int f3(void) {
    int T = 10;
    int r = T + 5;
    {
        typedef short T;
        T s = 7;
        r = r + s + (int)sizeof(T);
    }
    T = T + 1;
    return r + T;
}

int f4(void) {
    int sum = 0;
    for (int T = 1; T <= 4; T++) {
        sum = sum + T;
    }
    T after = 100;
    return sum + after;
}

int main(void) {
    T x = 4;
    S msg = "ok";
    printf("%d %d %d %d %s\\n", f1(x), f2(x), f3(), f4(), msg);
    return 0;
}
"""
    check_vs_gcc("b3_typedef_shadow", src)
    print("   B3 (typedef shadowing by param/local/for-init and nested re-typedef) ok")


def test_stage0_san(stage0_san):
    src = """
typedef int T;
int g = 7, *gp;
int f(int T) { return T * 2; }
int main(void) {
    gp = &g; *gp = 9;
    int *a = malloc(4 * sizeof(int));
    int *p = a; p++; p += 1; p -= 1; p--;
    T x = (int)(p - a) + f(*gp);
    free(a);
    return x - 18;
}
"""
    for flags in ((), ("--compact",), ("--no-inline",)):
        r = run_cmd([stage0_san, *flags], stdin_data=src.encode())
        assert r.returncode == 0, f"stage0_san failed ({flags}):\n{r.stderr.decode()}"
        serr = r.stderr.decode()
        assert "AddressSanitizer" not in serr and "UndefinedBehaviorSanitizer" not in serr and "LeakSanitizer" not in serr, serr
    print("   stage0 ASan+UBSan on B1/B2/B3 suite: 0 errors, 0 leaks ok")


def main():
    with tempfile.TemporaryDirectory() as td:
        stage0_san = os.path.join(td, "stage0_san")
        r = run_cmd([
            "gcc", "-O1", "-g", "-Wall", "-Wextra", "-Werror",
            "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
            OTCC_C, "-o", stage0_san,
        ])
        assert r.returncode == 0, f"stage0_san build failed:\n{r.stderr.decode()}"

        test_b1_global_addr()
        test_b2_ptr_inc_compound()
        test_b3_typedef_shadow()
        test_stage0_san(stage0_san)
    print("ALL V8.22 (B1/B2/B3) TESTS PASSED!")


if __name__ == "__main__":
    main()
