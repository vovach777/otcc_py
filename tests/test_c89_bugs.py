#!/usr/bin/env python3
"""v8.21 tests: 3 bugs (U"..." OOB, multi-decl _stk, missing main), --compact empty-call elision,
and basic C89 (multi-declarators, typedef, implicit int, K&R, array param decay)."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OTCC = os.path.join(ROOT, "otcc_py.py")
OTCC_C = os.path.join(ROOT, "otcc_py.c")


def run_cmd(cmd, stdin_data=b""):
    return subprocess.run(cmd, input=stdin_data, stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def compile_and_run_py(src, flags=(), args=()):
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
        rr = run_cmd([sys.executable, ppath, *args])
        if rr.returncode != 0:
            raise AssertionError(f"python run failed ({flags}):\n{rr.stderr.decode()}")
        return r.stdout.decode(), rr.stdout.decode()


def compile_and_run_gcc(src, args=()):
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "t.c")
        epath = os.path.join(td, "t.bin")
        with open(cpath, "w") as f:
            f.write(src)
        r = run_cmd(["gcc", "-std=c89", "-w", "-O1", cpath, "-o", epath])
        if r.returncode != 0:
            raise AssertionError(f"gcc failed:\n{r.stderr.decode()}")
        rr = run_cmd([epath, *args])
        if rr.returncode != 0:
            raise AssertionError(f"gcc run failed (rc={rr.returncode}):\n{rr.stderr.decode()}")
        return rr.stdout.decode()


def check_vs_gcc(name, src, modes=((), ("--no-inline",), ("--compact",)), args=()):
    expected = compile_and_run_gcc(src, args=args)
    for m in modes:
        _, got = compile_and_run_py(src, flags=m, args=args)
        if got != expected:
            raise AssertionError(f"{name} mismatch ({m}):\nexpected:\n{expected!r}\ngot:\n{got!r}")


def test_bug1_wide_str_and_ft_bounds(stage0_san):
    cases = [
        'unsigned int *salmon = U"... is very yummy";\nint main(void) { return 0; }\n',
        'int *a = u"hello";\nint main(void) { return 0; }\n',
        'char *a = u8"hello";\nint main(void) { return 0; }\n',
        'int *a = L"hello";\nint main(void) { return 0; }\n',
        'int main(void) { char *s = U"inside"; return s[0]; }\n',
    ]
    for src in cases:
        r = run_cmd([sys.executable, OTCC], stdin_data=src.encode())
        assert r.returncode != 0, f"expected compile error for {src!r}"
        err = r.stderr.decode()
        assert "wide/UTF string literal" in err, f"unexpected stderr: {err!r}"
        # Also verify stage0 ASan+UBSan has 0 OOB/UB/leaks
        rs = run_cmd([stage0_san], stdin_data=src.encode())
        assert rs.returncode != 0, f"stage0_san expected compile error for {src!r}"
        serr = rs.stderr.decode()
        assert "AddressSanitizer" not in serr and "UndefinedBehaviorSanitizer" not in serr and "LeakSanitizer" not in serr, (
            f"sanitizer error on {src!r}:\n{serr}"
        )
        assert "wide/UTF string literal" in serr, f"unexpected stage0 stderr: {serr!r}"

    # Verify identifiers named U, u, u8, L still work normally when not followed by '"'
    ok_src = """
#include <stdio.h>
int U = 10, u = 20, u8 = 30, L = 40;
int main(void) {
    printf("%d %d %d %d\\n", U, u, u8, L);
    return 0;
}
"""
    check_vs_gcc("bug1_ident_U", ok_src)
    print("   Bug 1 (wide/UTF string literals + ft_load/ft_restore bounds + ASan/UBSan) ok")


def test_bug2_multi_decl_stk():
    # 1998/dlowe repro + initializer-with-bracket + call-with-comma + typedef
    src = """
#include <stdio.h>
int helper(int a, int b) { return a + b; }
int main(void) {
    char *poo = "poot", *Poo = "pootpoot", O[9];
    int b[3] = {7, 8, 9};
    int a = b[1], c = helper(1, 2), Q[4];
    O[0] = 'O'; O[1] = 'K'; O[2] = 0;
    Q[0] = a; Q[1] = c; Q[2] = b[0]; Q[3] = b[2];
    printf("%s %s %s %d %d %d %d\\n", poo, Poo, O, Q[0], Q[1], Q[2], Q[3]);
    return 0;
}
"""
    check_vs_gcc("bug2_dlowe", src)
    print("   Bug 2 (multi-declarator local array _stk) ok")


def test_bug3_missing_main():
    no_main = "int f(int x) { return x + 1; }\n"
    fwd_main = "int main(void);\nint f(int x) { return x + 1; }\n"
    for src in (no_main, fwd_main):
        for flags in ((), ("--use-rt",)):
            r = run_cmd([sys.executable, OTCC, *flags], stdin_data=src.encode())
            assert r.returncode != 0, f"expected missing main error for {flags}"
            assert "undefined reference to 'main'" in r.stderr.decode(), r.stderr.decode()
        # --mod must succeed without main
        rm = run_cmd([sys.executable, OTCC, "--mod"], stdin_data=src.encode())
        assert rm.returncode == 0, f"--mod failed without main: {rm.stderr.decode()}"
    print("   Bug 3 (undefined reference to 'main' in standalone/--use-rt, allowed in --mod) ok")


def test_compact_empty_call_elision():
    src = """
#include <stdio.h>
#include <stdlib.h>

int g_cnt = 0;
int bump(int v) { g_cnt = g_cnt + v; return g_cnt; }
void nop0(void) {}
void nop1(int x) { ; ; }
void nop2(int a, int b) {}

int main(void) {
    char *p = malloc(16);
    char *q = malloc(16);
    char *r = malloc(16);
    free(p);
    if (1) free(q);
    {
        free(r);
    }
    nop0();
    nop1(42);
    nop2(bump(1), bump(10));
    int i = 0;
    for (nop0(); i < 3; nop0()) {
        if (i == 1) { i++; continue; }
        i++;
    }
    int k = 0;
    char *arr = malloc(8);
    free(arr + (k++));
    printf("%d %d %d\\n", g_cnt, i, k);
    return 0;
}
"""
    expected = compile_and_run_gcc(src)
    py_code, got = compile_and_run_py(src, flags=("--compact",))
    assert got == expected, f"compact elision output mismatch: expected {expected!r}, got {got!r}"
    # Verify _free, nop0, nop1, nop2 definitions and calls are completely absent!
    assert "def _free" not in py_code, "def _free should be absent in --compact"
    assert "_free(" not in py_code, "_free( call should be elided in --compact"
    assert "def nop0" not in py_code, "def nop0 should be tree-shaken in --compact"
    assert "def nop1" not in py_code, "def nop1 should be tree-shaken in --compact"
    assert "def nop2" not in py_code, "def nop2 should be tree-shaken in --compact"
    assert "nop0(" not in py_code and "nop1(" not in py_code and "nop2(" not in py_code

    # Default mode must still work identically
    _, got_def = compile_and_run_py(src, flags=())
    assert got_def == expected
    print("   --compact empty-call elision (free + user empty fns + side-effecting args + control flow) ok")


def test_c89_multi_decl():
    src = """
#include <stdio.h>
int ga = 1, *gp = 0, garr[3] = {10, 20, 30}, guns[] = {4, 5};
char *gs = "ok", gbuf[8] = "hi", gch = 'Z';
int gx, gy = 7;

int main(void) {
    int la = 2, *lp = &la, larr[3] = {100, 200, 300}, luns[] = {8, 9};
    char *ls = "yes", lbuf[8] = "abc", luns_s[] = "xy", lch = 'A';
    gp = &garr[1];
    *lp = *lp + 5;
    printf("%d %d %d %d %d %d %d %s %s %c %d %d\\n",
           ga, *gp, garr[0], garr[2], guns[0], guns[1], gx, gs, gbuf, gch, gy, la);
    printf("%d %d %d %d %s %s %s %c\\n",
           larr[0], larr[2], luns[0], luns[1], ls, lbuf, luns_s, lch);
    return 0;
}
"""
    check_vs_gcc("c89_multi_decl", src)
    print("   C89 multi-declarators (global & local, ptr/array/brace/string init) ok")


def test_c89_typedef():
    src = """
#include <stdio.h>
typedef int G;
typedef G *GP;
typedef unsigned char U8;
typedef char **C;

G add_g(G a, G b) {
    typedef int LocalT;
    {
        typedef int OnlyTd;
    }
    LocalT r = a + b;
    return r;
}

int main(int argc, C argv) {
    G x = 10, y = 20;
    GP p1 = &x, p2 = &y;
    U8 ub[2];
    ub[0] = (U8)300;
    ub[1] = 250;
    int u = (int)(U8)300;
    C c1 = argv + 1, c2 = argv + 2;
    printf("%d %d %d %d %d %d %d %d %d %d %s %s\\n",
           argc, add_g(*p1, *p2), u, (int)ub[0], (int)ub[1], (int)sizeof(G), (int)sizeof(U8),
           (int)sizeof(GP), (int)sizeof(C), (int)sizeof(c2), *c1, *c2);
    return 0;
}
"""
    check_vs_gcc("c89_typedef", src, args=("foo", "bar"))
    print("   C89 typedef (top-level, local, ptr-depth inheritance, casts, sizeof) ok")


def test_c89_implicit_int_and_kr():
    src = """
#include <stdio.h>
typedef int MyInt;
M, W = 5, V;
*gptr;

static dbl(x) { return x * 2; }

f(l) { return l + 1; }

add(a, b)
int a, b;
{
    return a + b;
}

sum_arr(a, n)
MyInt a[];
int n;
{
    int s = 0, i = 0;
    while (i < n) { s = s + a[i]; i++; }
    return s;
}

int sum_ansi(int a[], int n) {
    int s = 0, i = 0;
    while (i < n) { s = s + a[i]; i++; }
    return s;
}

main(argc, argv)
char **argv;
{
    int arr[4] = {1, 2, 3, 4};
    M = 3; V = 7;
    gptr = &arr[2];
    printf("%d %d %d %d %d %d %d %d %s\\n",
           M, *gptr, V, dbl(6), f(9), add(10, 20),
           sum_arr(arr, 4), sum_ansi(arr, 4), argc > 1 ? argv[1] : "none");
    return 0;
}
"""
    check_vs_gcc("c89_implicit_int_kr", src, args=("hello",))
    print("   C89 implicit int, K&R params & T param[] array decay ok")


def test_stage0_san_c89(stage0_san):
    combined = """
typedef int G;
typedef char *S;
A, B = 2;
add(x, y) G x, y; { return x + y; }
main(argc, argv) S *argv; {
    S p = "ok", q = "hi", buf[8];
    G a = 1, *pa = &a, arr[3] = {1, 2, 3};
    buf[0] = 'x';
    return add(*pa, arr[2]) + A + B - 7;
}
"""
    for flags in ((), ("--compact",), ("--no-inline",)):
        r = run_cmd([stage0_san, *flags], stdin_data=combined.encode())
        assert r.returncode == 0, f"stage0_san failed ({flags}):\n{r.stderr.decode()}"
        serr = r.stderr.decode()
        assert "AddressSanitizer" not in serr and "UndefinedBehaviorSanitizer" not in serr and "LeakSanitizer" not in serr, serr
    print("   stage0 ASan+UBSan on C89 suite: 0 errors, 0 leaks ok")


def main():
    with tempfile.TemporaryDirectory() as td:
        stage0_san = os.path.join(td, "stage0_san")
        r = run_cmd([
            "gcc", "-O1", "-g", "-Wall", "-Wextra", "-Werror",
            "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
            OTCC_C, "-o", stage0_san,
        ])
        assert r.returncode == 0, f"stage0_san build failed:\n{r.stderr.decode()}"

        test_bug1_wide_str_and_ft_bounds(stage0_san)
        test_bug2_multi_decl_stk()
        test_bug3_missing_main()
        test_compact_empty_call_elision()
        test_c89_multi_decl()
        test_c89_typedef()
        test_c89_implicit_int_and_kr()
        test_stage0_san_c89(stage0_san)
    print("ALL C89 & BUG-FIX TESTS PASSED!")


if __name__ == "__main__":
    main()
