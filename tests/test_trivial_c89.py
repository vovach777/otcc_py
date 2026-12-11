#!/usr/bin/env python3
"""Tests for v8.23 trivial C89 layer (T1-T6):
T1: comma operator (stmt, for init/step + continue, expr, ternary middle, call args)
T2: reverse indexing (i[a], 2[a], 1["xyz"], "abc"[2], 3[a] = 9, int + ptr)
T3: do ... while (continue -> condition, break, single-stmt without braces)
T4: function prototypes in declarator lists & local prototypes
T5: switch (fallthrough, default anywhere, break/continue in loop, empty, char, Duff error)
T6: array of pointers (global, local, static, brace init, *arr[i], ASan OOB & UAF)
"""
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OTCC = str(ROOT / "otcc_py.py")
TRIVIAL_DIR = ROOT / "research" / "claude" / "c89_probe" / "trivial"
MODES = [("default", []), ("compact", ["--compact"]), ("no-inline", ["--no-inline"])]


def compile_and_run(c_src: str, flags=None, expect_compile_fail=False):
    flags = flags or []
    r = subprocess.run(
        [sys.executable, OTCC] + flags,
        input=c_src.encode("utf-8"),
        capture_output=True,
    )
    if expect_compile_fail:
        assert r.returncode != 0, f"expected compile error, got rc=0\n{r.stdout.decode()}"
        return r.stderr.decode("utf-8", errors="replace")
    assert r.returncode == 0, f"compile failed (flags={flags}):\n{r.stderr.decode()}"
    rr = subprocess.run(
        [sys.executable, "-"],
        input=r.stdout,
        capture_output=True,
    )
    return rr.returncode, rr.stdout.decode("utf-8", errors="replace"), rr.stderr.decode("utf-8", errors="replace")


def check_all_modes(name: str, c_src: str, expected: str):
    for mname, flags in MODES:
        rc, out, err = compile_and_run(c_src, flags)
        assert rc == 0, f"{name} [{mname}] failed rc={rc}:\n{err}"
        assert out == expected, f"{name} [{mname}] mismatch:\n  got: {out!r}\n  exp: {expected!r}"


def test_reference_probes():
    probes = sorted(TRIVIAL_DIR.glob("*.c"))
    assert len(probes) >= 6, f"expected at least 6 trivial probes, found {len(probes)}"
    for cfile in probes:
        exp = cfile.with_suffix(".expected").read_text(encoding="utf-8")
        src = cfile.read_text(encoding="utf-8")
        check_all_modes(cfile.name, src, exp)


def test_t1_comma_edges():
    src = r'''
int ret_comma(int a) { return (a += 2, a * 3); }
int main() {
    int i, j, s = 0;
    for (i = 0, j = 10; i < 6; i++, j -= 2) {
        if (i == 2) continue;
        s += i + j;
    }
    printf("%d %d %d\n", s, j, ret_comma(4));
    return 0;
}
'''
    # i=0,j=10 -> +10; i=1,j=8 -> +9; i=2,j=6 -> skip (step runs!); i=3,j=4 -> +7; i=4,j=2 -> +6; i=5,j=0 -> +5
    # sum = 37, j after loop = -2, ret_comma(4) = 18
    check_all_modes("t1_comma_edges", src, "37 -2 18\n")


def test_t2_revidx_edges():
    src = r'''
int main() {
    int a[4];
    int i = 2;
    char *s = "world";
    a[0] = 10; a[1] = 20; a[2] = 30; a[3] = 40;
    i[a] = 99;
    (1 + 2)[a] += 5;
    printf("%d %d %d %c\n", i[a], (1 + 1)[a], 3[a], *(3 + s));
    return 0;
}
'''
    check_all_modes("t2_revidx_edges", src, "99 99 45 l\n")

    # ASan catches negative reverse index (-1)[a]
    neg_src = r'''
int main() {
    int a[3]; a[0] = 1;
    return (-1)[a];
}
'''
    rc, _, err = compile_and_run(neg_src, ["--asan"])
    assert rc != 0 and ("out-of-bounds" in err or "IndexError" in err or "ASan" in err), f"expected ASan on (-1)[a], got rc={rc} err={err}"


def test_t3_dowhile_edges():
    src = r'''
int main() {
    int c = 0, s = 0, i = 0;
    do { c++; continue; } while (0);
    do {
        int j = 0;
        i++;
        do {
            j++;
            if (j == 2) continue;
            s += j;
        } while (j < 3);
        if (i == 2) break;
    } while (i < 5);
    printf("%d %d %d\n", c, i, s);
    return 0;
}
'''
    # c=1 (continue in do..while(0) exits!); inner j=1(+1), j=2(skip), j=3(+3) => +4 per i; i=1,2 => s=8
    check_all_modes("t3_dowhile_edges", src, "1 2 8\n")


def test_t4_protos_edges():
    src = r'''
int f1(), g_v, f2(int x);
static int st_fn();
int main() {
    { int only_proto(); }
    g_v = 10;
    printf("%d %d %d %d\n", g_v, f1(), f2(5), st_fn());
    return 0;
}
int f1() { return 11; }
int f2(int x) { return x * 3; }
static int st_fn() { return 77; }
'''
    check_all_modes("t4_protos_edges", src, "10 11 15 77\n")


def test_t5_switch_edges():
    src = r'''
int se_cnt = 0;
int bump(int v) { se_cnt++; return v; }
int main() {
    int i, j, acc = 0;
    /* nested switch inside switch inside for with continue */
    for (i = 0; i < 4; i++) {
        switch (i) {
            case 0:
                for (j = 0; j < 3; j++) {
                    if (j == 1) continue;
                    if (j == 2) break;
                    acc += 1;
                }
                break;
            case 1:
                switch (10) {
                    case 10: continue;
                }
                acc += 1000;
            case 2:
                acc += 20;
                break;
            default:
                acc += 300;
        }
        acc += 1;
    }
    /* empty switch still evaluates expression */
    switch (bump(5)) { }
    /* negative & constant-expr case labels */
    switch (-1) {
        case 1 - 2: acc += 7; break;
        default: acc += 999;
    }
    printf("%d %d\n", acc, se_cnt);
    return 0;
}
'''
    # i=0: inner j=0 -> acc+=1, j=1 continue inner, j=2 break inner; switch break; acc+=1 -> acc=2
    # i=1: nested switch case 10 -> continue outer for! (skips acc+=1000 and acc+=1) -> acc=2
    # i=2: acc+=20, break, acc+=1 -> acc=23
    # i=3: default acc+=300, acc+=1 -> acc=324
    # bump(5) -> se_cnt=1; case -1 -> acc+=7 -> 331
    check_all_modes("t5_switch_edges", src, "331 1\n")

    # Duff's device (case inside nested loop) must be a compile error, not silent wrong code
    duff1 = r'''
int main() {
    int n = 5, s = 0;
    switch (n) {
        case 0: do { s++;
        case 1: s++;
        } while (--n > 0);
    }
    return s;
}
'''
    err1 = compile_and_run(duff1, [], expect_compile_fail=True)
    assert "case" in err1 or "default" in err1, f"unexpected Duff error: {err1}"

    duff2 = r'''
int main() {
    int i, s = 0;
    switch (1) {
        for (i = 0; i < 3; i++) {
            case 1: s += i;
        }
    }
    return s;
}
'''
    err2 = compile_and_run(duff2, [], expect_compile_fail=True)
    assert "case" in err2 or "default" in err2, f"unexpected Duff2 error: {err2}"


def test_t6_ptrarr_edges():
    src = r'''
char *g_names[2] = {"foo", "bar"};
int main() {
    static char *st[2] = {"hi", "lo"};
    char *loc[2] = {"ab", "cd"};
    printf("%s %s %s %s %c %d\n", g_names[0], g_names[1], st[1], loc[0], loc[1][0], (int)sizeof(g_names));
    return 0;
}
'''
    check_all_modes("t6_ptrarr_edges", src, "foo bar lo ab c 16\n")

    # ASan positive OOB on local pointer array
    oob_pos = r'''
int main() {
    int *loc[2];
    int x = 1;
    loc[0] = &x;
    return *loc[2];
}
'''
    rc, _, err = compile_and_run(oob_pos, ["--asan"])
    assert rc != 0 and ("out-of-bounds" in err or "IndexError" in err or "ASan" in err), f"expected OOB error, got rc={rc} err={err}"

    # ASan negative OOB on pointer array
    oob_neg = r'''
int main() {
    int *loc[2];
    int x = 1;
    int idx = -1;
    loc[0] = &x;
    loc[idx] = &x;
    return 0;
}
'''
    rc, _, err = compile_and_run(oob_neg, ["--asan"])
    assert rc != 0 and ("out-of-bounds" in err or "IndexError" in err or "ASan" in err), f"expected neg OOB error, got rc={rc} err={err}"

    # ASan stack UAF on local pointer array
    uaf_src = r'''
int *escape_loc() {
    int *loc[2];
    return loc;
}
int main() {
    int *p = escape_loc();
    return p[0];
}
'''
    rc, _, err = compile_and_run(uaf_src, ["--asan"])
    assert rc != 0 and ("out-of-bounds" in err or "IndexError" in err or "ASan" in err), f"expected stack UAF error, got rc={rc} err={err}"


def main():
    test_reference_probes()
    test_t1_comma_edges()
    test_t2_revidx_edges()
    test_t3_dowhile_edges()
    test_t4_protos_edges()
    test_t5_switch_edges()
    test_t6_ptrarr_edges()
    print("   test_trivial_c89: 6 reference probes (x3 modes) + edge/ASan/Duff checks OK")


if __name__ == "__main__":
    main()
