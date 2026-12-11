#!/usr/bin/env python3
"""Tests for v8.24 core type chain & multidimensional arrays:
- Reference probes in research/claude/c89_probe/core/ (md_basic, md_ioccc, md_oob)
- 2D/3D/4D arrays (global, local, static local), flat storage, compile-time strides
- Pointer-to-array int (*p)[N] (++, --, +=, -=, p - a, (*p)[j], sizeof(*p))
- Array parameters int a[][N], int a[M][N], int a[][3][4], K&R multi-dim params
- Nested brace initializers (full, partial zero-fill, flat, unsized outer dim, char rows)
- Compound assign & inc/dec on multi-dim elements, *(*(a+i)+j) = v, reverse indexing
- typedef for array & pointer-to-array
- ASan OOB (positive and negative) on multi-dim arrays
- __OTCC_PY_VERSION__ == 905
"""
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OTCC = str(ROOT / "otcc_py.py")
CORE_DIR = ROOT / "research" / "claude" / "c89_probe" / "core"
MODES = [("default", []), ("compact", ["--compact"]), ("no-inline", ["--no-inline"])]


def compile_and_run(c_src: str, flags=None):
    flags = flags or []
    r = subprocess.run(
        [sys.executable, OTCC] + flags,
        input=c_src.encode("utf-8"),
        capture_output=True,
    )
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
    for pname in ("md_basic", "md_ioccc"):
        cfile = CORE_DIR / f"{pname}.c"
        exp = (CORE_DIR / f"{pname}.expected").read_text(encoding="utf-8")
        src = cfile.read_text(encoding="utf-8")
        check_all_modes(cfile.name, src, exp)

    oob_src = (CORE_DIR / "md_oob.c").read_text(encoding="utf-8")
    for mname, flags in [("asan", ["--asan"]), ("asan+no-inline", ["--asan", "--no-inline"])]:
        rc, _, err = compile_and_run(oob_src, flags)
        assert rc != 0 and ("buffer-overflow" in err or "out-of-bounds" in err or "IndexError" in err), (
            f"md_oob.c [{mname}] expected ASan OOB, got rc={rc}, err={err!r}"
        )


def test_ptr_to_array_arith_and_mut():
    src = r'''
int main() {
    int a[4][3];
    int i, j;
    int (*p)[3];
    for (i = 0; i < 4; i++)
        for (j = 0; j < 3; j++)
            a[i][j] = i * 10 + j;
    p = a;
    p++;
    int d1 = (int)(p - a);
    p += 2;
    int d2 = (int)(p - a);
    p--;
    int d3 = (int)(p - a);
    int d_neg = (int)(a - p);
    (*p)[1] = 77;
    (*p)[2] += 5;
    (*p)[0]++;
    *(*(a + 3) + 2) = 99;
    int (*q)[3] = ++p;
    int d4 = (int)(q - a);
    int (*r)[3] = p--;
    int d5 = (int)(r - a);
    int d6 = (int)(p - a);
    printf("%d %d %d %d %d %d %d\n", d1, d2, d3, d_neg, d4, d5, d6);
    printf("%d %d %d %d\n", a[2][0], a[2][1], a[2][2], a[3][2]);
    printf("%d %d %d\n", (int)sizeof(p), (int)sizeof(*p), (int)sizeof((*p)[0]));
    return 0;
}
'''
    check_all_modes("ptr_to_array_arith_and_mut", src, "1 3 2 -2 3 3 2\n21 77 27 99\n8 12 4\n")


def test_3d_4d_and_params():
    src = r'''
int sum3(int t[][3][4], int n) {
    int i, j, k, s = 0;
    for (i = 0; i < n; i++)
        for (j = 0; j < 3; j++)
            for (k = 0; k < 4; k++)
                s += t[i][j][k];
    return s;
}
int knr_sum(a, n)
int a[][3];
int n;
{
    int i, j, s = 0;
    for (i = 0; i < n; i++)
        for (j = 0; j < 3; j++)
            s += a[i][j];
    return s;
}
int main() {
    int t[2][3][4];
    int m[2][3];
    int i, j, k;
    for (i = 0; i < 2; i++)
        for (j = 0; j < 3; j++)
            for (k = 0; k < 4; k++)
                t[i][j][k] = i * 100 + j * 10 + k;
    for (i = 0; i < 2; i++)
        for (j = 0; j < 3; j++)
            m[i][j] = i * 3 + j + 1;
    t[1][2][3] += 7;
    m[1][2]++;
    ++m[0][0];
    int rev = 1[m][2];
    printf("%d %d %d %d\n", sum3(t, 2), knr_sum(m, 2), rev, m[0][0]);
    printf("%d %d %d %d\n", (int)sizeof(t), (int)sizeof(t[0]), (int)sizeof(t[0][0]), (int)sizeof(t[0][0][0]));
    return 0;
}
'''
    # sum3(t, 2): base sum = 2*3*4 avg: i in {0,100} (12 each => 1200), j in {0,10,20} (8 each => 240), k in {0,1,2,3} (6 each => 36) => 1476 + 7 = 1483
    # m: originally 1..6 (sum 21), m[1][2]++ (6->7), ++m[0][0] (1->2) => sum 23, rev = m[1][2] = 7, m[0][0] = 2
    check_all_modes("3d_4d_and_params", src, "1483 23 7 2\n96 48 16 4\n")


def test_initializers_and_typedef():
    src = r'''
typedef int row3[3];
typedef int (*row3_p)[3];
int g_part[3][2] = {{1}, {3, 4}};
int g_flat[2][2] = {10, 20, 30, 40};
int g_uns[][2] = {{7, 8}, {9, 10}, {11, 12}};
char g_str[2][6] = {"hi", "ok!"};

int bump_static() {
    static int st[2][2] = {{1, 2}, {3, 4}};
    st[1][0] += 10;
    return st[0][1] + st[1][0];
}

int main() {
    int loc[2][3] = {{5}, {6, 7}};
    row3_p rp = loc;
    printf("%d %d %d %d %d\n", g_part[0][0], g_part[0][1], g_part[1][0], g_part[1][1], g_part[2][1]);
    printf("%d %d %d %d\n", g_flat[0][1], g_flat[1][0], g_uns[2][1], (int)sizeof(g_uns));
    printf("%s %s\n", g_str[0], g_str[1]);
    printf("%d %d %d %d\n", loc[0][0], loc[0][2], rp[1][1], (int)sizeof(row3));
    printf("%d %d\n", bump_static(), bump_static());
    return 0;
}
'''
    check_all_modes(
        "initializers_and_typedef",
        src,
        "1 0 3 4 0\n20 30 12 24\nhi ok!\n5 0 7 12\n15 25\n",
    )


def test_asan_oob_edges():
    neg_src = r'''
int main() {
    int a[3][4];
    int i = -1;
    a[i][0] = 1;
    return 0;
}
'''
    rc, _, err = compile_and_run(neg_src, ["--asan"])
    assert rc != 0 and ("out-of-bounds" in err or "IndexError" in err), f"expected negative OOB, got rc={rc} err={err!r}"

    pta_oob = r'''
int main() {
    int a[2][3];
    int (*p)[3] = a;
    int i = 2;
    p[i][0] = 5;
    return 0;
}
'''
    rc, _, err = compile_and_run(pta_oob, ["--asan"])
    assert rc != 0 and ("buffer-overflow" in err or "out-of-bounds" in err or "IndexError" in err), f"expected pta OOB, got rc={rc} err={err!r}"


def test_version_macro():
    src = r'''
int main() {
    printf("%d\n", __OTCC_PY_VERSION__ >= 905);
    return 0;
}
'''
    check_all_modes("version_macro", src, "1\n")


if __name__ == "__main__":
    test_reference_probes()
    test_ptr_to_array_arith_and_mut()
    test_3d_4d_and_params()
    test_initializers_and_typedef()
    test_asan_oob_edges()
    test_version_macro()
    print("test_core_types: ALL OK")
