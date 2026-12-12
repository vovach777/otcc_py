#!/usr/bin/env python3
"""Tests for v8.10 Bellard-style object-like text macros, lexer-driven scouts/rollbacks,
#if/#elif constant expressions, ASan negative-macro indexing, and CLI -D."""
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
COMPILER = ROOT / "otcc_py.py"


def compile_py(src_text, extra_args=None, src_name="t.c"):
    cmd = [sys.executable, str(COMPILER), "--src", src_name]
    if extra_args:
        cmd.extend(extra_args)
    return subprocess.run(
        cmd,
        input=src_text.encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )


def run_gcc_and_py(src_text, extra_d=None, tmpdir=None):
    c_path = os.path.join(tmpdir, "t.c")
    bin_path = os.path.join(tmpdir, "t_gcc")
    py_path = os.path.join(tmpdir, "t.py")
    with open(c_path, "w", encoding="utf-8") as f:
        f.write(src_text)

    gcc_cmd = ["gcc", "-O2", "-fno-strict-aliasing", "-w"]
    if extra_d:
        gcc_cmd.extend(extra_d)
    gcc_cmd.extend([c_path, "-o", bin_path])
    r = subprocess.run(gcc_cmd, input=b"", stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert r.returncode == 0, f"gcc failed: {r.stderr.decode()}"

    g_out = subprocess.run([bin_path], input=b"", stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert g_out.returncode == 0, f"gcc bin failed: {g_out.stderr.decode()}"

    c_res = compile_py(src_text, extra_args=extra_d)
    assert c_res.returncode == 0, f"otcc_py failed: {c_res.stderr.decode()}"
    with open(py_path, "wb") as f:
        f.write(c_res.stdout)

    env = dict(os.environ, OTCC_LSAN="0")
    p_out = subprocess.run(
        [sys.executable, py_path],
        input=b"",
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=env,
    )
    assert p_out.returncode == 0, f"py failed: {p_out.stderr.decode()}"
    assert g_out.stdout == p_out.stdout, (
        f"output mismatch:\ngcc:\n{g_out.stdout.decode()}\npy:\n{p_out.stdout.decode()}"
    )
    return c_res.stdout.decode("utf-8")


def test_text_macros_vs_gcc(tmpdir):
    code = r"""
#include <stdio.h>

#define FLAG
#define MASK 0xFFFFFFFFu
#define TOP (0x80000000)
#define HB (1u << 31)
#define P putchar
#define MSG "hi"
#define K (5)
#define NEGM (-1)
#define NEG_PLAIN -7
#define POS_PLAIN +9
#define E (2 + 3)
#define S 2 + 3
#define WLOG 10
#define WSIZE (1 << WLOG)
#define WMASK ((1 << WLOG) - 1)
#define M_INNER (10 + 20)
#define M_OUTER (M_INNER * 2)
#define CH_A 'a'
#define CH_NL ('\n')
#define CH_HEX ('\x7f')
#define CH_NEG ('\x80')
#define CH_DIFF ('z' - 'a' + 1)
#define BIT_OPS ((0x5Au & 0x3CL) | (010 ^ 077))
#define COM (3 /* inline comment */ + 4) // trailing comment
#define CONT (10 + \
              20)
#define IMIN (-2147483647 - 1)

#define AX &x
#define BUMP_G g_cnt = g_cnt + 5
#define INC_G g_cnt++

#if 0
#define SKIPPED_FUNC(x) ((x) + 1)
#if 1 / 0
#endif
#endif

int g_cnt = 10;
int g_neg = NEGM;
int g_arr[E];

void bump_ptr(int *p) {
    *p = *p + 7;
}

void modify_global(void) {
    BUMP_G;
    INC_G;
}

int test_escape(void) {
    int x = 100;
    bump_ptr(AX);
    return x;
}

int test_self_rec(void) {
    int A = 41;
#define A A + 1
    int r = A;
#undef A
    return r;
}

int test_fn_local_define(void) {
#define FN_LOCAL 123
    int a = FN_LOCAL;
#undef FN_LOCAL
#define FN_LOCAL 456
    int b = FN_LOCAL;
#undef FN_LOCAL
    return a * 1000 + b;
}

int main(void) {
    int if_res = 0;
#if defined(FLAG) && defined K && !defined(NO_SUCH_MAC) && (UNDEF_ZERO == 0)
    if_res += 1;
#endif
#if MASK > 0 && (MASK >> 28) == 15 && (HB >> 28) == 8
    if_res += 2;
#endif
#if S * 2 == 8
    if_res += 4;
#endif
#if 0 && (1 / 0)
    if_res += 8;
#elif (K == 5) && (WSIZE == 1024)
    if_res += 16;
#else
    if_res += 32;
#endif
#if 1 || (1 / 0)
    if_res += 64;
#endif

    int m_shr = MASK >> 28;
    int top_div = TOP / 3;
    int hb_shr = HB >> 28;
    int loc_arr[K];
    loc_arr[0] = 77;
    g_arr[0] = 88;

    P('[');
    printf("%s] %d %d %d %d %d %d\n", MSG, m_shr, top_div, hb_shr, K, NEGM, E);
    printf("%d %d %d %d %d %d\n", S * 2, M_OUTER, WSIZE, WMASK, BIT_OPS, if_res);
    printf("%d %d %d %d %d %d %d %d\n", CH_A, CH_NL, CH_HEX, CH_NEG, CH_DIFF, COM, CONT, IMIN);
    printf("%d %d %d %d\n", 10 - NEGM, -NEGM, NEGM * 3, ~NEGM);

    modify_global();
    printf("esc=%d g=%d gneg=%d rec=%d fnloc=%d arr=%d,%d\n",
           test_escape(), g_cnt, g_neg, test_self_rec(),
           test_fn_local_define(), loc_arr[0], g_arr[0]);
    return 0;
}
"""
    py_src = run_gcc_and_py(code, tmpdir=tmpdir)
    assert "global g_cnt" in py_src, "expected 'global g_cnt' in generated Python"
    assert "_slot(" in py_src, "expected '_slot(' for escaped local x via #define AX &x"


def test_compile_errors():
    cases = [
        ("func_like", "#define F(x) ((x)+1)\nint main(void) { return 0; }\n", 1),
        ("func_like_0", "#define G() 42\nint main(void) { return 0; }\n", 1),
        ("div_zero_if", "#if 1 / 0\n#endif\nint main(void) { return 0; }\n", 1),
        ("trailing_if", "#if 1 2\n#endif\nint main(void) { return 0; }\n", 1),
        ("missing_name", "#define 123\nint main(void) { return 0; }\n", 1),
        # Call-site line number in diagnostic for error inside macro body (defined line 1, used line 5)
        (
            "callsite_line",
            "#define BAD_TYPE long long long\n"
            "int main(void) {\n"
            "    int ok = 1;\n"
            "    ok = ok + 1;\n"
            "    BAD_TYPE x = 0;\n"
            "    return ok;\n"
            "}\n",
            5,
        ),
    ]
    for name, src_text, exp_line in cases:
        r = compile_py(src_text, src_name=f"{name}.c")
        err = r.stderr.decode("utf-8", errors="replace")
        assert r.returncode == 1, f"{name}: expected exit 1, got {r.returncode} (err={err!r})"
        assert f"{name}.c:{exp_line}: error:" in err, (
            f"{name}: expected {name}.c:{exp_line}: error:, got {err!r}"
        )


def test_asan_negative_macro(tmpdir):
    # Case 1: #define NEGM (-1); int s = NEGM; a[s]
    code1 = """
#include <stdio.h>
#define NEGM (-1)
int main(void) {
    int a[4];
    int s = NEGM;
    a[0] = 1;
    printf("%d\\n", a[s]);
    return 0;
}
"""
    # Case 2: #define NEG s = -1 (scout must see assignment through macro!)
    code2 = """
#include <stdio.h>
#define NEG s = -1
int main(void) {
    int a[4];
    int s = 0;
    a[0] = 1;
    NEG;
    printf("%d\\n", a[s]);
    return 0;
}
"""
    # Case 3: #undef POS followed by int POS = -1; a[POS]
    code3 = """
#include <stdio.h>
#define POS 1
#undef POS
int main(void) {
    int a[4];
    int POS = -1;
    a[0] = 1;
    printf("%d\\n", a[POS]);
    return 0;
}
"""
    for idx, code in enumerate((code1, code2, code3), 1):
        c_res = compile_py(code, extra_args=["--asan"], src_name=f"neg_mac_{idx}.c")
        assert c_res.returncode == 0, f"case {idx} compile failed: {c_res.stderr.decode()}"
        py_path = os.path.join(tmpdir, f"neg_mac_{idx}.py")
        with open(py_path, "wb") as f:
            f.write(c_res.stdout)
        r = subprocess.run(
            [sys.executable, py_path],
            input=b"",
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        err = r.stderr.decode("utf-8", errors="replace")
        assert r.returncode != 0, f"case {idx}: expected ASan trap"
        assert "[ASan] negative out-of-bounds" in err, f"case {idx}: unexpected stderr: {err!r}"


def test_cli_d_macros(tmpdir):
    code = """
#include <stdio.h>
int main(void) {
    int m = MASK >> 28;
    printf("%d %d %d %d %d %d\\n", m, K, NEGM, E, S * 2, FLAG);
    return 0;
}
"""
    run_gcc_and_py(
        code,
        extra_d=["-DMASK=0xFFFFFFFFu", "-DK=(5)", "-DNEGM=(-1)", "-DE=(2+3)", "-DS=2+3", "-DFLAG"],
        tmpdir=tmpdir,
    )

    r = compile_py("int main(void) { return 0; }\n", extra_args=["-D123=1"])
    assert r.returncode == 1, f"expected exit 1 for -D123=1, got {r.returncode}"


def main():
    with tempfile.TemporaryDirectory() as td:
        test_text_macros_vs_gcc(td)
        test_compile_errors()
        test_asan_negative_macro(td)
        test_cli_d_macros(td)
    print("   test_macros: Bellard text macros, scouts, #if/#elif, ASan, CLI -D vs gcc ok")


if __name__ == "__main__":
    main()
