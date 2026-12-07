#!/usr/bin/env python3
"""Tests for v8.9 preprocessor constant expressions, strict #define errors,
ASan negative-macro indexing, and CLI -D expressions."""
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


def test_valid_macros_vs_gcc(tmpdir):
    code = r"""
#include <stdio.h>

#define FLAG
#define K (5)
#define NEGM (-1)
#define NEG_PLAIN -7
#define POS_PLAIN +9
#define E (2 + 3)
#define WLOG 10
#define WSIZE (1 << WLOG)
#define WMASK ((1 << WLOG) - 1)
#define MUL_DIV ((-7 / 2) * 10 + (-7 % 2))
#define POS_DIV ((7 / -2) * 10 + (7 % -2))
#define BIT_OPS ((0x5Au & 0x3CL) | (010 ^ 077))
#define UN_OPS ((~0) + (!0) + (!5) + (-(2 + 3)))
#define CMP_OPS ((3 < 4) + (4 <= 4) * 2 + (5 > 6) * 4 + (5 >= 5) * 8 + (5 == 5) * 16 + (5 != 4) * 32)
#define LOG_SC ((0 && (1 / 0)) + (1 || (1 / 0)) * 2 + (1 ? 42 : (1 / 0)) + (0 ? (1 / 0) : 7))
#define NEST_TERN (K == 5 ? (NEGM < 0 ? 111 : 222) : 333)
#define CH_A 'a'
#define CH_NL ('\n')
#define CH_HEX ('\x7f')
#define CH_NEG ('\x80')
#define CH_DIFF ('z' - 'a' + 1)
#define COM (3 /* inline comment */ + 4) // trailing comment
#define CONT (10 + \
              20)
#define IMIN (-2147483647 - 1)

#if 0
#define SKIPPED_FUNC(x) ((x) + 1)
#if 1 / 0
#endif
#endif

int main(void) {
    int if_res = 0;
#if defined(FLAG) && defined K && !defined(NO_SUCH_MAC) && (UNDEF_ZERO == 0)
    if_res += 1;
#endif
#if (WSIZE == 1024) && (WMASK == 1023) && (NEGM == -1)
    if_res += 2;
#endif
#if 0 && (1 / 0)
    if_res += 4;
#endif
#if 1 || (1 / 0)
    if_res += 8;
#endif
#if (K > 3 ? (E == 5) : 0)
    if_res += 16;
#endif
    printf("%d %d %d %d %d %d\n", K, NEGM, NEG_PLAIN, POS_PLAIN, E, WSIZE);
    printf("%d %d %d %d %d %d\n", WMASK, MUL_DIV, POS_DIV, BIT_OPS, UN_OPS, CMP_OPS);
    printf("%d %d %d %d %d %d %d\n", LOG_SC, NEST_TERN, CH_A, CH_NL, CH_HEX, CH_NEG, CH_DIFF);
    printf("%d %d %d %d\n", COM, CONT, IMIN, if_res);
    printf("%d %d %d %d\n", 10 - NEGM, -NEGM, NEGM * 3, ~NEGM);
    return 0;
}
"""
    run_gcc_and_py(code, tmpdir=tmpdir)


def test_compile_errors():
    cases = [
        ("unparen_add", "#define S 2+3\nint main(void) { return S * 2; }\n"),
        ("unparen_after_paren", "#define BAD (2)+3\nint main(void) { return BAD; }\n"),
        ("unparen_shift", "#define SH 1<<8\nint main(void) { return SH; }\n"),
        ("func_like", "#define F(x) ((x)+1)\nint main(void) { return 0; }\n"),
        ("func_like_0", "#define G() 42\nint main(void) { return 0; }\n"),
        ("undef_in_define", "#define U UNDEF_MACRO\nint main(void) { return U; }\n"),
        ("string_in_define", '#define STR "hello"\nint main(void) { return 0; }\n'),
        ("div_zero_define", "#define DZ (1 / 0)\nint main(void) { return DZ; }\n"),
        ("mod_zero_define", "#define MZ (5 % 0)\nint main(void) { return MZ; }\n"),
        ("unbalanced_paren", "#define UB (1 + 2\nint main(void) { return 0; }\n"),
        ("bad_octal", "#define OCT (08)\nint main(void) { return OCT; }\n"),
        ("bad_suffix_ll", "#define LL (1LL)\nint main(void) { return LL; }\n"),
        ("div_zero_if", "#if 1 / 0\n#endif\nint main(void) { return 0; }\n"),
        ("trailing_if", "#if 1 2\n#endif\nint main(void) { return 0; }\n"),
        ("missing_name", "#define 123\nint main(void) { return 0; }\n"),
    ]
    for name, src_text in cases:
        r = compile_py(src_text, src_name=f"{name}.c")
        err = r.stderr.decode("utf-8", errors="replace")
        assert r.returncode == 1, f"{name}: expected exit 1, got {r.returncode} (err={err!r})"
        assert f"{name}.c:1: error:" in err, f"{name}: expected file:line: error:, got {err!r}"


def test_asan_negative_macro(tmpdir):
    code = """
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
    c_res = compile_py(code, src_name="neg_mac.c")
    assert c_res.returncode == 0, f"compile failed: {c_res.stderr.decode()}"
    py_path = os.path.join(tmpdir, "neg_mac.py")
    with open(py_path, "wb") as f:
        f.write(c_res.stdout)
    r = subprocess.run(
        [sys.executable, py_path],
        input=b"",
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    err = r.stderr.decode("utf-8", errors="replace")
    assert r.returncode != 0, "expected ASan trap on a[NEGM]"
    assert "[ASan] negative out-of-bounds" in err, f"unexpected stderr: {err!r}"

    # Also test #undef of a positive macro followed by local variable of same name set to -1
    code2 = """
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
    c_res2 = compile_py(code2, src_name="undef_pos.c")
    assert c_res2.returncode == 0, f"compile failed: {c_res2.stderr.decode()}"
    py_path2 = os.path.join(tmpdir, "undef_pos.py")
    with open(py_path2, "wb") as f:
        f.write(c_res2.stdout)
    r2 = subprocess.run(
        [sys.executable, py_path2],
        input=b"",
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    err2 = r2.stderr.decode("utf-8", errors="replace")
    assert r2.returncode != 0, "expected ASan trap on undef'd POS = -1"
    assert "[ASan] negative out-of-bounds" in err2, f"unexpected stderr: {err2!r}"


def test_cli_d_macros(tmpdir):
    code = """
#include <stdio.h>
int main(void) {
    printf("%d %d %d %d\\n", K, NEGM, E, FLAG);
    return 0;
}
"""
    run_gcc_and_py(
        code,
        extra_d=["-DK=(5)", "-DNEGM=(-1)", "-DE=(2+3)", "-DFLAG"],
        tmpdir=tmpdir,
    )

    # Invalid -D expressions must fail with exit 1
    bad_d = [
        ["-DS=2+3"],
        ["-DBAD=(2)+3"],
        ["-DU=UNDEF"],
        ["-DFOO="],
        ["-D123=1"],
    ]
    for args in bad_d:
        r = compile_py("int main(void) { return 0; }\n", extra_args=args)
        assert r.returncode == 1, f"expected exit 1 for {args}, got {r.returncode}"


def main():
    with tempfile.TemporaryDirectory() as td:
        test_valid_macros_vs_gcc(td)
        test_compile_errors()
        test_asan_negative_macro(td)
        test_cli_d_macros(td)
    print("   test_macros: parenthesized exprs vs gcc, strict errors, ASan NEGM, CLI -D ok")


if __name__ == "__main__":
    main()
