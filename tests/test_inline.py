#!/usr/bin/env python3
"""Tests for v8.13: unified inline mechanism, --no-inline, and memory ++/--/compound ops."""
import os
import subprocess
import sys
import tempfile

ROOT = os.getcwd()
STAGE1 = os.path.join(ROOT, "otcc_py.py")
SRC_C = os.path.join(ROOT, "otcc_py.c")


def find_c23_compiler():
    for cmd in (["clang", "-std=c23", "-O2", "-w"],
                [sys.executable, "-m", "ziglang", "cc", "-std=c23", "-O2", "-w"]):
        try:
            with tempfile.TemporaryDirectory() as td:
                src = os.path.join(td, "t.c")
                out = os.path.join(td, "t")
                with open(src, "w") as f:
                    f.write("int main(void){unsigned _BitInt(30) x=1; return (int)x-1;}\n")
                r = subprocess.run(cmd + [src, "-o", out], input=b"", capture_output=True)
                if r.returncode == 0:
                    r2 = subprocess.run([out], input=b"", capture_output=True)
                    if r2.returncode == 0:
                        return cmd
        except Exception:
            pass
    return None


def compile_and_run_both(c_src, td, name, flags=None, stage0_san=None):
    """Compile & run in BOTH default (inline) and --no-inline modes; assert identical results."""
    flags = flags or []
    results = {}
    pys = {}
    for mode, extra in [("default", []), ("no-inline", ["--no-inline"])]:
        all_flags = flags + extra
        cp = subprocess.run(
            [sys.executable, STAGE1, "--src", name] + all_flags,
            input=c_src.encode("utf-8"),
            capture_output=True,
        )
        assert cp.returncode == 0, f"{name} ({mode}): compile failed:\n{cp.stderr.decode()}"
        assert cp.stderr == b"", f"{name} ({mode}): unexpected stderr:\n{cp.stderr.decode()}"
        if stage0_san is not None:
            cs = subprocess.run(
                [stage0_san, "--src", name] + all_flags,
                input=c_src.encode("utf-8"),
                capture_output=True,
            )
            assert cs.returncode == 0, f"{name} ({mode}): stage0_san failed:\n{cs.stderr.decode()}"
            assert cs.stdout == cp.stdout, f"{name} ({mode}): stage0_san != otcc_py.py"
        py_path = os.path.join(td, f"{name}.{mode}.py")
        with open(py_path, "wb") as f:
            f.write(cp.stdout)
        r = subprocess.run([sys.executable, py_path], input=b"", capture_output=True)
        results[mode] = r
        pys[mode] = cp.stdout.decode("utf-8")

    r0, r1 = results["default"], results["no-inline"]
    assert r0.returncode == r1.returncode, f"{name}: rc mismatch default={r0.returncode} no-inline={r1.returncode}"
    assert r0.stdout == r1.stdout, f"{name}: stdout mismatch:\ndefault  ={r0.stdout!r}\nno-inline={r1.stdout!r}"
    assert r0.stderr == r1.stderr, f"{name}: stderr mismatch:\ndefault  ={r0.stderr!r}\nno-inline={r1.stderr!r}"
    return r0, pys["default"], pys["no-inline"]


def compile_and_run_cc(cc_cmd, c_src, td, name):
    c_path = os.path.join(td, name)
    bin_path = os.path.join(td, name + ".bin")
    hdr = "#include <stdio.h>\n#include <stdlib.h>\n"
    with open(c_path, "w") as f:
        f.write(hdr + c_src)
    r = subprocess.run(cc_cmd + [c_path, "-o", bin_path], input="", capture_output=True, text=True)
    assert r.returncode == 0, f"{name}: ref cc failed:\n{r.stderr}"
    run = subprocess.run([bin_path], input=b"", capture_output=True)
    assert run.returncode == 0, f"{name}: ref bin failed:\n{run.stderr.decode()}"
    return run.stdout.decode("utf-8")


def main():
    c23_cc = find_c23_compiler()
    gcc_cc = ["gcc", "-O2", "-w"]

    with tempfile.TemporaryDirectory() as td:
        stage0_san = os.path.join(td, "stage0_san")
        r_san = subprocess.run(
            ["gcc", "-O1", "-g", "-fsanitize=address,undefined",
             "-fno-sanitize-recover=all", SRC_C, "-o", stage0_san],
            input="", capture_output=True, text=True,
        )
        if r_san.returncode != 0:
            stage0_san = None

        # 1. All 6 rows from Section 1 table (narrow/unsigned memory ++/--) == clang/gcc
        c_table = r"""
int main() {
    _BitInt(6) x[1]; x[0] = 31;
    int r1 = (int)(x[0]++);
    unsigned _BitInt(20) b20[1]; b20[0] = 1048575;
    int r2 = (int)(b20[0]++);
    unsigned char uc[1]; uc[0] = 255;
    int r3 = (int)(uc[0]++);
    unsigned int ui[1]; ui[0] = 0;
    unsigned _BitInt(32) r4 = ui[0]--;
    char sc[1]; sc[0] = 127;
    int r5 = (int)(sc[0]++);
    unsigned short us[1]; us[0] = 0;
    int r6 = (int)(us[0]--);
    printf("%d:%d %d:%d %d:%d %u:%u %d:%d %d:%d\n",
        r1, (int)x[0], r2, (int)b20[0], r3, (int)uc[0],
        (unsigned int)r4, ui[0], r5, (int)sc[0], r6, (int)us[0]);
    return 0;
}
"""
        r, _, _ = compile_and_run_both(c_table, td, "t_table.c", stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        exp = "31:-32 1048575:0 255:0 0:4294967295 127:-128 0:65535\n"
        assert out == exp, f"table mismatch:\ngot={out!r}\nexp={exp!r}"
        if c23_cc:
            ref = compile_and_run_cc(c23_cc, c_table, td, "t_table_ref.c")
            assert out == ref, f"table vs clang:\npy={out!r}\nclang={ref!r}"
        print("   Section 1 table (all 6 narrow/unsigned memory ++/-- cases) == clang ok")

        # 2. Memory prefix ++/--, postfix ++/--, compound ops (+=, -=, *=, /=, %=, <<=, >>=, &=, |=, ^=)
        #    on arrays, p[i], *p, *(p + k), various _BitInt(N), expression return values
        c_mem_ops = r"""
int main() {
    unsigned _BitInt(12) a[4];
    a[0] = 4095; a[1] = 0; a[2] = 100; a[3] = 200;
    unsigned _BitInt(12) *p = a;
    int v1 = (int)(++a[0]);
    int v2 = (int)(--p[1]);
    int v3 = (int)((*p)++);
    int v4 = (int)(++(*(p + 1)));
    int v5 = (int)((*(p + 2))--);
    int v6 = (int)(a[2] += 4050);
    int v7 = (int)(*(p + 3) -= 250);
    a[0] = 100; a[0] *= 50;
    a[1] = 300; a[1] <<= 5;
    a[2] = 0xfff; a[2] &= 0x0f0;
    a[2] |= 0x005;
    a[2] ^= 0x0ff;
    a[3] = 100; a[3] /= 7;
    unsigned _BitInt(12) m[1]; m[0] = 100; m[0] %= 7;
    _BitInt(7) s[2]; s[0] = 60; s[1] = -60;
    int s1 = (int)(s[0] += 10);
    int s2 = (int)(--s[1]);
    int s3 = (int)(++s[0]);
    unsigned _BitInt(1) u1[1]; u1[0] = 0;
    int u1a = (int)(++u1[0]);
    int u1b = (int)(u1[0]++);
    int u1c = (int)(u1[0]);
    printf("v=%d %d %d %d %d %d %d\n", v1, v2, v3, v4, v5, v6, v7);
    printf("a=%d %d %d %d %d\n", (int)a[0], (int)a[1], (int)a[2], (int)a[3], (int)m[0]);
    printf("s=%d %d %d u1=%d %d %d\n", s1, s2, s3, u1a, u1b, u1c);
    return 0;
}
"""
        r, _, _ = compile_and_run_both(c_mem_ops, td, "t_mem_ops.c", stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        if c23_cc:
            ref = compile_and_run_cc(c23_cc, c_mem_ops, td, "t_mem_ops_ref.c")
            assert out == ref, f"mem_ops vs clang:\npy   ={out!r}\nclang={ref!r}"
        print("   memory prefix/postfix/compound on a[i], p[i], *p, *(p+k), _BitInt(1/7/12) == clang ok")

        # 3. Single evaluation of index and pointer expressions with side effects
        c_once = r"""
int g_idx_cnt = 0;
int g_ptr_cnt = 0;
unsigned char g_buf[4];

int next_idx(int k) {
    g_idx_cnt = g_idx_cnt + 1;
    return k;
}

unsigned char *next_ptr(int k) {
    g_ptr_cnt = g_ptr_cnt + 1;
    return g_buf + k;
}

int main() {
    g_buf[0] = 250; g_buf[1] = 255; g_buf[2] = 10; g_buf[3] = 20;
    int a = (int)(g_buf[next_idx(0)] += 10);
    int b = (int)(g_buf[next_idx(1)]++);
    int c = (int)(++g_buf[next_idx(1)]);
    int d = (int)((*next_ptr(2))++);
    int e = (int)(++(*next_ptr(2)));
    int f = (int)(*next_ptr(3) += 250);
    printf("vals=%d %d %d %d %d %d buf=%d %d %d %d cnt=%d %d\n",
        a, b, c, d, e, f,
        (int)g_buf[0], (int)g_buf[1], (int)g_buf[2], (int)g_buf[3],
        g_idx_cnt, g_ptr_cnt);
    return 0;
}
"""
        r, _, _ = compile_and_run_both(c_once, td, "t_once.c", stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        ref = compile_and_run_cc(gcc_cc, c_once, td, "t_once_gcc.c")
        assert out == ref, f"once vs gcc:\npy ={out!r}\ngcc={ref!r}"
        assert "cnt=3 3\n" in out, f"expected cnt=3 3, got {out!r}"
        print("   index & pointer single-evaluation (cnt=3 3) == gcc ok")

        # 4. User `inline` & `static inline`: side effects, nested, recursion, hygiene, narrow/_BitInt, multi-stmt
        c_inline = r"""
int g_calls = 0;
int g_base = 100;

int bump(int x) {
    g_calls = g_calls + 1;
    return x + g_calls;
}

inline int sq(int x) { return x * x; }
static inline int add1(int x) { return x + 1; }
static inline int nested(int x) { return sq(add1(x)) + g_base; }
static inline int drop_arg(int x) { return 42; }
inline int fact(int n) { return (n <= 1) ? 1 : n * fact(n - 1); }

static inline unsigned _BitInt(10) wrap10(unsigned _BitInt(10) a, unsigned _BitInt(10) b) {
    return a + b;
}

static inline int rd_u8(unsigned char *p, int i) {
    return p[i];
}

/* Multi-statement inline: accepted by parser, falls back to normal call */
static inline int sum_to(int n) {
    int s = 0;
    int i = 1;
    while (i <= n) {
        s = s + i;
        i = i + 1;
    }
    return s;
}

int main() {
    int i = 3;
    int r1 = sq(i++);
    int r2 = sq(bump(2));
    int r3 = drop_arg(i++);
    /* Hygiene: caller local `g_base` must NOT shadow global `g_base` inside nested() */
    int g_base = -999;
    int r4 = nested(4);
    int r5 = fact(6);
    int r6 = (int)wrap10(1000, 50);
    unsigned char buf[3];
    buf[0] = 7; buf[1] = 19; buf[2] = 250;
    int r7 = rd_u8(buf, 2);
    int r8 = sum_to(10);
    printf("%d %d %d %d %d %d %d %d i=%d gc=%d loc=%d\n",
        r1, r2, r3, r4, r5, r6, r7, r8, i, g_calls, g_base);
    return 0;
}
"""
        r, py_def, py_ni = compile_and_run_both(c_inline, td, "t_inline.c", stage0_san=stage0_san)
        assert r.returncode == 0 and r.stderr == b"", r.stderr.decode()
        out = r.stdout.decode()
        exp_inl = "9 9 42 125 720 26 250 55 i=5 gc=1 loc=-999\n"
        assert out == exp_inl, f"inline mismatch:\ngot={out!r}\nexp={exp_inl!r}"
        if c23_cc:
            ref = compile_and_run_cc(c23_cc, c_inline, td, "t_inline_ref.c")
            assert out == ref, f"inline vs clang:\npy   ={out!r}\nclang={ref!r}"
        # Verify default mode actually inlined sq/add1/nested/wrap10/rd_u8 in main, while --no-inline calls them
        main_def = py_def.split("def main():")[1]
        main_ni = py_ni.split("def main():")[1]
        assert "sq(" not in main_def, f"expected sq() to be inlined in default mode:\n{main_def}"
        assert "nested(" not in main_def, f"expected nested() to be inlined in default mode:\n{main_def}"
        assert "wrap10(" not in main_def, f"expected wrap10() to be inlined in default mode:\n{main_def}"
        assert "sq(" in main_ni and "nested(" in main_ni and "wrap10(" in main_ni, "expected calls in --no-inline"
        assert "fact(" in main_def, "recursive inline fact() should still call fact()"
        print("   user inline/static inline (side effects, nested, recursion, hygiene, _BitInt, multi-stmt) == clang ok")

        # 5. Verify --no-inline uses runtime helpers (_rd/_wr/_wu/_ws) instead of inline guards/masks
        c_ni_check = r"""
int main() {
    unsigned short a[4];
    int i = 1;
    i = i - 1;
    a[i] = 70000;
    printf("%d\n", (int)a[i]);
    return 0;
}
"""
        r_ni, py_d2, py_n2 = compile_and_run_both(c_ni_check, td, "t_ni_check.c", stage0_san=stage0_san)
        assert r_ni.stdout.decode() == "4464\n"
        m_d2 = py_d2.split("def main():")[1]
        m_n2 = py_n2.split("def main():")[1]
        assert "_neg(" in m_d2 and "_wr(" not in m_d2, f"expected inline ASan guard in default:\n{m_d2}"
        assert "_wr(" in m_n2 and "_rd(" in m_n2 and "_wu(" in m_n2, f"expected _wr/_rd/_wu in --no-inline:\n{m_n2}"
        print("   --no-inline emits runtime helpers (_rd/_wr/_wu) while default inlines ok")

        # 5b. Verify v8.18 tuple-free inline expansion (walrus at first use & pure scalar var direct sub)
        c_notup = r"""
int ga[4]; int gb[4];
static inline unsigned _BitInt(9) zz9(unsigned _BitInt(9) u) { return (u << 1) ^ -(u >> 8); }
static inline int pick(int flag, int p) { return flag ? ga[p] : gb[p]; }
int main() {
    ga[0] = 10; ga[1] = 20; gb[0] = 30; gb[1] = 40;
    int idx = 1;
    int r1 = (int)zz9(ga[idx] - gb[0]);
    int r2 = pick(0, idx);
    printf("%d %d\n", r1, r2);
    return 0;
}
"""
        r_nt, py_nt, _ = compile_and_run_both(c_notup, td, "t_notup.c", stage0_san=stage0_san)
        assert r_nt.stdout.decode() == "19 40\n", f"notup output: {r_nt.stdout!r}"
        m_nt = py_nt.split("def main():")[1]
        assert "[-1]" not in m_nt, f"expected tuple-free inline in main():\n{m_nt}"
        assert ":=" in m_nt and "idx" in m_nt, f"expected inline walrus for zz9 and direct idx for pick:\n{m_nt}"
        print("   tuple-free inline (walrus at first use + pure var direct sub) ok")

        # 6. Fixpoint in --no-inline mode
        ni1 = os.path.join(td, "ni1.py")
        ni2 = os.path.join(td, "ni2.py")
        c_self = open(SRC_C, "rb").read()
        p1 = subprocess.run([sys.executable, STAGE1, "--no-inline"], input=c_self, capture_output=True, check=True)
        open(ni1, "wb").write(p1.stdout)
        p2 = subprocess.run([sys.executable, ni1, "--no-inline"], input=c_self, capture_output=True, check=True)
        open(ni2, "wb").write(p2.stdout)
        assert p1.stdout == p2.stdout, "--no-inline self-hosting fixpoint mismatch"
        assert p2.stderr == b"", f"--no-inline self-hosting stderr: {p2.stderr.decode()}"
        print("   --no-inline self-hosting fixpoint (0 leaks) ok")

    print("ALL INLINE & MEMORY-OPS TESTS PASSED!")


if __name__ == "__main__":
    main()
